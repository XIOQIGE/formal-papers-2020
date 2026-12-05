module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Richardson, Joseph Y Halpern,
   "Probabilistic Dependency Graphs", arXiv:2012.10800 (v1), https://arxiv.org/abs/2012.10800v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_10800.LimitUniqueness
public import Papers.arxiv_2012_10800.BayesianNetworks
public import Papers.arxiv_2012_10800.FactorGraphs

/-!
# Probabilistic Dependency Graphs: Worked Examples

Concrete worked examples on canonical carriers under standard Lean axioms (`arXiv:2012.10800v1`):
- Example 1: `gunsFloompsPriorPDG_isConsistent`,
  `gunsFloompsInconsistentPDG_isInconsistent`.
- Examples 2–4:
  `smokingBNPDG_optimalDists_eq_singleton`, `smokingBNPDG_limitOptimalDists_eq_singleton`,
  `smokingContradictionPDG_isInconsistent`, `smokingRestrictedPDG_isConsistent`,
  `UnweightedPDG.setSemantics_subset_restrictEdges`, `UnweightedPDG.setSemantics_union`,
  `grokUnionPDG_isInconsistent`.
- Subsection 3.2: `edgeless_infoDeficiency_eq_neg_worldEntropy`,
  `twoNodeSingleEdge_infoDeficiency_eq_neg_srcEntropy`, `twoNodeParallelEdges_infoDeficiency_eq`,
  `twoNodeParallelEdges_infoDeficiency_pos`, `twoNodeCycle_infoDeficiency_eq`,
  `twoNodeCycle_infoDeficiency_ge_neg_log_two`, `twoNodeCycle_corr_infoDeficiency`.
- Example 5: `overdetPDG_optimalDists_zero_eq`,
  `overdetPDG_limitOptimalDists_eq`, `overdetPDG_optimalDists_one_eq`,
  `overdetFG_toPDG_optimalDists_one_eq`, `overdetWFG_optimalDists_one_eq`,
  `overdetNonnegWFG_optimalDists_one_eq`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory InformationTheory Filter Set

namespace Papers.arxiv_2012_10800

open scoped Papers.arxiv_2012_10800

/-! ### 1. Binary PMF Helper and Conditioning Utilities -/

section Helpers

private lemma isProbDist_boolWeights (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbDist (fun b : Bool ↦ if b then p else 1 - p) := by
  rw [isProbDist_iff, Fintype.sum_bool]
  exact ⟨fun b ↦ by cases b <;> simp [hp0, sub_nonneg.2 hp1], by simp⟩

/-- Binary PMF on `Bool` assigning probability $p$ to `true` and $1 - p$ to `false`. -/
def boolPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  IsProbDist.toPMF (isProbDist_boolWeights p hp0 hp1)

/-- Pointwise evaluation of `boolPMF p hp0 hp1`. -/
lemma boolPMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    boolPMF p hp0 hp1 b = ENNReal.ofReal (if b then p else 1 - p) := (rfl)

/-- Probability mass of `true` under `boolPMF p hp0 hp1`. -/
@[simp, grind =] lemma boolPMF_true {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1} :
    boolPMF p hp0 hp1 true = ENNReal.ofReal p := by simp [boolPMF_apply]

/-- Probability mass of `false` under `boolPMF p hp0 hp1`. -/
@[simp, grind =] lemma boolPMF_false {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1} :
    boolPMF p hp0 hp1 false = ENNReal.ofReal (1 - p) := by simp [boolPMF_apply]

/-- Real-valued probability of `true` under `boolPMF p hp0 hp1`. -/
@[grind =] lemma toReal_boolPMF_true {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1} :
    (boolPMF p hp0 hp1 true).toReal = p := by rw [boolPMF_true, ENNReal.toReal_ofReal hp0]

/-- Real-valued probability of `false` under `boolPMF p hp0 hp1`. -/
@[grind =] lemma toReal_boolPMF_false {p : ℝ} {hp0 : 0 ≤ p} {hp1 : p ≤ 1} :
    (boolPMF p hp0 hp1 false).toReal = 1 - p := by
  rw [boolPMF_false, ENNReal.toReal_ofReal (sub_nonneg.2 hp1)]

private lemma map_subsingleton_coord_eq_one {N : Type*} {val : N → Type*}
    (μ : PMF (World val)) (X : N) [Subsingleton (val X)] (x : val X) :
    μ.map (worldCoord val X) x = 1 := by
  have hall : ∀ w : World val, @ite ℝ≥0∞ (x = worldCoord val X w)
      (Classical.propDecidable _) (μ w) 0 = μ w := fun w ↦ by
    split_ifs with h <;> [rfl; exact absurd (Subsingleton.elim x _) h]
  rw [PMF.map_apply, tsum_congr hall, μ.tsum_coe]

private lemma edgeCondPMF_of_subsingleton_src {N E : Type*} {val : N → Type*}
    (G : PDGMultigraph N E val) (μ : PMF (World val)) (e : E) (X : N) (hsrc : G.src e = X)
    [Subsingleton (val X)] (x : val (G.src e)) (hx : μ.map (worldCoord val (G.src e)) x ≠ 0) :
    edgeCondPMF G μ e x hx = μ.map (worldCoord val (G.tgt e)) := by
  subst hsrc; ext y; rw [edgeCondPMF_def, PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun w ↦ ?_; by_cases hy : y = w (G.tgt e)
  · simp only [hy, ite_true, PMF.fiberCond_apply, worldCoord_apply]
    rw [map_subsingleton_coord_eq_one μ (G.src e) x]; simp [Subsingleton.elim (w (G.src e)) x]
  · simp [hy]

private lemma eq_of_matchesEdgeCPD_pure {N E : Type*} {val : N → Type*}
    (U : UnweightedPDG N E val) {μ : PMF (World val)} (e : E) (hmatch : MatchesEdgeCPD U μ e)
    (w : World val) (hw : μ w ≠ 0) (y₀ : val (U.tgt e))
    (hcpd : U.cpd e (w (U.src e)) = PMF.pure y₀) : w (U.tgt e) = y₀ := by
  have hwm : w ∈ μ.support := (μ.mem_support_iff w).2 hw
  have hx : μ.map (worldCoord val (U.src e)) (w (U.src e)) ≠ 0 :=
    ((μ.map _).mem_support_iff _).1 ((PMF.mem_support_map_iff _ μ _).2 ⟨w, hwm, rfl⟩)
  have hy : edgeCondPMF U.toPDGMultigraph μ e (w (U.src e)) hx (w (U.tgt e)) ≠ 0 := by
    rw [edgeCondPMF_def, ← PMF.mem_support_iff, PMF.mem_support_map_iff]
    exact ⟨w, by rw [PMF.support_fiberCond]; exact ⟨rfl, hwm⟩, rfl⟩
  rw [matchesEdgeCPD_iff.1 hmatch (w (U.src e)) hx, hcpd] at hy
  exact (PMF.mem_support_pure_iff y₀ (w (U.tgt e))).1 ((PMF.mem_support_iff _ _).2 hy)

private lemma pure_mem_setSemantics_of_forall {N E : Type*} {val : N → Type*}
    (U : UnweightedPDG N E val) (w₀ : World val)
    (hcpd : ∀ e : E, U.cpd e (w₀ (U.src e)) = PMF.pure (w₀ (U.tgt e))) :
    PMF.pure w₀ ∈ U.setSemantics := by
  classical
  rw [UnweightedPDG.mem_setSemantics_iff]; intro e; rw [matchesEdgeCPD_iff]; intro x hx
  obtain rfl : x = w₀ (U.src e) := by
    rw [PMF.pure_map] at hx
    exact (PMF.mem_support_pure_iff _ _).1 ((PMF.mem_support_iff _ _).2 hx)
  have hfib : (PMF.pure w₀).fiberCond (worldCoord val (U.src e)) (w₀ (U.src e)) hx =
      PMF.pure w₀ := by
    ext w; rw [PMF.fiberCond_apply, PMF.pure_map, worldCoord_apply, PMF.pure_apply_self, inv_one,
      mul_one, Set.indicator_apply]
    by_cases hw : w = w₀ <;> simp [PMF.pure_apply, hw, Set.mem_preimage]
  rw [edgeCondPMF_def, hfib, PMF.pure_map, hcpd e]; rfl

end Helpers

/-! ### 2. Example 1: Guns and Floomps -/

section GunsAndFloomps

/-- Variables of Example 1: `unit`, `floomp`, `gun`. -/
inductive GunsFloompsNode : Type | unit | floomp | gun deriving DecidableEq

/-- Finite-type instance for `GunsFloompsNode`. -/
scoped instance instFintypeGunsFloompsNode : Fintype GunsFloompsNode :=
  Fintype.ofEquiv (Fin 3) ⟨![.unit, .floomp, .gun], fun | .unit => 0 | .floomp => 1 | .gun => 2,
    fun i ↦ by fin_cases i <;> rfl, fun x ↦ by cases x <;> rfl⟩

/-- Variable state spaces for Example 1: `Unit` on `unit` and `Bool` on `floomp` and `gun`. -/
@[expose] def gunsFloompsVal : GunsFloompsNode → Type | .unit => Unit | .floomp | .gun => Bool

/-- Finite-type instance on `gunsFloompsVal X`. -/
scoped instance instFintypeGunsFloompsVal : ∀ X : GunsFloompsNode, Fintype (gunsFloompsVal X)
  | .unit => inferInstanceAs (Fintype Unit) | .floomp | .gun => inferInstanceAs (Fintype Bool)

/-- Decidable equality instance on `gunsFloompsVal X`. -/
scoped instance instDecidableEqGunsFloompsVal :
    ∀ X : GunsFloompsNode, DecidableEq (gunsFloompsVal X)
  | .unit => inferInstanceAs (DecidableEq Unit)
  | .floomp | .gun => inferInstanceAs (DecidableEq Bool)

/-- Subsingleton instance on `gunsFloompsVal .unit`. -/
scoped instance instSubsingletonGunsFloompsValUnit : Subsingleton (gunsFloompsVal .unit) :=
  inferInstanceAs (Subsingleton Unit)

/-- Construct a joint world of `gunsFloompsVal` from `(f, g)` for `floomp` and `gun`. -/
@[expose] def mkGunsFloompsWorld (f g : Bool) : World gunsFloompsVal
  | .unit => () | .floomp => f | .gun => g

private lemma sum_gunsFloompsWorld (f : World gunsFloompsVal → ℝ) :
    ∑ w : World gunsFloompsVal, f w = f (mkGunsFloompsWorld true true) +
      f (mkGunsFloompsWorld true false) + f (mkGunsFloompsWorld false true) +
      f (mkGunsFloompsWorld false false) := by
  let e : World gunsFloompsVal ≃ Bool × Bool := ⟨fun w ↦ (w .floomp, w .gun),
    fun p ↦ mkGunsFloompsWorld p.1 p.2, fun w ↦ funext fun X ↦ by cases X <;> rfl,
    fun ⟨_, _⟩ ↦ rfl⟩
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
    Fintype.sum_bool]; dsimp [e]; ring

/-- Prior edge labels in Example 1: `1 → F` and `1 → G`. -/
inductive GunsFloompsPriorEdge : Type | priorFloomp | priorGun deriving DecidableEq

/-- Finite-type instance for `GunsFloompsPriorEdge`. -/
scoped instance instFintypeGunsFloompsPriorEdge : Fintype GunsFloompsPriorEdge :=
  Fintype.ofEquiv Bool
    ⟨Bool.rec .priorFloomp .priorGun, fun | .priorFloomp => false | .priorGun => true,
      fun b ↦ by cases b <;> rfl, fun e ↦ by cases e <;> rfl⟩

/-- Unweighted PDG for the initial belief state of Example 1 (`1 → F` and `1 → G`). -/
@[expose] def gunsFloompsPriorUnweightedPDG :
    UnweightedPDG GunsFloompsNode GunsFloompsPriorEdge gunsFloompsVal where
  src _ := .unit; tgt | .priorFloomp => .floomp | .priorGun => .gun
  cpd | .priorFloomp => fun _ ↦ boolPMF (9 / 10) (by norm_num) (by norm_num)
      | .priorGun => fun _ ↦ boolPMF (1 / 20) (by norm_num) (by norm_num)

/-- Weighted PDG $(\mathcal{G}_0, \mathbf{p}_0, \mathbf{1}, \mathbf{1})$ of Example 1. -/
@[expose] def gunsFloompsPriorPDG : PDG GunsFloompsNode GunsFloompsPriorEdge gunsFloompsVal :=
  gunsFloompsPriorUnweightedPDG.toPDG

private def gunsFloompsIndepWeight (w : World gunsFloompsVal) : ℝ :=
  cond (w .floomp) (9 / 10 : ℝ) (1 / 10) * cond (w .gun) (1 / 20) (19 / 20)

private lemma isProbDist_gunsFloompsIndepWeight : IsProbDist gunsFloompsIndepWeight := by
  rw [isProbDist_iff, sum_gunsFloompsWorld]
  refine ⟨fun w ↦ ?_, by simp [gunsFloompsIndepWeight, mkGunsFloompsWorld]; norm_num⟩
  dsimp [gunsFloompsIndepWeight]; cases (w .floomp : Bool) <;> cases (w .gun : Bool) <;> norm_num

/-- Independent joint distribution for Example 1 ($\Pr(F) = 9/10$, $\Pr(G) = 1/20$). -/
def gunsFloompsIndepPMF : PMF (World gunsFloompsVal) :=
  IsProbDist.toPMF isProbDist_gunsFloompsIndepWeight

/-- Pointwise evaluation of `gunsFloompsIndepPMF`. -/
@[simp, grind =] lemma gunsFloompsIndepPMF_apply (w : World gunsFloompsVal) :
    gunsFloompsIndepPMF w = ENNReal.ofReal
      (cond (w .floomp) (9 / 10 : ℝ) (1 / 10) * cond (w .gun) (1 / 20) (19 / 20)) := (rfl)

/-- `gunsFloompsIndepPMF` belongs to $[\![\mathcal{M}_0]\!]_{\mathrm{sd}}$ in Example 1. -/
theorem gunsFloompsIndepPMF_mem_setSemantics :
    gunsFloompsIndepPMF ∈ gunsFloompsPriorPDG.setSemantics := by
  rw [PDG.mem_setSemantics_iff]; intro e; rw [matchesEdgeCPD_iff]; intro x hx
  have htr : ∀ (f : World gunsFloompsVal → Bool) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
      (∀ y : Bool, (gunsFloompsIndepPMF.map f y).toReal = (boolPMF p hp0 hp1 y).toReal) →
      gunsFloompsIndepPMF.map f = boolPMF p hp0 hp1 := fun f p hp0 hp1 h ↦ PMF.ext fun y ↦ by
    rw [← ENNReal.ofReal_toReal ((gunsFloompsIndepPMF.map f).apply_ne_top y),
      ← ENNReal.ofReal_toReal ((boolPMF p hp0 hp1).apply_ne_top y), h y]
  let fC : World gunsFloompsVal → Bool := worldCoord gunsFloompsVal .floomp
  let gC : World gunsFloompsVal → Bool := worldCoord gunsFloompsVal .gun
  cases e <;> rw [edgeCondPMF_of_subsingleton_src gunsFloompsPriorPDG.toPDGMultigraph
      gunsFloompsIndepPMF _ .unit rfl x hx] <;>
    [refine htr fC (9 / 10) (by norm_num) (by norm_num) fun y ↦ ?_;
     refine htr gC (1 / 20) (by norm_num) (by norm_num) fun y ↦ ?_] <;>
    · rw [toReal_pmf_map_eq_sum, sum_gunsFloompsWorld]
      cases y <;> simp [fC, gC, worldCoord_apply, mkGunsFloompsWorld] <;> norm_num

/-- Example 1 (, consistent prior PDG). -/
theorem gunsFloompsPriorPDG_isConsistent : gunsFloompsPriorPDG.IsConsistent :=
  (PDG.isConsistent_iff).2 ⟨gunsFloompsIndepPMF, gunsFloompsIndepPMF_mem_setSemantics⟩

/-- Extended edge labels in Example 1: adding `F → G`. -/
inductive GunsFloompsInconsistentEdge : Type | priorFloomp | priorGun | floompToGun
  deriving DecidableEq

/-- Finite-type instance for `GunsFloompsInconsistentEdge`. -/
scoped instance instFintypeGunsFloompsInconsistentEdge : Fintype GunsFloompsInconsistentEdge :=
  Fintype.ofEquiv (Fin 3) ⟨![.priorFloomp, .priorGun, .floompToGun],
    fun | .priorFloomp => 0 | .priorGun => 1 | .floompToGun => 2,
    fun i ↦ by fin_cases i <;> rfl, fun e ↦ by cases e <;> rfl⟩

/-- Unweighted PDG for Example 1 after adding $F \to G$ with $(0.92, 0.08)$. -/
@[expose] def gunsFloompsInconsistentUnweightedPDG :
    UnweightedPDG GunsFloompsNode GunsFloompsInconsistentEdge gunsFloompsVal where
  src | .priorFloomp | .priorGun => .unit | .floompToGun => .floomp
  tgt | .priorFloomp => .floomp | .priorGun | .floompToGun => .gun
  cpd | .priorFloomp => fun _ ↦ boolPMF (9 / 10) (by norm_num) (by norm_num)
      | .priorGun => fun _ ↦ boolPMF (1 / 20) (by norm_num) (by norm_num)
      | .floompToGun => fun (f : Bool) ↦ if f then boolPMF (92 / 100) (by norm_num) (by norm_num)
          else boolPMF (8 / 100) (by norm_num) (by norm_num)

/-- Weighted PDG for the inconsistent three-edge network of Example 1. -/
@[expose] def gunsFloompsInconsistentPDG :
    PDG GunsFloompsNode GunsFloompsInconsistentEdge gunsFloompsVal :=
  gunsFloompsInconsistentUnweightedPDG.toPDG

/-- Example 1: adding $F \to G$ makes the PDG inconsistent. -/
theorem gunsFloompsInconsistentPDG_isInconsistent :
    gunsFloompsInconsistentPDG.IsInconsistent := by
  rw [PDG.isInconsistent_iff, Set.eq_empty_iff_forall_notMem]; intro μ hμ
  rw [PDG.mem_setSemantics_iff] at hμ; simp only [matchesEdgeCPD_iff] at hμ
  let G := gunsFloompsInconsistentPDG.toPDGMultigraph
  let fC : World gunsFloompsVal → Bool := worldCoord gunsFloompsVal .floomp
  let gC : World gunsFloompsVal → Bool := worldCoord gunsFloompsVal .gun
  let u : gunsFloompsVal .unit := ()
  have hu : μ.map (worldCoord gunsFloompsVal .unit) u ≠ 0 := by
    rw [map_subsingleton_coord_eq_one]; exact one_ne_zero
  have hF : μ.map fC = boolPMF (9 / 10) (by norm_num) (by norm_num) :=
    (edgeCondPMF_of_subsingleton_src G μ .priorFloomp .unit rfl u hu).symm.trans
      (hμ .priorFloomp u hu)
  have hG : μ.map gC = boolPMF (1 / 20) (by norm_num) (by norm_num) :=
    (edgeCondPMF_of_subsingleton_src G μ .priorGun .unit rfl u hu).symm.trans
      (hμ .priorGun u hu)
  have hF_t : (μ.map fC true).toReal = 9 / 10 := by rw [hF, toReal_boolPMF_true]
  have hF_f : (μ.map fC false).toReal = 1 / 10 := by rw [hF, toReal_boolPMF_false]; norm_num
  have hG_t : (μ.map gC true).toReal = 1 / 20 := by rw [hG, toReal_boolPMF_true]
  have hF_ne : ∀ b : Bool,
      μ.map (worldCoord gunsFloompsVal .floomp) (b : gunsFloompsVal .floomp) ≠ 0 := fun b h0 ↦ by
    change μ.map fC b = 0 at h0
    cases b <;> [rw [h0, ENNReal.toReal_zero] at hF_f; rw [h0, ENNReal.toReal_zero] at hF_t] <;>
      norm_num at *
  let pairFG : World gunsFloompsVal → Bool × Bool := fun w ↦ (w .floomp, w .gun)
  have hp : ∀ (b : Bool) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
      gunsFloompsInconsistentPDG.cpd .floompToGun (b : gunsFloompsVal .floomp) =
        boolPMF p hp0 hp1 → (μ.map pairFG (b, true)).toReal = (μ.map fC b).toReal * p :=
    fun b p hp0 hp1 hc ↦ by
      have h := toReal_map_edgeProj_eq_mul_edgeCondPMF G μ .floompToGun
        (b : gunsFloompsVal .floomp) (hF_ne b) (true : Bool)
      rw [hμ .floompToGun _ (hF_ne b), hc] at h
      change (μ.map pairFG (b, true)).toReal =
        (μ.map fC b).toReal * (boolPMF p hp0 hp1 true).toReal at h
      rwa [toReal_boolPMF_true] at h
  have hG_law : (μ.map gC true).toReal =
      (μ.map pairFG (true, true)).toReal + (μ.map pairFG (false, true)).toReal := by
    rw [toReal_pmf_map_eq_sum μ gC true, toReal_pmf_map_eq_sum μ pairFG (true, true),
      toReal_pmf_map_eq_sum μ pairFG (false, true), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ ↦ by
      cases hfw : w .floomp <;> cases hgw : w .gun <;> simp [gC, pairFG, hfw, hgw]
  linarith [hp true (92 / 100) (by norm_num) (by norm_num) rfl,
    hp false (8 / 100) (by norm_num) (by norm_num) rfl]

end GunsAndFloomps

/-! ### 3. Examples 2–4: Smoking, Restriction, and Grok's Union -/

section SmokingAndGrok

/-- Bayesian network nodes of Example 2 (, Figure 2(a)):
parents smoke (`ps`), smoking (`s`), second-hand smoke (`sh`), cancer (`c`). -/
inductive SmokingBNNode : Type | ps | s | sh | c deriving DecidableEq

/-- Order equivalence between `SmokingBNNode` and `Fin 4`. -/
@[expose] def smokingBNOrder : SmokingBNNode ≃ Fin 4 :=
  ⟨fun | .ps => 0 | .s => 1 | .sh => 2 | .c => 3, ![.ps, .s, .sh, .c],
    fun x ↦ by cases x <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩

/-- Finite-type instance for `SmokingBNNode`. -/
scoped instance instFintypeSmokingBNNode : Fintype SmokingBNNode :=
  Fintype.ofEquiv (Fin 4) smokingBNOrder.symm

/-- Causal DAG of the smoking Bayesian network $\mathcal{B}$ in Example 2 (,
Figure 2(a)): $PS \to S$, $PS \to SH$, $S \to C$, $SH \to C$. -/
@[expose] def smokingBNDigraph : Digraph SmokingBNNode :=
  Digraph.mk' fun (u v : SmokingBNNode) ↦ match u, v with
    | .ps, .s | .ps, .sh | .s, .c | .sh, .c => true
    | _, _ => false

/-- Decidable adjacency instance for `smokingBNDigraph`. -/
scoped instance instDecidableRelSmokingBNDigraph : DecidableRel smokingBNDigraph.Adj :=
  inferInstanceAs <| DecidableRel (Digraph.mk' fun (u v : SmokingBNNode) ↦ match u, v with
    | .ps, .s | .ps, .sh | .s, .c | .sh, .c => true
    | _, _ => false).Adj

/-- `smokingBNDigraph` is acyclic (Theorem 4.1 non-vacuity witness). -/
theorem smokingBNDigraph_isAcyclic : smokingBNDigraph.IsAcyclic := by
  rw [Digraph.isAcyclic_iff_exists_equiv_fin]
  have hcard : Fintype.card SmokingBNNode = 4 := Fintype.card_congr smokingBNOrder
  refine ⟨smokingBNOrder.trans (finCongr hcard.symm), fun u v huv ↦ ?_⟩
  rw [Fin.lt_def]
  cases u <;> cases v <;> simp [smokingBNDigraph, smokingBNOrder] at huv ⊢

/-- Non-degenerate conditional probability table family for the smoking Bayesian network in
Example 2. -/
@[expose] def smokingBNCPT :
    ∀ v : SmokingBNNode, (smokingBNDigraph.inNeighborSet v → Bool) → Bool → ℝ
  | .ps, _, a => if a then 1 / 4 else 3 / 4
  | .s, u, a =>
      if u ⟨.ps, Digraph.mem_inNeighborSet_iff.2 (by simp [smokingBNDigraph])⟩ then
        if a then 4 / 5 else 1 / 5
      else if a then 1 / 5 else 4 / 5
  | .sh, u, a =>
      if u ⟨.ps, Digraph.mem_inNeighborSet_iff.2 (by simp [smokingBNDigraph])⟩ then
        if a then 3 / 5 else 2 / 5
      else if a then 1 / 10 else 9 / 10
  | .c, u, a =>
      match u ⟨.s, Digraph.mem_inNeighborSet_iff.2 (by simp [smokingBNDigraph])⟩,
        u ⟨.sh, Digraph.mem_inNeighborSet_iff.2 (by simp [smokingBNDigraph])⟩ with
      | true, true => if a then 7 / 10 else 3 / 10
      | true, false => if a then 2 / 5 else 3 / 5
      | false, true => if a then 1 / 2 else 1 / 2
      | false, false => if a then 1 / 10 else 9 / 10

/-- `smokingBNCPT` is a valid CPT family on `smokingBNDigraph`. -/
theorem isCondProbTableFamily_smokingBNCPT :
    IsCondProbTableFamily (α := fun _ ↦ Bool) smokingBNDigraph smokingBNCPT := by
  intro v u
  rw [isProbDist_iff]
  cases v
  · refine ⟨fun a ↦ by cases a <;> norm_num [smokingBNCPT], ?_⟩
    rw [Fintype.sum_bool]; norm_num [smokingBNCPT]
  · refine ⟨fun a ↦ by dsimp [smokingBNCPT]; split_ifs <;> norm_num, ?_⟩
    rw [Fintype.sum_bool]; dsimp [smokingBNCPT]; split_ifs <;> norm_num
  · refine ⟨fun a ↦ by dsimp [smokingBNCPT]; split_ifs <;> norm_num, ?_⟩
    rw [Fintype.sum_bool]; dsimp [smokingBNCPT]; split_ifs <;> norm_num
  · cases hs : u ⟨.s, Digraph.mem_inNeighborSet_iff.2 (by simp [smokingBNDigraph])⟩ <;>
      cases hsh : u ⟨.sh, Digraph.mem_inNeighborSet_iff.2 (by simp [smokingBNDigraph])⟩ <;>
      refine ⟨fun a ↦ by cases a <;> simp [smokingBNCPT, hs, hsh] <;> norm_num, ?_⟩ <;>
      (rw [Fintype.sum_bool]; simp [smokingBNCPT, hs, hsh]; norm_num)

/-- Example 2 (, Figure 2(b)): PDG $\mathrm{PDG}(\mathcal{B}, \beta)$
representing the smoking Bayesian network. -/
@[expose] def smokingBNPDG (β : BNEdge smokingBNDigraph → ℝ) (hβ : ∀ e, 0 < β e) :
    PDG (BNNode SmokingBNNode) (BNEdge smokingBNDigraph)
      (bnVal smokingBNDigraph (fun _ : SmokingBNNode ↦ Bool)) :=
  bnToPDG smokingBNDigraph smokingBNCPT isCondProbTableFamily_smokingBNCPT β hβ

/-- Example 2 and Theorem 4.1 witness: for any $\gamma > 0$ and $\beta > 0$,
$[\![\mathrm{PDG}(\mathcal{B}, \beta)]\!]_\gamma^* = \{\Pr_{\mathcal{B}}\}$. -/
theorem smokingBNPDG_optimalDists_eq_singleton (β : BNEdge smokingBNDigraph → ℝ)
    (hβ : ∀ e, 0 < β e) {γ : ℝ} (hγ : 0 < γ) :
    (smokingBNPDG β hβ).optimalDists γ =
      {bnLiftPMF smokingBNDigraph smokingBNCPT smokingBNDigraph_isAcyclic
        isCondProbTableFamily_smokingBNCPT} :=
  bnToPDG_optimalDists_eq_singleton smokingBNDigraph_isAcyclic
    isCondProbTableFamily_smokingBNCPT β hβ hγ

/-- Example 2 and Theorem 4.1 witness: the small-$\gamma$ limit of `smokingBNPDG` is the unique
lifted Bayesian network joint distribution $\Pr_{\mathcal{B}}$. -/
theorem smokingBNPDG_limitOptimalDists_eq_singleton (β : BNEdge smokingBNDigraph → ℝ)
    (hβ : ∀ e, 0 < β e) :
    (smokingBNPDG β hβ).limitOptimalDists =
      {bnLiftPMF smokingBNDigraph smokingBNCPT smokingBNDigraph_isAcyclic
        isCondProbTableFamily_smokingBNCPT} :=
  bnToPDG_limitOptimalDists_eq_singleton smokingBNDigraph_isAcyclic
    isCondProbTableFamily_smokingBNCPT β hβ

/-- Base variables of Example 2. -/
inductive SmokingBaseNode : Type
  | unit | parentsSmoke | smoking | secondHand | cancer | tanning deriving DecidableEq

/-- Variable state spaces for Example 2: `Unit` on `unit` and `Bool` on all other nodes. -/
@[expose] def smokingVal : SmokingBaseNode → Type | .unit => Unit | _ => Bool

/-- Base edges of Example 2 prior to reducing $(S, \mathit{SH}) \to C$. -/
inductive SmokingBaseEdge : Type | priorPS | psToSmoking | psToSecondHand | tanningToCancer
  deriving DecidableEq

/-- Base unweighted PDG for Example 2 (, lines 584–588) with deterministic
$T \to C$ predicting `false` ("no cancer"). -/
@[expose] def smokingBaseUnweightedPDG (pPS : PMF Bool) (pS pSH : Bool → PMF Bool) :
    UnweightedPDG SmokingBaseNode SmokingBaseEdge smokingVal where
  src | .priorPS => .unit | .psToSmoking | .psToSecondHand => .parentsSmoke
      | .tanningToCancer => .tanning
  tgt | .priorPS => .parentsSmoke | .psToSmoking => .smoking | .psToSecondHand => .secondHand
      | .tanningToCancer => .cancer
  cpd | .priorPS => fun _ ↦ pPS | .psToSmoking => pS | .psToSecondHand => pSH
      | .tanningToCancer => fun _ ↦ PMF.pure false

/-- Unweighted PDG via `hyperedgeReduction` with $(S, \mathit{SH}) \to C$ predicting `true`. -/
@[expose] def smokingContradictionUnweightedPDG (pPS : PMF Bool) (pS pSH : Bool → PMF Bool) :
    UnweightedPDG (HyperedgeNode SmokingBaseNode) (HyperedgeEdge SmokingBaseEdge)
      (hyperedgeVal smokingVal .smoking .secondHand) :=
  hyperedgeReduction (smokingBaseUnweightedPDG pPS pS pSH) .smoking .secondHand .cancer
    (fun _ ↦ PMF.pure true)

/-- Weighted PDG for the conflicting smoking and tanning network of Example 2. -/
@[expose] def smokingContradictionPDG (pPS : PMF Bool) (pS pSH : Bool → PMF Bool) :
    PDG (HyperedgeNode SmokingBaseNode) (HyperedgeEdge SmokingBaseEdge)
      (hyperedgeVal smokingVal .smoking .secondHand) :=
  (smokingContradictionUnweightedPDG pPS pS pSH).toPDG

/-- Example 2: deterministic $(S,\mathit{SH})\to C$ and $T\to C$ clash. -/
theorem smokingContradictionPDG_isInconsistent (pPS : PMF Bool) (pS pSH : Bool → PMF Bool) :
    (smokingContradictionPDG pPS pS pSH).IsInconsistent := by
  rw [PDG.isInconsistent_iff, Set.eq_empty_iff_forall_notMem]; intro μ hμ
  rw [PDG.mem_setSemantics_iff] at hμ; obtain ⟨w, hw⟩ := μ.support_nonempty
  have hw0 : μ w ≠ 0 := (μ.mem_support_iff w).1 hw
  let U := smokingContradictionUnweightedPDG pPS pS pSH
  have h1 := eq_of_matchesEdgeCPD_pure U .jointHead (hμ .jointHead) w hw0 true rfl
  have h2 := eq_of_matchesEdgeCPD_pure U (.base .tanningToCancer)
    (hμ (.base .tanningToCancer)) w hw0 false rfl
  cases h1.symm.trans h2

/-- Edge restriction of `U` along `f : E' → E` (Example 3, ). -/
@[expose] def UnweightedPDG.restrictEdges {N E E' : Type*} {val : N → Type*}
    (U : UnweightedPDG N E val) (f : E' → E) : UnweightedPDG N E' val where
  src e' := U.src (f e'); tgt e' := U.tgt (f e'); cpd e' := U.cpd (f e')

/-- Example 3: restricting edges only enlarges `setSemantics`. -/
theorem UnweightedPDG.setSemantics_subset_restrictEdges {N E E' : Type*} {val : N → Type*}
    (U : UnweightedPDG N E val) (f : E' → E) :
    U.setSemantics ⊆ (U.restrictEdges f).setSemantics := fun _ hμ ↦ by
  simp only [UnweightedPDG.mem_setSemantics_iff, matchesEdgeCPD_iff, edgeCondPMF_def] at hμ ⊢
  exact fun e' ↦ hμ (f e')

/-- Restricting edges preserves PDG consistency. -/
theorem PDG.isConsistent_restrictEdges {N E E' : Type*} {val : N → Type*}
    (U : UnweightedPDG N E val) (f : E' → E) (hcons : U.toPDG.IsConsistent) :
    (U.restrictEdges f).toPDG.IsConsistent := by
  rw [PDG.isConsistent_iff, PDG.setSemantics_def, UnweightedPDG.toPDG_toUnweightedPDG] at hcons ⊢
  exact hcons.mono (U.setSemantics_subset_restrictEdges f)

/-- Edge labels retained in the restricted smoking subgraph of Example 3. -/
inductive SmokingRestrictEdge : Type | projFst | projSnd | jointHead deriving DecidableEq

/-- Embedding of `SmokingRestrictEdge` into `HyperedgeEdge SmokingBaseEdge`. -/
@[expose] def smokingRestrictMap : SmokingRestrictEdge → HyperedgeEdge SmokingBaseEdge
  | .projFst => .projFst | .projSnd => .projSnd | .jointHead => .jointHead

/-- Restricted smoking unweighted PDG retaining only the $(S, \mathit{SH}) \to C$ hyperedge. -/
@[expose] def smokingRestrictedUnweightedPDG (pPS : PMF Bool) (pS pSH : Bool → PMF Bool) :
    UnweightedPDG (HyperedgeNode SmokingBaseNode) SmokingRestrictEdge
      (hyperedgeVal smokingVal .smoking .secondHand) :=
  (smokingContradictionUnweightedPDG pPS pS pSH).restrictEdges smokingRestrictMap

/-- Weighted version of `smokingRestrictedUnweightedPDG`. -/
@[expose] def smokingRestrictedPDG (pPS : PMF Bool) (pS pSH : Bool → PMF Bool) :
    PDG (HyperedgeNode SmokingBaseNode) SmokingRestrictEdge
      (hyperedgeVal smokingVal .smoking .secondHand) :=
  (smokingRestrictedUnweightedPDG pPS pS pSH).toPDG

/-- Example 3: restricting `smokingContradictionUnweightedPDG` enlarges `setSemantics`. -/
theorem smokingContradiction_setSemantics_subset_restricted (pPS : PMF Bool)
    (pS pSH : Bool → PMF Bool) : (smokingContradictionUnweightedPDG pPS pS pSH).setSemantics ⊆
      (smokingRestrictedUnweightedPDG pPS pS pSH).setSemantics :=
  UnweightedPDG.setSemantics_subset_restrictEdges _ smokingRestrictMap

/-- Example 3: `smokingRestrictedPDG` is consistent. -/
theorem smokingRestrictedPDG_isConsistent (pPS : PMF Bool) (pS pSH : Bool → PMF Bool) :
    (smokingRestrictedPDG pPS pS pSH).IsConsistent := by
  let w₀ : World (hyperedgeVal smokingVal .smoking .secondHand)
    | .none => (true, true) | .some .unit => () | .some .parentsSmoke | .some .smoking
    | .some .secondHand | .some .cancer | .some .tanning => true
  rw [PDG.isConsistent_iff, PDG.setSemantics_def, smokingRestrictedPDG,
    UnweightedPDG.toPDG_toUnweightedPDG]
  exact ⟨PMF.pure w₀, pure_mem_setSemantics_of_forall _ w₀ fun e ↦ by cases e <;> rfl⟩

/-- Union of two unweighted PDGs sharing variables `N` and state spaces `val`
(Example 4, ). -/
@[expose] def UnweightedPDG.union {N E₁ E₂ : Type*} {val : N → Type*}
    (U₁ : UnweightedPDG N E₁ val) (U₂ : UnweightedPDG N E₂ val) :
    UnweightedPDG N (E₁ ⊕ E₂) val where
  src | .inl e₁ => U₁.src e₁ | .inr e₂ => U₂.src e₂
  tgt | .inl e₁ => U₁.tgt e₁ | .inr e₂ => U₂.tgt e₂
  cpd | .inl e₁ => U₁.cpd e₁ | .inr e₂ => U₂.cpd e₂

/-- Example 4: set semantics of `U₁.union U₂` is the intersection. -/
theorem UnweightedPDG.setSemantics_union {N E₁ E₂ : Type*} {val : N → Type*}
    (U₁ : UnweightedPDG N E₁ val) (U₂ : UnweightedPDG N E₂ val) :
    (U₁.union U₂).setSemantics = U₁.setSemantics ∩ U₂.setSemantics := by
  ext μ; simp only [UnweightedPDG.mem_setSemantics_iff, Set.mem_inter_iff, Sum.forall,
    matchesEdgeCPD_iff, edgeCondPMF_def]; rfl

/-- Variables of Example 4. -/
inductive GrokUnionNode : Type
  | smoking | secondHand | cancer | tanning | supremeLeader | pairSSH | pairCT
  deriving DecidableEq

/-- Variable state spaces for Example 4. -/
@[expose] def grokUnionVal : GrokUnionNode → Type | .pairSSH | .pairCT => Bool × Bool | _ => Bool

/-- Edges of the empirical study fragment in Example 4 (`studyTC` carries `(0.10, 0.01)`). -/
inductive GrokStudyEdge : Type | projS | projSH | studyCancer | studyTC deriving DecidableEq

/-- Edges of Grok's prior fragment in Example 4 (`priorTC` carries `(0.15, 0.02)`). -/
inductive GrokPriorEdge : Type | projC | projT | priorSL | priorTC deriving DecidableEq

/-- Empirical study PDG fragment with edge `studyTC : T → C` carrying `(0.10, 0.01)`. -/
@[expose] def grokStudyUnweightedPDG (pSSH : Bool × Bool → PMF Bool) :
    UnweightedPDG GrokUnionNode GrokStudyEdge grokUnionVal where
  src | .projS | .projSH | .studyCancer => .pairSSH | .studyTC => .tanning
  tgt | .projS => .smoking | .projSH => .secondHand | .studyCancer | .studyTC => .cancer
  cpd | .projS => fun p ↦ PMF.pure p.1 | .projSH => fun p ↦ PMF.pure p.2 | .studyCancer => pSSH
      | .studyTC => fun (t : Bool) ↦ if t then boolPMF (10 / 100) (by norm_num) (by norm_num)
          else boolPMF (1 / 100) (by norm_num) (by norm_num)

/-- Grok's prior PDG fragment with edge `priorTC : T → C` carrying `(0.15, 0.02)`. -/
@[expose] def grokPriorUnweightedPDG (pCT : Bool × Bool → PMF Bool) :
    UnweightedPDG GrokUnionNode GrokPriorEdge grokUnionVal where
  src | .projC | .projT | .priorSL => .pairCT | .priorTC => .tanning
  tgt | .projC => .cancer | .projT => .tanning | .priorSL => .supremeLeader | .priorTC => .cancer
  cpd | .projC => fun p ↦ PMF.pure p.1 | .projT => fun p ↦ PMF.pure p.2 | .priorSL => pCT
      | .priorTC => fun (t : Bool) ↦ if t then boolPMF (15 / 100) (by norm_num) (by norm_num)
          else boolPMF (2 / 100) (by norm_num) (by norm_num)

/-- Combined PDG `(grokStudyUnweightedPDG pSSH).union (grokPriorUnweightedPDG pCT)`. -/
@[expose] def grokUnionUnweightedPDG (pSSH pCT : Bool × Bool → PMF Bool) :
    UnweightedPDG GrokUnionNode (GrokStudyEdge ⊕ GrokPriorEdge) grokUnionVal :=
  (grokStudyUnweightedPDG pSSH).union (grokPriorUnweightedPDG pCT)

/-- Weighted version of `grokUnionUnweightedPDG`. -/
@[expose] def grokUnionPDG (pSSH pCT : Bool × Bool → PMF Bool) :
    PDG GrokUnionNode (GrokStudyEdge ⊕ GrokPriorEdge) grokUnionVal :=
  (grokUnionUnweightedPDG pSSH pCT).toPDG

/-- Example 4: Grok's combined multigraph is inconsistent. -/
theorem grokUnionPDG_isInconsistent (pSSH pCT : Bool × Bool → PMF Bool) :
    (grokUnionPDG pSSH pCT).IsInconsistent := by
  rw [PDG.isInconsistent_iff, Set.eq_empty_iff_forall_notMem]; intro μ hμ
  rw [PDG.setSemantics_def, grokUnionPDG, UnweightedPDG.toPDG_toUnweightedPDG,
    grokUnionUnweightedPDG, UnweightedPDG.setSemantics_union, Set.mem_inter_iff] at hμ
  obtain ⟨h1, h2⟩ := hμ; obtain ⟨w, hw⟩ := μ.support_nonempty
  have ht : μ.map (worldCoord grokUnionVal .tanning) (w .tanning) ≠ 0 :=
    ((μ.map _).mem_support_iff _).1 ((PMF.mem_support_map_iff _ _ _).2 ⟨w, hw, rfl⟩)
  simp only [UnweightedPDG.mem_setSemantics_iff, matchesEdgeCPD_iff, edgeCondPMF_def] at h1 h2
  have htrue := congrArg (fun p : PMF Bool ↦ (p true).toReal)
    ((h1 .studyTC (w .tanning) ht).symm.trans (h2 .priorTC (w .tanning) ht))
  cases hwt : (w .tanning : Bool) <;>
    simp [grokStudyUnweightedPDG, grokPriorUnweightedPDG, hwt] at htrue <;> norm_num at htrue

end SmokingAndGrok

/-! ### 4. Subsection 3.2: Two-Node Information Deficiency Calculations -/

section TwoNodeInfoDeficiency

/-- Subsection 3.2: on an edgeless multigraph, $\mathrm{IDef}_G(\mu) = -\mathrm{H}(\mu)$. -/
theorem edgeless_infoDeficiency_eq_neg_worldEntropy {N : Type*} {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (G : PDGMultigraph N Empty val)
    (μ : PMF (World val)) : G.infoDeficiency μ = -worldEntropy μ := by simp

private lemma worldEntropy_eq_srcEntropy_add_edgeCondEntropy {N E : Type*} {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (G : PDGMultigraph N E val) (e : E)
    (hcover : ∀ Z : N, Z = G.src e ∨ Z = G.tgt e) (μ : PMF (World val)) :
    worldEntropy μ =
      pmfShannonEntropyReal (μ.map (worldCoord val (G.src e))) + edgeCondEntropy G μ e := by
  classical
  let _ : MeasurableSpace (World val) := ⊤; let _ : MeasurableSpace (val (G.tgt e)) := ⊤
  let _ : MeasurableSpace (val (G.src e)) := ⊤
  have _ : MeasurableSingletonClass (World val) := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass (val (G.tgt e)) := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass (val (G.src e)) := ⟨fun _ ↦ trivial⟩
  let φ : World val → val (G.tgt e) × val (G.src e) :=
    fun w ↦ (worldCoord val (G.tgt e) w, worldCoord val (G.src e) w)
  have hφ : Function.Injective φ := fun _ _ h ↦ funext fun Z ↦ by
    obtain ⟨_, _⟩ := Prod.mk.inj h; rcases hcover Z with rfl | rfl <;> assumption
  have hw : worldEntropy μ = shannonEntropyReal ((@PMF.toMeasure (World val) ⊤ μ).map φ) := by
    rw [worldEntropy_def, ← pmfShannonEntropyReal_map_of_injective μ hφ,
      pmfShannonEntropyReal_def, shannonEntropyReal_def]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [toReal_pmf_toMeasure_map_singleton μ φ z]
  rw [hw, shannonEntropyReal_eq_snd_add_condEntropyReal, edgeCondEntropy_def,
    condEntropyRVReal_def]; congr 1; rw [shannonEntropyReal_def, pmfShannonEntropyReal_def]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [Measure.snd, Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      toReal_pmf_toMeasure_map_singleton μ _ x]; rfl

/-- Subsection 3.2: single edge $e : X \to Y$ has $\mathrm{IDef}_G(\mu) = -\mathrm{H}_\mu(X)$. -/
theorem twoNodeSingleEdge_infoDeficiency_eq_neg_srcEntropy {N : Type*} {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (G : PDGMultigraph N Unit val)
    (hcover : ∀ Z : N, Z = G.src () ∨ Z = G.tgt ()) (μ : PMF (World val)) :
    G.infoDeficiency μ = -pmfShannonEntropyReal (μ.map (worldCoord val (G.src ()))) := by
  rw [PDGMultigraph.infoDeficiency_def, Finset.univ_unique, Finset.sum_singleton,
    worldEntropy_eq_srcEntropy_add_edgeCondEntropy G () hcover μ]; ring

/-- Subsection 3.2 (lines 1016–1021): on $k \ge 1$ parallel edges $X \to Y$,
$\mathrm{IDef}_G(\mu) = (k - 1)\,\mathrm{H}_\mu(Y \mid X) - \mathrm{H}_\mu(X)$. -/
theorem twoNodeParallelEdges_infoDeficiency_eq {N : Type*} {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] {k : ℕ} (hk : 0 < k)
    (G : PDGMultigraph N (Fin k) val) (X Y : N)
    (hsrc : ∀ i : Fin k, G.src i = X) (htgt : ∀ i : Fin k, G.tgt i = Y)
    (hcover : ∀ Z : N, Z = X ∨ Z = Y) (μ : PMF (World val)) :
    G.infoDeficiency μ = ((k : ℝ) - 1) * edgeCondEntropy G μ ⟨0, hk⟩ -
      pmfShannonEntropyReal (μ.map (worldCoord val X)) := by
  have hce : ∀ i : Fin k, edgeCondEntropy G μ i = edgeCondEntropy G μ ⟨0, hk⟩ := fun i ↦ by
    have hs := (hsrc i).trans (hsrc ⟨0, hk⟩).symm; have ht := (htgt i).trans (htgt ⟨0, hk⟩).symm
    simp only [edgeCondEntropy_def]; revert hs ht
    generalize G.src i = s₁, G.src ⟨0, hk⟩ = s₂, G.tgt i = t₁, G.tgt ⟨0, hk⟩ = t₂
    rintro rfl rfl; rfl
  rw [PDGMultigraph.infoDeficiency_def, Finset.sum_congr rfl fun i _ ↦ hce i, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    worldEntropy_eq_srcEntropy_add_edgeCondEntropy G ⟨0, hk⟩
      (fun Z ↦ by rw [hsrc ⟨0, hk⟩, htgt ⟨0, hk⟩]; exact hcover Z) μ, hsrc ⟨0, hk⟩]; ring

/-- Subsection 3.2 (lines 1016–1021): when $\mathrm{H}_\mu(Y \mid X) > 0$, sufficiently many
parallel edges $X \to Y$ give $\mathrm{IDef}_G(\mu) > 0$. -/
theorem twoNodeParallelEdges_infoDeficiency_pos {N : Type*} {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (X Y : N)
    (hcover : ∀ Z : N, Z = X ∨ Z = Y) (μ : PMF (World val))
    (hcond : 0 < @condEntropyRVReal (World val) (val Y) (val X) ⊤ _ _ ⊤ ⊤
      (worldCoord val Y) (worldCoord val X) (@PMF.toMeasure (World val) ⊤ μ)) :
    ∃ K : ℕ, ∀ (k : ℕ) (_hk : 0 < k) (G : PDGMultigraph N (Fin k) val),
      (∀ i : Fin k, G.src i = X) → (∀ i : Fin k, G.tgt i = Y) → K ≤ k →
      0 < G.infoDeficiency μ := by
  let c := @condEntropyRVReal (World val) (val Y) (val X) ⊤ _ _ ⊤ ⊤
    (worldCoord val Y) (worldCoord val X) (@PMF.toMeasure (World val) ⊤ μ)
  let hX := pmfShannonEntropyReal (μ.map (worldCoord val X))
  refine ⟨Nat.floor (hX / c) + 2, fun k _hk G hsrc htgt hKk ↦ ?_⟩
  have hce₀ : edgeCondEntropy G μ ⟨0, _hk⟩ = c := by
    have hs := hsrc ⟨0, _hk⟩; have ht := htgt ⟨0, _hk⟩; simp only [edgeCondEntropy_def, c]
    revert hs ht; generalize G.src ⟨0, _hk⟩ = s, G.tgt ⟨0, _hk⟩ = t; rintro rfl rfl; rfl
  rw [twoNodeParallelEdges_infoDeficiency_eq _hk G X Y hsrc htgt hcover μ, hce₀]
  have hk_cast : ((Nat.floor (hX / c) : ℝ) + 2) ≤ (k : ℝ) := by exact_mod_cast hKk
  have hmul : hX < ((k : ℝ) - 1) * c :=
    (div_lt_iff₀ hcond).1 (lt_of_lt_of_le (Nat.lt_floor_add_one _) (by linarith))
  linarith

/-- Subsection 3.2: on a 2-cycle $X \leftrightarrow Y$, $\mathrm{IDef}_G(\mu)$ decomposition. -/
theorem twoNodeCycle_infoDeficiency_eq {N : Type*} {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (G : PDGMultigraph N Bool val)
    (μ : PMF (World val)) :
    G.infoDeficiency μ =
      edgeCondEntropy G μ false + edgeCondEntropy G μ true - worldEntropy μ := by
  rw [PDGMultigraph.infoDeficiency_def, Fintype.sum_bool, add_comm]

/-- Subsection 3.2: on a binary 2-cycle with $|Y| = 2$, $\mathrm{IDef}_G(\mu) \ge -\log 2$. -/
theorem twoNodeCycle_infoDeficiency_ge_neg_log_two {N : Type*} {val : N → Type*}
    [∀ X, Fintype (val X)] [Fintype (World val)] (G : PDGMultigraph N Bool val)
    (X Y : N) (hsrc : G.src true = Y) (htgt : G.tgt true = X)
    (hcover : ∀ Z : N, Z = X ∨ Z = Y) (hcardY : Fintype.card (val Y) = 2)
    (μ : PMF (World val)) : -Real.log 2 ≤ G.infoDeficiency μ := by
  rw [twoNodeCycle_infoDeficiency_eq, worldEntropy_eq_srcEntropy_add_edgeCondEntropy G true
    (fun Z ↦ by rw [hsrc, htgt]; rcases hcover Z with rfl | rfl <;> simp) μ, hsrc]
  have hce_nn : 0 ≤ edgeCondEntropy G μ false := by
    let _ : MeasurableSpace (World val) := ⊤; let _ : MeasurableSpace (val (G.tgt false)) := ⊤
    let _ : MeasurableSpace (val (G.src false)) := ⊤
    have _ := PMF.toMeasure.isProbabilityMeasure μ
    rw [edgeCondEntropy_def]; exact condEntropyRVReal_nonneg _ _ _
  have hY : pmfShannonEntropyReal (μ.map (worldCoord val Y)) ≤ Real.log 2 := by
    simpa [hcardY] using pmfShannonEntropyReal_le_log_card (μ.map (worldCoord val Y))
  linarith

/-- Concrete binary 2-cycle multigraph with `false : false → true` and `true : true → false`. -/
@[expose] def twoNodeCycleMultigraph : PDGMultigraph Bool Bool (fun _ : Bool ↦ Bool) where
  src b := b; tgt b := !b

/-- Perfectly correlated 2-cycle distribution $\mu(0,0) = \mu(1,1) = 1/2$. -/
def twoNodeCycleCorrPMF : PMF (World (fun _ : Bool ↦ Bool)) :=
  (boolPMF (1 / 2) (by norm_num) (by norm_num)).map (fun b _ ↦ b)

/-- Definitional unfolding of `twoNodeCycleCorrPMF`. -/
lemma twoNodeCycleCorrPMF_def :
    twoNodeCycleCorrPMF = (boolPMF (1 / 2) (by norm_num) (by norm_num)).map (fun b _ ↦ b) := (rfl)

/-- Pointwise evaluation of `twoNodeCycleCorrPMF` on diagonal worlds `(b, b)`. -/
lemma twoNodeCycleCorrPMF_apply_const (b : Bool) :
    twoNodeCycleCorrPMF (fun _ ↦ b) = ENNReal.ofReal (1 / 2) := by
  rw [twoNodeCycleCorrPMF_def, PMF.map_apply, tsum_eq_single b]
  · split_ifs <;> [cases b <;> norm_num [boolPMF_apply]; contradiction]
  · intro b' hb'; split_ifs with h <;> [exact absurd (congrFun h false).symm hb'; rfl]

/-- Off-diagonal worlds `(0, 1)` and `(1, 0)` have probability `0` under `twoNodeCycleCorrPMF`. -/
lemma twoNodeCycleCorrPMF_apply_of_ne {w : World (fun _ : Bool ↦ Bool)} (h : w false ≠ w true) :
    twoNodeCycleCorrPMF w = 0 := by
  rw [twoNodeCycleCorrPMF_def, PMF.map_apply, tsum_eq_zero_iff]
  intro b; split_ifs with hw <;> [(rw [hw] at h; exact absurd rfl h); rfl]

private lemma boolPMF_half_eq_uniform :
    boolPMF (1 / 2) (by norm_num) (by norm_num) = PMF.uniformFintype Bool := by
  ext b; rw [PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
  cases b <;> norm_num [boolPMF_apply]

/-- `twoNodeCycleCorrPMF` achieves maximum joint entropy $\mathrm{H}(\mu) = \log 2$. -/
theorem twoNodeCycle_corr_worldEntropy : worldEntropy twoNodeCycleCorrPMF = Real.log 2 := by
  rw [worldEntropy_def, twoNodeCycleCorrPMF_def, pmfShannonEntropyReal_map_of_injective _
    fun _ _ h ↦ congrFun h false, boolPMF_half_eq_uniform,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).2 rfl, Fintype.card_bool,
    Nat.cast_ofNat]

/-- Under `twoNodeCycleCorrPMF`, both conditional entropies vanish. -/
theorem twoNodeCycle_corr_edgeCondEntropy (e : Bool) :
    edgeCondEntropy twoNodeCycleMultigraph twoNodeCycleCorrPMF e = 0 := by
  have hsrc : pmfShannonEntropyReal (twoNodeCycleCorrPMF.map
      (worldCoord (fun _ : Bool ↦ Bool) (twoNodeCycleMultigraph.src e))) = Real.log 2 := by
    rw [twoNodeCycleCorrPMF_def, PMF.map_comp,
      show worldCoord (fun _ : Bool ↦ Bool) (twoNodeCycleMultigraph.src e) ∘
        (fun b _ ↦ b) = id from funext fun _ ↦ rfl, PMF.map_id, boolPMF_half_eq_uniform,
      (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype Bool)).2 rfl,
      Fintype.card_bool, Nat.cast_ofNat]
  linarith [worldEntropy_eq_srcEntropy_add_edgeCondEntropy twoNodeCycleMultigraph e
    (fun Z ↦ by cases e <;> cases Z <;> decide) twoNodeCycleCorrPMF,
    twoNodeCycle_corr_worldEntropy]

/-- Subsection 3.2: `twoNodeCycleCorrPMF` attains $\mathrm{IDef}_G(\mu) = -\log 2$. -/
theorem twoNodeCycle_corr_infoDeficiency :
    twoNodeCycleMultigraph.infoDeficiency twoNodeCycleCorrPMF = -Real.log 2 := by
  rw [twoNodeCycle_infoDeficiency_eq, twoNodeCycle_corr_edgeCondEntropy false,
    twoNodeCycle_corr_edgeCondEntropy true, twoNodeCycle_corr_worldEntropy]; ring

end TwoNodeInfoDeficiency

/-! ### 5. Example 5: Overdetermined Parallel Priors -/

section OverdetExample

/-- Variables of Example 5: `unit` ($\mathbf{1}$) and `varX` ($X$). -/
inductive OverdetNode : Type | unit | varX deriving DecidableEq

/-- Finite-type instance for `OverdetNode`. -/
scoped instance instFintypeOverdetNode : Fintype OverdetNode := Fintype.ofEquiv Bool
  ⟨Bool.rec .unit .varX, fun | .unit => false | .varX => true, fun b ↦ by cases b <;> rfl,
    fun x ↦ by cases x <;> rfl⟩

/-- Parallel edge labels `edgeP` and `edgeQ` from `unit` to `varX` in Example 5. -/
inductive OverdetEdge : Type | edgeP | edgeQ deriving DecidableEq

/-- Finite-type instance for `OverdetEdge`. -/
scoped instance instFintypeOverdetEdge : Fintype OverdetEdge := Fintype.ofEquiv Bool
  ⟨Bool.rec .edgeP .edgeQ, fun | .edgeP => false | .edgeQ => true, fun b ↦ by cases b <;> rfl,
    fun e ↦ by cases e <;> rfl⟩

/-- Variable state spaces for Example 5: `Unit` on `unit` and `Bool` on `varX`. -/
@[expose] def overdetVal : OverdetNode → Type | .unit => Unit | .varX => Bool

/-- Finite-type instance on `overdetVal X`. -/
scoped instance instFintypeOverdetVal : ∀ X : OverdetNode, Fintype (overdetVal X)
  | .unit => inferInstanceAs (Fintype Unit) | .varX => inferInstanceAs (Fintype Bool)

/-- Decidable equality instance on `overdetVal X`. -/
scoped instance instDecidableEqOverdetVal : ∀ X : OverdetNode, DecidableEq (overdetVal X)
  | .unit => inferInstanceAs (DecidableEq Unit) | .varX => inferInstanceAs (DecidableEq Bool)

/-- Nonemptiness instance on `overdetVal X`. -/
scoped instance instNonemptyOverdetVal : ∀ X : OverdetNode, Nonempty (overdetVal X)
  | .unit => ⟨()⟩ | .varX => ⟨false⟩

/-- Subsingleton instance on `overdetVal .unit`. -/
scoped instance instSubsingletonOverdetValUnit : Subsingleton (overdetVal .unit) :=
  inferInstanceAs (Subsingleton Unit)

/-- Construct a joint world of `overdetVal` from `x : Bool`. -/
@[expose] def mkOverdetWorld (x : Bool) : World overdetVal | .unit => () | .varX => x

private def overdetCoordX (w : World overdetVal) : Bool := w .varX

private lemma mk_overdetCoordX (w : World overdetVal) : mkOverdetWorld (overdetCoordX w) = w :=
  funext fun n ↦ by cases n <;> rfl

private lemma map_mkOverdetWorld_apply (p : PMF Bool) (x : Bool) :
    p.map mkOverdetWorld (mkOverdetWorld x) = p x := by
  rw [PMF.map_apply, tsum_eq_single x]
  · split_ifs <;> [rfl; contradiction]
  · intro b hb; split_ifs with h <;> [exact absurd (congrArg overdetCoordX h).symm hb; rfl]

/-- Unweighted PDG for Example 5 with two parallel edges `1 → X` carrying `(7/10, 3/10)`. -/
@[expose] def overdetUnweightedPDG : UnweightedPDG OverdetNode OverdetEdge overdetVal where
  src _ := .unit; tgt _ := .varX; cpd _ _ := boolPMF (7 / 10) (by norm_num) (by norm_num)

/-- Weighted PDG $\mathcal{M}$ of Example 5 with $\alpha = \beta = 1$. -/
@[expose] def overdetPDG : PDG OverdetNode OverdetEdge overdetVal := overdetUnweightedPDG.toPDG

/-- Target distribution $\mu_{7/10}$ on `World overdetVal`. -/
def overdetTargetPMF : PMF (World overdetVal) :=
  (boolPMF (7 / 10) (by norm_num) (by norm_num)).map mkOverdetWorld

/-- Definitional unfolding of `overdetTargetPMF`. -/
lemma overdetTargetPMF_def : overdetTargetPMF =
    (boolPMF (7 / 10) (by norm_num) (by norm_num)).map mkOverdetWorld := (rfl)

/-- Pointwise evaluation of `overdetTargetPMF` on `mkOverdetWorld x`. -/
@[simp, grind =] lemma overdetTargetPMF_apply_mk (x : Bool) :
    overdetTargetPMF (mkOverdetWorld x) = boolPMF (7 / 10) (by norm_num) (by norm_num) x :=
  map_mkOverdetWorld_apply _ x

/-- Example 5: $\mu_{7/10} \in [\![\mathcal{M}]\!]_{\mathrm{sd}}$. -/
theorem overdetTargetPMF_mem_setSemantics : overdetTargetPMF ∈ overdetPDG.setSemantics := by
  rw [PDG.mem_setSemantics_iff]; intro e; rw [matchesEdgeCPD_iff]; intro x hx
  have hmap : overdetTargetPMF.map overdetCoordX =
      boolPMF (7 / 10) (by norm_num) (by norm_num) := by
    rw [overdetTargetPMF_def, PMF.map_comp,
      show overdetCoordX ∘ mkOverdetWorld = id from funext fun _ ↦ rfl, PMF.map_id]
  cases e <;> exact (edgeCondPMF_of_subsingleton_src overdetPDG.toPDGMultigraph
    overdetTargetPMF _ .unit rfl x hx).trans hmap

/-- Example 5: `overdetPDG` is consistent. -/
theorem overdetPDG_isConsistent : overdetPDG.IsConsistent :=
  (PDG.isConsistent_iff).2 ⟨overdetTargetPMF, overdetTargetPMF_mem_setSemantics⟩

/-- Example 5 ($\gamma = 0$ optimum): $[\![\mathcal{M}]\!]_0^* = \{\mu_{7/10}\}$. -/
theorem overdetPDG_optimalDists_zero_eq : overdetPDG.optimalDists 0 = {overdetTargetPMF} := by
  ext μ; rw [PDG.mem_optimalDists_iff, Set.mem_singleton_iff]
  have hs : overdetPDG.score 0 overdetTargetPMF = 0 := by
    rw [PDG.score_zero, PDG.incompatibility_eq_zero_iff]; exact overdetTargetPMF_mem_setSemantics
  refine ⟨fun hopt ↦ ?_, fun h ↦ h ▸ fun ν ↦ by
    rw [hs, PDG.score_zero]; exact overdetPDG.incompatibility_nonneg ν⟩
  have hle := hopt overdetTargetPMF; rw [PDG.score_zero, hs] at hle
  have hmem := matchesEdgeCPD_iff.1 (PDG.mem_setSemantics_iff.1
    ((overdetPDG.incompatibility_eq_zero_iff μ).1
      (le_antisymm hle (overdetPDG.incompatibility_nonneg μ))) .edgeP)
  let u : overdetVal .unit := ()
  have hu : μ.map (worldCoord overdetVal .unit) u ≠ 0 := by
    rw [map_subsingleton_coord_eq_one]; exact one_ne_zero
  have hmap : μ.map overdetCoordX = boolPMF (7 / 10) (by norm_num) (by norm_num) :=
    (edgeCondPMF_of_subsingleton_src overdetPDG.toPDGMultigraph
      μ .edgeP .unit rfl u hu).symm.trans (hmem u hu)
  rw [← PMF.map_id μ, ← show mkOverdetWorld ∘ overdetCoordX = id from funext mk_overdetCoordX,
    ← PMF.map_comp, hmap, overdetTargetPMF_def]

/-- Example 5: $\lim_{\gamma \to 0^+} [\![\mathcal{M}]\!]_\gamma^* = \{\mu_{7/10}\}$. -/
theorem overdetPDG_limitOptimalDists_eq : overdetPDG.limitOptimalDists = {overdetTargetPMF} := by
  have hfin := overdetPDG.exists_incompatibility_ne_top_of_isConsistent overdetPDG_isConsistent
  have hmem := overdetPDG.optimalDist_mem_optimalDists_zero hfin
  rw [overdetPDG_optimalDists_zero_eq, Set.mem_singleton_iff] at hmem
  rw [overdetPDG.limitOptimalDists_eq_singleton hfin, hmem]

/-- Factor-graph Gibbs distribution $\Pr_{\Phi_{\mathcal{M}}}$ ($\mu_{49/58}$) for Example 5. -/
def overdetWFGTargetPMF : PMF (World overdetVal) :=
  (boolPMF (49 / 58) (by norm_num) (by norm_num)).map mkOverdetWorld

/-- Definitional unfolding of `overdetWFGTargetPMF`. -/
lemma overdetWFGTargetPMF_def : overdetWFGTargetPMF =
    (boolPMF (49 / 58) (by norm_num) (by norm_num)).map mkOverdetWorld := (rfl)

/-- Pointwise evaluation of `overdetWFGTargetPMF` on `mkOverdetWorld x`. -/
@[simp, grind =] lemma overdetWFGTargetPMF_apply_mk (x : Bool) :
    overdetWFGTargetPMF (mkOverdetWorld x) = boolPMF (49 / 58) (by norm_num) (by norm_num) x :=
  map_mkOverdetWorld_apply _ x

/-- Factor graph $\Phi_{\mathcal{M}}$ obtained from `overdetUnweightedPDG` (`pdgToFG`). -/
@[expose] def overdetFG : FactorGraph OverdetNode OverdetEdge overdetVal :=
  pdgToFG overdetUnweightedPDG

/-- Each local factor partition function of `overdetFG` is strictly positive. -/
lemma overdetFG_factorPartition_pos (j : OverdetEdge) :
    0 < overdetFG.factorPartition j := by
  have hvx : OverdetNode.varX ∈ overdetFG.scope j := by
    simp [overdetFG, overdetUnweightedPDG]
  let eScope : (∀ v : overdetFG.scope j, overdetVal v.1) ≃ Bool :=
    ⟨fun u ↦ u ⟨.varX, hvx⟩, fun b v ↦ mkOverdetWorld b v.1,
      fun u ↦ funext fun ⟨v, hv⟩ ↦ by
        cases v
        · exact Subsingleton.elim _ _
        · rfl,
      fun _ ↦ rfl⟩
  rw [FactorGraph.factorPartition_def,
    (Fintype.sum_equiv eScope _
      (fun b ↦ (boolPMF (7 / 10) (by norm_num) (by norm_num) b).toReal)
      fun u ↦ by cases j <;> rfl),
    Fintype.sum_bool, toReal_boolPMF_true, toReal_boolPMF_false]
  norm_num

private lemma overdetFG_prod_eval (x : Bool) :
    ∏ j : OverdetEdge, overdetFG.evalFactor j (mkOverdetWorld x) =
      (boolPMF (7 / 10) (by norm_num) (by norm_num) x).toReal ^ 2 := by
  rw [show (Finset.univ : Finset OverdetEdge) = {.edgeP, .edgeQ} from by decide,
    Finset.prod_pair (by decide), sq]; rfl

private lemma overdetFG_partitionFunction_eq : overdetFG.partitionFunction = 58 / 100 := by
  let eW : World overdetVal ≃ Bool :=
    ⟨overdetCoordX, mkOverdetWorld, mk_overdetCoordX, fun _ ↦ rfl⟩
  rw [FactorGraph.partitionFunction_def, ← Equiv.sum_comp eW.symm, Fintype.sum_bool]
  change (∏ j, overdetFG.evalFactor j (mkOverdetWorld true)) +
    (∏ j, overdetFG.evalFactor j (mkOverdetWorld false)) = 58 / 100
  rw [overdetFG_prod_eval true, overdetFG_prod_eval false,
    toReal_boolPMF_true, toReal_boolPMF_false]
  norm_num

/-- The global partition function of `overdetFG` is strictly positive. -/
lemma overdetFG_partitionFunction_pos : 0 < overdetFG.partitionFunction := by
  rw [overdetFG_partitionFunction_eq]; norm_num

private lemma overdetFG_toPMF_eq :
    overdetFG.toPMF overdetFG_partitionFunction_pos = overdetWFGTargetPMF := by
  ext w; rw [← mk_overdetCoordX w, FactorGraph.toPMF_apply, overdetFG_partitionFunction_eq,
    overdetFG_prod_eval (overdetCoordX w), overdetWFGTargetPMF_apply_mk]
  cases overdetCoordX w <;> simp [boolPMF_false, boolPMF_true] <;> congr 1 <;> norm_num

/-- Example 5: $[\![\mathcal{M}]\!]_1^* = \{\mu_{49/58}\}$. -/
theorem overdetPDG_optimalDists_one_eq : overdetPDG.optimalDists 1 = {overdetWFGTargetPMF} := by
  rw [overdetPDG, ← UnweightedPDG.optimalDists_def]
  rw [pdgToFG_optimalDists_one_eq_singleton overdetUnweightedPDG overdetFG_partitionFunction_pos]
  exact congrArg singleton overdetFG_toPMF_eq

/-- Example 5 and Theorem 4.2 witness: `fgToUnweightedPDG overdetFG` uniquely minimizes its
$\gamma = 1$ score at the lifted Gibbs distribution $\mathrm{lift}(\mu_{49/58})$. -/
theorem overdetFG_toPDG_optimalDists_one_eq :
    (fgToUnweightedPDG overdetFG overdetFG_factorPartition_pos).optimalDists 1 =
      {overdetWFGTargetPMF.map (wfgLiftWorld overdetFG)} := by
  rw [fgToUnweightedPDG_optimalDists_one_eq_singleton overdetFG
    overdetFG_factorPartition_pos overdetFG_partitionFunction_pos, overdetFG_toPMF_eq]

/-- The weighted partition function of `overdetPDG.toWFG` is strictly positive. -/
lemma overdetWFG_partitionFunction_pos : 0 < overdetPDG.toWFG.partitionFunction := by
  have heq : overdetPDG.toWFG.partitionFunction = overdetFG.partitionFunction := by
    rw [WeightedFactorGraph.partitionFunction_def, FactorGraph.partitionFunction_def]
    refine Finset.sum_congr rfl fun w _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
    have h1 : overdetPDG.toWFG.evalFactor j w = overdetFG.evalFactor j w := rfl
    have h2 : overdetPDG.toWFG.weight j = 1 := rfl
    rw [h1, h2, Real.rpow_one]
  rw [heq]; exact overdetFG_partitionFunction_pos

/-- Example 5, Theorem 4.4, and Corollary 4.4.1 witness (positive weights):
`wfgToPDG overdetPDG.toWFG 1` has unique $\gamma = 1$ optimal distribution
`wfgLiftPMF overdetPDG.toWFG`. -/
theorem overdetWFG_optimalDists_one_eq :
    (wfgToPDG overdetPDG.toWFG 1 overdetFG_factorPartition_pos zero_lt_one
      (fun _ ↦ by change (0 : ℝ) < 1; exact zero_lt_one)).optimalDists 1 =
      {wfgLiftPMF overdetPDG.toWFG overdetWFG_partitionFunction_pos} :=
  wfgToPDG_one_optimalDists_eq_singleton overdetPDG.toWFG
    overdetFG_factorPartition_pos overdetWFG_partitionFunction_pos
    (fun _ ↦ by change (0 : ℝ) < 1; exact zero_lt_one)

/-- Weighted factor graph on `overdetFG` with nonnegative weights $(2, 0)$ (exercising a zero
weight $\theta_{\mathrm{edgeQ}} = 0$). -/
@[expose] def overdetNonnegWFG : WeightedFactorGraph OverdetNode OverdetEdge overdetVal where
  toFactorGraph := overdetFG
  weight | .edgeP => 2 | .edgeQ => 0
  weight_nonneg e := by cases e <;> norm_num

/-- The partition function of `overdetNonnegWFG` is strictly positive. -/
lemma overdetNonnegWFG_partitionFunction_pos : 0 < overdetNonnegWFG.partitionFunction := by
  let eW : World overdetVal ≃ Bool :=
    ⟨overdetCoordX, mkOverdetWorld, mk_overdetCoordX, fun _ ↦ rfl⟩
  have hprod : ∀ x : Bool, ∏ j : OverdetEdge,
      (overdetNonnegWFG.evalFactor j (mkOverdetWorld x)) ^ (overdetNonnegWFG.weight j) =
      (boolPMF (7 / 10) (by norm_num) (by norm_num) x).toReal ^ 2 := fun x ↦ by
    rw [show (Finset.univ : Finset OverdetEdge) = {.edgeP, .edgeQ} from by decide,
      Finset.prod_pair (by decide)]
    change ((boolPMF (7 / 10) (by norm_num) (by norm_num) x).toReal ^ (2 : ℝ)) *
      ((boolPMF (7 / 10) (by norm_num) (by norm_num) x).toReal ^ (0 : ℝ)) = _
    rw [Real.rpow_zero, mul_one, ← Real.rpow_natCast]; norm_num
  have hsum : overdetNonnegWFG.partitionFunction =
      (∏ j : OverdetEdge,
        (overdetNonnegWFG.evalFactor j (mkOverdetWorld true)) ^ (overdetNonnegWFG.weight j)) +
      (∏ j : OverdetEdge,
        (overdetNonnegWFG.evalFactor j (mkOverdetWorld false)) ^ (overdetNonnegWFG.weight j)) := by
    rw [WeightedFactorGraph.partitionFunction_def,
      ← Fintype.sum_equiv eW.symm
        (fun x ↦ ∏ j, (overdetNonnegWFG.evalFactor j (mkOverdetWorld x)) ^
          (overdetNonnegWFG.weight j))
        (fun w ↦ ∏ j, (overdetNonnegWFG.evalFactor j w) ^ (overdetNonnegWFG.weight j))
        (fun _ ↦ rfl),
      Fintype.sum_bool]
  rw [hsum, hprod true, hprod false, toReal_boolPMF_true, toReal_boolPMF_false]; norm_num

/-- Example 5, Theorem 4.4, and Corollary 4.4.1 witness (general nonnegative weights with
$\theta_{\mathrm{edgeQ}} = 0$): `wfgToNonnegPDG overdetNonnegWFG 1` has unique $\gamma = 1$
optimal distribution `wfgLiftPMF overdetNonnegWFG`. -/
theorem overdetNonnegWFG_optimalDists_one_eq :
    (wfgToNonnegPDG overdetNonnegWFG 1 overdetFG_factorPartition_pos zero_le_one).optimalDists 1 =
      {wfgLiftPMF overdetNonnegWFG overdetNonnegWFG_partitionFunction_pos} :=
  wfgToNonnegPDG_one_optimalDists_eq_singleton overdetNonnegWFG
    overdetFG_factorPartition_pos overdetNonnegWFG_partitionFunction_pos

end OverdetExample

end Papers.arxiv_2012_10800

end
