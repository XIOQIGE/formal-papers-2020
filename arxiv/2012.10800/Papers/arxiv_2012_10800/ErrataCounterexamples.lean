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

public import Papers.arxiv_2012_10800.Examples

/-!
# Probabilistic Dependency Graphs: Boundary-Hypothesis and Statement Counterexamples

Compiling counterexamples under standard Lean axioms (`arXiv:2012.10800v1`) demonstrating the
necessity of boundary hypotheses and statement repairs documented under
`## Formalization Notes` in `Papers/arxiv_2012_10800/README.md`:

- `contradictionSelfLoopPDG`, `cex_optimalDists_not_singleton_of_incompatibility_top`,
  `cex_limitOptimalDists_not_singleton_of_incompatibility_top`: finite-incompatibility non-vacuity
  required in Propositions 3.2 and 3.3.
- `conflictingPriorPDG`, `cex_conflictingPriorPDG_optimalDists_not_singleton`,
  `cex_pdgToFG_zero_partitionFunction`: loopless acyclic conflicting-prior PDG whose global
  incompatibility is identically `⊤` and whose translated factor graph has $Z_\Phi = 0$.
- `zeroFactorGraph`, `cex_fg_zero_partitionFunction`, `conflictingFG`,
  `cex_conflictingFG_zero_partitionFunction`: positivity of $Z_\Phi > 0$ required in Section 4.2
  even when every local factor partition $Z_J > 0$.
- `edgelessBoolPDG`, `seqZeroLimitNonneg`, `cex_seqZeroLimit_allowing_zero_not_singleton`:
  positivity $\gamma_i > 0$ required in `seqZeroLimit` for Proposition 3.3.
- `zeroBetaNonnegPDG`, `cex_nonnegPDG_beta_zero_prop31`: strict positivity $\beta_L > 0$ required
  in Proposition 3.1.
- `cex_overdetPDG_optimalDists_one_ne_pointEightFive`: exact $\mu_{49/58}$ vs. $\mu_{0.85}$ in
  Example 5.
- `uniformBoolPMF`, `cex_factA4_condSub_literal_false`, `cex_factA4_indep_literal_false`:
  refutation of the literal $Y \leftrightarrow Z$ swaps in Fact A.4(1) and Fact A.4(3).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory InformationTheory Filter Set

namespace Papers.arxiv_2012_10800

open scoped Papers.arxiv_2012_10800

private lemma pure_true_ne_pure_false_unit_bool :
    (PMF.pure (fun _ : Unit ↦ true) : PMF (World (fun _ : Unit ↦ Bool))) ≠
      PMF.pure (fun _ : Unit ↦ false) := fun h ↦ by
  have h1 := congrArg (fun p : PMF (World (fun _ : Unit ↦ Bool)) ↦ p (fun _ ↦ true)) h
  have hne : (fun _ : Unit ↦ true) ≠ (fun _ : Unit ↦ false) := fun hf ↦
    Bool.noConfusion (congrFun hf ())
  rw [PMF.pure_apply_self, PMF.pure_apply_of_ne _ _ hne] at h1
  exact one_ne_zero h1

/-! ### 1. Finite-Incompatibility Non-Vacuity (Propositions 3.2 and 3.3) -/

section SelfLoopContradiction

/-- Unweighted PDG with a single binary variable and two contradictory deterministic self-loops
assigning probability $1$ to `true` and `false` respectively. -/
@[expose] def contradictionSelfLoopUnweightedPDG :
    UnweightedPDG Unit Bool (fun _ : Unit ↦ Bool) where
  src _ := ()
  tgt _ := ()
  cpd e _ := PMF.pure e

/-- Weighted PDG $(\mathcal{G}, \mathbf{p}, \mathbf{1}, \mathbf{1})$ for
`contradictionSelfLoopUnweightedPDG`. -/
@[expose] def contradictionSelfLoopPDG : PDG Unit Bool (fun _ : Unit ↦ Bool) :=
  contradictionSelfLoopUnweightedPDG.toPDG

/-- Every distribution $\mu$ has infinite incompatibility on `contradictionSelfLoopPDG`. -/
theorem contradictionSelfLoopPDG_incompatibility_eq_top
    (μ : PMF (World (fun _ : Unit ↦ Bool))) :
    contradictionSelfLoopPDG.incompatibility μ = ⊤ := by
  obtain ⟨w, hw⟩ := μ.support_nonempty
  let e : Bool := !(w ())
  have he_top : edgeIncompatibility contradictionSelfLoopPDG.toUnweightedPDG μ e = ⊤ := by
    by_contra hne
    have hsupp := (edgeIncompatibility_ne_top_iff _ μ e).1 hne
    have hxy : μ.map (contradictionSelfLoopPDG.toUnweightedPDG.edgeProj e) (w (), w ()) ≠ 0 :=
      ((μ.map _).mem_support_iff _).1 ((PMF.mem_support_map_iff _ _ _).2 ⟨w, hw, rfl⟩)
    have hcpd := hsupp (w ()) (w ()) hxy
    have hne_b : w () ≠ e := by dsimp [e]; cases w () <;> decide
    exact hcpd (PMF.pure_apply_of_ne e (w ()) hne_b)
  rw [PDG.incompatibility_apply, EReal.coe_ennreal_eq_top_iff, ENNReal.sum_eq_top]
  refine ⟨e, Finset.mem_univ e, ?_⟩
  rw [he_top]
  simp [contradictionSelfLoopPDG]

/-- Every distribution minimizes `contradictionSelfLoopPDG.score γ` for all `γ : ℝ`. -/
theorem contradictionSelfLoopPDG_optimalDists_eq_univ (γ : ℝ) :
    contradictionSelfLoopPDG.optimalDists γ = Set.univ := by
  ext μ
  simp only [PDG.mem_optimalDists_iff, Set.mem_univ, iff_true]
  intro ν
  rw [PDG.score_apply, PDG.score_apply, contradictionSelfLoopPDG_incompatibility_eq_top μ,
    contradictionSelfLoopPDG_incompatibility_eq_top ν, EReal.top_add_coe, EReal.top_add_coe]

/-- Counterexample for Proposition 3.2: without assuming a
distribution of finite incompatibility, $[\![\mathcal{M}]\!]_\gamma^* = \Delta\mathcal{V}$ can
fail to be a singleton even when $0 < \gamma \le \min_L \beta_L / \alpha_L$. -/
theorem cex_optimalDists_not_singleton_of_incompatibility_top :
    (∀ μ, contradictionSelfLoopPDG.incompatibility μ = ⊤) ∧
    (∀ e : Bool, (0 : ℝ) < 1 ∧
      (1 : ℝ) ≤ contradictionSelfLoopPDG.beta e / contradictionSelfLoopPDG.alpha e) ∧
    (∀ γ : ℝ, contradictionSelfLoopPDG.optimalDists γ = Set.univ ∧
      ¬ (contradictionSelfLoopPDG.optimalDists γ).Subsingleton) := by
  refine ⟨contradictionSelfLoopPDG_incompatibility_eq_top, fun _ ↦ ?_, fun γ ↦ ?_⟩
  · simp [contradictionSelfLoopPDG, contradictionSelfLoopUnweightedPDG]
  · rw [contradictionSelfLoopPDG_optimalDists_eq_univ γ]
    exact ⟨rfl, fun hsub ↦ pure_true_ne_pure_false_unit_bool (hsub trivial trivial)⟩

/-- Counterexample for Proposition 3.3: without assuming a
distribution of finite incompatibility, $\lim_{\gamma \to 0^+} [\![\mathcal{M}]\!]_\gamma^* =
\Delta\mathcal{V}$ is not a singleton. -/
theorem cex_limitOptimalDists_not_singleton_of_incompatibility_top :
    contradictionSelfLoopPDG.limitOptimalDists = Set.univ ∧
    ¬ contradictionSelfLoopPDG.limitOptimalDists.Subsingleton := by
  have huniv : contradictionSelfLoopPDG.limitOptimalDists = Set.univ := by
    ext μ
    simp only [PDG.mem_limitOptimalDists_iff, mem_seqZeroLimit_iff, Set.mem_univ, iff_true]
    let γs : ℕ → ℝ := fun i ↦ 1 / ((i : ℝ) + 1)
    refine ⟨γs, fun _ ↦ μ, fun i ↦ ?_, tendsto_one_div_add_atTop_nhds_zero_nat,
      fun i ↦ ?_, tendstoPMF_iff.2 fun _ ↦ tendsto_const_nhds⟩
    · refine ⟨by dsimp [γs]; positivity, ?_⟩
      dsimp [γs]
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by positivity)
    · rw [contradictionSelfLoopPDG_optimalDists_eq_univ]
      exact trivial
  rw [huniv]
  exact ⟨rfl, fun hsub ↦ pure_true_ne_pure_false_unit_bool (hsub trivial trivial)⟩

end SelfLoopContradiction

/-! ### 2. Loopless Conflicting-Prior PDG and Zero Factor-Graph Partition Function -/

section ConflictingPrior

/-- Loopless unweighted PDG on `1 → X` with contradictory deterministic priors
$\delta_{\mathrm{true}}$ on `edgeP` and $\delta_{\mathrm{false}}$ on `edgeQ`. -/
@[expose] def conflictingPriorUnweightedPDG :
    UnweightedPDG OverdetNode OverdetEdge overdetVal where
  src _ := .unit
  tgt _ := .varX
  cpd | .edgeP => fun _ ↦ PMF.pure true
      | .edgeQ => fun _ ↦ PMF.pure false

/-- Weighted PDG $(\mathcal{G}, \mathbf{p}, \mathbf{1}, \mathbf{1})$ for
`conflictingPriorUnweightedPDG`. -/
@[expose] def conflictingPriorPDG : PDG OverdetNode OverdetEdge overdetVal :=
  conflictingPriorUnweightedPDG.toPDG

/-- `conflictingPriorPDG` has no self-loops (`src e ≠ tgt e` for all `e`). -/
theorem conflictingPriorPDG_loopless :
    ∀ e : OverdetEdge, conflictingPriorPDG.src e ≠ conflictingPriorPDG.tgt e := fun e ↦ by
  cases e <;> decide

/-- Every distribution $\mu$ has infinite incompatibility on `conflictingPriorPDG`. -/
theorem conflictingPriorPDG_incompatibility_eq_top (μ : PMF (World overdetVal)) :
    conflictingPriorPDG.incompatibility μ = ⊤ := by
  obtain ⟨w, hw⟩ := μ.support_nonempty
  have hex : ∃ e : OverdetEdge,
      edgeIncompatibility conflictingPriorPDG.toUnweightedPDG μ e = ⊤ := by
    cases hwx : (w .varX : Bool)
    · refine ⟨.edgeP, ?_⟩
      by_contra hne
      have hsupp := (edgeIncompatibility_ne_top_iff _ μ OverdetEdge.edgeP).1 hne
      have hxy : μ.map (conflictingPriorPDG.toUnweightedPDG.edgeProj .edgeP)
          (w .unit, w .varX) ≠ 0 :=
        ((μ.map _).mem_support_iff _).1 ((PMF.mem_support_map_iff _ _ _).2 ⟨w, hw, rfl⟩)
      have hcpd := hsupp (w .unit) (w .varX) hxy
      change (PMF.pure true : PMF Bool) (w .varX) ≠ 0 at hcpd
      rw [hwx] at hcpd
      exact hcpd (PMF.pure_apply_of_ne true false (by decide))
    · refine ⟨.edgeQ, ?_⟩
      by_contra hne
      have hsupp := (edgeIncompatibility_ne_top_iff _ μ OverdetEdge.edgeQ).1 hne
      have hxy : μ.map (conflictingPriorPDG.toUnweightedPDG.edgeProj .edgeQ)
          (w .unit, w .varX) ≠ 0 :=
        ((μ.map _).mem_support_iff _).1 ((PMF.mem_support_map_iff _ _ _).2 ⟨w, hw, rfl⟩)
      have hcpd := hsupp (w .unit) (w .varX) hxy
      change (PMF.pure false : PMF Bool) (w .varX) ≠ 0 at hcpd
      rw [hwx] at hcpd
      exact hcpd (PMF.pure_apply_of_ne false true (by decide))
  obtain ⟨e, he_top⟩ := hex
  rw [PDG.incompatibility_apply, EReal.coe_ennreal_eq_top_iff, ENNReal.sum_eq_top]
  refine ⟨e, Finset.mem_univ e, ?_⟩
  rw [he_top]
  simp [conflictingPriorPDG]

/-- Counterexample showing Proposition 3.2 also requires finite
incompatibility on loopless acyclic PDGs. -/
theorem cex_conflictingPriorPDG_optimalDists_not_singleton :
    (∀ e : OverdetEdge, conflictingPriorPDG.src e ≠ conflictingPriorPDG.tgt e) ∧
    (∀ μ, conflictingPriorPDG.incompatibility μ = ⊤) ∧
    (∀ e : OverdetEdge, (0 : ℝ) < 1 ∧
      (1 : ℝ) ≤ conflictingPriorPDG.beta e / conflictingPriorPDG.alpha e) ∧
    (∀ γ : ℝ, conflictingPriorPDG.optimalDists γ = Set.univ ∧
      ¬ (conflictingPriorPDG.optimalDists γ).Subsingleton) := by
  refine ⟨conflictingPriorPDG_loopless, conflictingPriorPDG_incompatibility_eq_top,
    fun e ↦ ?_, fun γ ↦ ?_⟩
  · cases e <;> simp [conflictingPriorPDG, conflictingPriorUnweightedPDG]
  · have huniv : conflictingPriorPDG.optimalDists γ = Set.univ := by
      ext μ
      simp only [PDG.mem_optimalDists_iff, Set.mem_univ, iff_true]
      intro ν
      rw [PDG.score_apply, PDG.score_apply, conflictingPriorPDG_incompatibility_eq_top μ,
        conflictingPriorPDG_incompatibility_eq_top ν, EReal.top_add_coe, EReal.top_add_coe]
    have hne : PMF.pure (mkOverdetWorld true) ≠ PMF.pure (mkOverdetWorld false) := fun h ↦ by
      have h1 := congrArg (fun p : PMF (World overdetVal) ↦ p (mkOverdetWorld true)) h
      have hmk : mkOverdetWorld true ≠ mkOverdetWorld false := fun hf ↦
        Bool.noConfusion (congrFun hf OverdetNode.varX)
      rw [PMF.pure_apply_self, PMF.pure_apply_of_ne _ _ hmk] at h1
      exact one_ne_zero h1
    rw [huniv]
    exact ⟨rfl, fun hsub ↦ hne (hsub trivial trivial)⟩

/-- Counterexample for Theorems 4.3 and 4.5: the factor graph `pdgToFG
conflictingPriorPDG.toUnweightedPDG` has
partition function $Z_\Phi = 0$. -/
theorem cex_pdgToFG_zero_partitionFunction :
    (pdgToFG conflictingPriorPDG.toUnweightedPDG).partitionFunction = 0 := by
  rw [conflictingPriorPDG, UnweightedPDG.toPDG_toUnweightedPDG, FactorGraph.partitionFunction_def,
    Finset.sum_eq_zero]
  intro w _
  rw [show (Finset.univ : Finset OverdetEdge) = {.edgeP, .edgeQ} from by decide,
    Finset.prod_pair (by decide), evalFactor_pdgToFG, evalFactor_pdgToFG]
  change (PMF.pure true (w .varX)).toReal * (PMF.pure false (w .varX)).toReal = 0
  rw [mul_eq_zero]
  cases hwx : (w .varX : Bool)
  · left; rw [PMF.pure_apply_of_ne true false (by decide), ENNReal.toReal_zero]
  · right; rw [PMF.pure_apply_of_ne false true (by decide), ENNReal.toReal_zero]

end ConflictingPrior

/-! ### 3. Positivity of Factor-Graph Partition Functions (Section 4.2–4.3) -/

section ZeroPartitionFunction

/-- Factor graph with a single identically zero factor on a binary variable. -/
@[expose] def zeroFactorGraph : FactorGraph Unit Unit (fun _ : Unit ↦ Bool) where
  scope _ := {()}
  factor _ _ := 0
  factor_nonneg _ _ := le_rfl

/-- Counterexample for Section 4.2–4.3: an identically zero factor graph has
$Z_\Phi = 0$ and $Z_J = 0$. -/
theorem cex_fg_zero_partitionFunction :
    zeroFactorGraph.partitionFunction = 0 ∧
    ∀ j : Unit, zeroFactorGraph.factorPartition j = 0 := by
  simp [FactorGraph.partitionFunction_def, FactorGraph.factorPartition_def, zeroFactorGraph]

/-- Factor graph on a single binary variable with two contradictory deterministic factors
$\phi_{\mathrm{true}} = \delta_{\mathrm{true}}$ and
$\phi_{\mathrm{false}} = \delta_{\mathrm{false}}$. -/
@[expose] def conflictingFG : FactorGraph Unit Bool (fun _ : Unit ↦ Bool) where
  scope _ := {()}
  factor j u := if u ⟨(), Finset.mem_singleton_self ()⟩ = j then 1 else 0
  factor_nonneg _ _ := by split_ifs <;> norm_num

/-- Each local factor partition function of `conflictingFG` equals `1`. -/
theorem conflictingFG_factorPartition_eq_one (j : Bool) :
    conflictingFG.factorPartition j = 1 := by
  let eScope : (∀ v : ({()} : Finset Unit), Bool) ≃ Bool :=
    ⟨fun u ↦ u ⟨(), Finset.mem_singleton_self ()⟩, fun b _ ↦ b,
      fun u ↦ funext fun ⟨v, hv⟩ ↦ by cases v; rfl, fun _ ↦ rfl⟩
  rw [FactorGraph.factorPartition_def]
  refine (Fintype.sum_equiv eScope _ (fun b ↦ if b = j then 1 else 0) fun _ ↦ rfl).trans ?_
  rw [Fintype.sum_bool]
  cases j <;> norm_num

/-- Counterexample for Theorem 4.2: `conflictingFG` has
strictly positive local partitions $Z_J = 1 > 0$ for every factor $J$, yet global partition
function $Z_\Phi = 0$. -/
theorem cex_conflictingFG_zero_partitionFunction :
    (∀ j : Bool, 0 < conflictingFG.factorPartition j) ∧
    conflictingFG.partitionFunction = 0 := by
  refine ⟨fun j ↦ by rw [conflictingFG_factorPartition_eq_one]; exact zero_lt_one, ?_⟩
  rw [FactorGraph.partitionFunction_def, Finset.sum_eq_zero]
  intro w _
  rw [Fintype.prod_bool, FactorGraph.evalFactor_apply, FactorGraph.evalFactor_apply]
  cases hw : w () <;> simp [conflictingFG, hw]

end ZeroPartitionFunction

/-! ### 4. Positivity of $\gamma_i > 0$ in the Small-$\gamma$ Limit (Proposition 3.3) -/

section NonnegLimitCounterexample

/-- Edgeless PDG with a single binary variable ($N = \mathrm{Unit}$, $E = \mathrm{Empty}$). -/
@[expose] def edgelessBoolPDG : PDG Unit Empty (fun _ : Unit ↦ Bool) where
  src := Empty.elim
  tgt := Empty.elim
  cpd := Empty.elim
  alpha := Empty.elim
  beta := Empty.elim
  alpha_nonneg e := Empty.elim e
  beta_pos e := Empty.elim e

/-- Sequential limit variant allowing $\gamma_i = 0$ ($0 \le \gamma_i \le 1$) as in the
unqualified text formulation $\gamma_i \to 0$. -/
def seqZeroLimitNonneg {Ω : Type*} (S : ℝ → Set (PMF Ω)) : Set (PMF Ω) :=
  {μ : PMF Ω | ∃ (γs : ℕ → ℝ) (μs : ℕ → PMF Ω),
    (∀ i, 0 ≤ γs i ∧ γs i ≤ 1) ∧ Tendsto γs atTop (𝓝 0) ∧
    (∀ i, μs i ∈ S (γs i)) ∧ TendstoPMF μs μ}

/-- Definitional unfolding of `seqZeroLimitNonneg`. -/
lemma seqZeroLimitNonneg_def {Ω : Type*} (S : ℝ → Set (PMF Ω)) :
    seqZeroLimitNonneg S =
      {μ : PMF Ω | ∃ (γs : ℕ → ℝ) (μs : ℕ → PMF Ω),
        (∀ i, 0 ≤ γs i ∧ γs i ≤ 1) ∧ Tendsto γs atTop (𝓝 0) ∧
        (∀ i, μs i ∈ S (γs i)) ∧ TendstoPMF μs μ} := (rfl)

/-- Membership characterization for `seqZeroLimitNonneg`. -/
@[grind =]
lemma mem_seqZeroLimitNonneg_iff {Ω : Type*} {S : ℝ → Set (PMF Ω)} {μ : PMF Ω} :
    μ ∈ seqZeroLimitNonneg S ↔ ∃ (γs : ℕ → ℝ) (μs : ℕ → PMF Ω),
      (∀ i, 0 ≤ γs i ∧ γs i ≤ 1) ∧ Tendsto γs atTop (𝓝 0) ∧
      (∀ i, μs i ∈ S (γs i)) ∧ TendstoPMF μs μ := Iff.rfl

/-- At $\gamma = 0$, every distribution is optimal for `edgelessBoolPDG`. -/
theorem edgelessBoolPDG_optimalDists_zero_eq_univ :
    edgelessBoolPDG.optimalDists 0 = Set.univ := by
  ext μ
  simp [PDG.mem_optimalDists_iff, PDG.incompatibility_apply]

/-- Counterexample for Proposition 3.3: allowing
$\gamma_i = 0$ in `seqZeroLimitNonneg` makes the limit set equal to $\Delta\mathcal{V}$ on
`edgelessBoolPDG`, whereas requiring $\gamma_i > 0$ yields a singleton. -/
theorem cex_seqZeroLimit_allowing_zero_not_singleton :
    edgelessBoolPDG.optimalDists 0 = Set.univ ∧
    seqZeroLimitNonneg edgelessBoolPDG.optimalDists = Set.univ ∧
    ¬ (seqZeroLimitNonneg edgelessBoolPDG.optimalDists).Subsingleton := by
  have hlim : seqZeroLimitNonneg edgelessBoolPDG.optimalDists = Set.univ := by
    ext μ
    simp only [mem_seqZeroLimitNonneg_iff, Set.mem_univ, iff_true]
    refine ⟨fun _ ↦ 0, fun _ ↦ μ, fun _ ↦ ⟨le_rfl, zero_le_one⟩, tendsto_const_nhds,
      fun _ ↦ ?_, tendstoPMF_iff.2 fun _ ↦ tendsto_const_nhds⟩
    rw [edgelessBoolPDG_optimalDists_zero_eq_univ]
    exact trivial
  refine ⟨edgelessBoolPDG_optimalDists_zero_eq_univ, hlim, ?_⟩
  rw [hlim]
  exact fun hsub ↦ pure_true_ne_pure_false_unit_bool (hsub trivial trivial)

/-- Under the positive-sequence `seqZeroLimit` ($\gamma_i > 0$), `edgelessBoolPDG` has a unique
small-$\gamma$ limit distribution. -/
theorem edgelessBoolPDG_limitOptimalDists_singleton :
    ∃ μ : PMF (World (fun _ : Unit ↦ Bool)), edgelessBoolPDG.limitOptimalDists = {μ} :=
  edgelessBoolPDG.limitOptimalDists_eq_singleton_of_cpd_ne_zero fun e ↦ e.elim

end NonnegLimitCounterexample

/-! ### 5. Strict Positivity $\beta_L > 0$ Required in Proposition 3.1 -/

section ZeroBetaCounterexample

/-- One-edge `NonnegPDG` with reliability weight $\beta = 0$ and deterministic CPD
$\delta_{\mathrm{true}}$. -/
@[expose] def zeroBetaNonnegPDG : NonnegPDG Unit Unit (fun _ : Unit ↦ Bool) where
  src _ := ()
  tgt _ := ()
  cpd _ _ := PMF.pure true
  alpha _ := 1
  beta _ := 0
  alpha_nonneg _ := zero_le_one
  beta_nonneg _ := le_rfl

/-- Counterexample for Proposition 3.1: for a `NonnegPDG`
allowing $\beta_L = 0$, a distribution $\mu$ can have $[\![\mathcal{M}]\!]_0(\mu) = 0$ without
belonging to $[\![\mathcal{M}]\!]_{\mathrm{sd}}$. -/
theorem cex_nonnegPDG_beta_zero_prop31 :
    ∃ μ : PMF (World (fun _ : Unit ↦ Bool)),
      zeroBetaNonnegPDG.score 0 μ = 0 ∧ μ ∉ zeroBetaNonnegPDG.setSemantics ∧
      zeroBetaNonnegPDG.setSemantics ≠
        {μ : PMF (World (fun _ : Unit ↦ Bool)) | zeroBetaNonnegPDG.score 0 μ = 0} := by
  let w₀ : World (fun _ : Unit ↦ Bool) := fun _ ↦ false
  let μ₀ : PMF (World (fun _ : Unit ↦ Bool)) := PMF.pure w₀
  have hscore : zeroBetaNonnegPDG.score 0 μ₀ = 0 := by
    simp [NonnegPDG.incompatibility_def, NonnegPDG.incompatibilityENNReal_def, zeroBetaNonnegPDG]
  have hnmem : μ₀ ∉ zeroBetaNonnegPDG.setSemantics := by
    intro hmem
    have hmatch := NonnegPDG.mem_setSemantics_iff.1 hmem ()
    have hx : μ₀.map (worldCoord (fun _ : Unit ↦ Bool) ()) false ≠ 0 := by
      dsimp [μ₀]
      rw [PMF.pure_map]
      simp [w₀]
    have hcond := matchesEdgeCPD_iff.1 hmatch false hx
    have hmul := map_edgeProj_eq_mul_edgeCondPMF zeroBetaNonnegPDG.toPDGMultigraph μ₀ ()
      false hx false
    rw [hcond] at hmul
    dsimp [μ₀, zeroBetaNonnegPDG] at hmul
    rw [PMF.pure_map] at hmul
    simp [w₀, PDGMultigraph.edgeProj_apply] at hmul
  refine ⟨μ₀, hscore, hnmem, fun heq ↦ hnmem ?_⟩
  rw [heq]
  exact hscore

end ZeroBetaCounterexample

/-! ### 6. Example 5 Arithmetic Correction (`49 / 58` vs. `0.85`) -/

section OverdetArithmetic

/-- Counterexample for Example 5: the unique $\gamma = 1$
optimal distribution of `overdetPDG` is $\mu_{49/58}$ (`49/58 ≈ 0.8448`), not $\mu_{0.85}$. -/
theorem cex_overdetPDG_optimalDists_one_ne_pointEightFive :
    overdetPDG.optimalDists 1 ≠
      {(boolPMF (85 / 100) (by norm_num) (by norm_num)).map mkOverdetWorld} := by
  intro heq
  rw [overdetPDG_optimalDists_one_eq, Set.singleton_eq_singleton_iff] at heq
  let p85 := boolPMF (85 / 100) (by norm_num) (by norm_num)
  have h85 : (p85.map mkOverdetWorld (mkOverdetWorld true)).toReal = 85 / 100 := by
    have hsum : p85.map mkOverdetWorld (mkOverdetWorld true) = p85 true := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
      have hne : mkOverdetWorld true ≠ mkOverdetWorld false := fun h ↦
        Bool.noConfusion (congrFun h .varX)
      simp [hne]
    rw [hsum, toReal_boolPMF_true]
  have h49 : (overdetWFGTargetPMF (mkOverdetWorld true)).toReal = 49 / 58 := by
    rw [overdetWFGTargetPMF_apply_mk, toReal_boolPMF_true]
  have hval := congrArg (fun ν : PMF (World overdetVal) ↦ (ν (mkOverdetWorld true)).toReal) heq
  rw [h49, h85] at hval
  norm_num at hval

end OverdetArithmetic

/-! ### 7. Fact A.4 Swapped Variables in Conditional Mutual Information -/

section FactA4SwappedVariables

/-- Uniform distribution on `Bool` (`p = 1 / 2`), used to refute the literal `Y ↔ Z` swaps in
Fact A.4(1) and Fact A.4(3). -/
@[expose] def uniformBoolPMF : PMF Bool :=
  boolPMF (1 / 2) (by norm_num) (by norm_num)

private lemma uniformBoolPMF_apply_toReal (b : Bool) :
    (uniformBoolPMF b).toReal = 1 / 2 := by
  cases b
  · rw [uniformBoolPMF, toReal_boolPMF_false]; norm_num
  · rw [uniformBoolPMF, toReal_boolPMF_true]

private lemma uniformBoolPMF_map_pair_id_unit (b : Bool) :
    (uniformBoolPMF.map (fun a : Bool ↦ (a, ())) (b, ())).toReal = 1 / 2 := by
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  cases b <;> simp [uniformBoolPMF_apply_toReal]

private lemma uniformBoolPMF_map_pair_unit_id (b : Bool) :
    (uniformBoolPMF.map (fun a : Bool ↦ ((), a)) ((), b)).toReal = 1 / 2 := by
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  cases b <;> simp [uniformBoolPMF_apply_toReal]

private lemma uniformBoolPMF_map_triple_id_unit_id (x y : Bool) :
    (uniformBoolPMF.map (fun a : Bool ↦ (a, (), a)) (x, (), y)).toReal =
      if x = y then 1 / 2 else 0 := by
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  cases x <;> cases y <;> simp [uniformBoolPMF_apply_toReal]

private lemma uniformBoolPMF_map_triple_id_id_unit (x y : Bool) :
    (uniformBoolPMF.map (fun a : Bool ↦ (a, a, ())) (x, y, ())).toReal =
      if x = y then 1 / 2 else 0 := by
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  cases x <;> cases y <;> simp [uniformBoolPMF_apply_toReal]

private lemma uniformBoolPMF_map_id_id (x y : Bool) :
    (uniformBoolPMF.map (fun a : Bool ↦ (a, a)) (x, y)).toReal =
      if x = y then 1 / 2 else 0 := by
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  cases x <;> cases y <;> simp [uniformBoolPMF_apply_toReal]

private lemma condIndepPMF_uniformBool_id_unit_id :
    CondIndepPMF uniformBoolPMF id (fun _ : Bool ↦ ()) id := by
  rw [condIndepPMF_iff]
  intro x y z
  cases y
  simp only [id_eq]
  rw [uniformBoolPMF_map_triple_id_unit_id, PMF.map_id, uniformBoolPMF_apply_toReal,
    uniformBoolPMF_map_id_id, uniformBoolPMF_map_pair_unit_id]

private lemma not_condIndepPMF_uniformBool_id_id_unit :
    ¬ CondIndepPMF uniformBoolPMF id id (fun _ : Bool ↦ ()) := by
  intro hci
  have h := (condIndepPMF_iff.mp hci) true false ()
  simp only [id_eq] at h
  rw [uniformBoolPMF_map_triple_id_id_unit, uniformBoolPMF_map_pair_id_unit,
    uniformBoolPMF_map_pair_id_unit] at h
  have hunit : (uniformBoolPMF.map (fun _ : Bool ↦ ()) ()).toReal = 1 := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    simp only [↓reduceIte]
    rw [ENNReal.toReal_add (uniformBoolPMF.apply_ne_top true) (uniformBoolPMF.apply_ne_top false),
      uniformBoolPMF_apply_toReal, uniformBoolPMF_apply_toReal]
    norm_num
  rw [hunit] at h
  norm_num at h

/-- Counterexample for Fact A.4(3): the literal equivalence
$\mathrm{I}_\mu(X; Y \mid Z) = 0 \iff X \perp_\mu Z \mid Y$ fails for `uniformBoolPMF` with
$X = Y = \mathrm{id}$ and $Z = \mathrm{const}\ ()$. -/
theorem cex_factA4_indep_literal_false :
    ¬ (condMutualInfoPMF uniformBoolPMF id id (fun _ : Bool ↦ ()) = 0 ↔
        CondIndepPMF uniformBoolPMF id (fun _ : Bool ↦ ()) id) := by
  intro heqv
  have h0 : condMutualInfoPMF uniformBoolPMF id id (fun _ : Bool ↦ ()) = 0 :=
    heqv.mpr condIndepPMF_uniformBool_id_unit_id
  exact not_condIndepPMF_uniformBool_id_id_unit
    ((condMutualInfoPMF_eq_zero_iff uniformBoolPMF id id (fun _ : Bool ↦ ())).mp h0)

/-- Counterexample for Fact A.4(1): the literal identity
$\mathrm{I}_\mu(X; Y \mid Z) = \mathrm{H}_\mu(X \mid Y) - \mathrm{H}_\mu(X \mid Y, Z)$ fails for
`uniformBoolPMF` with $X = Y = \mathrm{id}$ and $Z = \mathrm{const}\ ()$. -/
theorem cex_factA4_condSub_literal_false :
    condMutualInfoPMF uniformBoolPMF id id (fun _ : Bool ↦ ()) ≠
      condEntropyPMF uniformBoolPMF id id -
        condEntropyPMF uniformBoolPMF id (fun b : Bool ↦ (b, ())) := by
  have h1 : condEntropyPMF uniformBoolPMF id id = 0 :=
    condEntropyPMF_comp_self uniformBoolPMF id id
  have h2 : condEntropyPMF uniformBoolPMF id (fun b : Bool ↦ (b, ())) = 0 :=
    condEntropyPMF_comp_self uniformBoolPMF Prod.fst (fun b : Bool ↦ (b, ()))
  rw [h1, h2, sub_zero]
  intro h0
  exact not_condIndepPMF_uniformBool_id_id_unit
    ((condMutualInfoPMF_eq_zero_iff uniformBoolPMF id id (fun _ : Bool ↦ ())).mp h0)

end FactA4SwappedVariables

end Papers.arxiv_2012_10800

end
