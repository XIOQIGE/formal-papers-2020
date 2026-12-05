module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Dvorkin, Ferdinando Fioretto,
   Pascal Van Hentenryck, Pierre Pinson, Jalal Kazempour, "Differentially Private Optimal Power
   Flow for Distribution Grids", arXiv:2004.03921, https://arxiv.org/abs/2004.03921v2. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.WeightedGaussianMechanism
public import Papers.arxiv_2004_03921.ChanceConstrainedOPF

/-!
# Active Branch-Flow Standard Deviation Lower Bound and Load Sensitivity Repairs

Active branch-flow standard deviation lower bounds under balanced affine DER recourse policies,
exact single-line perturbation calibration, a 3-bus voltage-leverage counterexample to unconditional
`D-OPF` active branch-flow load sensitivity, and sharp fixed-DER and unconstrained-voltage
merit-order economic dispatch sensitivity repairs from `arXiv:2004.03921v2`.

## Main declarations
- **Standard-deviation lower bound**: `sigma_le_std_randFlowP_of_isBalancedPolicy`,
  `std_randFlowP_piSingle_eq_sigma`, `sigma_le_std_randFlowP_of_isCCOPFFeasible`,
  `sigma_le_std_randFlowP_of_isCCOPFOptimal`.
- **Sensitivity counterexample & repairs**: `lemma2_voltage_leverage_counterexample`,
  `sub_fP_eq_of_eq_off`, `abs_sub_fP_iff_subtree_gen_response`,
  `abs_sub_fP_le_of_subtree_gen_response`, `abs_sub_fP_le_of_fixed_nonSlack_gen`,
  `IsEconDispatchFeasible`, `IsEconDispatchOptimal`, `isEconDispatchOptimal_of_isDOPFOptimal`,
  `monotone_gen_of_isEconDispatchOptimal`, `abs_sub_fP_le_of_meritOrder_dopfOptimal`.

## Source correspondence (`root.tex`, `arXiv:2004.03921v2`)
-  and Remark 1: `sigma_le_std_randFlowP_of_isBalancedPolicy`,
  `std_randFlowP_piSingle_eq_sigma`, `sigma_le_std_randFlowP_of_isCCOPFFeasible`,
  `sigma_le_std_randFlowP_of_isCCOPFOptimal`.
- : `lemma2_voltage_leverage_counterexample`,
  `abs_sub_fP_iff_subtree_gen_response`, `abs_sub_fP_le_of_fixed_nonSlack_gen`,
  `abs_sub_fP_le_of_meritOrder_dopfOptimal`.
- , :
  `isDOPFBalanced_randDispatch_iff_sum_rhoQ_eq_zero`,
  `nonuniform_tanPhi_reactive_root_counterexample`.

## Formalization Notes
In , binding downstream voltage limits on a 3-bus feeder can
force an upstream DER to ramp by more than a downstream load increment (`|Δf_0^p| = 2 β_2 > β_2`,
`lemma2_voltage_leverage_counterexample`); the bound `|Δf_ℓ^p| ≤ β_i` holds for fixed non-root DERs
and for unconstrained-voltage/flow merit-order economic dispatch. In  under
`\rho_i^q = \rho_i^p \tan\phi_i`, substation reactive balance holds across all `ξ` iff every column
of `rhoQ` sums to zero (`isDOPFBalanced_randDispatch_iff_sum_rhoQ_eq_zero`; counterexample for
heterogeneous `\tan\phi_i`: `nonuniform_tanPhi_reactive_root_counterexample`).
-/

public section
open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal RealInnerProductSpace
namespace Papers.arxiv_2004_03921

/-! ### 1. Active Branch-Flow Standard Deviation Lower Bound -/
section FlowStdLowerBound
variable {n m : ℕ}

/-- Any balanced affine DER recourse policy `IsBalancedPolicy F.isTree α` guarantees that the
standard deviation of `randFlowP` on line `ℓ` is at least `σ ℓ`, independently of optimality. -/
theorem sigma_le_std_randFlowP_of_isBalancedPolicy (F : DistributionFeeder n) (s : OPFDispatch n)
    {α : Fin (n + 1) → Fin n → ℝ} (hbal : IsBalancedPolicy F.isTree α)
    {σ : Fin n → ℝ} {ℓ : Fin n} (hσ : 0 ≤ σ ℓ) :
    σ ℓ ≤ √(Var[fun ξ ↦ randFlowP F.isTree s α ξ.ofLp ℓ;
      ChanceConstrained.diagonalGaussianMeasure σ]) := by
  rw [sqrt_variance_randFlowP_diagonalGaussianMeasure]
  exact sigma_le_norm_flowResponseVec hbal hσ

/-- Under a single-line Gaussian perturbation `Pi.single ℓ (σ ℓ)` with `0 ≤ σ ℓ`, any balanced
recourse policy achieves exact standard deviation `σ ℓ` on line `ℓ`. -/
theorem std_randFlowP_piSingle_eq_sigma (F : DistributionFeeder n) (s : OPFDispatch n)
    {α : Fin (n + 1) → Fin n → ℝ} (hbal : IsBalancedPolicy F.isTree α)
    {σ : Fin n → ℝ} {ℓ : Fin n} (hσ : 0 ≤ σ ℓ) :
    √(Var[fun ξ ↦ randFlowP F.isTree s α ξ.ofLp ℓ;
      ChanceConstrained.diagonalGaussianMeasure (Pi.single ℓ (σ ℓ))]) = σ ℓ := by
  let σ' : Fin n → ℝ := Pi.single ℓ (σ ℓ)
  rw [sqrt_variance_randFlowP_diagonalGaussianMeasure F.isTree σ' s α ℓ, PiLp.norm_eq_of_L2]
  have hsum : (∑ k : Fin n, ‖flowResponseVec F.isTree (rhoP F.isTree α) ℓ k * σ' k‖ ^ 2) =
      (σ ℓ) ^ 2 := by
    rw [Fintype.sum_eq_single ℓ fun k hk ↦ by simp [σ', Pi.single_eq_of_ne hk],
      flowResponseVec_rhoP_self hbal ℓ]
    simp [σ', Real.norm_eq_abs]
  rw [hsum, Real.sqrt_sq hσ]

/-- Every feasible solution `(s, α)` of `CC-OPF` satisfies `σ ℓ ≤ std[randFlowP ℓ]`. -/
theorem sigma_le_std_randFlowP_of_isCCOPFFeasible {F : DistributionFeeder n} {P : FlowPolygon m}
    {dP dQ σ : Fin n → ℝ} {ηG ηU ηF : ℝ} {s : OPFDispatch n} {α : Fin (n + 1) → Fin n → ℝ}
    (hfeas : IsCCOPFFeasible F P dP dQ σ ηG ηU ηF s α) {ℓ : Fin n} (hσ : 0 ≤ σ ℓ) :
    σ ℓ ≤ √(Var[fun ξ ↦ randFlowP F.isTree s α ξ.ofLp ℓ;
      ChanceConstrained.diagonalGaussianMeasure σ]) :=
  sigma_le_std_randFlowP_of_isBalancedPolicy F s ((isCCOPFFeasible_iff ..).mp hfeas).2.1 hσ

/-- Every optimal solution `(s, α)` of `CC-OPF` satisfies `σ ℓ ≤ std[randFlowP ℓ]`. -/
theorem sigma_le_std_randFlowP_of_isCCOPFOptimal {F : DistributionFeeder n} {P : FlowPolygon m}
    {dP dQ σ : Fin n → ℝ} {ηG ηU ηF : ℝ} {s : OPFDispatch n} {α : Fin (n + 1) → Fin n → ℝ}
    (hopt : IsCCOPFOptimal F P dP dQ σ ηG ηU ηF s α) {ℓ : Fin n} (hσ : 0 ≤ σ ℓ) :
    σ ℓ ≤ √(Var[fun ξ ↦ randFlowP F.isTree s α ξ.ofLp ℓ;
      ChanceConstrained.diagonalGaussianMeasure σ]) :=
  sigma_le_std_randFlowP_of_isCCOPFFeasible ((isCCOPFOptimal_iff ..).mp hopt).1 hσ

end FlowStdLowerBound

/-! ### 2. Branch-Flow Load Sensitivity: Voltage-Leverage Counterexample and Sharp Repairs -/
section FlowLoadSensitivity

private lemma pathFeeder_fields {n : ℕ} (r x fMax : Fin n → ℝ)
    (gMinP gMaxP gMinQ gMaxQ vMin vMax cost tanPhi : Fin (n + 1) → ℝ) :
    let F := pathFeeder r x fMax gMinP gMaxP gMinQ gMaxQ vMin vMax cost tanPhi
    F.r = r ∧ F.x = x ∧ F.fMax = fMax ∧ F.gMinP = gMinP ∧ F.gMaxP = gMaxP ∧
      F.gMinQ = gMinQ ∧ F.gMaxQ = gMaxQ ∧ F.vMin = vMin ∧ F.vMax = vMax ∧
      F.cost = cost ∧ F.tanPhi = tanPhi := by
  intro F; dsimp only [F]; rw [pathFeeder_def]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma path3_sets {G : SimpleGraph (Fin 3)} (hG : G.IsTree)
    (hl : ∀ ℓ : Fin 2, lineParent hG ℓ = ℓ.castSucc) :
    rootPathLines hG 1 = {0} ∧ rootPathLines hG 2 = {1, 0} ∧
      downstreamLines hG 0 = {1} ∧ downstreamLines hG 1 = ∅ ∧
      lineDownstreamNodes hG 0 = {1, 2} ∧ lineDownstreamNodes hG 1 = {2} := by
  have hr1 : rootPathLines hG 1 = {0} := by
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, rootPathLines_succ, hl 0, Fin.castSucc_zero,
      rootPathLines_zero]; rfl
  have hr2 : rootPathLines hG 2 = {1, 0} := by
    rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, rootPathLines_succ, hl 1, Fin.castSucc_one,
      hr1]
  refine ⟨hr1, hr2, ?_, ?_, ?_, ?_⟩ <;> ext x <;>
    simp only [mem_downstreamLines_iff, mem_lineDownstreamNodes_iff, ← mem_rootPathLines_iff] <;>
    fin_cases x <;> simp [rootPathLines_zero, hr1, hr2]

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

/-- Explicit 3-bus radial feeder (`0 → 1 → 2`) satisfying all standing positivity and
non-degeneracy assumptions on which a `β_2 = 1 / 10` load increase at bus `2` tightens the bus-`2`
lower voltage limit, forcing the expensive bus-`1` DER to ramp by `+3 / 10` so the unique optimal
upstream active flow changes by `|sOpt.fP 0 - sOpt'.fP 0| = 2 / 10 > β_2`. -/
theorem lemma2_voltage_leverage_counterexample :
    ∃ (F : DistributionFeeder 2) (β D D' : Fin 2 → ℝ) (sOpt sOpt' : OPFDispatch 2),
      (∀ ℓ, lineParent F.isTree ℓ = ℓ.castSucc) ∧
      (∀ ℓ, 0 < F.r ℓ ∧ 0 < F.x ℓ ∧ 0 < F.fMax ℓ) ∧
      (∀ i, F.gMinP i < F.gMaxP i ∧ F.gMinQ i < F.gMaxQ i ∧
        0 < F.vMin i ∧ F.vMin i < 1 ∧ 1 < F.vMax i ∧ 0 < F.cost i) ∧
      (∀ i, F.tanPhi i = F.tanPhi 0) ∧
      (∀ ℓ, 0 < β ℓ ∧ 0 ≤ D ℓ ∧ 0 ≤ D' ℓ) ∧
      InformationTheory.WeightedAdjacent β D D' ∧
      (D 0 = D' 0 ∧ |D 1 - D' 1| = β 1) ∧
      (IsDOPFOptimal F D 0 sOpt ∧ ∀ s, IsDOPFOptimal F D 0 s → s = sOpt) ∧
      (IsDOPFOptimal F D' 0 sOpt' ∧ ∀ s, IsDOPFOptimal F D' 0 s → s = sOpt') ∧
      |sOpt.fP 0 - sOpt'.fP 0| = 2 / 10 ∧ β 1 < |sOpt.fP 0 - sOpt'.fP 0| := by
  let F : DistributionFeeder 2 := pathFeeder ![1 / 20, 1 / 10] ![1 / 20, 1 / 20] ![10, 10]
    ![-10, 0, 0] ![10, 5, 1 / 10] ![-1, -1, -1] ![1, 1 / 10, 1 / 10]
    ![9 / 10, 9 / 10, 9 / 10] ![11 / 10, 11 / 10, 11 / 10] ![1, 10, 1 / 10] 0
  let β : Fin 2 → ℝ := ![1 / 10, 1 / 10]
  let D : Fin 2 → ℝ := ![13 / 10, 1 / 2]; let D' : Fin 2 → ℝ := ![13 / 10, 3 / 5]
  let sOpt : OPFDispatch 2 := ⟨![7 / 5, 3 / 10, 1 / 10], ![-1 / 5, 1 / 10, 1 / 10],
    ![1, 88 / 100, 81 / 100], ![7 / 5, 2 / 5], ![-1 / 5, -1 / 10]⟩
  let sOpt' : OPFDispatch 2 := ⟨![6 / 5, 3 / 5, 1 / 10], ![-1 / 5, 1 / 10, 1 / 10],
    ![1, 90 / 100, 81 / 100], ![6 / 5, 1 / 2], ![-1 / 5, -1 / 10]⟩
  obtain ⟨hr, hx, hfMax, hgMinP, hgMaxP, hgMinQ, hgMaxQ, hvMin, hvMax, hcostF, htan⟩ :=
    pathFeeder_fields ![1 / 20, 1 / 10] ![1 / 20, 1 / 20] ![10, 10] ![-10, 0, 0] ![10, 5, 1 / 10]
      ![-1, -1, -1] ![1, 1 / 10, 1 / 10] ![9 / 10, 9 / 10, 9 / 10]
      ![11 / 10, 11 / 10, 11 / 10] ![1, 10, 1 / 10] 0
  have hl : ∀ ℓ, lineParent F.isTree ℓ = ℓ.castSucc := lineParent_pathFeeder _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨hrp1, hrp2, hdl0, hdl1, _, _⟩ := path3_sets F.isTree hl
  have h10 : (1 : Fin 2) ∉ ({0} : Finset (Fin 2)) := by decide
  have hF_bal {d : Fin 2 → ℝ} {s : OPFDispatch 2} (h : IsDOPFFeasible F d 0 s) :
      s.gQ 1 ≤ 1 / 10 ∧ s.gQ 2 ≤ 1 / 10 ∧ s.gQ 0 = -s.gQ 1 - s.gQ 2 ∧
      s.fQ 0 = -s.gQ 1 - s.gQ 2 ∧ s.fQ 1 = -s.gQ 2 ∧
      s.gP 0 = d 0 + d 1 - s.gP 1 - s.gP 2 ∧ s.gP 2 ≤ 1 / 10 ∧
      s.fP 0 = d 0 + d 1 - s.gP 1 - s.gP 2 ∧ s.fP 1 = d 1 - s.gP 2 ∧
      s.u 0 = 1 ∧ s.u 1 = 1 - s.fP 0 / 10 - s.fQ 0 / 10 ∧
      s.u 2 = 1 - s.fP 0 / 10 - s.fP 1 / 5 - (s.fQ 0 + s.fQ 1) / 10 ∧
      d 0 + 3 * d 1 - 19 / 10 ≤ s.gP 1 + 3 * s.gP 2 + s.gQ 1 + 2 * s.gQ 2 ∧
      dopfCost F s.gP = d 0 + d 1 + 9 * s.gP 1 - (9 / 10) * s.gP 2 := by
    rw [isDOPFFeasible_iff, isDOPFBalanced_iff, isGenBounded_iff] at h
    obtain ⟨⟨hgP0, hgQ0, hu0, hfP, hfQ, hu⟩, _, hgen, hvolt⟩ := h
    have hgQ0_eq : s.gQ 0 = -s.gQ 1 - s.gQ 2 := by
      rw [hgQ0, Fin.sum_univ_two]
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Pi.zero_apply]; ring
    have hgQ1 : s.gQ 1 ≤ 1 / 10 := by have hi := (hgen 1).2.2.2; rw [hgMaxQ] at hi; exact hi
    have hgQ2 : s.gQ 2 ≤ 1 / 10 := by have hi := (hgen 2).2.2.2; rw [hgMaxQ] at hi; exact hi
    have hfQ0 : s.fQ 0 = -s.gQ 1 - s.gQ 2 := by
      have h0 := hfQ 0; rw [hdl0, Finset.sum_singleton] at h0
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Pi.zero_apply] at h0; linarith
    have hfQ1 : s.fQ 1 = -s.gQ 2 := by
      have h1 := hfQ 1; rw [hdl1, Finset.sum_empty] at h1
      simp only [Fin.succ_one_eq_two, Pi.zero_apply] at h1; linarith
    have hgP0_eq : s.gP 0 = d 0 + d 1 - s.gP 1 - s.gP 2 := by
      rw [hgP0, Fin.sum_univ_two]; simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]; ring
    have hfP0 : s.fP 0 = d 0 + d 1 - s.gP 1 - s.gP 2 := by
      have h0 := hfP 0; rw [hdl0, Finset.sum_singleton] at h0
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h0; linarith
    have hfP1 : s.fP 1 = d 1 - s.gP 2 := by
      have h1 := hfP 1; rw [hdl1, Finset.sum_empty] at h1; simp only [Fin.succ_one_eq_two] at h1
      linarith
    have hu1 : s.u 1 = 1 - s.fP 0 / 10 - s.fQ 0 / 10 := by
      have h1 := hu 0; change s.u 1 = _ at h1
      rw [hu0, show (0 : Fin 2).succ = 1 from rfl, hrp1, Finset.sum_singleton, hr, hx] at h1
      norm_num at h1; linarith
    have hu2 : s.u 2 = 1 - s.fP 0 / 10 - s.fP 1 / 5 - (s.fQ 0 + s.fQ 1) / 10 := by
      have h2 := hu 1; change s.u 2 = _ at h2
      rw [hu0, show (1 : Fin 2).succ = 2 from rfl, hrp2, Finset.sum_insert h10,
        Finset.sum_singleton, hr, hx] at h2; norm_num at h2; linarith
    have hv2 : 81 / 100 ≤ s.u 2 := by
      have hv := (hvolt 1).1; rw [hvMin] at hv; norm_num at hv; exact hv
    have hg2 : s.gP 2 ≤ 1 / 10 := by have hg := (hgen 2).2.1; rw [hgMaxP] at hg; exact hg
    have hcost : dopfCost F s.gP = d 0 + d 1 + 9 * s.gP 1 - (9 / 10) * s.gP 2 := by
      rw [dopfCost_apply, Fin.sum_univ_three, hgP0_eq, hcostF]; norm_num; ring
    exact ⟨hgQ1, hgQ2, hgQ0_eq, hfQ0, hfQ1, hgP0_eq, hg2, hfP0, hfP1, hu0, hu1, hu2,
      by linarith, hcost⟩
  have mkFeas {d : Fin 2 → ℝ} {s : OPFDispatch 2}
      (hnum : s.gP 0 = (∑ m : Fin 2, (d m - s.gP m.succ)) ∧
        s.gQ 0 = (∑ m : Fin 2, ((0 : Fin 2 → ℝ) m - s.gQ m.succ)) ∧ s.u 0 = 1 ∧
        s.fP 0 = d 0 - s.gP 1 + (d 1 - s.gP 2) ∧ s.fP 1 = d 1 - s.gP 2 ∧
        s.fQ 0 = 0 - s.gQ 1 + (0 - s.gQ 2) ∧ s.fQ 1 = 0 - s.gQ 2 ∧
        s.u 1 = 1 - 2 * (s.fP 0 * (1 / 20) + s.fQ 0 * (1 / 20)) ∧
        s.u 2 = 1 - 2 * (s.fP 1 * (1 / 10) + s.fQ 1 * (1 / 20) +
          (s.fP 0 * (1 / 20) + s.fQ 0 * (1 / 20))) ∧
        (s.fP 0) ^ 2 + (s.fQ 0) ^ 2 ≤ 100 ∧ (s.fP 1) ^ 2 + (s.fQ 1) ^ 2 ≤ 100 ∧
        -10 ≤ s.gP 0 ∧ s.gP 0 ≤ 10 ∧ 0 ≤ s.gP 1 ∧ s.gP 1 ≤ 5 ∧ 0 ≤ s.gP 2 ∧ s.gP 2 ≤ 1 / 10 ∧
        -1 ≤ s.gQ 0 ∧ s.gQ 0 ≤ 1 ∧ -1 ≤ s.gQ 1 ∧ s.gQ 1 ≤ 1 / 10 ∧
        -1 ≤ s.gQ 2 ∧ s.gQ 2 ≤ 1 / 10 ∧
        81 / 100 ≤ s.u 1 ∧ s.u 1 ≤ 121 / 100 ∧ 81 / 100 ≤ s.u 2 ∧ s.u 2 ≤ 121 / 100) :
      IsDOPFFeasible F d 0 s := by
    rw [isDOPFFeasible_iff, isDOPFBalanced_iff, isGenBounded_iff]
    refine ⟨⟨hnum.1, hnum.2.1, hnum.2.2.1, fun ℓ ↦ ?_, fun ℓ ↦ ?_, fun i ↦ ?_⟩,
      fun ℓ ↦ by rw [hfMax]; fin_cases ℓ <;> norm_num <;> linarith,
      fun i ↦ by rw [hgMinP, hgMaxP, hgMinQ, hgMaxQ]; fin_cases i <;> norm_num <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩,
      fun i ↦ by rw [hvMin, hvMax]; fin_cases i <;> norm_num <;> exact ⟨by linarith, by linarith⟩⟩
    · fin_cases ℓ <;> simp [hdl0, hdl1, hnum.2.2.2.1, hnum.2.2.2.2.1]
    · fin_cases ℓ <;> simp [hdl0, hdl1, hnum.2.2.2.2.2.1, hnum.2.2.2.2.2.2.1]
    · rcases fin2_cases i with rfl | rfl
      · change s.u 1 = _; rw [hnum.2.2.1, show (0 : Fin 2).succ = 1 from rfl, hrp1,
          Finset.sum_singleton, hr, hx]; simpa using hnum.2.2.2.2.2.2.2.1
      · change s.u 2 = _; rw [hnum.2.2.1, show (1 : Fin 2).succ = 2 from rfl, hrp2,
          Finset.sum_insert h10, Finset.sum_singleton, hr, hx]
        simpa using hnum.2.2.2.2.2.2.2.2.1
  have hfeasD : IsDOPFFeasible F D 0 sOpt :=
    mkFeas (by simp only [Fin.sum_univ_two, Pi.zero_apply]; norm_num [D, sOpt])
  have hfeasD' : IsDOPFFeasible F D' 0 sOpt' :=
    mkFeas (by simp only [Fin.sum_univ_two, Pi.zero_apply]; norm_num [D', sOpt'])
  have mkOpt {d : Fin 2 → ℝ} {s0 : OPFDispatch 2} (hf0 : IsDOPFFeasible F d 0 s0)
      (hval : s0.gP 1 = d 0 + 3 * d 1 - 25 / 10 ∧ s0.gP 2 = 1 / 10 ∧
        s0.gP 0 = d 0 + d 1 - s0.gP 1 - s0.gP 2 ∧
        s0.gQ 0 = -1 / 5 ∧ s0.gQ 1 = 1 / 10 ∧ s0.gQ 2 = 1 / 10 ∧
        s0.fP 0 = d 0 + d 1 - s0.gP 1 - s0.gP 2 ∧ s0.fP 1 = d 1 - s0.gP 2 ∧
        s0.fQ 0 = -1 / 5 ∧ s0.fQ 1 = -1 / 10 ∧
        s0.u 0 = 1 ∧ s0.u 1 = 1 - s0.fP 0 / 10 - s0.fQ 0 / 10 ∧
        s0.u 2 = 1 - s0.fP 0 / 10 - s0.fP 1 / 5 - (s0.fQ 0 + s0.fQ 1) / 10) :
      IsDOPFOptimal F d 0 s0 ∧ ∀ s, IsDOPFOptimal F d 0 s → s = s0 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hc0⟩ := hF_bal hf0
    have hmin (s : OPFDispatch 2) (hs : IsDOPFFeasible F d 0 s) :
        dopfCost F s0.gP ≤ dopfCost F s.gP := by
      obtain ⟨hgQ1, hgQ2, _, _, _, _, hg2, _, _, _, _, _, hv, hc⟩ := hF_bal hs; linarith
    refine ⟨(isDOPFOptimal_iff F d 0 s0).mpr ⟨hf0, hmin⟩, fun s hs ↦ ?_⟩
    obtain ⟨hsf, hle⟩ := (isDOPFOptimal_iff F d 0 s).mp hs
    have hle0 := hle s0 hf0
    obtain ⟨hgQ1, hgQ2, hgQ0, hfQ0, hfQ1, hgP0, hg2, hfP0, hfP1, hu0, hu1, hu2, hv, hc⟩ :=
      hF_bal hsf
    have hgQ1_eq : s.gQ 1 = 1 / 10 := by linarith
    have hgQ2_eq : s.gQ 2 = 1 / 10 := by linarith
    have hg2_eq : s.gP 2 = 1 / 10 := by linarith
    have hgP2 : s.gP 2 = s0.gP 2 := by rw [hg2_eq, hval.2.1]
    have hgP1 : s.gP 1 = s0.gP 1 := by linarith
    have hgP0' : s.gP 0 = s0.gP 0 := by rw [hgP0, hgP1, hgP2, hval.2.2.1]
    have hgQ1' : s.gQ 1 = s0.gQ 1 := by rw [hgQ1_eq, hval.2.2.2.2.1]
    have hgQ2' : s.gQ 2 = s0.gQ 2 := by rw [hgQ2_eq, hval.2.2.2.2.2.1]
    have hgQ0' : s.gQ 0 = s0.gQ 0 := by rw [hgQ0, hgQ1_eq, hgQ2_eq, hval.2.2.2.1]; norm_num
    have hfP0' : s.fP 0 = s0.fP 0 := by rw [hfP0, hgP1, hgP2, hval.2.2.2.2.2.2.1, hval.2.1]
    have hfP1' : s.fP 1 = s0.fP 1 := by rw [hfP1, hgP2, hval.2.2.2.2.2.2.2.1, hval.2.1]
    have hfQ0' : s.fQ 0 = s0.fQ 0 := by
      rw [hfQ0, hgQ1_eq, hgQ2_eq, hval.2.2.2.2.2.2.2.2.1]; norm_num
    have hfQ1' : s.fQ 1 = s0.fQ 1 := by rw [hfQ1, hgQ2_eq, hval.2.2.2.2.2.2.2.2.2.1]; norm_num
    have hu0' : s.u 0 = s0.u 0 := by rw [hu0, hval.2.2.2.2.2.2.2.2.2.2.1]
    have hu1' : s.u 1 = s0.u 1 := by rw [hu1, hfP0', hfQ0', hval.2.2.2.2.2.2.2.2.2.2.2.1]
    have hu2' : s.u 2 = s0.u 2 := by
      rw [hu2, hfP0', hfP1', hfQ0', hfQ1', hval.2.2.2.2.2.2.2.2.2.2.2.2]
    ext i
    · rcases fin3_cases i with rfl | rfl | rfl <;> assumption
    · rcases fin3_cases i with rfl | rfl | rfl <;> assumption
    · rcases fin3_cases i with rfl | rfl | rfl <;> assumption
    · rcases fin2_cases i with rfl | rfl <;> assumption
    · rcases fin2_cases i with rfl | rfl <;> assumption
  refine ⟨F, β, D, D', sOpt, sOpt', hl,
    fun ℓ ↦ by rw [hr, hx, hfMax]; fin_cases ℓ <;> norm_num,
    fun i ↦ by rw [hgMinP, hgMaxP, hgMinQ, hgMaxQ, hvMin, hvMax, hcostF]; fin_cases i <;> norm_num,
    fun i ↦ by rw [htan]; rfl,
    fun ℓ ↦ by fin_cases ℓ <;> norm_num [β, D, D'],
    (InformationTheory.weightedAdjacent_iff β D D').mpr
      ⟨1, by norm_num [D, D', β], fun j hj ↦ by fin_cases j <;> simp [D, D'] at hj ⊢⟩,
    ⟨by norm_num [D, D'], by norm_num [D, D', β]⟩,
    mkOpt hfeasD (by norm_num [D, sOpt]), mkOpt hfeasD' (by norm_num [D', sOpt']),
    by norm_num [sOpt, sOpt'], by norm_num [β, sOpt, sOpt']⟩

private lemma sum_lineDownstreamNodes_eq_sum_subtreeLines {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    (hG : G.IsTree) (f : Fin (n + 1) → ℝ) (ℓ : Fin n) :
    (∑ j ∈ lineDownstreamNodes hG ℓ, f j) = ∑ m ∈ subtreeLines hG ℓ, f m.succ := by
  rw [sum_lineDownstreamNodes, sum_downstreamNodes_succ, subtreeLines_eq_insert,
    Finset.sum_insert (by simp)]

/-- Exact active branch-flow change when active loads `D` and `D'` agree outside customer `i`. -/
theorem sub_fP_eq_of_eq_off {n : ℕ} {F : DistributionFeeder n} {D D' dQ dQ' : Fin n → ℝ}
    {s s' : OPFDispatch n} {i : Fin n} (heq : ∀ j : Fin n, j ≠ i → D j = D' j)
    (hs : IsDOPFBalanced F D dQ s) (hs' : IsDOPFBalanced F D' dQ' s') (ℓ : Fin n) :
    s.fP ℓ - s'.fP ℓ = (if i ∈ subtreeLines F.isTree ℓ then D i - D' i else 0) -
      ∑ m ∈ subtreeLines F.isTree ℓ, (s.gP m.succ - s'.gP m.succ) := by
  rw [sub_fP_of_isDOPFBalanced hs hs' ℓ, sum_lineDownstreamNodes_eq_sum_subtreeLines]
  congr 1; split_ifs with hi
  · exact Finset.sum_eq_single i (fun j _ hji ↦ by rw [heq j hji, sub_self])
      (fun hni ↦ absurd hi hni)
  · exact Finset.sum_eq_zero fun j hj ↦ by rw [heq j (fun hji ↦ hi (hji ▸ hj)), sub_self]

/-- Necessary and sufficient subtree generation condition for `|s.fP ℓ - s'.fP ℓ| ≤ β i` on
datasets differing only at customer `i`. -/
theorem abs_sub_fP_iff_subtree_gen_response {n : ℕ} {F : DistributionFeeder n}
    {β D D' dQ dQ' : Fin n → ℝ} {s s' : OPFDispatch n} {i ℓ : Fin n}
    (heq : ∀ j : Fin n, j ≠ i → D j = D' j)
    (hs : IsDOPFBalanced F D dQ s) (hs' : IsDOPFBalanced F D' dQ' s') :
    |s.fP ℓ - s'.fP ℓ| ≤ β i ↔
      |(if i ∈ subtreeLines F.isTree ℓ then D i - D' i else 0) -
        ∑ m ∈ subtreeLines F.isTree ℓ, (s.gP m.succ - s'.gP m.succ)| ≤ β i := by
  rw [sub_fP_eq_of_eq_off heq hs hs' ℓ]

/-- Monotonic non-overshooting subtree DER response repair: if `|D i - D' i| ≤ β i`, `D` and `D'`
agree outside `i`, and the aggregate active DER shift `ΔG` in `subtreeLines F.isTree ℓ` moves in
the same direction as `D i - D' i` by at most `|D i - D' i|`, then `|s.fP ℓ - s'.fP ℓ| ≤ β i`. -/
theorem abs_sub_fP_le_of_subtree_gen_response {n : ℕ} {F : DistributionFeeder n}
    {β D D' dQ dQ' : Fin n → ℝ} {s s' : OPFDispatch n} {i ℓ : Fin n}
    (hd : |D i - D' i| ≤ β i) (heq : ∀ j : Fin n, j ≠ i → D j = D' j)
    (hs : IsDOPFBalanced F D dQ s) (hs' : IsDOPFBalanced F D' dQ' s')
    (hsign : 0 ≤ (D i - D' i) * ∑ m ∈ subtreeLines F.isTree ℓ, (s.gP m.succ - s'.gP m.succ))
    (hmag : |∑ m ∈ subtreeLines F.isTree ℓ, (s.gP m.succ - s'.gP m.succ)| ≤ |D i - D' i|) :
    |s.fP ℓ - s'.fP ℓ| ≤ β i := by
  rw [sub_fP_eq_of_eq_off heq hs hs' ℓ]
  set δd := D i - D' i; set ΔG := ∑ m ∈ subtreeLines F.isTree ℓ, (s.gP m.succ - s'.gP m.succ)
  split_ifs with hi
  · rcases le_or_gt 0 δd with hδ | hδ
    · rw [abs_of_nonneg hδ] at hmag hd
      rcases le_or_gt 0 ΔG with hΔ | hΔ
      · rw [abs_of_nonneg hΔ] at hmag; exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans hd
      · rw [abs_of_neg hΔ] at hmag; nlinarith
    · rw [abs_of_neg hδ] at hmag hd; have hΔ : ΔG ≤ 0 := by nlinarith
      rw [abs_of_nonpos hΔ] at hmag; exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans hd
  · rw [zero_sub, abs_neg]; exact hmag.trans hd

/-- Fixed non-root DER sensitivity repair: when non-slack active DER outputs are unchanged, every
active branch flow changes by at most `β i`. -/
theorem abs_sub_fP_le_of_fixed_nonSlack_gen {n : ℕ} {F : DistributionFeeder n}
    {β D D' dQ dQ' : Fin n → ℝ} {s s' : OPFDispatch n} {i : Fin n}
    (hd : |D i - D' i| ≤ β i) (heq : ∀ j : Fin n, j ≠ i → D j = D' j)
    (hs : IsDOPFBalanced F D dQ s) (hs' : IsDOPFBalanced F D' dQ' s')
    (hgen : ∀ m : Fin n, s.gP m.succ = s'.gP m.succ) (ℓ : Fin n) :
    |s.fP ℓ - s'.fP ℓ| ≤ β i :=
  abs_sub_fP_le_of_subtree_gen_response hd heq hs hs' (by simp [hgen]) (by simp [hgen])

/-- Feasibility of active generation `gP` for the economic dispatch relaxation. -/
def IsEconDispatchFeasible {n : ℕ} (F : DistributionFeeder n) (dP : Fin n → ℝ)
    (gP : Fin (n + 1) → ℝ) : Prop :=
  gP 0 = (∑ m : Fin n, (dP m - gP m.succ)) ∧ ∀ j : Fin (n + 1), F.gMinP j ≤ gP j ∧ gP j ≤ F.gMaxP j

theorem isEconDispatchFeasible_def {n : ℕ} (F : DistributionFeeder n) (dP : Fin n → ℝ)
    (gP : Fin (n + 1) → ℝ) : IsEconDispatchFeasible F dP gP ↔
      gP 0 = (∑ m : Fin n, (dP m - gP m.succ)) ∧
        ∀ j : Fin (n + 1), F.gMinP j ≤ gP j ∧ gP j ≤ F.gMaxP j := by rfl

@[simp] theorem isEconDispatchFeasible_iff {n : ℕ} (F : DistributionFeeder n) (dP : Fin n → ℝ)
    (gP : Fin (n + 1) → ℝ) : IsEconDispatchFeasible F dP gP ↔
      gP 0 = (∑ m : Fin n, (dP m - gP m.succ)) ∧
        ∀ j : Fin (n + 1), F.gMinP j ≤ gP j ∧ gP j ≤ F.gMaxP j := by rfl

/-- Optimality of active generation `gP` for the active economic dispatch relaxation. -/
def IsEconDispatchOptimal {n : ℕ} (F : DistributionFeeder n) (dP : Fin n → ℝ)
    (gP : Fin (n + 1) → ℝ) : Prop :=
  IsEconDispatchFeasible F dP gP ∧
    ∀ gP' : Fin (n + 1) → ℝ, IsEconDispatchFeasible F dP gP' → dopfCost F gP ≤ dopfCost F gP'

theorem isEconDispatchOptimal_def {n : ℕ} (F : DistributionFeeder n) (dP : Fin n → ℝ)
    (gP : Fin (n + 1) → ℝ) : IsEconDispatchOptimal F dP gP ↔ IsEconDispatchFeasible F dP gP ∧
      ∀ gP' : Fin (n + 1) → ℝ, IsEconDispatchFeasible F dP gP' → dopfCost F gP ≤ dopfCost F gP' :=
  by rfl

@[simp] theorem isEconDispatchOptimal_iff {n : ℕ} (F : DistributionFeeder n) (dP : Fin n → ℝ)
    (gP : Fin (n + 1) → ℝ) : IsEconDispatchOptimal F dP gP ↔ IsEconDispatchFeasible F dP gP ∧
      ∀ gP' : Fin (n + 1) → ℝ, IsEconDispatchFeasible F dP gP' → dopfCost F gP ≤ dopfCost F gP' :=
  by rfl

/-- When slack voltage and thermal limits allow every economic-dispatch-feasible active profile to
extend to an `IsDOPFFeasible` state, any `IsDOPFOptimal` solution is `IsEconDispatchOptimal`. -/
theorem isEconDispatchOptimal_of_isDOPFOptimal {n : ℕ} {F : DistributionFeeder n}
    {dP dQ : Fin n → ℝ} {s : OPFDispatch n} (hopt : IsDOPFOptimal F dP dQ s)
    (hslack : ∀ gP : Fin (n + 1) → ℝ, IsEconDispatchFeasible F dP gP →
      ∃ s' : OPFDispatch n, s'.gP = gP ∧ IsDOPFFeasible F dP dQ s') :
    IsEconDispatchOptimal F dP s.gP := by
  obtain ⟨hfeas, hmin⟩ := (isDOPFOptimal_iff F dP dQ s).mp hopt
  rw [isDOPFFeasible_iff, isDOPFBalanced_iff, isGenBounded_iff] at hfeas
  rw [isEconDispatchOptimal_iff, isEconDispatchFeasible_iff]
  refine ⟨⟨hfeas.1.1, fun j ↦ ⟨(hfeas.2.2.1 j).1, (hfeas.2.2.1 j).2.1⟩⟩, fun gP' hgP' ↦ ?_⟩
  obtain ⟨s', rfl, hs'⟩ := hslack gP' ((isEconDispatchFeasible_iff F dP gP').mpr hgP')
  exact hmin s' hs'

private lemma sum_univ_eq_of_isEconDispatchFeasible {n : ℕ} {F : DistributionFeeder n}
    {dP : Fin n → ℝ} {gP : Fin (n + 1) → ℝ} (h : IsEconDispatchFeasible F dP gP) :
    (∑ j : Fin (n + 1), gP j) = ∑ m : Fin n, dP m := by
  rw [Fin.sum_univ_succ, ((isEconDispatchFeasible_iff F dP gP).mp h).1, Finset.sum_sub_distrib]
  ring

private lemma sum_two_point_pert {m : ℕ} {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂) (w : Fin m → ℝ)
    (δ : ℝ) : (∑ j : Fin m, w j * (if j = j₁ then δ else if j = j₂ then -δ else 0)) =
      δ * (w j₁ - w j₂) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩)]
  have h0 : ∑ x ∈ (Finset.univ.erase j₁).erase j₂,
      w x * (if x = j₁ then δ else if x = j₂ then -δ else 0) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      simp [(Finset.mem_erase.mp hx).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1]
  simp only [↓reduceIte, hne.symm, h0, add_zero]; ring

/-- Under injective nodal generation costs `Function.Injective F.cost`, increasing aggregate active
demand monotonically increases every bus's optimal active economic dispatch (`g' j ≤ g j`). -/
theorem monotone_gen_of_isEconDispatchOptimal {n : ℕ} {F : DistributionFeeder n}
    (hcost : Function.Injective F.cost) {D D' : Fin n → ℝ} {g g' : Fin (n + 1) → ℝ}
    (hg : IsEconDispatchOptimal F D g) (hg' : IsEconDispatchOptimal F D' g')
    (hsum : (∑ m : Fin n, D' m) ≤ ∑ m : Fin n, D m) (j₁ : Fin (n + 1)) : g' j₁ ≤ g j₁ := by
  obtain ⟨hgf, hgmin⟩ := (isEconDispatchOptimal_iff F D g).mp hg
  obtain ⟨hgf', hgmin'⟩ := (isEconDispatchOptimal_iff F D' g').mp hg'
  have hbox := ((isEconDispatchFeasible_iff F D g).mp hgf).2
  have hbox' := ((isEconDispatchFeasible_iff F D' g').mp hgf').2
  by_contra hlt; push Not at hlt
  have hdiff_sum : 0 ≤ ∑ j : Fin (n + 1), (g j - g' j) := by
    rw [Finset.sum_sub_distrib, sum_univ_eq_of_isEconDispatchFeasible hgf,
      sum_univ_eq_of_isEconDispatchFeasible hgf']; linarith
  have hex : ∃ j₂ : Fin (n + 1), g' j₂ < g j₂ := by
    by_contra hall; push Not at hall
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₁)] at hdiff_sum
    linarith [Finset.sum_nonpos (s := Finset.univ.erase j₁) fun j _ ↦ sub_nonpos.mpr (hall j)]
  obtain ⟨j₂, hj₂⟩ := hex
  have hne : j₁ ≠ j₂ := fun h ↦ by subst h; linarith
  let δ := min (g' j₁ - g j₁) (g j₂ - g' j₂)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hlt) (sub_pos.mpr hj₂)
  have hpert {Da : Fin n → ℝ} {ga gb : Fin (n + 1) → ℝ} (hgfa : IsEconDispatchFeasible F Da ga)
      (hba : ∀ j, F.gMinP j ≤ ga j ∧ ga j ≤ F.gMaxP j)
      (hbb : ∀ j, F.gMinP j ≤ gb j ∧ gb j ≤ F.gMaxP j)
      (hmina : ∀ gP', IsEconDispatchFeasible F Da gP' → dopfCost F ga ≤ dopfCost F gP')
      {k₁ k₂ : Fin (n + 1)} (hk : k₁ ≠ k₂) (hk1 : δ ≤ gb k₁ - ga k₁) (hk2 : δ ≤ ga k₂ - gb k₂) :
      0 ≤ δ * (F.cost k₁ - F.cost k₂) := by
    let st (j : Fin (n + 1)) : ℝ := if j = k₁ then δ else if j = k₂ then -δ else 0
    let gp (j : Fin (n + 1)) := ga j + st j
    have hst0 : (∑ j : Fin (n + 1), st j) = 0 := by simpa using sum_two_point_pert hk (fun _ ↦ 1) δ
    have hfp : IsEconDispatchFeasible F Da gp := by
      rw [isEconDispatchFeasible_iff]; refine ⟨?_, fun j ↦ ?_⟩
      · have hs : (∑ j, gp j) = ∑ m, Da m := by
          simp only [gp, Finset.sum_add_distrib, hst0, add_zero,
            sum_univ_eq_of_isEconDispatchFeasible hgfa]
        rw [Fin.sum_univ_succ] at hs; rw [Finset.sum_sub_distrib]; linarith
      · dsimp only [gp, st]; split_ifs with h1 h2
        · subst h1; exact ⟨by linarith [(hba j).1], by linarith [(hbb j).2]⟩
        · subst h2; exact ⟨by linarith [(hbb j).1], by linarith [(hba j).2]⟩
        · rw [add_zero]; exact hba j
    have h := sub_nonneg.mpr (hmina gp hfp)
    rwa [dopfCost_apply, dopfCost_apply, ← Finset.sum_sub_distrib,
      show (∑ j, (F.cost j * gp j - F.cost j * ga j)) = ∑ j, F.cost j * st j from
        Finset.sum_congr rfl fun j _ ↦ by dsimp only [gp]; ring,
      sum_two_point_pert hk F.cost δ] at h
  have hc1 := hpert hgf hbox hbox' hgmin hne (min_le_left _ _) (min_le_right _ _)
  have hc2 := hpert hgf' hbox' hbox hgmin' hne.symm (min_le_right _ _) (min_le_left _ _)
  exact hne (hcost (by nlinarith))

private lemma meritOrder_nonneg {n : ℕ} {F : DistributionFeeder n}
    (hcost : Function.Injective F.cost) {β D D' dQ dQ' : Fin n → ℝ} {s s' : OPFDispatch n}
    {i : Fin n} (hpos : 0 ≤ D i - D' i) (hd : |D i - D' i| ≤ β i)
    (heq : ∀ j : Fin n, j ≠ i → D j = D' j)
    (hs : IsDOPFBalanced F D dQ s) (hs' : IsDOPFBalanced F D' dQ' s')
    (hopt : IsEconDispatchOptimal F D s.gP) (hopt' : IsEconDispatchOptimal F D' s'.gP) :
    (∀ m : Fin n, 0 ≤ (D i - D' i) * (s.gP m.succ - s'.gP m.succ)) ∧
      |∑ m : Fin n, (s.gP m.succ - s'.gP m.succ)| ≤ |D i - D' i| ∧
      ∀ ℓ : Fin n, |s.fP ℓ - s'.fP ℓ| ≤ β i := by
  have hD_sum : (∑ m : Fin n, D m) - ∑ m : Fin n, D' m = D i - D' i := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i
      (fun j _ hji ↦ by rw [heq j hji, sub_self]) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  have h1 := sum_univ_eq_of_isEconDispatchFeasible ((isEconDispatchOptimal_iff ..).mp hopt).1
  have h2 := sum_univ_eq_of_isEconDispatchFeasible ((isEconDispatchOptimal_iff ..).mp hopt').1
  rw [Fin.sum_univ_succ] at h1 h2
  have hmono (j : Fin (n + 1)) : 0 ≤ s.gP j - s'.gP j :=
    sub_nonneg.mpr (monotone_gen_of_isEconDispatchOptimal hcost hopt hopt' (by linarith) j)
  have hsum_le : (∑ m : Fin n, (s.gP m.succ - s'.gP m.succ)) ≤ D i - D' i := by
    linarith [hmono 0, Finset.sum_sub_distrib (s := Finset.univ)
      (fun m : Fin n ↦ s.gP m.succ) (fun m ↦ s'.gP m.succ)]
  refine ⟨fun m ↦ mul_nonneg hpos (hmono m.succ), ?_, fun ℓ ↦ ?_⟩
  · rw [abs_of_nonneg (Finset.sum_nonneg fun m _ ↦ hmono m.succ), abs_of_nonneg hpos]
    exact hsum_le
  · have hsub0 : 0 ≤ ∑ m ∈ subtreeLines F.isTree ℓ, (s.gP m.succ - s'.gP m.succ) :=
      Finset.sum_nonneg fun m _ ↦ hmono m.succ
    refine abs_sub_fP_le_of_subtree_gen_response hd heq hs hs' (mul_nonneg hpos hsub0) ?_
    rw [abs_of_nonneg hsub0, abs_of_nonneg hpos]
    exact (Finset.sum_le_univ_sum_of_nonneg fun m : Fin n ↦ hmono m.succ).trans hsum_le

/-- Sharp merit-order sensitivity repair: when `s` and `s'` optimize the active economic dispatch
with injective nodal costs `Function.Injective F.cost` and `D, D'` differ at customer `i` by at
most `β i`, every non-root generator shifts in the same sign as `D i - D' i`, the aggregate
non-root generation shift is bounded by `|D i - D' i|`, and `|s.fP ℓ - s'.fP ℓ| ≤ β i` holds
unconditionally on every line `ℓ`. -/
theorem abs_sub_fP_le_of_meritOrder_dopfOptimal {n : ℕ} {F : DistributionFeeder n}
    (hcost : Function.Injective F.cost) {β D D' dQ dQ' : Fin n → ℝ} {s s' : OPFDispatch n}
    {i : Fin n} (hd : |D i - D' i| ≤ β i) (heq : ∀ j : Fin n, j ≠ i → D j = D' j)
    (hs : IsDOPFBalanced F D dQ s) (hs' : IsDOPFBalanced F D' dQ' s')
    (hopt : IsEconDispatchOptimal F D s.gP) (hopt' : IsEconDispatchOptimal F D' s'.gP) :
    (∀ m : Fin n, 0 ≤ (D i - D' i) * (s.gP m.succ - s'.gP m.succ)) ∧
      |∑ m : Fin n, (s.gP m.succ - s'.gP m.succ)| ≤ |D i - D' i| ∧
      ∀ ℓ : Fin n, |s.fP ℓ - s'.fP ℓ| ≤ β i := by
  rcases le_total 0 (D i - D' i) with hpos | hneg
  · exact meritOrder_nonneg hcost hpos hd heq hs hs' hopt hopt'
  · obtain ⟨h1, h2, h3⟩ := meritOrder_nonneg hcost (by linarith : 0 ≤ D' i - D i)
      (abs_sub_comm (D' i) (D i) ▸ hd) (fun j hj ↦ (heq j hj).symm) hs' hs hopt' hopt
    refine ⟨fun m ↦ by convert h1 m using 1; ring, ?_,
      fun ℓ ↦ abs_sub_comm (s.fP ℓ) (s'.fP ℓ) ▸ h3 ℓ⟩
    have hsum_neg : (∑ m : Fin n, (s.gP m.succ - s'.gP m.succ)) =
        -∑ m : Fin n, (s'.gP m.succ - s.gP m.succ) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hsum_neg, abs_neg, abs_sub_comm]; exact h2

end FlowLoadSensitivity

/-! ### 3. Substation Reactive Balance under Heterogeneous Power Factors -/
section ReactiveSubstationBalance

/-- Given nominal `IsDOPFBalanced` and `IsBalancedPolicy`, the perturbed dispatch `randDispatch`
satisfies `IsDOPFBalanced` across all noise realizations `ξ` iff every column of `rhoQ` sums to
zero (`∀ k, ∑ i, rhoQ F α i k = 0`). -/
theorem isDOPFBalanced_randDispatch_iff_sum_rhoQ_eq_zero {n : ℕ} {F : DistributionFeeder n}
    {dP dQ : Fin n → ℝ} {s : OPFDispatch n} {α : Fin (n + 1) → Fin n → ℝ}
    (hs : IsDOPFBalanced F dP dQ s) (hbal : IsBalancedPolicy F.isTree α) :
    (∀ ξ : Fin n → ℝ, IsDOPFBalanced F dP dQ (randDispatch F s α ξ)) ↔
      ∀ k : Fin n, (∑ i : Fin (n + 1), rhoQ F α i k) = 0 := by
  obtain ⟨hgP0, hgQ0, hu0, hfP, hfQ, hu⟩ := (isDOPFBalanced_iff F dP dQ s).mp hs
  refine ⟨fun hall k ↦ ?_, fun hcol ξ ↦ ?_⟩
  · let e : Fin n → ℝ := Pi.single k 1
    have hξ := ((isDOPFBalanced_iff F dP dQ (randDispatch F s α e)).mp (hall e)).2.1
    simp only [randDispatch_gQ, randGenQ_apply] at hξ
    have hsum : (∑ i : Fin (n + 1), rhoQ F α i k) =
        (∑ l : Fin n, rhoQ F α 0 l * e l) + ∑ m : Fin n, ∑ l : Fin n, rhoQ F α m.succ l * e l := by
      rw [Fin.sum_univ_succ]
      congr 1
      · rw [Fintype.sum_eq_single k fun l hl ↦ by simp [e, Pi.single_eq_of_ne hl]]; simp [e]
      · refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Fintype.sum_eq_single k fun l hl ↦ by simp [e, Pi.single_eq_of_ne hl]]; simp [e]
    have hbal_m : (∑ m : Fin n, (dQ m - (s.gQ m.succ + ∑ l, rhoQ F α m.succ l * e l))) =
        (∑ m : Fin n, (dQ m - s.gQ m.succ)) -
          ∑ m : Fin n, ∑ l : Fin n, rhoQ F α m.succ l * e l := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  · rw [isDOPFBalanced_iff]
    simp only [randDispatch_gP, randDispatch_gQ, randDispatch_u, randDispatch_fP, randDispatch_fQ]
    refine ⟨randGenP_zero_eq_balance hgP0 hbal ξ, ?_, randVoltSq_zero F s α ξ ▸ hu0,
      randFlowP_eq_balance hfP α ξ, randFlowQ_eq_balance hfQ α ξ, randVoltSq_eq_drop hu α ξ⟩
    simp only [randGenQ_apply]
    have htot : (∑ l : Fin n, (∑ i : Fin (n + 1), rhoQ F α i l) * ξ l) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by rw [hcol l, zero_mul]
    have hsplit : (∑ l : Fin n, (∑ i : Fin (n + 1), rhoQ F α i l) * ξ l) =
        (∑ l : Fin n, rhoQ F α 0 l * ξ l) +
          ∑ m : Fin n, ∑ l : Fin n, rhoQ F α m.succ l * ξ l := by
      simp_rw [Fin.sum_univ_succ, add_mul, Finset.sum_mul, Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := Finset.univ)]
    have hbal_m : (∑ m : Fin n, (dQ m - (s.gQ m.succ + ∑ l, rhoQ F α m.succ l * ξ l))) =
        (∑ m : Fin n, (dQ m - s.gQ m.succ)) -
          ∑ m : Fin n, ∑ l : Fin n, rhoQ F α m.succ l * ξ l := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith

/-- Explicit 2-bus radial feeder with heterogeneous constant power factors (`tanPhi = ![0, 1 / 2]`)
where nominal `D-OPF` feasibility and `IsBalancedPolicy` hold, yet nonzero perturbation `ξ = ![1]`
violates substation reactive balance in `IsDOPFBalanced`. -/
theorem nonuniform_tanPhi_reactive_root_counterexample :
    ∃ (F : DistributionFeeder 1) (dP dQ : Fin 1 → ℝ) (s : OPFDispatch 1)
      (α : Fin 2 → Fin 1 → ℝ) (ξ : Fin 1 → ℝ),
      (∀ ℓ, 0 < F.r ℓ ∧ 0 < F.x ℓ ∧ 0 < F.fMax ℓ) ∧
      (∀ i, F.gMinP i < F.gMaxP i ∧ F.gMinQ i < F.gMaxQ i ∧
        0 < F.vMin i ∧ F.vMin i < 1 ∧ 1 < F.vMax i ∧ 0 < F.cost i) ∧
      (∀ ℓ, 0 ≤ dP ℓ) ∧
      IsDOPFFeasible F dP dQ s ∧ IsBalancedPolicy F.isTree α ∧
      ¬ IsDOPFBalanced F dP dQ (randDispatch F s α ξ) := by
  let F : DistributionFeeder 1 := pathFeeder ![1 / 20] ![1 / 20] ![10] ![-10, 0] ![10, 10]
    ![-10, -10] ![10, 10] ![9 / 10, 9 / 10] ![11 / 10, 11 / 10] ![1, 2] ![0, 1 / 2]
  let dP : Fin 1 → ℝ := ![1]; let dQ : Fin 1 → ℝ := ![0]
  let s : OPFDispatch 1 := ⟨![1, 0], ![0, 0], ![1, 9 / 10], ![1], ![0]⟩
  let α : Fin 2 → Fin 1 → ℝ := localPolicy F.isTree
  have hrp : rootPathLines F.isTree 1 = {0} := by ext ℓ; fin_cases ℓ; simp
  have hdl : downstreamLines F.isTree 0 = ∅ := by ext ℓ; fin_cases ℓ; simp
  have hbal : IsDOPFBalanced F dP dQ s := by
    rw [isDOPFBalanced_iff]; refine ⟨by norm_num [Fin.sum_univ_one, s, dP],
      by norm_num [Fin.sum_univ_one, s, dQ], rfl, fun ℓ ↦ by fin_cases ℓ; simp [hdl, s, dP],
      fun ℓ ↦ by fin_cases ℓ; simp [hdl, s, dQ], fun i ↦ ?_⟩
    fin_cases i; change (9 / 10 : ℝ) = 1 - 2 * ∑ ℓ ∈ rootPathLines F.isTree 1, _
    rw [hrp, Finset.sum_singleton]; dsimp only [F, s]; rw [pathFeeder_def]; norm_num
  have hfeas : IsDOPFFeasible F dP dQ s := by
    rw [isDOPFFeasible_iff, isGenBounded_iff]
    refine ⟨hbal, fun ℓ ↦ by fin_cases ℓ; dsimp only [F, s]; rw [pathFeeder_def]; norm_num,
      fun i ↦ by fin_cases i <;> dsimp only [F, s] <;> rw [pathFeeder_def] <;> norm_num,
      fun i ↦ by fin_cases i; dsimp only [F, s]; rw [pathFeeder_def]; norm_num⟩
  refine ⟨F, dP, dQ, s, α, ![1],
    fun ℓ ↦ by fin_cases ℓ; dsimp only [F]; rw [pathFeeder_def]; norm_num,
    fun i ↦ by fin_cases i <;> dsimp only [F] <;> rw [pathFeeder_def] <;> norm_num,
    fun ℓ ↦ by fin_cases ℓ; norm_num [dP],
    hfeas, isBalancedPolicy_localPolicy F.isTree, fun hbad ↦ ?_⟩
  have hq0 := ((isDOPFBalanced_iff F dP dQ (randDispatch F s α ![1])).mp hbad).2.1
  have hl0 : lineParent F.isTree 0 = 0 := lineParent_pathFeeder _ _ _ _ _ _ _ _ _ _ _ 0
  have hu0 : (0 : Fin 2) ∈ lineUpstreamNodes F.isTree 0 := zero_mem_lineUpstreamNodes F.isTree 0
  have hd1 : (1 : Fin 2) ∈ lineDownstreamNodes F.isTree 0 := succ_mem_lineDownstreamNodes F.isTree 0
  have hnu1 : (1 : Fin 2) ∉ lineUpstreamNodes F.isTree 0 :=
    Finset.disjoint_right.mp (disjoint_lineUpstreamNodes_lineDownstreamNodes F.isTree 0) hd1
  simp only [randDispatch_gQ, randGenQ_apply, Fin.sum_univ_one, Fin.succ_zero_eq_one, rhoQ_apply,
    rhoP_apply, topologyMatrix_apply, α, localPolicy_apply, hl0, hu0, hnu1, hd1, ↓reduceIte,
    or_true, true_or] at hq0
  dsimp only [F, s, dQ] at hq0; rw [pathFeeder_def] at hq0; norm_num at hq0

end ReactiveSubstationBalance
end Papers.arxiv_2004_03921
end

