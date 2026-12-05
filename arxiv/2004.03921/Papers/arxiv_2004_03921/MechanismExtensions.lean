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

public import Papers.arxiv_2004_03921.ChanceConstrainedOPF

/-!
# Mechanism Extensions: Variance Control and Optimality Loss Control

Second-order cone variance-control (`ToV-CC-OPF`, `TaV-CC-OPF`) and optimality-loss-control
(`CVaR-CC-OPF`) extensions of the differentially private OPF mechanism from `arXiv:2004.03921v2`,
together with a 4-bus Y-branching joint non-vacuity theorem, formalized under standard Lean axioms.

## Main declarations
- **`ToV-CC-OPF`**: `tovObjective`, `IsToVCCOPFFeasible`, `IsToVCCOPFOptimal`,
  `convex_isToVCCOPFFeasible`, `t_eq_std_of_isToVCCOPFOptimal`, `isToVCCOPFOptimal_iff_min_std`,
  `sigma_le_std_and_t_of_isToVCCOPFFeasible`.
- **`TaV-CC-OPF`**: `tavObjective`, `IsTaVCCOPFFeasible`, `IsTaVCCOPFOptimal`,
  `convex_isTaVCCOPFFeasible`, `tav_epigraph_slack_counterexample`,
  `t_and_tau_eq_of_isTaVCCOPFOptimal_of_actual_std_ge`, `leafPerturbation_variance_reduction`.
- **`CVaR-CC-OPF` & non-vacuity**: `expectedOptimalityLoss`, `costResponseVec`,
  `rvExpectedShortfall_dopfCost_randGenP`, `cvarFactor`, `cvarObjective`, `IsCVaRCCOPFFeasible`,
  `IsCVaRCCOPFOptimal`, `isCVaRCCOPFOptimal_iff_min_mean_cvar`,
  `branchingFourBus_all_models_nonvacuous`.

## Source correspondence (`root.tex`, `arXiv:2004.03921v2`)
- : `IsToVCCOPFFeasible`, `isToVCCOPFOptimal_iff_min_std`.
- , : `IsTaVCCOPFFeasible`,
  `tav_epigraph_slack_counterexample`, `t_and_tau_eq_of_isTaVCCOPFOptimal_of_actual_std_ge`,
  `leafPerturbation_variance_reduction`.
- , : `expectedOptimalityLoss`,
  `rvExpectedShortfall_dopfCost_randGenP`, `IsCVaRCCOPFFeasible`,
  `isCVaRCCOPFOptimal_iff_min_mean_cvar`.

## Formalization Notes
In , `t_ℓ` enters only as an upper bound on flow std while
`|t_ℓ - σ_ℓ| ≤ τ_ℓ` penalizes distance to `σ_ℓ`; even under strictly positive perturbation noise
`σHat`, when actual std is below `σ_ℓ`, an optimum sets `t_ℓ = σ_ℓ` (`τ_ℓ = 0`), satisfying
`t_ℓ ≥ σ_ℓ` despite insufficient variance (`tav_epigraph_slack_counterexample`). Checking actual
std restores exactness (`t_and_tau_eq_of_isTaVCCOPFOptimal_of_actual_std_ge`).
-/

public section
open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal RealInnerProductSpace
namespace Papers.arxiv_2004_03921

/-! ### 1. Total Variance Minimization (`ToV-CC-OPF`) -/
section TotalVarianceControl
variable {n m : ℕ}
private lemma flowResponse_rhoP_add {G : SimpleGraph (Fin (n + 1))} (hG : G.IsTree)
    (α₁ α₂ : Fin (n + 1) → Fin n → ℝ) (ℓ k : Fin n) : flowResponseVec hG (rhoP hG (α₁ + α₂)) ℓ k =
      flowResponseVec hG (rhoP hG α₁) ℓ k + flowResponseVec hG (rhoP hG α₂) ℓ k := by
  rw [show rhoP hG (α₁ + α₂) = rhoP hG α₁ + rhoP hG α₂ by ext i j; simp [mul_add],
    flowResponseVec_add]
private lemma flowResponse_rhoP_smul {G : SimpleGraph (Fin (n + 1))} (hG : G.IsTree) (r : ℝ)
    (α : Fin (n + 1) → Fin n → ℝ) (ℓ k : Fin n) :
    flowResponseVec hG (rhoP hG (r • α)) ℓ k = r * flowResponseVec hG (rhoP hG α) ℓ k := by
  rw [show rhoP hG (r • α) = r • rhoP hG α by ext i j; simp [mul_left_comm], flowResponseVec_smul]
private lemma sum_mul_update (ψ x : Fin n → ℝ) (ℓ : Fin n) (v : ℝ) :
    (∑ k : Fin n, ψ k * Function.update x ℓ v k) - (∑ k : Fin n, ψ k * x k) = ψ ℓ * (v - x ℓ) := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ℓ]; · simp [mul_sub]
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ ℓ) h
section ToVDefs
variable (F : DistributionFeeder n) (P : FlowPolygon m) (ψ dP dQ σ : Fin n → ℝ) (ηG ηU ηF : ℝ)
  (s : OPFDispatch n) (α : Fin (n + 1) → Fin n → ℝ) (t : Fin n → ℝ)
/-- Objective of `ToV-CC-OPF`: generation cost plus `ψ`-weighted flow standard-deviation bounds. -/
def tovObjective (gP : Fin (n + 1) → ℝ) (t : Fin n → ℝ) : ℝ := dopfCost F gP + ∑ ℓ, ψ ℓ * t ℓ
theorem tovObjective_def : tovObjective F ψ = fun gP t ↦ dopfCost F gP + ∑ ℓ, ψ ℓ * t ℓ := by rfl
@[simp] theorem tovObjective_apply (gP : Fin (n + 1) → ℝ) (t : Fin n → ℝ) :
    tovObjective F ψ gP t = dopfCost F gP + ∑ ℓ, ψ ℓ * t ℓ := by rfl
/-- Feasibility of `(s, α, t)` for the `ToV-CC-OPF` second-order cone problem. -/
def IsToVCCOPFFeasible : Prop := IsCCOPFFeasible F P dP dQ σ ηG ηU ηF s α ∧
  ∀ ℓ : Fin n, ‖WithLp.toLp 2 (fun k ↦ flowResponseVec F.isTree (rhoP F.isTree α) ℓ k * σ k)‖ ≤ t ℓ
theorem isToVCCOPFFeasible_def : IsToVCCOPFFeasible F P dP dQ σ ηG ηU ηF s α t ↔
    IsCCOPFFeasible F P dP dQ σ ηG ηU ηF s α ∧ ∀ ℓ : Fin n,
      ‖WithLp.toLp 2 (fun k ↦ flowResponseVec F.isTree (rhoP F.isTree α) ℓ k * σ k)‖ ≤ t ℓ := by rfl
@[simp] theorem isToVCCOPFFeasible_iff : IsToVCCOPFFeasible F P dP dQ σ ηG ηU ηF s α t ↔
    IsCCOPFFeasible F P dP dQ σ ηG ηU ηF s α ∧ ∀ ℓ : Fin n,
      ‖WithLp.toLp 2 (fun k ↦ flowResponseVec F.isTree (rhoP F.isTree α) ℓ k * σ k)‖ ≤ t ℓ := by rfl
/-- Global optimality of `(s, α, t)` for the `ToV-CC-OPF` problem. -/
def IsToVCCOPFOptimal : Prop := IsToVCCOPFFeasible F P dP dQ σ ηG ηU ηF s α t ∧
  ∀ s' α' t', IsToVCCOPFFeasible F P dP dQ σ ηG ηU ηF s' α' t' →
    tovObjective F ψ s.gP t ≤ tovObjective F ψ s'.gP t'
theorem isToVCCOPFOptimal_def : IsToVCCOPFOptimal F P ψ dP dQ σ ηG ηU ηF s α t ↔
    IsToVCCOPFFeasible F P dP dQ σ ηG ηU ηF s α t ∧ ∀ s' α' t',
      IsToVCCOPFFeasible F P dP dQ σ ηG ηU ηF s' α' t' →
        tovObjective F ψ s.gP t ≤ tovObjective F ψ s'.gP t' := by rfl
@[simp] theorem isToVCCOPFOptimal_iff : IsToVCCOPFOptimal F P ψ dP dQ σ ηG ηU ηF s α t ↔
    IsToVCCOPFFeasible F P dP dQ σ ηG ηU ηF s α t ∧ ∀ s' α' t',
      IsToVCCOPFFeasible F P dP dQ σ ηG ηU ηF s' α' t' →
        tovObjective F ψ s.gP t ≤ tovObjective F ψ s'.gP t' := by rfl
end ToVDefs
/-- Convexity of the `ToV-CC-OPF` conic feasible set for `ηG, ηU, ηF ∈ Set.Ioc (0 : ℝ) (1 / 2)`. -/
theorem convex_isToVCCOPFFeasible (F : DistributionFeeder n) (P : FlowPolygon m)
    (dP dQ σ : Fin n → ℝ) {ηG ηU ηF : ℝ} (hηG : ηG ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hηU : ηU ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hηF : ηF ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    Convex ℝ {v : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ×
        (Fin n → ℝ) × (Fin n → ℝ) × (Fin (n + 1) → Fin n → ℝ) × (Fin n → ℝ) |
      IsToVCCOPFFeasible F P dP dQ σ ηG ηU ηF
        ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1⟩ v.2.2.2.2.2.1 v.2.2.2.2.2.2} := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, isToVCCOPFFeasible_iff] at hv₁ hv₂ ⊢
  refine ⟨convex_isCCOPFFeasible F P dP dQ σ hηG hηU hηF
    (x := (v₁.1, v₁.2.1, v₁.2.2.1, v₁.2.2.2.1, v₁.2.2.2.2.1, v₁.2.2.2.2.2.1)) hv₁.1
    (y := (v₂.1, v₂.2.1, v₂.2.2.1, v₂.2.2.2.1, v₂.2.2.2.2.1, v₂.2.2.2.2.2.1)) hv₂.1 ha hb hab,
    fun ℓ ↦ (norm_weighted_combo_le σ (fun α ↦ flowResponseVec F.isTree (rhoP F.isTree α) ℓ)
      (fun x y k ↦ flowResponse_rhoP_add F.isTree x y ℓ k)
      (fun r x k ↦ flowResponse_rhoP_smul F.isTree r x ℓ k) v₁.2.2.2.2.2.1 v₂.2.2.2.2.2.1
      ha hb).trans (add_le_add (mul_le_mul_of_nonneg_left (hv₁.2 ℓ) ha)
        (mul_le_mul_of_nonneg_left (hv₂.2 ℓ) hb))⟩
/-- At any `IsToVCCOPFOptimal` solution with `0 < ψ ℓ`, `t ℓ` equals the exact flow std on `ℓ`. -/
theorem t_eq_std_of_isToVCCOPFOptimal {F : DistributionFeeder n} {P : FlowPolygon m}
    {ψ dP dQ σ : Fin n → ℝ} {ηG ηU ηF : ℝ} {s : OPFDispatch n} {α : Fin (n + 1) → Fin n → ℝ}
    {t : Fin n → ℝ} (hOpt : IsToVCCOPFOptimal F P ψ dP dQ σ ηG ηU ηF s α t) {ℓ : Fin n}
    (hψ : 0 < ψ ℓ) : t ℓ = √(Var[fun ξ ↦ randFlowP F.isTree s α ξ.ofLp ℓ;
      ChanceConstrained.diagonalGaussianMeasure σ]) := by
  rw [sqrt_variance_randFlowP_diagonalGaussianMeasure]
  obtain ⟨⟨hcc, ht⟩, hmin⟩ := (isToVCCOPFOptimal_iff ..).mp hOpt
  set v := ‖WithLp.toLp 2 (fun k ↦ flowResponseVec F.isTree (rhoP F.isTree α) ℓ k * σ k)‖
  have hfeas' : IsToVCCOPFFeasible F P dP dQ σ ηG ηU ηF s α (Function.update t ℓ v) := by
    rw [isToVCCOPFFeasible_iff]; refine ⟨hcc, fun k ↦ ?_⟩
    by_cases hk : k = ℓ; · subst hk; simp [v]
    · simpa [hk] using ht k
  have hle := hmin s α (Function.update t ℓ v) hfeas'; simp only [tovObjective_apply] at hle
  have hdiff := sum_mul_update ψ t ℓ v; exact le_antisymm (by nlinarith) (ht ℓ)
/-- For `∀ ℓ, 0 ≤ ψ ℓ`, `(s, α)` extends to a `ToV-CC-OPF` optimum iff `(s, α)` minimizes nominal
generation cost plus `ψ`-weighted active-flow standard deviations over `IsCCOPFFeasible`. -/
theorem isToVCCOPFOptimal_iff_min_std (F : DistributionFeeder n) (P : FlowPolygon m)
    {ψ : Fin n → ℝ} (hψ : ∀ ℓ, 0 ≤ ψ ℓ) (dP dQ σ : Fin n → ℝ) (ηG ηU ηF : ℝ)
    (s : OPFDispatch n) (α : Fin (n + 1) → Fin n → ℝ) :
    (∃ t, IsToVCCOPFOptimal F P ψ dP dQ σ ηG ηU ηF s α t) ↔
      IsCCOPFFeasible F P dP dQ σ ηG ηU ηF s α ∧
        ∀ s' α', IsCCOPFFeasible F P dP dQ σ ηG ηU ηF s' α' →
          dopfCost F s.gP + (∑ ℓ : Fin n, ψ ℓ * √(Var[fun ξ ↦ randFlowP F.isTree s α ξ.ofLp ℓ;
              ChanceConstrained.diagonalGaussianMeasure σ])) ≤
            dopfCost F s'.gP + ∑ ℓ : Fin n, ψ ℓ * √(Var[fun ξ ↦ randFlowP F.isTree s' α' ξ.ofLp ℓ;
              ChanceConstrained.diagonalGaussianMeasure σ]) := by
  simp_rw [sqrt_variance_randFlowP_diagonalGaussianMeasure]; refine ⟨?_, fun ⟨hcc, hmin⟩ ↦ ?_⟩
  · rintro ⟨t, hOpt⟩; obtain ⟨⟨hcc, ht⟩, hmin⟩ := (isToVCCOPFOptimal_iff ..).mp hOpt
    refine ⟨hcc, fun s' α' hcc' ↦ ?_⟩
    have h1 := Finset.sum_le_sum (s := Finset.univ) fun ℓ _ ↦ mul_le_mul_of_nonneg_left (ht ℓ)
      (hψ ℓ)
    have h2 := hmin s' α' _ ⟨hcc', fun _ ↦ le_rfl⟩; simp only [tovObjective_apply] at h2; linarith
  · refine ⟨_, (isToVCCOPFOptimal_iff ..).mpr ⟨⟨hcc, fun _ ↦ le_rfl⟩, fun s' α' t' hfeas' ↦ ?_⟩⟩
    obtain ⟨hcc', ht'⟩ := (isToVCCOPFFeasible_iff ..).mp hfeas'; have h1 := hmin s' α' hcc'
    have h2 := Finset.sum_le_sum (s := Finset.univ) fun ℓ _ ↦ mul_le_mul_of_nonneg_left (ht' ℓ)
      (hψ ℓ)
    simp only [tovObjective_apply]; linarith
/-- Every `IsToVCCOPFFeasible` solution preserves the privacy lower bound `σ ℓ ≤ std ≤ t ℓ`. -/
theorem sigma_le_std_and_t_of_isToVCCOPFFeasible {F : DistributionFeeder n} {P : FlowPolygon m}
    {dP dQ σ : Fin n → ℝ} {ηG ηU ηF : ℝ} {s : OPFDispatch n} {α : Fin (n + 1) → Fin n → ℝ}
    {t : Fin n → ℝ} (h : IsToVCCOPFFeasible F P dP dQ σ ηG ηU ηF s α t) {ℓ : Fin n}
    (hσ : 0 ≤ σ ℓ) : σ ℓ ≤ √(Var[fun ξ ↦ randFlowP F.isTree s α ξ.ofLp ℓ;
        ChanceConstrained.diagonalGaussianMeasure σ]) ∧
      √(Var[fun ξ ↦ randFlowP F.isTree s α ξ.ofLp ℓ;
        ChanceConstrained.diagonalGaussianMeasure σ]) ≤ t ℓ := by
  rw [sqrt_variance_randFlowP_diagonalGaussianMeasure]
  obtain ⟨hcc, ht⟩ := (isToVCCOPFFeasible_iff ..).mp h
  exact ⟨sigma_le_norm_flowResponseVec (((isCCOPFFeasible_iff ..).mp hcc).2.1) hσ, ht ℓ⟩
end TotalVarianceControl

/-! ### 2. Pursuing Target Variance (`TaV-CC-OPF`), Counterexample, Repair, and Leaf Perturbation -/
section TargetVarianceControl
variable {n m : ℕ}
section TaVDefs
variable (F : DistributionFeeder n) (P : FlowPolygon m) (ψ dP dQ σ σHat : Fin n → ℝ)
  (ηG ηU ηF : ℝ) (s : OPFDispatch n) (α : Fin (n + 1) → Fin n → ℝ) (t τ : Fin n → ℝ)
/-- Objective of `TaV-CC-OPF`: generation cost plus `ψ`-weighted target-distance bounds `τ`. -/
def tavObjective (gP : Fin (n + 1) → ℝ) (τ : Fin n → ℝ) : ℝ := dopfCost F gP + ∑ ℓ, ψ ℓ * τ ℓ
theorem tavObjective_def : tavObjective F ψ = fun gP τ ↦ dopfCost F gP + ∑ ℓ, ψ ℓ * τ ℓ := by rfl
@[simp] theorem tavObjective_apply (gP : Fin (n + 1) → ℝ) (τ : Fin n → ℝ) :
    tavObjective F ψ gP τ = dopfCost F gP + ∑ ℓ, ψ ℓ * τ ℓ := by rfl
/-- Feasibility of `(s, α, t, τ)` for `TaV-CC-OPF` under perturbation `σHat` and target `σ`. -/
def IsTaVCCOPFFeasible : Prop := (∑ ℓ : Fin n, (σHat ℓ) ^ 2 ≤ ∑ ℓ : Fin n, (σ ℓ) ^ 2) ∧
  IsCCOPFFeasible F P dP dQ σHat ηG ηU ηF s α ∧
  (∀ ℓ, ‖WithLp.toLp 2 (fun k ↦ flowResponseVec F.isTree (rhoP F.isTree α) ℓ k * σHat k)‖ ≤ t ℓ) ∧
  ∀ ℓ : Fin n, |t ℓ - σ ℓ| ≤ τ ℓ
theorem isTaVCCOPFFeasible_def : IsTaVCCOPFFeasible F P dP dQ σ σHat ηG ηU ηF s α t τ ↔
    (∑ ℓ : Fin n, (σHat ℓ) ^ 2 ≤ ∑ ℓ : Fin n, (σ ℓ) ^ 2) ∧
      IsCCOPFFeasible F P dP dQ σHat ηG ηU ηF s α ∧
      (∀ ℓ, ‖WithLp.toLp 2 (fun k ↦ flowResponseVec F.isTree (rhoP F.isTree α) ℓ k * σHat k)‖ ≤
        t ℓ) ∧ ∀ ℓ : Fin n, |t ℓ - σ ℓ| ≤ τ ℓ := by rfl
@[simp] theorem isTaVCCOPFFeasible_iff : IsTaVCCOPFFeasible F P dP dQ σ σHat ηG ηU ηF s α t τ ↔
    (∑ ℓ : Fin n, (σHat ℓ) ^ 2 ≤ ∑ ℓ : Fin n, (σ ℓ) ^ 2) ∧
      IsCCOPFFeasible F P dP dQ σHat ηG ηU ηF s α ∧
      (∀ ℓ, ‖WithLp.toLp 2 (fun k ↦ flowResponseVec F.isTree (rhoP F.isTree α) ℓ k * σHat k)‖ ≤
        t ℓ) ∧ ∀ ℓ : Fin n, |t ℓ - σ ℓ| ≤ τ ℓ := by rfl
/-- Global optimality of `(s, α, t, τ)` for the `TaV-CC-OPF` problem. -/
def IsTaVCCOPFOptimal : Prop := IsTaVCCOPFFeasible F P dP dQ σ σHat ηG ηU ηF s α t τ ∧
  ∀ s' α' t' τ', IsTaVCCOPFFeasible F P dP dQ σ σHat ηG ηU ηF s' α' t' τ' →
    tavObjective F ψ s.gP τ ≤ tavObjective F ψ s'.gP τ'
theorem isTaVCCOPFOptimal_def : IsTaVCCOPFOptimal F P ψ dP dQ σ σHat ηG ηU ηF s α t τ ↔
    IsTaVCCOPFFeasible F P dP dQ σ σHat ηG ηU ηF s α t τ ∧ ∀ s' α' t' τ',
      IsTaVCCOPFFeasible F P dP dQ σ σHat ηG ηU ηF s' α' t' τ' →
        tavObjective F ψ s.gP τ ≤ tavObjective F ψ s'.gP τ' := by rfl
@[simp] theorem isTaVCCOPFOptimal_iff : IsTaVCCOPFOptimal F P ψ dP dQ σ σHat ηG ηU ηF s α t τ ↔
    IsTaVCCOPFFeasible F P dP dQ σ σHat ηG ηU ηF s α t τ ∧ ∀ s' α' t' τ',
      IsTaVCCOPFFeasible F P dP dQ σ σHat ηG ηU ηF s' α' t' τ' →
        tavObjective F ψ s.gP τ ≤ tavObjective F ψ s'.gP τ' := by rfl
end TaVDefs
/-- Convexity of the `TaV-CC-OPF` feasible set for `ηG, ηU, ηF ∈ Set.Ioc (0 : ℝ) (1 / 2)`. -/
theorem convex_isTaVCCOPFFeasible (F : DistributionFeeder n) (P : FlowPolygon m)
    (dP dQ σ σHat : Fin n → ℝ) {ηG ηU ηF : ℝ} (hηG : ηG ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hηU : ηU ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hηF : ηF ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    Convex ℝ {v : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ×
        (Fin n → ℝ) × (Fin n → ℝ) × (Fin (n + 1) → Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) |
      IsTaVCCOPFFeasible F P dP dQ σ σHat ηG ηU ηF
        ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1⟩
        v.2.2.2.2.2.1 v.2.2.2.2.2.2.1 v.2.2.2.2.2.2.2} := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, isTaVCCOPFFeasible_iff] at hv₁ hv₂ ⊢
  refine ⟨hv₁.1, convex_isCCOPFFeasible F P dP dQ σHat hηG hηU hηF
    (x := (v₁.1, v₁.2.1, v₁.2.2.1, v₁.2.2.2.1, v₁.2.2.2.2.1, v₁.2.2.2.2.2.1)) hv₁.2.1
    (y := (v₂.1, v₂.2.1, v₂.2.2.1, v₂.2.2.2.1, v₂.2.2.2.2.1, v₂.2.2.2.2.2.1)) hv₂.2.1 ha hb hab,
    fun ℓ ↦ (norm_weighted_combo_le σHat (fun α ↦ flowResponseVec F.isTree (rhoP F.isTree α) ℓ)
      (fun x y k ↦ flowResponse_rhoP_add F.isTree x y ℓ k)
      (fun r x k ↦ flowResponse_rhoP_smul F.isTree r x ℓ k) v₁.2.2.2.2.2.1 v₂.2.2.2.2.2.1
      ha hb).trans (add_le_add (mul_le_mul_of_nonneg_left (hv₁.2.2.1 ℓ) ha)
        (mul_le_mul_of_nonneg_left (hv₂.2.2.1 ℓ) hb)), fun ℓ ↦ ?_⟩
  simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [show a * v₁.2.2.2.2.2.2.1 ℓ + b * v₂.2.2.2.2.2.2.1 ℓ - σ ℓ =
      a * (v₁.2.2.2.2.2.2.1 ℓ - σ ℓ) + b * (v₂.2.2.2.2.2.2.1 ℓ - σ ℓ) by
    linear_combination σ ℓ * hab]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact add_le_add (mul_le_mul_of_nonneg_left (hv₁.2.2.2 ℓ) ha)
    (mul_le_mul_of_nonneg_left (hv₂.2.2.2 ℓ) hb)
/-- Epigraph-slack counterexample for `TaV-CC-OPF` on a non-degenerate 2-bus radial feeder with
strictly positive perturbation noise: with `σ = ![1]`, `σHat = ![1 / 2]` (`0 < σHat 0`), and
`ψ = ![1]`, there exists an `IsTaVCCOPFOptimal` solution satisfying `∀ ℓ, σ ℓ ≤ t ℓ` (`t = σ`,
`τ = 0`) whose actual active-flow standard deviation is `1 / 2` (`0 < 1 / 2 < σ 0`). -/
theorem tav_epigraph_slack_counterexample :
    ∃ (F : DistributionFeeder 1) (dP dQ σ σHat : Fin 1 → ℝ) (s : OPFDispatch 1)
      (α : Fin 2 → Fin 1 → ℝ) (t τ : Fin 1 → ℝ),
      (∀ ℓ, 0 < F.r ℓ ∧ 0 < F.x ℓ ∧ 0 < F.fMax ℓ) ∧ (∀ i, F.gMinP i < F.gMaxP i ∧
        F.gMinQ i < F.gMaxQ i ∧ 0 < F.vMin i ∧ F.vMin i < 1 ∧ 1 < F.vMax i ∧ 0 < F.cost i) ∧
      (∀ ℓ, 0 < σ ℓ ∧ 0 < σHat ℓ) ∧ (∑ ℓ, (σHat ℓ) ^ 2 < ∑ ℓ, (σ ℓ) ^ 2) ∧
      IsTaVCCOPFOptimal F diamondFlowPolygon (fun _ ↦ 1) dP dQ σ σHat (1 / 20) (1 / 20) (1 / 10)
        s α t τ ∧ (∀ ℓ, σ ℓ ≤ t ℓ) ∧
      0 < √(Var[fun ξ ↦ randFlowP F.isTree s α ξ.ofLp 0;
        ChanceConstrained.diagonalGaussianMeasure σHat]) ∧
      √(Var[fun ξ ↦ randFlowP F.isTree s α ξ.ofLp 0;
        ChanceConstrained.diagonalGaussianMeasure σHat]) = 1 / 2 ∧
      √(Var[fun ξ ↦ randFlowP F.isTree s α ξ.ofLp 0;
        ChanceConstrained.diagonalGaussianMeasure σHat]) < σ 0 := by
  let F : DistributionFeeder 1 := pathFeeder ![1 / 200] ![1 / 200] ![10] ![-10, -10] ![10, 10]
    ![-10, -10] ![10, 10] ![9 / 10, 9 / 10] ![11 / 10, 11 / 10] ![1, 1] (fun _ ↦ 1 / 2)
  let dP : Fin 1 → ℝ := ![1]; let dQ : Fin 1 → ℝ := ![0]
  let σ : Fin 1 → ℝ := ![1]; let σHat : Fin 1 → ℝ := ![1 / 2]; let α := localPolicy F.isTree
  let s : OPFDispatch 1 := ⟨![1, 0], ![0, 0], ![1, 99 / 100], ![1], ![0]⟩
  have hrp : rootPathLines F.isTree 1 = {0} := by ext ℓ; fin_cases ℓ; simp
  have hdl : downstreamLines F.isTree 0 = ∅ := by ext ℓ; fin_cases ℓ; simp
  have hF_r : F.r = ![1 / 200] := by dsimp only [F]; rw [pathFeeder_def]
  have hF_x : F.x = ![1 / 200] := by dsimp only [F]; rw [pathFeeder_def]
  have hF_fMax : F.fMax = ![10] := by dsimp only [F]; rw [pathFeeder_def]
  have hF_gMinP : F.gMinP = ![-10, -10] := by dsimp only [F]; rw [pathFeeder_def]
  have hF_gMaxP : F.gMaxP = ![10, 10] := by dsimp only [F]; rw [pathFeeder_def]
  have hF_gMinQ : F.gMinQ = ![-10, -10] := by dsimp only [F]; rw [pathFeeder_def]
  have hF_gMaxQ : F.gMaxQ = ![10, 10] := by dsimp only [F]; rw [pathFeeder_def]
  have hF_vMin : F.vMin = ![9 / 10, 9 / 10] := by dsimp only [F]; rw [pathFeeder_def]
  have hF_vMax : F.vMax = ![11 / 10, 11 / 10] := by dsimp only [F]; rw [pathFeeder_def]
  have hF_cost : F.cost = ![1, 1] := by dsimp only [F]; rw [pathFeeder_def]
  have hF_tan (i : Fin 2) : F.tanPhi i = 1 / 2 := by dsimp only [F]; rw [pathFeeder_def]
  have hrhoP : ∀ i : Fin 2, ‖WithLp.toLp 2 (fun k ↦ rhoP F.isTree α i k * σHat k)‖ = 1 / 2 := by
    intro i; rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
    have hu0 : (0 : Fin 2) ∈ lineUpstreamNodes F.isTree 0 := zero_mem_lineUpstreamNodes F.isTree 0
    have hd1 : (1 : Fin 2) ∈ lineDownstreamNodes F.isTree 0 :=
      succ_mem_lineDownstreamNodes F.isTree 0
    have hnu1 : (1 : Fin 2) ∉ lineUpstreamNodes F.isTree 0 :=
      Finset.disjoint_right.mp (disjoint_lineUpstreamNodes_lineDownstreamNodes F.isTree 0) hd1
    fin_cases i
    · simp [rhoP_apply, topologyMatrix_apply, α, localPolicy_apply, hu0, σHat]
    · simp [rhoP_apply, topologyMatrix_apply, α, localPolicy_apply, hnu1, hd1, σHat]
  have hrhoQ : ∀ i : Fin 2, ‖WithLp.toLp 2 (fun k ↦ rhoQ F α i k * σHat k)‖ = 1 / 4 := by
    intro i
    have hvec : (WithLp.toLp 2 (fun k ↦ rhoQ F α i k * σHat k)) =
        (1 / 2 : ℝ) • WithLp.toLp 2 (fun k ↦ rhoP F.isTree α i k * σHat k) := by
      ext k; change rhoQ F α i k * σHat k = (1 / 2 : ℝ) * (rhoP F.isTree α i k * σHat k)
      rw [rhoQ_apply, hF_tan]; ring
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hrhoP i]; norm_num
  have hflowP : ‖WithLp.toLp 2 (fun k ↦ flowResponseVec F.isTree (rhoP F.isTree α) 0 k * σHat k)‖ =
      1 / 2 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, WithLp.ofLp_toLp, Real.norm_eq_abs,
      Real.sqrt_sq (abs_nonneg _)]
    dsimp only [α]; rw [flowResponseVec_rhoP_localPolicy]; simp [σHat]
  have hfq_eq (ℓ k : Fin 1) : flowResponseVec F.isTree (rhoQ F α) ℓ k =
      (1 / 2 : ℝ) * flowResponseVec F.isTree (rhoP F.isTree α) ℓ k := by
    rw [flowResponseVec_eq_sum_lineDownstreamNodes, flowResponseVec_eq_sum_lineDownstreamNodes,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [rhoQ_apply, hF_tan]; ring
  have hflowQ : ‖WithLp.toLp 2 (fun k ↦ flowResponseVec F.isTree (rhoQ F α) 0 k * σHat k)‖ =
      1 / 4 := by
    have hvec : (WithLp.toLp 2 (fun k ↦ flowResponseVec F.isTree (rhoQ F α) 0 k * σHat k)) =
        (1 / 2 : ℝ) •
          WithLp.toLp 2 (fun k ↦ flowResponseVec F.isTree (rhoP F.isTree α) 0 k * σHat k) := by
      ext k; change flowResponseVec F.isTree (rhoQ F α) 0 k * σHat k =
        (1 / 2 : ℝ) * (flowResponseVec F.isTree (rhoP F.isTree α) 0 k * σHat k)
      rw [hfq_eq]; ring
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hflowP]; norm_num
  have hvolt : ‖WithLp.toLp 2 (fun k ↦ voltResponseVec F α 0 k * σHat k)‖ = 3 / 800 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, WithLp.ofLp_toLp, Real.norm_eq_abs,
      Real.sqrt_sq (abs_nonneg _), voltResponseVec_apply,
      show (0 : Fin 1).succ = 1 from rfl, hrp, Finset.sum_singleton]
    have hq0 : flowResponseVec F.isTree (rhoQ F α) 0 0 = -1 / 2 := by
      rw [hfq_eq]; dsimp only [α]; rw [flowResponseVec_rhoP_localPolicy]; norm_num
    dsimp only [α]; rw [flowResponseVec_rhoP_localPolicy, hq0, hF_r, hF_x]; norm_num [σHat]
  have hz20 : zQuantile (1 / 20) < 5 := by
    have hle := zQuantile_le_inv_sqrt (η := 1 / 20) ⟨by norm_num, by norm_num⟩
    have hsq : 1 / √(1 / 20 : ℝ) < 5 := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 20), Real.sqrt_nonneg (1 / 20)]
    linarith
  have hz10 : zQuantile (1 / 10) < 4 := by
    have hle := zQuantile_le_inv_sqrt (η := 1 / 10) ⟨by norm_num, by norm_num⟩
    have hsq : 1 / √(1 / 10 : ℝ) < 4 := by
      rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 10), Real.sqrt_nonneg (1 / 10)]
    linarith
  have hz20_nn : 0 ≤ zQuantile (1 / 20) :=
    (zQuantile_pos_of_mem_Ioo ⟨by norm_num, by norm_num⟩).le
  have hz10_nn : 0 ≤ zQuantile (1 / 10) :=
    (zQuantile_pos_of_mem_Ioo ⟨by norm_num, by norm_num⟩).le
  have hbal : IsDOPFBalanced F dP dQ s := by
    rw [isDOPFBalanced_iff]; refine ⟨by norm_num [Fin.sum_univ_one, s, dP],
      by norm_num [Fin.sum_univ_one, s, dQ], rfl, fun ℓ ↦ by fin_cases ℓ; simp [hdl, s, dP],
      fun ℓ ↦ by fin_cases ℓ; simp [hdl, s, dQ], fun i ↦ ?_⟩
    fin_cases i; change (99 / 100 : ℝ) = 1 - 2 * ∑ ℓ ∈ rootPathLines F.isTree 1, _
    rw [hrp, Finset.sum_singleton, hF_r, hF_x]; dsimp only [s]; norm_num
  have hcc : IsCCOPFFeasible F diamondFlowPolygon dP dQ σHat (1 / 20) (1 / 20) (1 / 10) s α := by
    rw [isCCOPFFeasible_iff]
    refine ⟨hbal, isBalancedPolicy_localPolicy F.isTree, fun i ↦ ?_, fun i ↦ ?_, fun ℓ c ↦ ?_⟩
    · rw [hrhoP i, hrhoQ i, hF_gMinP, hF_gMaxP, hF_gMinQ, hF_gMaxQ]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> fin_cases i <;> dsimp only [s] <;> norm_num <;> linarith
    · obtain rfl := Fin.eq_zero i
      rw [hvolt, hF_vMin, hF_vMax]; dsimp only [s]; norm_num
      exact ⟨by linarith, by linarith⟩
    · obtain rfl := Fin.eq_zero ℓ
      have hpoly_le : ‖WithLp.toLp 2 (fun k ↦ polyFlowResponseVec F diamondFlowPolygon α 0 c k *
          σHat k)‖ ≤ 3 / 4 := by
        rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, WithLp.ofLp_toLp, Real.norm_eq_abs,
          Real.sqrt_sq (abs_nonneg _), polyFlowResponseVec_apply]
        have hq0 : flowResponseVec F.isTree (rhoQ F α) 0 0 = -1 / 2 := by
          rw [hfq_eq]; dsimp only [α]; rw [flowResponseVec_rhoP_localPolicy]; norm_num
        dsimp only [α]; rw [flowResponseVec_rhoP_localPolicy, hq0, diamondFlowPolygon_def]
        fin_cases c <;> norm_num [σHat]
      have hz_mul : zQuantile (1 / 10) *
          ‖WithLp.toLp 2 (fun k ↦ polyFlowResponseVec F diamondFlowPolygon α 0 c k * σHat k)‖ ≤
          3 := by nlinarith
      have hrhs : 9 ≤ -diamondFlowPolygon.γP c * s.fP 0 - diamondFlowPolygon.γQ c * s.fQ 0 -
          diamondFlowPolygon.γS c * F.fMax 0 := by
        rw [hF_fMax, diamondFlowPolygon_def]; fin_cases c <;> simp [s] <;> norm_num
      linarith
  have hfeas : IsTaVCCOPFFeasible F diamondFlowPolygon dP dQ σ σHat (1 / 20) (1 / 20) (1 / 10)
      s α σ 0 := ⟨by norm_num [Fin.sum_univ_one, σ, σHat], hcc,
    fun ℓ ↦ by obtain rfl := Fin.eq_zero ℓ; rw [hflowP]; norm_num [σ], fun _ ↦ by simp⟩
  have hopt : IsTaVCCOPFOptimal F diamondFlowPolygon (fun _ ↦ 1) dP dQ σ σHat (1 / 20) (1 / 20)
      (1 / 10) s α σ 0 := by
    rw [isTaVCCOPFOptimal_iff]; refine ⟨hfeas, fun s' α' t' τ' hf' ↦ ?_⟩
    obtain ⟨_, hcc', _, hτ'⟩ := (isTaVCCOPFFeasible_iff ..).mp hf'
    have hdopf' : IsDOPFFeasible F dP dQ s' := hcc'.isDOPFFeasible ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (fun (ℓ : Fin 1) ↦ by obtain rfl := Fin.eq_zero ℓ; rw [hF_fMax]; norm_num)
      isInnerDiskPolygon_diamondFlowPolygon
    obtain ⟨hbal', _, _, _⟩ := (isDOPFFeasible_iff F dP dQ s').mp hdopf'
    have hg0' : s'.gP 0 = 1 - s'.gP 1 := by
      simpa [Fin.sum_univ_one, dP] using ((isDOPFBalanced_iff F dP dQ s').mp hbal').1
    have hτ0' : 0 ≤ τ' 0 := (abs_nonneg _).trans (hτ' 0)
    simp only [tavObjective_apply, dopfCost_apply, Fin.sum_univ_succ]
    rw [hF_cost]; dsimp only [s]; norm_num; linarith
  refine ⟨F, dP, dQ, σ, σHat, s, α, σ, 0,
    fun ℓ ↦ by obtain rfl := Fin.eq_zero ℓ; rw [hF_r, hF_x, hF_fMax]; norm_num,
    fun i ↦ by
      rw [hF_gMinP, hF_gMaxP, hF_gMinQ, hF_gMaxQ, hF_vMin, hF_vMax, hF_cost]
      fin_cases i <;> norm_num,
    fun ℓ ↦ by fin_cases ℓ; norm_num [σ, σHat], by norm_num [Fin.sum_univ_one, σ, σHat],
    hopt, fun _ ↦ le_rfl, ?_, ?_, ?_⟩
  · rw [sqrt_variance_randFlowP_diagonalGaussianMeasure, hflowP]; norm_num
  · rw [sqrt_variance_randFlowP_diagonalGaussianMeasure, hflowP]
  · rw [sqrt_variance_randFlowP_diagonalGaussianMeasure, hflowP]; norm_num [σ]
/-- Repaired `TaV-CC-OPF` exactness when `0 < ψ ℓ` and `σ ℓ ≤ √(Var[randFlowP ...; σHat])`. -/
theorem t_and_tau_eq_of_isTaVCCOPFOptimal_of_actual_std_ge {F : DistributionFeeder n}
    {P : FlowPolygon m} {ψ dP dQ σ σHat : Fin n → ℝ} {ηG ηU ηF : ℝ} {s : OPFDispatch n}
    {α : Fin (n + 1) → Fin n → ℝ} {t τ : Fin n → ℝ}
    (hOpt : IsTaVCCOPFOptimal F P ψ dP dQ σ σHat ηG ηU ηF s α t τ) {ℓ : Fin n} (hψ : 0 < ψ ℓ)
    (hstd : σ ℓ ≤ √(Var[fun ξ ↦ randFlowP F.isTree s α ξ.ofLp ℓ;
      ChanceConstrained.diagonalGaussianMeasure σHat])) :
    t ℓ = √(Var[fun ξ ↦ randFlowP F.isTree s α ξ.ofLp ℓ;
        ChanceConstrained.diagonalGaussianMeasure σHat]) ∧
      τ ℓ = √(Var[fun ξ ↦ randFlowP F.isTree s α ξ.ofLp ℓ;
        ChanceConstrained.diagonalGaussianMeasure σHat]) - σ ℓ := by
  rw [sqrt_variance_randFlowP_diagonalGaussianMeasure] at hstd ⊢
  obtain ⟨⟨hsum, hcc, ht, hτ⟩, hmin⟩ := (isTaVCCOPFOptimal_iff ..).mp hOpt
  set v := ‖WithLp.toLp 2 (fun k ↦ flowResponseVec F.isTree (rhoP F.isTree α) ℓ k * σHat k)‖
  have hfeas' : IsTaVCCOPFFeasible F P dP dQ σ σHat ηG ηU ηF s α
      (Function.update t ℓ v) (Function.update τ ℓ (v - σ ℓ)) := by
    rw [isTaVCCOPFFeasible_iff]; refine ⟨hsum, hcc, fun k ↦ ?_, fun k ↦ ?_⟩
    · by_cases hk : k = ℓ; · subst hk; simp [v]
      · simpa [hk] using ht k
    · by_cases hk : k = ℓ; · subst hk; simp [abs_of_nonneg (sub_nonneg.mpr hstd)]
      · simpa [hk] using hτ k
  have hle := hmin s α (Function.update t ℓ v) (Function.update τ ℓ (v - σ ℓ)) hfeas'
  simp only [tavObjective_apply] at hle; have hdiff := sum_mul_update ψ τ ℓ (v - σ ℓ)
  have hτ_le : τ ℓ ≤ v - σ ℓ := by nlinarith
  have ht_sub : t ℓ - σ ℓ ≤ τ ℓ := (le_abs_self _).trans (hτ ℓ)
  exact ⟨by linarith [ht ℓ], by linarith [ht ℓ]⟩
/-- When `t ℓ` equals actual active-flow std on `ℓ` and `0 < ψ ℓ`, `τ ℓ = |√(Var[...]) - σ ℓ|`. -/
theorem tau_eq_abs_std_sub_of_isTaVCCOPFOptimal_of_t_eq {F : DistributionFeeder n}
    {P : FlowPolygon m} {ψ dP dQ σ σHat : Fin n → ℝ} {ηG ηU ηF : ℝ} {s : OPFDispatch n}
    {α : Fin (n + 1) → Fin n → ℝ} {t τ : Fin n → ℝ}
    (hOpt : IsTaVCCOPFOptimal F P ψ dP dQ σ σHat ηG ηU ηF s α t τ) {ℓ : Fin n} (hψ : 0 < ψ ℓ)
    (ht_eq : t ℓ = √(Var[fun ξ ↦ randFlowP F.isTree s α ξ.ofLp ℓ;
      ChanceConstrained.diagonalGaussianMeasure σHat])) :
    τ ℓ = |√(Var[fun ξ ↦ randFlowP F.isTree s α ξ.ofLp ℓ;
      ChanceConstrained.diagonalGaussianMeasure σHat]) - σ ℓ| := by
  obtain ⟨⟨hsum, hcc, ht, hτ⟩, hmin⟩ := (isTaVCCOPFOptimal_iff ..).mp hOpt
  have hfeas' : IsTaVCCOPFFeasible F P dP dQ σ σHat ηG ηU ηF s α t
      (Function.update τ ℓ |t ℓ - σ ℓ|) := by
    rw [isTaVCCOPFFeasible_iff]; refine ⟨hsum, hcc, ht, fun k ↦ ?_⟩
    by_cases hk : k = ℓ; · subst hk; simp
    · simpa [hk] using hτ k
  have hle := hmin s α t (Function.update τ ℓ |t ℓ - σ ℓ|) hfeas'
  simp only [tavObjective_apply] at hle; have hdiff := sum_mul_update ψ τ ℓ |t ℓ - σ ℓ|
  rw [← ht_eq]; exact le_antisymm (by nlinarith) (hτ ℓ)
/-- On `pathFeeder`, rooted ancestry `IsTreeAncestor` coincides with `u ≤ v` on `Fin (n + 1)`. -/
theorem isTreeAncestor_pathFeeder_iff (r x fMax : Fin n → ℝ)
    (gMinP gMaxP gMinQ gMaxQ vMin vMax cost tanPhi : Fin (n + 1) → ℝ) (u v : Fin (n + 1)) :
    IsTreeAncestor (pathFeeder r x fMax gMinP gMaxP gMinQ gMaxQ vMin vMax cost tanPhi).isTree u v ↔
      u ≤ v := by
  induction v using Fin.induction with
  | zero => rw [isTreeAncestor_zero_right_iff]; exact ⟨fun h ↦ h ▸ le_rfl, Fin.le_zero_iff.mp⟩
  | succ k ih =>
    rw [isTreeAncestor_succ_iff, lineParent_pathFeeder, ih]
    exact ⟨fun h ↦ h.elim (fun heq ↦ heq ▸ le_rfl) fun hk ↦ hk.trans k.castSucc_lt_succ.le,
      fun h ↦ (eq_or_lt_of_le h).imp Eq.symm Fin.le_castSucc_iff.mpr⟩
/-- On `pathFeeder`, line `k` belongs to `subtreeLines` of line `ℓ` iff `ℓ ≤ k`. -/
theorem mem_subtreeLines_pathFeeder_iff (r x fMax : Fin n → ℝ)
    (gMinP gMaxP gMinQ gMaxQ vMin vMax cost tanPhi : Fin (n + 1) → ℝ) (ℓ k : Fin n) :
    k ∈ subtreeLines
        (pathFeeder r x fMax gMinP gMaxP gMinQ gMaxQ vMin vMax cost tanPhi).isTree ℓ ↔ ℓ ≤ k := by
  rw [mem_subtreeLines_iff, isTreeAncestor_pathFeeder_iff, Fin.succ_le_succ_iff]
/-- Constructive leaf-perturbation variance reduction on a radial branch of `k + 2 ≥ 2` lines:
perturbing only leaf `Fin.last (k + 1)` with `σ₀ > 0` under `substationPolicy` strictly reduces
input variance, achieves target `σ₀` on every line, whereas full `σ` inflates total flow std. -/
theorem leafPerturbation_variance_reduction {k : ℕ} (r x fMax : Fin (k + 2) → ℝ)
    (gMinP gMaxP gMinQ gMaxQ vMin vMax cost tanPhi : Fin (k + 3) → ℝ)
    (s : OPFDispatch (k + 2)) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    let F := pathFeeder r x fMax gMinP gMaxP gMinQ gMaxQ vMin vMax cost tanPhi
    let σ : Fin (k + 2) → ℝ := fun _ ↦ σ₀; let σHat : Fin (k + 2) → ℝ := Pi.single (Fin.last _) σ₀
    (∑ ℓ, (σHat ℓ) ^ 2 < ∑ ℓ, (σ ℓ) ^ 2) ∧ (∀ ℓ, √(Var[fun ξ ↦ randFlowP F.isTree s
        substationPolicy ξ.ofLp ℓ; ChanceConstrained.diagonalGaussianMeasure σHat]) = σ ℓ) ∧
      (∑ ℓ, σ ℓ < ∑ ℓ, √(Var[fun ξ ↦ randFlowP F.isTree s substationPolicy ξ.ofLp ℓ;
        ChanceConstrained.diagonalGaussianMeasure σ])) := by
  intro F σ σHat; refine ⟨?_, fun ℓ ↦ ?_, ?_⟩
  · have hhat : (∑ ℓ : Fin (k + 2), (σHat ℓ) ^ 2) = σ₀ ^ 2 := by
      rw [Finset.sum_eq_single (Fin.last (k + 1))]
      · simp [σHat]
      · intro j _ hj; simp [σHat, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hfull : (∑ ℓ : Fin (k + 2), (σ ℓ) ^ 2) = (k + 2 : ℝ) * σ₀ ^ 2 := by simp [σ]
    rw [hhat, hfull]
    have hk : (1 : ℝ) < (k + 2 : ℝ) := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    nlinarith [sq_pos_of_pos hσ₀]
  · rw [sqrt_variance_randFlowP_diagonalGaussianMeasure, PiLp.norm_eq_of_L2]
    have hsum : (∑ j : Fin (k + 2),
        ‖flowResponseVec F.isTree (rhoP F.isTree substationPolicy) ℓ j * σHat j‖ ^ 2) = σ₀ ^ 2 := by
      rw [Finset.sum_eq_single (Fin.last (k + 1))]
      · have hmem : Fin.last (k + 1) ∈ subtreeLines F.isTree ℓ :=
          (mem_subtreeLines_pathFeeder_iff ..).mpr (Fin.le_last ℓ)
        rw [flowResponseVec_rhoP_substationPolicy, ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
        simp [σHat]
      · intro j _ hj; simp [σHat, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, Real.sqrt_sq hσ₀.le]
  · simp_rw [sqrt_variance_randFlowP_diagonalGaussianMeasure]
    refine Finset.sum_lt_sum (fun ℓ _ ↦
      sigma_le_norm_flowResponseVec (isBalancedPolicy_substationPolicy F.isTree) hσ₀.le) ⟨0,
        Finset.mem_univ 0, ?_⟩
    rw [PiLp.norm_eq_of_L2]
    have h0 : (0 : Fin (k + 2)) ∈ subtreeLines F.isTree 0 :=
      (mem_subtreeLines_pathFeeder_iff ..).mpr le_rfl
    have h1 : (1 : Fin (k + 2)) ∈ subtreeLines F.isTree 0 :=
      (mem_subtreeLines_pathFeeder_iff ..).mpr (Fin.zero_le 1)
    have hle_sum : 2 * σ₀ ^ 2 ≤ ∑ j : Fin (k + 2),
        ‖flowResponseVec F.isTree (rhoP F.isTree substationPolicy) 0 j * σ j‖ ^ 2 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one]
      have hrest : 0 ≤ ∑ j : Fin k, ‖flowResponseVec F.isTree (rhoP F.isTree substationPolicy) 0
          j.succ.succ * σ j.succ.succ‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have ht0 : ‖flowResponseVec F.isTree (rhoP F.isTree substationPolicy) 0 0 * σ 0‖ ^ 2 =
          σ₀ ^ 2 := by
        rw [flowResponseVec_rhoP_substationPolicy, ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
        simp [σ]
      have ht1 : ‖flowResponseVec F.isTree (rhoP F.isTree substationPolicy) 0 1 * σ 1‖ ^ 2 =
          σ₀ ^ 2 := by
        rw [flowResponseVec_rhoP_substationPolicy, ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
        simp [σ]
      linarith
    exact (Real.sqrt_sq hσ₀.le).symm.trans_lt
      (Real.sqrt_lt_sqrt (sq_nonneg _) ((by nlinarith [sq_pos_of_pos hσ₀] :
        σ₀ ^ 2 < 2 * σ₀ ^ 2).trans_le hle_sum))
end TargetVarianceControl

/-! ### 3. Optimality Loss Control (`CVaR-CC-OPF`) -/
section CVaROptimalityLossControl
variable {n m : ℕ}
/-- Expected optimality loss `|cStar - 𝔼[dopfCost F (randGenP ...)]|` relative to `cStar`. -/
noncomputable def expectedOptimalityLoss (cStar : ℝ) (F : DistributionFeeder n) (σ : Fin n → ℝ)
    (s : OPFDispatch n) (α : Fin (n + 1) → Fin n → ℝ) : ℝ :=
  |cStar - ∫ ξ, dopfCost F (randGenP F.isTree s α ξ.ofLp)
    ∂(ChanceConstrained.diagonalGaussianMeasure σ)|
theorem expectedOptimalityLoss_def (cStar : ℝ) (F : DistributionFeeder n) (σ : Fin n → ℝ) :
    expectedOptimalityLoss cStar F σ = fun s α ↦
      |cStar - ∫ ξ, dopfCost F (randGenP F.isTree s α ξ.ofLp)
        ∂(ChanceConstrained.diagonalGaussianMeasure σ)| := by rfl
@[simp] theorem expectedOptimalityLoss_eq_abs_sub (cStar : ℝ) (F : DistributionFeeder n)
    (σ : Fin n → ℝ) (s : OPFDispatch n) (α : Fin (n + 1) → Fin n → ℝ) :
    expectedOptimalityLoss cStar F σ s α = |cStar - dopfCost F s.gP| := by
  rw [expectedOptimalityLoss, integral_dopfCost_randGenP]
/-- Relative to `IsDOPFOptimal` `sOpt`, expected optimality loss is `c^⊤ s.gP - c^⊤ sOpt.gP`. -/
theorem expectedOptimalityLoss_of_isDOPFOptimal {F : DistributionFeeder n} {P : FlowPolygon m}
    {dP dQ σ : Fin n → ℝ} {ηG ηU ηF : ℝ} {sOpt s : OPFDispatch n} {α : Fin (n + 1) → Fin n → ℝ}
    (hOpt : IsDOPFOptimal F dP dQ sOpt) (h : IsCCOPFFeasible F P dP dQ σ ηG ηU ηF s α)
    (hηG : ηG ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hηU : ηU ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hηF : ηF ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hfMax : ∀ ℓ, 0 ≤ F.fMax ℓ)
    (hP : IsInnerDiskPolygon P) :
    expectedOptimalityLoss (dopfCost F sOpt.gP) F σ s α = dopfCost F s.gP - dopfCost F sOpt.gP := by
  rw [expectedOptimalityLoss_eq_abs_sub, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (dopfCost_le_of_isCCOPFFeasible hOpt h hηG hηU hηF hfMax hP))]
/-- Operational-cost sensitivity coefficient `(c^⊤ ρ)_k = ∑ i, F.cost i * rhoP F.isTree α i k`. -/
noncomputable def costResponseVec (F : DistributionFeeder n) (α : Fin (n + 1) → Fin n → ℝ)
    (k : Fin n) : ℝ := ∑ i, F.cost i * rhoP F.isTree α i k
theorem costResponseVec_def (F : DistributionFeeder n) (α : Fin (n + 1) → Fin n → ℝ) :
    costResponseVec F α = fun k ↦ ∑ i, F.cost i * rhoP F.isTree α i k := by rfl
@[simp] theorem costResponseVec_apply (F : DistributionFeeder n) (α : Fin (n + 1) → Fin n → ℝ)
    (k : Fin n) : costResponseVec F α k = ∑ i, F.cost i * rhoP F.isTree α i k := by rfl
/-- Affine decomposition of randomized operational cost in terms of `costResponseVec`. -/
theorem dopfCost_randGenP_eq_costResponseVec (F : DistributionFeeder n) (s : OPFDispatch n)
    (α : Fin (n + 1) → Fin n → ℝ) (ξ : Fin n → ℝ) : dopfCost F (randGenP F.isTree s α ξ) =
      dopfCost F s.gP + ∑ k, costResponseVec F α k * ξ k := by rw [dopfCost_randGenP]; rfl
private lemma costResponseVec_add (F : DistributionFeeder n) (α₁ α₂ : Fin (n + 1) → Fin n → ℝ)
    (k : Fin n) : costResponseVec F (α₁ + α₂) k = costResponseVec F α₁ k + costResponseVec F α₂ k :=
  by simp only [costResponseVec_apply, Pi.add_apply, rhoP_apply, mul_add, Finset.sum_add_distrib]
private lemma costResponseVec_smul (F : DistributionFeeder n) (r : ℝ) (α : Fin (n + 1) → Fin n → ℝ)
    (k : Fin n) : costResponseVec F (r • α) k = r * costResponseVec F α k := by
  simp only [costResponseVec_apply, Pi.smul_apply, smul_eq_mul, rhoP_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Standard deviation of randomized operational cost under `diagonalGaussianMeasure σ`. -/
theorem sqrt_variance_dopfCost_randGenP (F : DistributionFeeder n) (σ : Fin n → ℝ)
    (s : OPFDispatch n) (α : Fin (n + 1) → Fin n → ℝ) :
    √(Var[fun ξ ↦ dopfCost F (randGenP F.isTree s α ξ.ofLp);
      ChanceConstrained.diagonalGaussianMeasure σ]) =
      ‖WithLp.toLp 2 (fun k ↦ costResponseVec F α k * σ k)‖ := by
  simp_rw [dopfCost_randGenP_eq_costResponseVec]
  exact ChanceConstrained.sqrt_variance_affine_diagonalGaussianMeasure σ (costResponseVec F α) _
/-- Closed-form Gaussian `rvExpectedShortfall` of operational generation cost for `ϱ ∈ Ioo 0 1`. -/
theorem rvExpectedShortfall_dopfCost_randGenP (F : DistributionFeeder n) (σ : Fin n → ℝ)
    (s : OPFDispatch n) (α : Fin (n + 1) → Fin n → ℝ) {ϱ : ℝ} (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1) :
    rvExpectedShortfall (ChanceConstrained.diagonalGaussianMeasure σ) (1 - ϱ)
        (fun ξ ↦ dopfCost F (randGenP F.isTree s α ξ.ofLp)) =
      dopfCost F s.gP + ‖WithLp.toLp 2 (fun k ↦ costResponseVec F α k * σ k)‖ *
        (gaussianPDFReal 0 1 (zQuantile ϱ) / ϱ) := by
  simp_rw [dopfCost_randGenP_eq_costResponseVec, zQuantile_apply]
  exact ChanceConstrained.rvExpectedShortfall_diagonalGaussianMeasure_affine σ _ _ hϱ
/-- Standard normal Conditional Value-at-Risk tail multiplier `ϕ(Φ⁻¹(1 - ϱ)) / ϱ`. -/
noncomputable def cvarFactor (ϱ : ℝ) : ℝ := gaussianPDFReal 0 1 (zQuantile ϱ) / ϱ
theorem cvarFactor_def : cvarFactor = fun ϱ ↦ gaussianPDFReal 0 1 (zQuantile ϱ) / ϱ := by rfl
@[simp] theorem cvarFactor_apply (ϱ : ℝ) : cvarFactor ϱ = gaussianPDFReal 0 1 (zQuantile ϱ) / ϱ :=
  by rfl
/-- Strict positivity of `cvarFactor ϱ` for every tail probability `ϱ ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem cvarFactor_pos {ϱ : ℝ} (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1) : 0 < cvarFactor ϱ := by
  rw [cvarFactor_apply, zQuantile_apply]; exact ChanceConstrained.gaussianESFactor_pos hϱ
section CVaRDefs
variable (F : DistributionFeeder n) (P : FlowPolygon m) (dP dQ σ : Fin n → ℝ) (ηG ηU ηF θ ϱ : ℝ)
  (s : OPFDispatch n) (α : Fin (n + 1) → Fin n → ℝ) (σc : ℝ)
/-- Mean-CVaR trade-off objective `(1 - θ) * c^⊤ gP + θ * (c^⊤ gP + σc * cvarFactor ϱ)`. -/
noncomputable def cvarObjective (gP : Fin (n + 1) → ℝ) (σc : ℝ) : ℝ :=
  (1 - θ) * dopfCost F gP + θ * (dopfCost F gP + σc * cvarFactor ϱ)
theorem cvarObjective_def : cvarObjective F θ ϱ =
    fun gP σc ↦ (1 - θ) * dopfCost F gP + θ * (dopfCost F gP + σc * cvarFactor ϱ) := by rfl
@[simp] theorem cvarObjective_eq (gP : Fin (n + 1) → ℝ) (σc : ℝ) :
    cvarObjective F θ ϱ gP σc = dopfCost F gP + θ * σc * cvarFactor ϱ := by
  change (1 - θ) * dopfCost F gP + θ * (dopfCost F gP + σc * cvarFactor ϱ) = _; ring
/-- At `θ = 0`, `cvarObjective` reduces to nominal generation cost `dopfCost F gP`. -/
theorem cvarObjective_zero_theta (gP : Fin (n + 1) → ℝ) (σc : ℝ) :
    cvarObjective F 0 ϱ gP σc = dopfCost F gP := by rw [cvarObjective_eq]; ring
/-- Feasibility of `(s, α, σc)` for the `CVaR-CC-OPF` second-order cone problem. -/
def IsCVaRCCOPFFeasible : Prop := IsCCOPFFeasible F P dP dQ σ ηG ηU ηF s α ∧
  ‖WithLp.toLp 2 (fun k ↦ costResponseVec F α k * σ k)‖ ≤ σc
theorem isCVaRCCOPFFeasible_def : IsCVaRCCOPFFeasible F P dP dQ σ ηG ηU ηF s α σc ↔
    IsCCOPFFeasible F P dP dQ σ ηG ηU ηF s α ∧
      ‖WithLp.toLp 2 (fun k ↦ costResponseVec F α k * σ k)‖ ≤ σc := by rfl
@[simp] theorem isCVaRCCOPFFeasible_iff : IsCVaRCCOPFFeasible F P dP dQ σ ηG ηU ηF s α σc ↔
    IsCCOPFFeasible F P dP dQ σ ηG ηU ηF s α ∧
      ‖WithLp.toLp 2 (fun k ↦ costResponseVec F α k * σ k)‖ ≤ σc := by rfl
/-- Global optimality of `(s, α, σc)` for the `CVaR-CC-OPF` problem. -/
def IsCVaRCCOPFOptimal : Prop := IsCVaRCCOPFFeasible F P dP dQ σ ηG ηU ηF s α σc ∧
  ∀ s' α' σc', IsCVaRCCOPFFeasible F P dP dQ σ ηG ηU ηF s' α' σc' →
    cvarObjective F θ ϱ s.gP σc ≤ cvarObjective F θ ϱ s'.gP σc'
theorem isCVaRCCOPFOptimal_def : IsCVaRCCOPFOptimal F P dP dQ σ ηG ηU ηF θ ϱ s α σc ↔
    IsCVaRCCOPFFeasible F P dP dQ σ ηG ηU ηF s α σc ∧ ∀ s' α' σc',
      IsCVaRCCOPFFeasible F P dP dQ σ ηG ηU ηF s' α' σc' →
        cvarObjective F θ ϱ s.gP σc ≤ cvarObjective F θ ϱ s'.gP σc' := by rfl
@[simp] theorem isCVaRCCOPFOptimal_iff : IsCVaRCCOPFOptimal F P dP dQ σ ηG ηU ηF θ ϱ s α σc ↔
    IsCVaRCCOPFFeasible F P dP dQ σ ηG ηU ηF s α σc ∧ ∀ s' α' σc',
      IsCVaRCCOPFFeasible F P dP dQ σ ηG ηU ηF s' α' σc' →
        cvarObjective F θ ϱ s.gP σc ≤ cvarObjective F θ ϱ s'.gP σc' := by rfl
end CVaRDefs
/-- Convexity of the `CVaR-CC-OPF` conic feasible set for `ηG, ηU, ηF ∈ Set.Ioc (0 : ℝ) (1 / 2)`. -/
theorem convex_isCVaRCCOPFFeasible (F : DistributionFeeder n) (P : FlowPolygon m)
    (dP dQ σ : Fin n → ℝ) {ηG ηU ηF : ℝ} (hηG : ηG ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (hηU : ηU ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hηF : ηF ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    Convex ℝ {v : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) ×
        (Fin n → ℝ) × (Fin n → ℝ) × (Fin (n + 1) → Fin n → ℝ) × ℝ |
      IsCVaRCCOPFFeasible F P dP dQ σ ηG ηU ηF
        ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1⟩ v.2.2.2.2.2.1 v.2.2.2.2.2.2} := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, isCVaRCCOPFFeasible_iff] at hv₁ hv₂ ⊢
  exact ⟨convex_isCCOPFFeasible F P dP dQ σ hηG hηU hηF
    (x := (v₁.1, v₁.2.1, v₁.2.2.1, v₁.2.2.2.1, v₁.2.2.2.2.1, v₁.2.2.2.2.2.1)) hv₁.1
    (y := (v₂.1, v₂.2.1, v₂.2.2.1, v₂.2.2.2.1, v₂.2.2.2.2.1, v₂.2.2.2.2.2.1)) hv₂.1 ha hb hab,
    (norm_weighted_combo_le σ (costResponseVec F) (fun x y k ↦ costResponseVec_add F x y k)
      (fun r x k ↦ costResponseVec_smul F r x k) v₁.2.2.2.2.2.1 v₂.2.2.2.2.2.1 ha hb).trans
      (add_le_add (mul_le_mul_of_nonneg_left hv₁.2 ha) (mul_le_mul_of_nonneg_left hv₂.2 hb))⟩
/-- At any `IsCVaRCCOPFOptimal` solution with `0 < θ` and `ϱ ∈ Ioo 0 1`, `σc` is tight. -/
theorem sigmac_eq_norm_of_isCVaRCCOPFOptimal {F : DistributionFeeder n} {P : FlowPolygon m}
    {dP dQ σ : Fin n → ℝ} {ηG ηU ηF θ ϱ : ℝ} {s : OPFDispatch n}
    {α : Fin (n + 1) → Fin n → ℝ} {σc : ℝ}
    (hOpt : IsCVaRCCOPFOptimal F P dP dQ σ ηG ηU ηF θ ϱ s α σc) (hθ : 0 < θ)
    (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1) :
    σc = ‖WithLp.toLp 2 (fun k ↦ costResponseVec F α k * σ k)‖ := by
  obtain ⟨⟨hcc, hσc⟩, hmin⟩ := (isCVaRCCOPFOptimal_iff ..).mp hOpt
  have hle := hmin s α _ ⟨hcc, le_rfl⟩; rw [cvarObjective_eq, cvarObjective_eq] at hle
  have hpos : 0 < θ * cvarFactor ϱ := mul_pos hθ (cvarFactor_pos hϱ)
  exact le_antisymm (by nlinarith) hσc
/-- Exact equivalence between `CVaR-CC-OPF` optimality and minimizing `(1 - θ) * 𝔼 + θ * CVaR`
over `IsCCOPFFeasible` for `θ ∈ Set.Icc (0 : ℝ) 1` and `ϱ ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem isCVaRCCOPFOptimal_iff_min_mean_cvar (F : DistributionFeeder n) (P : FlowPolygon m)
    (dP dQ σ : Fin n → ℝ) (ηG ηU ηF : ℝ) {θ ϱ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1) (s : OPFDispatch n) (α : Fin (n + 1) → Fin n → ℝ) :
    (∃ σc, IsCVaRCCOPFOptimal F P dP dQ σ ηG ηU ηF θ ϱ s α σc) ↔
      IsCCOPFFeasible F P dP dQ σ ηG ηU ηF s α ∧
        ∀ s' α', IsCCOPFFeasible F P dP dQ σ ηG ηU ηF s' α' →
          (1 - θ) * (∫ ξ, dopfCost F (randGenP F.isTree s α ξ.ofLp)
              ∂(ChanceConstrained.diagonalGaussianMeasure σ)) +
            θ * rvExpectedShortfall (ChanceConstrained.diagonalGaussianMeasure σ) (1 - ϱ)
              (fun ξ ↦ dopfCost F (randGenP F.isTree s α ξ.ofLp)) ≤
          (1 - θ) * (∫ ξ, dopfCost F (randGenP F.isTree s' α' ξ.ofLp)
              ∂(ChanceConstrained.diagonalGaussianMeasure σ)) +
            θ * rvExpectedShortfall (ChanceConstrained.diagonalGaussianMeasure σ) (1 - ϱ)
              (fun ξ ↦ dopfCost F (randGenP F.isTree s' α' ξ.ofLp)) := by
  have hcvar_pos : 0 ≤ cvarFactor ϱ := (cvarFactor_pos hϱ).le
  simp_rw [integral_dopfCost_randGenP, rvExpectedShortfall_dopfCost_randGenP F σ _ _ hϱ,
    ← cvarFactor_apply]
  refine ⟨?_, fun ⟨hcc, hmin⟩ ↦ ?_⟩
  · rintro ⟨σc, hOpt⟩; obtain ⟨⟨hcc, hσc⟩, hmin⟩ := (isCVaRCCOPFOptimal_iff ..).mp hOpt
    refine ⟨hcc, fun s' α' hcc' ↦ ?_⟩
    have hle := hmin s' α' _ ⟨hcc', le_rfl⟩; rw [cvarObjective_eq, cvarObjective_eq] at hle
    have hv_le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσc hθ.1) hcvar_pos
    linarith
  · refine ⟨_, (isCVaRCCOPFOptimal_iff ..).mpr ⟨⟨hcc, le_rfl⟩, fun s' α' σc' hfeas' ↦ ?_⟩⟩
    obtain ⟨hcc', hσc'⟩ := (isCVaRCCOPFFeasible_iff ..).mp hfeas'; have h1 := hmin s' α' hcc'
    have hv'_le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hσc' hθ.1) hcvar_pos
    rw [cvarObjective_eq, cvarObjective_eq]; linarith
/-- Fixed-cost regime: when `costResponseVec F α = 0`, cost CVaR coincides with its mean. -/
theorem rvExpectedShortfall_eq_mean_of_costResponseVec_eq_zero (F : DistributionFeeder n)
    (σ : Fin n → ℝ) (s : OPFDispatch n) (α : Fin (n + 1) → Fin n → ℝ)
    (hzero : ∀ k, costResponseVec F α k = 0) {ϱ : ℝ} (hϱ : ϱ ∈ Set.Ioo (0 : ℝ) 1) :
    rvExpectedShortfall (ChanceConstrained.diagonalGaussianMeasure σ) (1 - ϱ)
        (fun ξ ↦ dopfCost F (randGenP F.isTree s α ξ.ofLp)) =
      ∫ ξ, dopfCost F (randGenP F.isTree s α ξ.ofLp)
        ∂(ChanceConstrained.diagonalGaussianMeasure σ) := by
  rw [rvExpectedShortfall_dopfCost_randGenP F σ s α hϱ, integral_dopfCost_randGenP]
  rw [show WithLp.toLp 2 (fun k ↦ costResponseVec F α k * σ k) = 0 by
    ext k; rw [WithLp.ofLp_toLp, WithLp.ofLp_zero, Pi.zero_apply, hzero k, zero_mul],
    norm_zero, zero_mul, add_zero]
/-- Every `IsCVaRCCOPFFeasible` solution preserves the privacy lower bound `σ ℓ ≤ std`. -/
theorem sigma_le_std_of_isCVaRCCOPFFeasible {F : DistributionFeeder n} {P : FlowPolygon m}
    {dP dQ σ : Fin n → ℝ} {ηG ηU ηF : ℝ} {s : OPFDispatch n} {α : Fin (n + 1) → Fin n → ℝ}
    {σc : ℝ} (h : IsCVaRCCOPFFeasible F P dP dQ σ ηG ηU ηF s α σc) {ℓ : Fin n} (hσ : 0 ≤ σ ℓ) :
    σ ℓ ≤ √(Var[fun ξ ↦ randFlowP F.isTree s α ξ.ofLp ℓ;
      ChanceConstrained.diagonalGaussianMeasure σ]) := by
  rw [sqrt_variance_randFlowP_diagonalGaussianMeasure]
  exact sigma_le_norm_flowResponseVec
    (((isCCOPFFeasible_iff ..).mp ((isCVaRCCOPFFeasible_iff ..).mp h).1).2.1) hσ
end CVaROptimalityLossControl

/-! ### 4. Joint Non-Vacuity on a 4-Bus Branching Radial Feeder -/
section JointBranchingNonVacuity
/-- Simultaneous non-vacuity of `D-OPF`, probabilistic `CC-OPF`, conic `CC-OPF`, `ToV-CC-OPF`,
`TaV-CC-OPF` (with strictly reduced input variance and actual-std target satisfaction), and
`CVaR-CC-OPF` on a 4-bus Y-branching radial feeder (`0 → 1`, `1 → 2`, `1 → 3`). -/
theorem branchingFourBus_all_models_nonvacuous :
    ∃ (F : DistributionFeeder 3) (dP dQ β σHat : Fin 3 → ℝ) (s : OPFDispatch 3)
      (α : Fin 4 → Fin 3 → ℝ) (tToV tTaV τTaV : Fin 3 → ℝ) (σc : ℝ),
      let σ := privacyNoiseScale (1 / 2) (1 / 10) β
      lineParent F.isTree 0 = 0 ∧ lineParent F.isTree 1 = 1 ∧ lineParent F.isTree 2 = 1 ∧
      (∀ ℓ, 0 < F.r ℓ ∧ 0 < F.x ℓ ∧ 0 < F.fMax ℓ ∧ 0 < β ℓ ∧ 0 < σ ℓ) ∧
      (∀ i, F.tanPhi i = 1 / 2) ∧ IsDOPFFeasible F dP dQ s ∧
      IsProbCCOPFFeasible F diamondFlowPolygon dP dQ σ (1 / 20) (1 / 20) (1 / 10) s α ∧
      IsCCOPFFeasible F diamondFlowPolygon dP dQ σ (1 / 20) (1 / 20) (1 / 10) s α ∧
      IsToVCCOPFFeasible F diamondFlowPolygon dP dQ σ (1 / 20) (1 / 20) (1 / 10) s α tToV ∧
      (∑ ℓ, (σHat ℓ) ^ 2 < ∑ ℓ, (σ ℓ) ^ 2) ∧
      IsTaVCCOPFFeasible F diamondFlowPolygon dP dQ σ σHat (1 / 20) (1 / 20) (1 / 10)
        s α tTaV τTaV ∧ (∀ ℓ, σ ℓ ≤ √(Var[fun ξ ↦ randFlowP F.isTree s α ξ.ofLp ℓ;
          ChanceConstrained.diagonalGaussianMeasure σHat])) ∧ 0 < σc ∧
      IsCVaRCCOPFFeasible F diamondFlowPolygon dP dQ σ (1 / 20) (1 / 20) (1 / 10) s α σc ∧
      cvarObjective F (1 / 2) (1 / 10) s.gP σc =
        (1 - 1 / 2) * (∫ ξ, dopfCost F (randGenP F.isTree s α ξ.ofLp)
            ∂(ChanceConstrained.diagonalGaussianMeasure σ)) +
          (1 / 2) * rvExpectedShortfall (ChanceConstrained.diagonalGaussianMeasure σ) (1 - 1 / 10)
            (fun ξ ↦ dopfCost F (randGenP F.isTree s α ξ.ofLp)) := by
  let par : Fin 3 → Fin 4 := ![0, 1, 1]; have hpar : ∀ ℓ : Fin 3, par ℓ < ℓ.succ := by decide
  let F : DistributionFeeder 3 := ⟨parentTree par, isTree_parentTree hpar, fun _ ↦ 1 / 100,
    fun _ ↦ 1 / 100, fun _ ↦ 20, fun _ ↦ -20, fun _ ↦ 20, fun _ ↦ -20, fun _ ↦ 20,
    fun _ ↦ 4 / 5, fun _ ↦ 6 / 5, ![1, 2, 2, 2], fun _ ↦ 1 / 2⟩
  let dP : Fin 3 → ℝ := ![1, 1, 1]; let dQ : Fin 3 → ℝ := ![0, 0, 0]
  let β : Fin 3 → ℝ := fun _ ↦ 1 / 2000; let σ : Fin 3 → ℝ := privacyNoiseScale (1 / 2) (1 / 10) β
  let σHat : Fin 3 → ℝ := ![0, σ 1, σ 2]; let α : Fin 4 → Fin 3 → ℝ := substationPolicy
  let s : OPFDispatch 3 := ⟨![3, 0, 0, 0], ![0, 0, 0, 0], ![1, 47 / 50, 23 / 25, 23 / 25],
    ![3, 1, 1], ![0, 0, 0]⟩
  have hl0 : lineParent F.isTree 0 = 0 := lineParent_isTree_parentTree hpar 0
  have hl1 : lineParent F.isTree 1 = 1 := lineParent_isTree_parentTree hpar 1
  have hl2 : lineParent F.isTree 2 = 1 := lineParent_isTree_parentTree hpar 2
  have hσ_pos (ℓ : Fin 3) : 0 < σ ℓ :=
    privacyNoiseScale_pos (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num [β])
  have hσ_eq (ℓ : Fin 3) : σ ℓ = σ 0 := by simp only [σ, privacyNoiseScale_apply, β]
  have hσ_le (ℓ : Fin 3) : σ ℓ ≤ 1 / 200 := by
    refine (privacyNoiseScale_le_of_pos (by norm_num) (by norm_num) (by norm_num [β])).trans ?_
    have := (Real.sqrt_le_sqrt (by norm_num : 2 * (1.25 / (1 / 10 : ℝ) - 1) ≤ 5 ^ 2)).trans_eq
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5))
    dsimp only [β]; linarith
  have hzQ_bd {η B : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) 1 := by norm_num) (hB : 0 < B := by norm_num)
      (hsq : (1 / B) ^ 2 ≤ η := by norm_num) : zQuantile η ≤ B := by
    refine (zQuantile_le_inv_sqrt hη).trans ((div_le_iff₀ (Real.sqrt_pos.mpr hη.1)).mpr ?_)
    have h1 := (Real.sqrt_sq (div_nonneg zero_le_one hB.le)).symm.trans_le (Real.sqrt_le_sqrt hsq)
    simpa [mul_inv_cancel₀ hB.ne'] using mul_le_mul_of_nonneg_left h1 hB.le
  have hzG_le : zQuantile (1 / 20) ≤ 5 := hzQ_bd; have hzF_le : zQuantile (1 / 10) ≤ 4 := hzQ_bd
  have hzG0 := zQuantile_nonneg_of_mem_Ioc (η := 1 / 20) ⟨by norm_num, by norm_num⟩
  have hzF0 := zQuantile_nonneg_of_mem_Ioc (η := 1 / 10) ⟨by norm_num, by norm_num⟩
  have hdopf : IsDOPFFeasible F dP dQ s := by
    rw [isDOPFFeasible_iff_isLinDistFlowFeasible F (fun _ ↦ by norm_num [F]),
      Optimization.isLinDistFlowFeasible_iff]
    simp only [isGenBounded_iff, Optimization.isDistFlowOhm_iff, Optimization.isVoltageBounded_iff,
      Optimization.isBranchThermalBounded_iff]
    refine ⟨by norm_num [Fin.sum_univ_three, s, dP], by norm_num [Fin.sum_univ_three, s, dQ],
      fun (i : Fin 4) ↦ by fin_cases i <;> norm_num [F, s], rfl, ?_, ?_,
      fun ℓ ↦ by fin_cases ℓ <;> simp [hl0, hl1, hl2, F, s] <;> norm_num,
      fun i ↦ by fin_cases i <;> norm_num [s], Fin.cases (by simp [s]) fun j ↦ by
        simp only [Fin.cases_succ]; fin_cases j <;> norm_num [F, s],
      fun ℓ ↦ by fin_cases ℓ <;> norm_num [F, s]⟩
    · refine Fin.cases (fun h ↦ absurd rfl h) fun j _ ↦ ?_; simp only [Fin.cases_succ]
      fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_three,
        ElectricalNetwork.directedIncidenceMatrix_apply, hl0, hl1, hl2, s, dP]; norm_num
    · refine Fin.cases (fun h ↦ absurd rfl h) fun j _ ↦ ?_; simp only [Fin.cases_succ]
      fin_cases j <;> simp [mulVec, dotProduct, Fin.sum_univ_three,
        ElectricalNetwork.directedIncidenceMatrix_apply, hl0, hl1, hl2, s, dQ]
  have hbal : IsDOPFBalanced F dP dQ s := ((isDOPFFeasible_iff F dP dQ s).mp hdopf).1
  have hfp_abs (ℓ k : Fin 3) : |flowResponseVec F.isTree (rhoP F.isTree α) ℓ k| ≤ 1 := by
    dsimp only [α]; rw [flowResponseVec_rhoP_substationPolicy]; split_ifs <;> norm_num
  have hfq_abs (ℓ k : Fin 3) : |flowResponseVec F.isTree (rhoQ F α) ℓ k| ≤ 1 := by
    have hq_eq : flowResponseVec F.isTree (rhoQ F α) ℓ k =
        flowResponseVec F.isTree (rhoP F.isTree α) ℓ k * (1 / 2) := by
      rw [flowResponseVec_eq_sum_lineDownstreamNodes, flowResponseVec_eq_sum_lineDownstreamNodes,
        Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [rhoQ_apply]
    rw [hq_eq, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]; linarith [hfp_abs ℓ k]
  have hcc_of_le (ν : Fin 3 → ℝ) (hν0 : ∀ k, 0 ≤ ν k) (hν_le : ∀ k, ν k ≤ 1 / 200) :
      IsCCOPFFeasible F diamondFlowPolygon dP dQ ν (1 / 20) (1 / 20) (1 / 10) s α := by
    have hbd {η B M : ℝ} (hη0 : 0 ≤ zQuantile η) (hηB : zQuantile η ≤ B) (hM : 0 ≤ M)
        (a : Fin 3 → ℝ) (ha : ∀ k, |a k| ≤ M) :
        zQuantile η * ‖WithLp.toLp 2 (fun k ↦ a k * ν k)‖ ≤ B * M / 100 := by
      have hn : ‖WithLp.toLp 2 (fun k ↦ a k * ν k)‖ ≤ M / 100 := by
        rw [PiLp.norm_eq_of_L2]
        have hterm (k : Fin 3) : ‖a k * ν k‖ ^ 2 ≤ (M / 200) ^ 2 := by
          have hk : |a k * ν k| ≤ M / 200 := by
            rw [abs_mul, abs_of_nonneg (hν0 k)]; linarith [mul_le_mul (ha k) (hν_le k) (hν0 k) hM]
          rw [Real.norm_eq_abs]
          exact sq_le_sq.mpr (by rwa [abs_abs, abs_of_nonneg (div_nonneg hM (by norm_num))])
        have hsum : (∑ k : Fin 3, ‖a k * ν k‖ ^ 2) ≤ (M / 100) ^ 2 := by
          rw [Fin.sum_univ_three]; nlinarith [hterm 0, hterm 1, hterm 2, sq_nonneg (M / 200)]
        exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (div_nonneg hM (by norm_num)))
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun k ↦ a k * ν k))]
    rw [isCCOPFFeasible_iff]
    refine ⟨hbal, isBalancedPolicy_substationPolicy F.isTree, fun i ↦ ?_, fun i ↦ ?_, fun ℓ c ↦ ?_⟩
    · have hp (k : Fin 3) : |rhoP F.isTree α i k| ≤ 1 := by
        dsimp only [α]; rw [rhoP_apply, topologyMatrix_apply, substationPolicy_apply]
        split_ifs <;> norm_num
      have hq (k : Fin 3) : |rhoQ F α i k| ≤ 1 := by
        rw [rhoQ_apply, show F.tanPhi i = 1 / 2 from rfl, abs_mul,
          show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]; linarith [hp k]
      have hmP := hbd hzG0 hzG_le zero_le_one _ hp; have hmQ := hbd hzG0 hzG_le zero_le_one _ hq
      have hr : 1 / 20 ≤ F.gMaxP i - s.gP i ∧ 1 / 20 ≤ s.gP i - F.gMinP i ∧
          1 / 20 ≤ F.gMaxQ i - s.gQ i ∧ 1 / 20 ≤ s.gQ i - F.gMinQ i := by
        fin_cases i <;> norm_num [F, s]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · have hv (k : Fin 3) : |voltResponseVec F α i k| ≤ 1 := by
        rw [voltResponseVec_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          ((Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _).trans ?_)
        have hterm (ℓ : Fin 3) : |F.r ℓ * flowResponseVec F.isTree (rhoP F.isTree α) ℓ k +
            F.x ℓ * flowResponseVec F.isTree (rhoQ F α) ℓ k| ≤ 1 / 50 := by
          refine (abs_add_le _ _).trans ?_; dsimp only [F]
          rw [abs_mul, abs_mul, show |(1 / 100 : ℝ)| = 1 / 100 by norm_num]
          linarith [hfp_abs ℓ k, hfq_abs ℓ k]
        rw [Fin.sum_univ_three]; linarith [hterm 0, hterm 1, hterm 2]
      have hmV := hbd hzG0 hzG_le zero_le_one _ hv
      have hr : 1 / 20 ≤ ((F.vMax i.succ) ^ 2 - s.u i.succ) / 2 ∧
          1 / 20 ≤ (s.u i.succ - (F.vMin i.succ) ^ 2) / 2 := by fin_cases i <;> norm_num [F, s]
      exact ⟨by linarith, by linarith⟩
    · have hpf (k : Fin 3) : |polyFlowResponseVec F diamondFlowPolygon α ℓ c k| ≤ 2 := by
        rw [polyFlowResponseVec_apply]; refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
        have hγ : |diamondFlowPolygon.γP c| = 1 ∧ |diamondFlowPolygon.γQ c| = 1 := by
          fin_cases c <;> rw [diamondFlowPolygon_def] <;> norm_num
        rw [hγ.1, hγ.2]; linarith [hfp_abs ℓ k, hfq_abs ℓ k]
      have hmF := hbd hzF0 hzF_le zero_le_two _ hpf
      have hr : 2 / 25 ≤ -diamondFlowPolygon.γP c * s.fP ℓ - diamondFlowPolygon.γQ c * s.fQ ℓ -
          diamondFlowPolygon.γS c * F.fMax ℓ := by
        fin_cases ℓ <;> fin_cases c <;> rw [diamondFlowPolygon_def] <;> norm_num [F, s]
      linarith
  have hcc := hcc_of_le σ (fun k ↦ (hσ_pos k).le) hσ_le
  have hcc_hat := hcc_of_le σHat (fun k ↦ by fin_cases k <;> simp [σHat, (hσ_pos _).le])
    (fun k ↦ by fin_cases k <;> dsimp [σHat] <;> linarith [hσ_le 1, hσ_le 2])
  have hhat_lt : (∑ ℓ : Fin 3, (σHat ℓ) ^ 2) < ∑ ℓ : Fin 3, (σ ℓ) ^ 2 := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    change 0 ^ 2 + (σ 1) ^ 2 + (σ 2) ^ 2 < (σ 0) ^ 2 + (σ 1) ^ 2 + (σ 2) ^ 2
    nlinarith [sq_pos_of_pos (hσ_pos 0)]
  let tToV := fun ℓ ↦ ‖WithLp.toLp 2 (fun k ↦ flowResponseVec F.isTree (rhoP F.isTree α) ℓ k * σ k)‖
  let tTaV :=
    fun ℓ ↦ ‖WithLp.toLp 2 (fun k ↦ flowResponseVec F.isTree (rhoP F.isTree α) ℓ k * σHat k)‖
  let τTaV : Fin 3 → ℝ := fun ℓ ↦ |tTaV ℓ - σ ℓ|
  let σc : ℝ := ‖WithLp.toLp 2 (fun k ↦ costResponseVec F α k * σ k)‖
  have hstd_hat (ℓ : Fin 3) : σ ℓ ≤ √(Var[fun ξ ↦ randFlowP F.isTree s α ξ.ofLp ℓ;
      ChanceConstrained.diagonalGaussianMeasure σHat]) := by
    rw [sqrt_variance_randFlowP_diagonalGaussianMeasure]; fin_cases ℓ
    · have h10 : (1 : Fin 3) ∈ subtreeLines F.isTree 0 := by
        rw [mem_subtreeLines_iff]; have := isTreeAncestor_lineParent F.isTree 1; rwa [hl1] at this
      rw [PiLp.norm_eq_of_L2]
      have h1 := Finset.single_le_sum (f := fun k : Fin 3 ↦
        ‖flowResponseVec F.isTree (rhoP F.isTree α) 0 k * σHat k‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 1)
      dsimp only [α] at h1
      rw [flowResponseVec_rhoP_substationPolicy, ite_eq_left_iff.mpr fun h ↦ absurd h10 h,
        show σHat 1 = σ 0 from hσ_eq 1, neg_one_mul, Real.norm_eq_abs, abs_neg, sq_abs] at h1
      exact (Real.sqrt_sq (hσ_pos 0).le).symm.trans_le (Real.sqrt_le_sqrt h1)
    · exact sigma_le_norm_flowResponseVec (isBalancedPolicy_substationPolicy F.isTree)
        (σ := σHat) (ℓ := 1) (hσ_pos 1).le
    · exact sigma_le_norm_flowResponseVec (isBalancedPolicy_substationPolicy F.isTree)
        (σ := σHat) (ℓ := 2) (hσ_pos 2).le
  have hσc_pos : 0 < σc := by
    have hc0 : costResponseVec F α 0 = -1 := by
      have hup0 : (0 : Fin 4) ∈ lineUpstreamNodes F.isTree 0 := zero_mem_lineUpstreamNodes _ _
      have hdn1 : (1 : Fin 4) ∈ lineDownstreamNodes F.isTree 0 := succ_mem_lineDownstreamNodes _ 0
      have hnot_up1 : (1 : Fin 4) ∉ lineUpstreamNodes F.isTree 0 := by
        rw [mem_lineUpstreamNodes_iff]; simp
      rw [costResponseVec_apply, Fin.sum_univ_four]
      simp [α, rhoP_apply, topologyMatrix_apply, substationPolicy_apply, hup0, hdn1, hnot_up1, F]
      norm_num
    dsimp only [σc]; rw [PiLp.norm_eq_of_L2]
    have h0_le := Finset.single_le_sum (f := fun k : Fin 3 ↦ ‖costResponseVec F α k * σ k‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ 0)
    rw [hc0, neg_one_mul, Real.norm_eq_abs, abs_neg, sq_abs] at h0_le
    exact Real.sqrt_pos.mpr ((sq_pos_of_pos (hσ_pos 0)).trans_le h0_le)
  refine ⟨F, dP, dQ, β, σHat, s, α, tToV, tTaV, τTaV, σc, hl0, hl1, hl2,
    fun ℓ ↦ ⟨by norm_num [F], by norm_num [F], by norm_num [F], by norm_num [β], hσ_pos ℓ⟩,
    fun _ ↦ rfl, hdopf, (isProbCCOPFFeasible_iff_isCCOPFFeasible F diamondFlowPolygon dP dQ σ
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ _ _).mpr hcc,
    hcc, ⟨hcc, fun _ ↦ le_rfl⟩, hhat_lt, ⟨hhat_lt.le, hcc_hat, fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩,
    hstd_hat, hσc_pos, ⟨hcc, le_rfl⟩, ?_⟩
  rw [integral_dopfCost_randGenP, rvExpectedShortfall_dopfCost_randGenP F σ s α
    ⟨by norm_num, by norm_num⟩, cvarObjective_eq, cvarFactor_apply]; ring
end JointBranchingNonVacuity
end Papers.arxiv_2004_03921
end
