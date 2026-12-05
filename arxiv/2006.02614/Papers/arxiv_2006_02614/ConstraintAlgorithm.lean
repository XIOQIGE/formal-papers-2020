module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achilles D. Speliotopoulos, "Constrained
   Dynamics: Generalized Lie Symmetries, Singular Lagrangians, and the Passage to Hamiltonian
   Mechanics", arXiv:2006.02614 (v1), https://arxiv.org/abs/2006.02614, DOI:
   https://doi.org/10.1088/2399-6528/ab923c. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2006_02614.ConstraintStep

import TauCeti.Analysis.Normed.Module.FiniteDimension

/-!
# Constraint Algorithm for Second-Order Euler–Lagrange Vector Fields

Formalization of the iterative constraint algorithm and finite-termination analysis of
Section III.G (`\label{&StabC}`) of `arXiv:2006.02614v1`: constraint locus `P_L^{[k]}`, covector
differential span and rank `I_k`, the `2 * finrank ℝ E` rank bound, finite termination at
`n_F ≤ 2 * finrank ℝ E`, SOELVF and constraint preservation at termination, and a non-vacuous
three-step singular Lagrangian witness, under standard Lean axioms.

## Main declarations

- **Constraint locus and covector rank**: `constraintLocus`, `constraintLocus_def`,
  `mem_constraintLocus_iff`, `constraintLocus_antitone`, `constraintCovectorSpan`,
  `constraintCovectorSpan_def`, `constraintCovectorSpan_mono`, `constraintCovectorRank`,
  `constraintCovectorRank_def`, `constraintCovectorRank_mono`, `constraintCovectorRank_le`,
  `constraintCovectorSpan_eq_top_of_rank_eq`, `fderiv_mem_constraintCovectorSpan_of_rank_eq`.
- **Iterative execution, finite termination, and preservation**: `exists_termination_step_le`,
  `IsConstraintAlgorithmRunOn`, `isConstraintAlgorithmRunOn_def`, `isConstraintAlgorithmRunOn_iff`,
  `IsInitialConstraintStageOn`, `isInitialConstraintStageOn_def`, `isInitialConstraintStageOn_iff`,
  `isInitialConstraintStageOn_of_firstOrder`, `constraintLocus_firstOrder_eq`,
  `constraintAlgorithm_stage_invariant`, `constraintAlgorithm_rank_mono`,
  `constraintAlgorithm_terminates`, `constraintAlgorithm_resolvedMultipliers_inv`,
  `constraintAlgorithm_soelvf_preservation`.
- **Non-vacuous three-step witness**: `threeStepSingularLagrangian_witness`.

## Source correspondence

Corresponds to `arXiv:2006.02614v1`
(`CombConDyn_JOPC_PublishedVersion_20200519.tex`, Section III.G,
`\label{&StabC}`, lines 1730–1807):
- Covector span, differential rank `I_k`, and `I_k ≤ 2 D` rank bound: `constraintCovectorSpan`,
  `constraintCovectorRank`, `constraintCovectorRank_le`, `constraintCovectorSpan_eq_top_of_rank_eq`.
- Iterative execution, rank monotonicity, finite termination `n_F ≤ 2D`, and SOELVF preservation:
  `IsConstraintAlgorithmRunOn`, `IsInitialConstraintStageOn`,
  `isInitialConstraintStageOn_of_firstOrder`, `constraintLocus_firstOrder_eq`,
  `constraintAlgorithm_stage_invariant`, `constraintAlgorithm_resolvedMultipliers_inv`,
  `exists_termination_step_le`, `constraintAlgorithm_rank_mono`, `constraintAlgorithm_terminates`,
  `constraintAlgorithm_soelvf_preservation`.
- Non-vacuous three-step witness: `threeStepSingularLagrangian_witness`.

## Formalization notes

None for the iterative termination and invariant proofs formalized in this module.
-/

public section

namespace Papers.arxiv_2006_02614

open Filter Set TauCeti ContinuousLinearMap
open scoped Topology ContDiff Matrix

/-! ### 1. Iterative constraint algorithm, rank bound, termination, and SOELVF preservation -/

section ConstraintLocus
variable {E : Type*}

/-- Constraint locus `P_L^{[k]} = {u ∈ U | ∀ g ∈ C, g u = 0}`. -/
def constraintLocus (U : Set (E × E)) (C : Set (E × E → ℝ)) : Set (E × E) :=
  {u ∈ U | ∀ g ∈ C, g u = 0}

theorem constraintLocus_def (U : Set (E × E)) (C : Set (E × E → ℝ)) :
    constraintLocus U C = {u ∈ U | ∀ g ∈ C, g u = 0} := by rfl

@[simp, grind =]
theorem mem_constraintLocus_iff {U : Set (E × E)} {C : Set (E × E → ℝ)} {u : E × E} :
    u ∈ constraintLocus U C ↔ u ∈ U ∧ ∀ g ∈ C, g u = 0 := Iff.rfl

theorem constraintLocus_antitone {U : Set (E × E)} {C₁ C₂ : Set (E × E → ℝ)} (hC : C₁ ⊆ C₂) :
    constraintLocus U C₂ ⊆ constraintLocus U C₁ := fun _ hu ↦ ⟨hu.1, fun g hg ↦ hu.2 g (hC hg)⟩

end ConstraintLocus

section IterativeAlgorithm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Covector differential span `span {dγ(u) | γ ∈ C}` in `StrongDual ℝ (E × E)`. -/
noncomputable def constraintCovectorSpan (C : Set (E × E → ℝ)) (u : E × E) :
    Submodule ℝ (StrongDual ℝ (E × E)) :=
  Submodule.span ℝ ((fun g : E × E → ℝ ↦ fderiv ℝ g u) '' C)

theorem constraintCovectorSpan_def (C : Set (E × E → ℝ)) (u : E × E) :
    constraintCovectorSpan C u = Submodule.span ℝ ((fun g : E × E → ℝ ↦ fderiv ℝ g u) '' C) := by
  rfl

theorem constraintCovectorSpan_mono {C₁ C₂ : Set (E × E → ℝ)} (hC : C₁ ⊆ C₂) (u : E × E) :
    constraintCovectorSpan C₁ u ≤ constraintCovectorSpan C₂ u :=
  Submodule.span_mono (Set.image_mono hC)

/-- Covector differential rank `I_k(u) = dim (span {dγ(u) | γ ∈ C})`. -/
noncomputable def constraintCovectorRank (C : Set (E × E → ℝ)) (u : E × E) : ℕ :=
  Module.finrank ℝ (constraintCovectorSpan C u)

theorem constraintCovectorRank_def (C : Set (E × E → ℝ)) (u : E × E) :
    constraintCovectorRank C u = Module.finrank ℝ (constraintCovectorSpan C u) := by rfl

theorem constraintCovectorRank_mono [FiniteDimensional ℝ E] {C₁ C₂ : Set (E × E → ℝ)}
    (hC : C₁ ⊆ C₂) (u : E × E) : constraintCovectorRank C₁ u ≤ constraintCovectorRank C₂ u :=
  Submodule.finrank_mono (constraintCovectorSpan_mono hC u)

/-- Fundamental `2 * finrank ℝ E` phase-space differential rank upper bound. -/
theorem constraintCovectorRank_le [FiniteDimensional ℝ E] (C : Set (E × E → ℝ)) (u : E × E) :
    constraintCovectorRank C u ≤ 2 * Module.finrank ℝ E := by
  have h1 := Submodule.finrank_le (constraintCovectorSpan C u)
  have h2 : Module.finrank ℝ (StrongDual ℝ (E × E)) = 2 * Module.finrank ℝ E := by
    rw [ContinuousLinearMap.dual_finrank_eq, Module.finrank_prod]; ring
  rw [constraintCovectorRank_def]; exact h1.trans_eq h2

/-- When `I_k(u) = 2 * finrank ℝ E`, `constraintCovectorSpan C u = ⊤` (dynamics exhausted). -/
theorem constraintCovectorSpan_eq_top_of_rank_eq [FiniteDimensional ℝ E]
    {C : Set (E × E → ℝ)} {u : E × E}
    (hrank : constraintCovectorRank C u = 2 * Module.finrank ℝ E) :
    constraintCovectorSpan C u = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [ContinuousLinearMap.dual_finrank_eq, Module.finrank_prod, ← two_mul,
    ← constraintCovectorRank_def, hrank]

/-- If `C₁ ⊆ C₂` and `I(C₂) = I(C₁)`, then `dγ(u) ∈ constraintCovectorSpan C₁ u` for `γ ∈ C₂`. -/
theorem fderiv_mem_constraintCovectorSpan_of_rank_eq [FiniteDimensional ℝ E]
    {C₁ C₂ : Set (E × E → ℝ)} (hC : C₁ ⊆ C₂) {u : E × E}
    (hrank : constraintCovectorRank C₂ u = constraintCovectorRank C₁ u) {g : E × E → ℝ}
    (hg : g ∈ C₂) : fderiv ℝ g u ∈ constraintCovectorSpan C₁ u := by
  rw [Submodule.eq_of_le_of_finrank_eq (constraintCovectorSpan_mono hC u) hrank.symm]
  exact Submodule.subset_span ⟨g, hg, rfl⟩

/-- Discrete bounded monotone sequence termination at `n_F ≤ M`. -/
theorem exists_termination_step_le {M : ℕ} {I : ℕ → ℕ} (hmono : ∀ k < M, I k ≤ I (k + 1))
    (hle : ∀ k ≤ M, I k ≤ M) :
    ∃ n_F ≤ M, (I n_F = M ∨ (0 < n_F ∧ I n_F = I (n_F - 1))) ∧
      (∀ k, k + 1 < n_F → I k < I (k + 1)) ∧ ∀ k < n_F, I k < M := by
  classical
  let P : ℕ → Prop := fun n ↦ n ≤ M ∧ (I n = M ∨ (0 < n ∧ I n = I (n - 1)))
  have hex : ∃ n, P n := by
    by_contra hnone
    have hstrict : ∀ k ≤ M, I 0 + k ≤ I k := fun k hk ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        have hkM : k < M := by omega
        have hlt : I k < I (k + 1) := by
          have h1 := hmono k hkM; by_contra hge
          exact hnone ⟨k + 1, by omega, Or.inr ⟨Nat.succ_pos k,
            by simpa using (by omega : I (k + 1) = I k)⟩⟩
        have hih := ih (Nat.le_of_lt hkM); omega
    have hM := hstrict M le_rfl; have hM_le := hle M le_rfl
    exact hnone ⟨M, le_rfl, Or.inl (by omega)⟩
  let n_F := Nat.find hex; have hnF := Nat.find_spec hex
  refine ⟨n_F, hnF.1, hnF.2, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have hle_k := hmono k (by omega); by_contra hge
    exact Nat.find_min hex hk ⟨by omega, Or.inr ⟨Nat.succ_pos k,
      by simpa using (by omega : I (k + 1) = I k)⟩⟩
  · have hle_k := hle k (Nat.le_of_lt (Nat.lt_of_lt_of_le hk hnF.1)); by_contra hge
    exact Nat.find_min hex hk ⟨Nat.le_of_lt (Nat.lt_of_lt_of_le hk hnF.1), Or.inl (by omega)⟩

/-- Valid `K`-step constant-rank execution of the constraint algorithm on `U`. -/
def IsConstraintAlgorithmRunOn (U : Set (E × E)) (st : ℕ → ConstraintStage E) (K : ℕ) : Prop :=
  ∀ k < K, ∃ (r : ℕ)
    (rowSplit : Fin r ⊕ Fin ((st k).activeConstraintCount - r) ≃ Fin (st k).activeConstraintCount)
    (colSplit : Fin r ⊕ Fin ((st k).activeBasisCount - r) ≃ Fin (st k).activeBasisCount),
    HasConstantRankStepOn U (st k) r rowSplit colSplit ∧
      st (k + 1) = (st k).step r rowSplit colSplit

theorem isConstraintAlgorithmRunOn_def (U : Set (E × E)) (st : ℕ → ConstraintStage E) (K : ℕ) :
    IsConstraintAlgorithmRunOn U st K =
      (∀ k < K, ∃ (r : ℕ)
        (rowSplit : Fin r ⊕ Fin ((st k).activeConstraintCount - r) ≃
          Fin (st k).activeConstraintCount)
        (colSplit : Fin r ⊕ Fin ((st k).activeBasisCount - r) ≃ Fin (st k).activeBasisCount),
        HasConstantRankStepOn U (st k) r rowSplit colSplit ∧
          st (k + 1) = (st k).step r rowSplit colSplit) := by rfl

@[simp, grind =]
theorem isConstraintAlgorithmRunOn_iff {U : Set (E × E)} {st : ℕ → ConstraintStage E} {K : ℕ} :
    IsConstraintAlgorithmRunOn U st K ↔
      ∀ k < K, ∃ (r : ℕ)
        (rowSplit : Fin r ⊕ Fin ((st k).activeConstraintCount - r) ≃
          Fin (st k).activeConstraintCount)
        (colSplit : Fin r ⊕ Fin ((st k).activeBasisCount - r) ≃ Fin (st k).activeBasisCount),
        HasConstantRankStepOn U (st k) r rowSplit colSplit ∧
          st (k + 1) = (st k).step r rowSplit colSplit := Iff.rfl

/-- Initial-stage admissibility on `U`. -/
def IsInitialConstraintStageOn (L : E × E → ℝ) (U : Set (E × E))
    (st₀ : ConstraintStage E) : Prop :=
  st₀.constraints = Set.range st₀.activeConstraints ∧
    (∀ i, ContDiffOn ℝ ∞ (st₀.activeConstraints i) U ∧
      IsVertNullInvariantFunOn L U (st₀.activeConstraints i)) ∧
    (∀ j, ContDiffOn ℝ ∞ (st₀.activeBasis j) U ∧
      IsOmegaLBarKerSectionOn L U (st₀.activeBasis j)) ∧
    (ContDiffOn ℝ ∞ st₀.drift U ∧ IsEnergySolutionOn L U st₀.drift ∧
      IsVertNullNormalizerOn L U st₀.drift)

theorem isInitialConstraintStageOn_def (L : E × E → ℝ) (U : Set (E × E))
    (st₀ : ConstraintStage E) :
    IsInitialConstraintStageOn L U st₀ =
      (st₀.constraints = Set.range st₀.activeConstraints ∧
        (∀ i, ContDiffOn ℝ ∞ (st₀.activeConstraints i) U ∧
          IsVertNullInvariantFunOn L U (st₀.activeConstraints i)) ∧
        (∀ j, ContDiffOn ℝ ∞ (st₀.activeBasis j) U ∧
          IsOmegaLBarKerSectionOn L U (st₀.activeBasis j)) ∧
        (ContDiffOn ℝ ∞ st₀.drift U ∧ IsEnergySolutionOn L U st₀.drift ∧
          IsVertNullNormalizerOn L U st₀.drift)) := by rfl

@[simp, grind =]
theorem isInitialConstraintStageOn_iff {L : E × E → ℝ} {U : Set (E × E)}
    {st₀ : ConstraintStage E} :
    IsInitialConstraintStageOn L U st₀ ↔
      st₀.constraints = Set.range st₀.activeConstraints ∧
        (∀ i, ContDiffOn ℝ ∞ (st₀.activeConstraints i) U ∧
          IsVertNullInvariantFunOn L U (st₀.activeConstraints i)) ∧
        (∀ j, ContDiffOn ℝ ∞ (st₀.activeBasis j) U ∧
          IsOmegaLBarKerSectionOn L U (st₀.activeBasis j)) ∧
        (ContDiffOn ℝ ∞ st₀.drift U ∧ IsEnergySolutionOn L U st₀.drift ∧
          IsVertNullNormalizerOn L U st₀.drift) := Iff.rfl

/-- Bridge from Section III.D–E first-order data to `IsInitialConstraintStageOn`. -/
theorem isInitialConstraintStageOn_of_firstOrder [FiniteDimensional ℝ E] {N₀ : ℕ}
    {L : E × E → ℝ} {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ ∞ L U)
    (hrankL : ∀ u ∈ U, ∀ᶠ x in 𝓝 u, Module.finrank ℝ (hessianKer L x) =
      Module.finrank ℝ (hessianKer L u))
    {P : Fin N₀ → E × E → E × E} {Xbar : E × E → E × E}
    (hP_smooth : ∀ j, ContDiffOn ℝ ∞ (P j) U) (hP : ∀ j, IsOmegaLBarKerSectionOn L U (P j))
    (hX_smooth : ContDiffOn ℝ ∞ Xbar U) (hX_sol : IsEnergySolutionOn L U Xbar)
    (hX_norm : IsVertNullNormalizerOn L U Xbar) :
    let γ₁ : Fin N₀ → E × E → ℝ := fun i ↦ firstOrderConstraintFun L (fun x ↦ (P i x).1)
    let st₀ : ConstraintStage E :=
      { activeConstraintCount := N₀, activeBasisCount := N₀, constraints := Set.range γ₁,
        activeConstraints := γ₁, activeBasis := P, drift := Xbar }
    IsInitialConstraintStageOn L U st₀ := by
  intro γ₁ st₀
  have hL3 : ContDiffOn ℝ 3 L U := hL.of_le (by simp)
  refine isInitialConstraintStageOn_iff.mpr
    ⟨rfl, fun i ↦ ⟨?_, ?_⟩, fun j ↦ ⟨hP_smooth j, hP j⟩, ⟨hX_smooth, hX_sol, hX_norm⟩⟩
  · have hE_smooth : ContDiffOn ℝ ∞ (lagrangianLinearEnergy L) U := fun u hu ↦ by
      have hLu := hL.contDiffAt (hU.mem_nhds hu)
      have hp : ContDiffAt ℝ ∞ (fun x : E × E ↦ (linearLegendreMap L x).2) u := by
        rw [show (fun x : E × E ↦ (linearLegendreMap L x).2) =
            fun x : E × E ↦ fderiv ℝ (fun v ↦ L (x.1, v)) x.2 from funext (linearLegendreMap_snd L)]
        exact ContDiffAt.fderiv (m := ∞) (n := ∞) (hLu.comp (u, u.2)
          ((contDiffAt_fst.comp (u, u.2) contDiffAt_fst).prodMk contDiffAt_snd))
          contDiffAt_snd (by simp)
      rw [show lagrangianLinearEnergy L = fun x : E × E ↦ (linearLegendreMap L x).2 x.2 - L x from
        funext (lagrangianLinearEnergy_def L)]
      exact ((hp.clm_apply contDiffAt_snd).sub hLu).contDiffWithinAt
    exact ((hE_smooth.fderiv_of_isOpen hU (by simp)).clm_apply (hP_smooth i)).congr fun u hu ↦ by
      dsimp only [st₀, γ₁]; rw [firstOrderConstraintFun_def]
      exact (fderiv_lagrangianLinearEnergy_apply_omegaLKer
        ((hL3.contDiffAt (hU.mem_nhds hu)).of_le (by norm_num))
        ((isOmegaLBarKerSectionOn_iff.mp (hP i)).2.2.1 u hu)).symm
  · exact isVertNullInvariantFunOn_firstOrderConstraintFun_of_omegaLBarKer hU hL3 hrankL
      ((hP_smooth i).differentiableOn (by simp)) (hP i)

/-- Identification of the initial constraint locus with `firstOrderConstraintSet L U`. -/
theorem constraintLocus_firstOrder_eq {N₀ : ℕ} {L : E × E → ℝ} {U : Set (E × E)}
    {P : Fin N₀ → E × E → E × E} (hker : ∀ u ∈ U, ∀ i, (P i u).1 ∈ hessianKer L u)
    (hspan : ∀ u ∈ U, hessianKer L u ≤ Submodule.span ℝ (Set.range fun i ↦ (P i u).1)) :
    constraintLocus U (Set.range fun i ↦ firstOrderConstraintFun L (fun x ↦ (P i x).1)) =
      firstOrderConstraintSet L U := by
  ext u
  simp only [mem_constraintLocus_iff, mem_firstOrderConstraintSet_iff, Set.mem_range,
    forall_exists_index, forall_apply_eq_imp_iff, firstOrderConstraintFun_def]
  refine and_congr_right fun huU ↦ ⟨fun h c hc ↦ ?_, fun h i ↦ h _ (hker u huU i)⟩
  rcases (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hspan u huU hc) with ⟨a, rfl⟩
  rw [map_sum]; exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, h i, smul_zero]

/-- Stage-by-stage inductive invariants of `IsConstraintAlgorithmRunOn`. -/
theorem constraintAlgorithm_stage_invariant [FiniteDimensional ℝ E] {L : E × E → ℝ}
    {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) (hrankL : ∀ u ∈ U, ∀ᶠ x in 𝓝 u,
      Module.finrank ℝ (hessianKer L x) = Module.finrank ℝ (hessianKer L u))
    {st : ℕ → ConstraintStage E} {K : ℕ}
    (hinit : IsInitialConstraintStageOn L U (st 0)) (hrun : IsConstraintAlgorithmRunOn U st K) :
    ∀ k ≤ K,
      (∀ g ∈ (st k).constraints, ContDiffOn ℝ ∞ g U ∧ IsVertNullInvariantFunOn L U g) ∧
        (∀ i, ContDiffOn ℝ ∞ ((st k).activeConstraints i) U ∧
          IsVertNullInvariantFunOn L U ((st k).activeConstraints i) ∧
          (st k).activeConstraints i ∈ (st k).constraints) ∧
        (∀ m, ContDiffOn ℝ ∞ ((st k).activeBasis m) U ∧
          IsOmegaLBarKerSectionOn L U ((st k).activeBasis m)) ∧
        (ContDiffOn ℝ ∞ (st k).drift U ∧ IsEnergySolutionOn L U (st k).drift ∧
          IsVertNullNormalizerOn L U (st k).drift) ∧
        IsOmegaLBarKerSectionOn L U ((st k).drift - (st 0).drift) ∧
        (st k).activeBasisCount ≤ (st 0).activeBasisCount ∧
        (∀ m, ∀ j < k, ∀ g ∈ (st j).constraints, ∀ u ∈ U,
          fderiv ℝ g u ((st k).activeBasis m u) = 0) ∧
        (∀ j < k, ∀ g ∈ (st j).constraints, ∀ u ∈ constraintLocus U (st k).constraints,
          fderiv ℝ g u ((st k).drift u) = 0) := by
  intro k hk
  induction k with
  | zero =>
    rcases isInitialConstraintStageOn_iff.mp hinit with ⟨h0_eq, h0_γ, h0_P, h0_X⟩
    refine ⟨fun g hg ↦ ?_, fun i ↦ ⟨(h0_γ i).1, (h0_γ i).2, h0_eq ▸ ⟨i, rfl⟩⟩, h0_P, h0_X, ?_,
      le_rfl, fun _ _ hj ↦ absurd hj (Nat.not_lt_zero _),
      fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    · rw [h0_eq] at hg; rcases hg with ⟨i, rfl⟩; exact h0_γ i
    · rw [sub_self]
      exact isOmegaLBarKerSectionOn_iff.mpr ⟨hU, differentiableOn_const 0,
        fun _ _ ↦ Submodule.zero_mem _, fun G _ _ u _ ↦ by
          rw [VectorField.lieBracket, show fderiv ℝ (0 : E × E → E × E) u = 0 from
            (hasFDerivAt_const (𝕜 := ℝ) (0 : E × E) u).fderiv,
            zero_apply, Pi.zero_apply, map_zero, sub_self]; exact Submodule.zero_mem _⟩
  | succ k ih =>
    rcases ih (Nat.le_of_lt hk) with ⟨hk_C, hk_γ, hk_P, hk_X, hk_diff, hk_cnt, hk_P0, hk_X0⟩
    rcases isConstraintAlgorithmRunOn_iff.mp hrun k hk with ⟨r, rowSplit, colSplit, hstep, hnext⟩
    have hstep_γ := fun i ↦ stepNextConstraints_smooth_and_inv hU hL hrankL hstep
      (fun q ↦ (hk_γ q).1) (fun q ↦ (hk_γ q).2.1) (fun m ↦ (hk_P m).1) (fun m ↦ (hk_P m).2)
      hk_X.1 hk_X.2.2 i
    have hstep_P := fun m ↦ stepNextBasis_smooth_and_omegaLBarKer hU hL hrankL hstep
      (fun q ↦ (hk_γ q).1) (fun q ↦ (hk_γ q).2.1) (fun n ↦ (hk_P n).1) (fun n ↦ (hk_P n).2) m
    have hstep_X := stepNextDrift_smooth_and_soelvf hU hL hrankL hstep (fun q ↦ (hk_γ q).1)
      (fun q ↦ (hk_γ q).2.1) (fun m ↦ (hk_P m).1) (fun m ↦ (hk_P m).2)
      hk_X.1 hk_X.2.1 hk_X.2.2
    have hmem_decomp (j : ℕ) (hj : j ≤ k) (g : E × E → ℝ) (hg : g ∈ (st j).constraints) :
        (∃ j' < k, g ∈ (st j').constraints) ∨ ∃ i, g = (st k).activeConstraints i := by
      rcases lt_or_eq_of_le hj with hlt | rfl
      · exact Or.inl ⟨j, hlt, hg⟩
      · rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · rw [(isInitialConstraintStageOn_iff.mp hinit).1] at hg
          rcases hg with ⟨i, rfl⟩; exact Or.inr ⟨i, rfl⟩
        · obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hjpos); subst hk'
          rcases isConstraintAlgorithmRunOn_iff.mp hrun k' (by omega) with ⟨_, _, _, _, hnext'⟩
          have hst : st k'.succ = (st k').step _ _ _ := hnext'
          rw [hst] at hg ⊢
          rcases hg with hg'' | ⟨i, rfl⟩
          · exact Or.inl ⟨k', by omega, hg''⟩
          · exact Or.inr ⟨i, rfl⟩
    rw [hnext]
    refine ⟨?_, fun i ↦ ⟨(hstep_γ i).1, (hstep_γ i).2, Or.inr ⟨i, rfl⟩⟩,
      fun m ↦ ⟨(hstep_P m).1, (hstep_P m).2.1⟩, ⟨hstep_X.1, hstep_X.2.1, hstep_X.2.2.1⟩, ?_,
      (Nat.sub_le _ _).trans hk_cnt, ?_, ?_⟩
    · rintro g (hg | ⟨i, rfl⟩)
      · exact hk_C g hg
      · exact hstep_γ i
    · rw [ConstraintStage.step_drift,
        show stepNextDrift (st k) r rowSplit colSplit - (st 0).drift =
          (stepNextDrift (st k) r rowSplit colSplit - (st k).drift) +
            ((st k).drift - (st 0).drift) from funext fun u ↦ (sub_add_sub_cancel _ _ _).symm]
      exact isOmegaLBarKerSectionOn_add hU
        ((hstep_X.1.differentiableOn (by simp)).sub (hk_X.1.differentiableOn (by simp)))
        ((hk_X.1.differentiableOn (by simp)).sub
          ((isInitialConstraintStageOn_iff.mp hinit).2.2.2.1.differentiableOn (by simp)))
        hstep_X.2.2.2 hk_diff
    · intro (m : Fin ((st k).activeBasisCount - r)) j hj g hg u hu
      rcases hmem_decomp j (Nat.lt_succ_iff.mp hj) g hg with ⟨j', hj', hg'⟩ | ⟨i, rfl⟩
      · change fderiv ℝ g u (stepNextBasis (st k) r rowSplit colSplit m u) = 0
        simp only [stepNextBasis_def, map_sub, map_sum, map_smul, smul_eq_mul]
        rw [hk_P0 (colSplit (Sum.inr m)) j' hj' g hg' u hu, Finset.sum_eq_zero fun p _ ↦ by
          rw [hk_P0 (colSplit (Sum.inl p)) j' hj' g hg' u hu, mul_zero], sub_zero]
      · exact (hstep_P m).2.2 u hu i
    · intro j hj g hg u hu
      rcases hmem_decomp j (Nat.lt_succ_iff.mp hj) g hg with ⟨j', hj', hg'⟩ | ⟨i, rfl⟩
      · simp only [ConstraintStage.step_drift, stepNextDrift_def, map_add, map_sum, map_smul,
          smul_eq_mul]
        rw [hk_X0 j' hj' g hg' u (constraintLocus_antitone Set.subset_union_left hu),
          Finset.sum_eq_zero fun p _ ↦ by
            rw [hk_P0 (colSplit (Sum.inl p)) j' hj' g hg' u hu.1, mul_zero], add_zero]
      · simpa using stepNext_stabilizes_prev_constraints hstep (fun q ↦ (hk_γ q).2.1)
          (u_rem := 0) (G₀ := 0) (isVertNullSectionOn_iff.mpr fun _ _ ↦ Submodule.zero_mem _)
          hu.1 (fun i' ↦ hu.2 _ (Or.inr ⟨i', rfl⟩)) i

private theorem constraints_subset_of_le {U : Set (E × E)} {st : ℕ → ConstraintStage E} {K : ℕ}
    (hrun : IsConstraintAlgorithmRunOn U st K) :
    ∀ {j k}, j ≤ k → k ≤ K → (st j).constraints ⊆ (st k).constraints := by
  intro j k hjk hk
  induction k with
  | zero => rw [Nat.le_zero.mp hjk]
  | succ k' ih =>
    rcases Nat.lt_or_eq_of_le hjk with hlt | rfl
    · rcases isConstraintAlgorithmRunOn_iff.mp hrun k' hk with ⟨_, _, _, _, hnext⟩
      exact (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_lt hk)).trans
        (by rw [hnext]; exact Set.subset_union_left)
    · exact Subset.rfl

/-- Monotonicity of differential rank `I_k` and antotonicity of active basis count `N_0^{[k]}`. -/
theorem constraintAlgorithm_rank_mono [FiniteDimensional ℝ E] {U : Set (E × E)}
    {st : ℕ → ConstraintStage E} {K : ℕ} (hrun : IsConstraintAlgorithmRunOn U st K) :
    ∀ k < K, ∀ u : E × E,
      constraintCovectorRank (st k).constraints u ≤
        constraintCovectorRank (st (k + 1)).constraints u ∧
        (st (k + 1)).activeBasisCount ≤ (st k).activeBasisCount := fun k hk u ↦ by
  rcases isConstraintAlgorithmRunOn_iff.mp hrun k hk with ⟨_, _, _, _, hnext⟩
  exact ⟨constraintCovectorRank_mono (by rw [hnext]; exact Set.subset_union_left) u,
    by rw [hnext]; exact Nat.sub_le _ _⟩

/-- Finite termination of the constraint algorithm at `n_F ≤ 2 * Module.finrank ℝ E`. -/
theorem constraintAlgorithm_terminates [FiniteDimensional ℝ E] {U : Set (E × E)}
    {st : ℕ → ConstraintStage E}
    (hrun : IsConstraintAlgorithmRunOn U st (2 * Module.finrank ℝ E)) (u : E × E) :
    ∃ n_F ≤ 2 * Module.finrank ℝ E,
      (constraintCovectorRank (st n_F).constraints u = 2 * Module.finrank ℝ E ∨
        (0 < n_F ∧
          constraintCovectorRank (st n_F).constraints u =
            constraintCovectorRank (st (n_F - 1)).constraints u)) ∧
      (∀ k, k + 1 < n_F → constraintCovectorRank (st k).constraints u <
        constraintCovectorRank (st (k + 1)).constraints u) ∧
      ∀ k < n_F, constraintCovectorRank (st k).constraints u < 2 * Module.finrank ℝ E :=
  exists_termination_step_le (M := 2 * Module.finrank ℝ E)
    (fun k hk ↦ (constraintAlgorithm_rank_mono hrun k hk u).1)
    (fun _ _ ↦ constraintCovectorRank_le _ u)

/-- Vertical-null invariance of all resolved multipliers generated at each step `< K`. -/
theorem constraintAlgorithm_resolvedMultipliers_inv [FiniteDimensional ℝ E] {L : E × E → ℝ}
    {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) (hrankL : ∀ u ∈ U, ∀ᶠ x in 𝓝 u,
      Module.finrank ℝ (hessianKer L x) = Module.finrank ℝ (hessianKer L u))
    {st : ℕ → ConstraintStage E} {K : ℕ}
    (hinit : IsInitialConstraintStageOn L U (st 0)) (hrun : IsConstraintAlgorithmRunOn U st K) :
    ∀ k < K, ∀ (r : ℕ)
      (rowSplit : Fin r ⊕ Fin ((st k).activeConstraintCount - r) ≃
        Fin (st k).activeConstraintCount)
      (colSplit : Fin r ⊕ Fin ((st k).activeBasisCount - r) ≃ Fin (st k).activeBasisCount),
      HasConstantRankStepOn U (st k) r rowSplit colSplit → ∀ p : Fin r,
        ContDiffOn ℝ ∞ (stepResolvedMultipliers (st k) r rowSplit colSplit p) U ∧
          IsVertNullInvariantFunOn L U (stepResolvedMultipliers (st k) r rowSplit colSplit p) :=
  fun k hk _ _ _ hstep p ↦ by
    rcases constraintAlgorithm_stage_invariant hU hL hrankL hinit hrun k (Nat.le_of_lt hk) with
      ⟨_, hk_γ, hk_P, hk_X, _⟩
    exact stepResolvedMultipliers_smooth_and_inv hU hL hrankL hstep (fun i ↦ (hk_γ i).1)
      (fun i ↦ (hk_γ i).2.1) (fun m ↦ (hk_P m).1) (fun m ↦ (hk_P m).2) hk_X.1 hk_X.2.2 p

/-- Complete SOELVF and constraint preservation at every stage `k ≤ K`. -/
theorem constraintAlgorithm_soelvf_preservation [FiniteDimensional ℝ E] {L : E × E → ℝ}
    {U : Set (E × E)} (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U) (hrankL : ∀ u ∈ U, ∀ᶠ x in 𝓝 u,
      Module.finrank ℝ (hessianKer L x) = Module.finrank ℝ (hessianKer L u))
    {st : ℕ → ConstraintStage E} {K : ℕ}
    (hinit : IsInitialConstraintStageOn L U (st 0)) (hrun : IsConstraintAlgorithmRunOn U st K)
    {k : ℕ} (hk : k ≤ K) {u_rem : Fin (st k).activeBasisCount → E × E → ℝ}
    {G₀ : E × E → E × E} (hu_diff : ∀ m, DifferentiableOn ℝ (u_rem m) U)
    (hu_inv : ∀ m, IsVertNullInvariantFunOn L U (u_rem m))
    (hG₀_diff : DifferentiableOn ℝ G₀ U) (hG₀ : IsVertNullSectionOn L U G₀) :
    let X_EL := (st k).drift +
      (fun x ↦ ∑ m : Fin (st k).activeBasisCount, u_rem m x • (st k).activeBasis m x) + G₀
    (∀ g ∈ (st k).constraints, IsVertNullInvariantFunOn L U g) ∧
      IsOmegaLBarKerSectionOn L U ((st k).drift - (st 0).drift) ∧
      (IsEnergySolutionOn L U X_EL ∧ IsVertNullNormalizerOn L U X_EL ∧
        IsEulerLagrangeEnergySolutionOn L U X_EL) ∧
      (∀ j < k, ∀ g ∈ (st j).constraints, ∀ u ∈ constraintLocus U (st k).constraints,
        fderiv ℝ g u (X_EL u) = 0) ∧
      (∀ u ∈ constraintLocus U (st k).constraints, 0 < k →
        constraintCovectorRank (st k).constraints u =
          constraintCovectorRank (st (k - 1)).constraints u →
        ∀ g ∈ (st k).constraints, fderiv ℝ g u (X_EL u) = 0) := by
  intro X_EL
  rcases constraintAlgorithm_stage_invariant hU hL hrankL hinit hrun k hk with
    ⟨hk_C, _, hk_P, hk_X, hk_diff, _, hk_P0, hk_X0⟩
  have hsoelvf := isEnergySolutionOn_and_isVertNullNormalizerOn_soelvf hU hL
    (hk_X.1.differentiableOn (by simp)) hk_X.2.1 hk_X.2.2
    (fun m ↦ (hk_P m).1.differentiableOn (by simp)) (fun m ↦ (hk_P m).2)
    hu_diff hu_inv hG₀_diff hG₀
  have hprev : ∀ j < k, ∀ g ∈ (st j).constraints, ∀ u ∈ constraintLocus U (st k).constraints,
      fderiv ℝ g u (X_EL u) = 0 := fun j hj g hg u hu ↦ by
    have hG0 := (isVertNullInvariantFunOn_iff.mp
      (hk_C g (constraints_subset_of_le hrun (Nat.le_of_lt hj) hk hg)).2).2.2
      u hu.1 (G₀ u) (isVertNullSectionOn_iff.mp hG₀ u hu.1)
    change fderiv ℝ g u (((st k).drift u +
      ∑ m : Fin (st k).activeBasisCount, u_rem m u • (st k).activeBasis m u) + G₀ u) = 0
    rw [map_add, hG0, add_zero, map_add, map_sum, hk_X0 j hj g hg u hu, zero_add]
    exact Finset.sum_eq_zero fun m _ ↦ by
      rw [map_smul, smul_eq_mul, hk_P0 m j hj g hg u hu.1, mul_zero]
  refine ⟨fun g hg ↦ (hk_C g hg).2, hk_diff, hsoelvf, hprev, ?_⟩
  intro u hu hk_pos hrank_eq g hg
  have hk_prev : k - 1 < k := Nat.pred_lt (Nat.ne_of_gt hk_pos)
  have hsub : (st (k - 1)).constraints ⊆ (st k).constraints := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk_pos)
    rcases isConstraintAlgorithmRunOn_iff.mp hrun k' hk with ⟨_, _, _, _, hnext⟩
    rw [Nat.succ_sub_one, hnext]; exact Set.subset_union_left
  have hmem := fderiv_mem_constraintCovectorSpan_of_rank_eq hsub hrank_eq hg
  have hspan_le : constraintCovectorSpan (st (k - 1)).constraints u ≤
      LinearMap.ker (ContinuousLinearMap.apply ℝ ℝ (X_EL u)).toLinearMap := by
    rw [constraintCovectorSpan_def, Submodule.span_le]
    rintro _ ⟨h, hh, rfl⟩; exact hprev (k - 1) hk_prev h hh u hu
  exact hspan_le hmem

end IterativeAlgorithm

/-! ### 2. Concrete three-step singular Lagrangian non-vacuity witness -/

section NonVacuityWitness

private def zeroPivotEquiv (n : ℕ) : Fin 0 ⊕ Fin (n - 0) ≃ Fin n where
  toFun := Sum.elim Fin.elim0 id
  invFun := Sum.inr
  left_inv := by rintro (i | i) <;> [exact i.elim0; rfl]
  right_inv _ := rfl

private def onePivotEquiv : Fin 1 ⊕ Fin (1 - 1) ≃ Fin 1 where
  toFun := Sum.elim id Fin.elim0
  invFun := Sum.inl
  left_inv := by rintro (i | i) <;> [rfl; exact i.elim0]
  right_inv _ := rfl

private def onePivotEquivOfEq {n : ℕ} (hn : n = 1) : Fin 1 ⊕ Fin (n - 1) ≃ Fin n := by
  subst hn; exact onePivotEquiv

private theorem rank_const_neg_one {m n : ℕ} (hm : m = 1) (hn : n = 1) :
    (Matrix.of (fun (_ : Fin m) (_ : Fin n) ↦ (-1 : ℝ))).rank = 1 := by
  subst hm hn
  have hli : LinearIndependent ℝ (Matrix.of (fun (_ : Fin 1) (_ : Fin 1) ↦ (-1 : ℝ))).row := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    fin_cases i; simpa [Finset.sum_apply] using congr_fun hc 0
  exact hli.rank_matrix.trans (by simp)

private theorem range_const_of_eq_one {n : ℕ} (hn : n = 1) {α : Type*} (f : Fin n → α) (a : α)
    (hf : ∀ i, f i = a) : Set.range f = {a} := by
  rw [funext hf]; exact @Set.range_const _ _ ⟨⟨0, hn ▸ Nat.zero_lt_one⟩⟩ a

private noncomputable def threeStepLagrangian (u : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  (1 / 2 : ℝ) * u.2.1 ^ 2 + u.1.1 * u.1.2

private def threeStepP0 (_ : (ℝ × ℝ) × (ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) := ((0, 1), (0, 0))

private def threeStepXbar0 (u : (ℝ × ℝ) × (ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) := ((u.2.1, 0), (u.1.2, 0))

private noncomputable abbrev threeStepSt0 : ConstraintStage (ℝ × ℝ) :=
  let γ₁ := firstOrderConstraintFun threeStepLagrangian (fun x ↦ (threeStepP0 x).1)
  { activeConstraintCount := 1, activeBasisCount := 1,
    constraints := Set.range (fun _ : Fin 1 ↦ γ₁),
    activeConstraints := fun _ ↦ γ₁, activeBasis := fun _ ↦ threeStepP0, drift := threeStepXbar0 }

private noncomputable abbrev threeStepSt1 : ConstraintStage (ℝ × ℝ) :=
  threeStepSt0.step 0 (zeroPivotEquiv 1) (zeroPivotEquiv 1)

private noncomputable abbrev threeStepSt2 : ConstraintStage (ℝ × ℝ) :=
  threeStepSt1.step 0 (zeroPivotEquiv threeStepSt1.activeConstraintCount)
    (zeroPivotEquiv threeStepSt1.activeBasisCount)

private noncomputable abbrev threeStepSt3 : ConstraintStage (ℝ × ℝ) :=
  threeStepSt2.step 1 (onePivotEquivOfEq rfl) (onePivotEquivOfEq rfl)

private noncomputable def threeStepStage : ℕ → ConstraintStage (ℝ × ℝ)
  | 0 => threeStepSt0
  | 1 => threeStepSt1
  | 2 => threeStepSt2
  | 3 => threeStepSt3
  | _ + 4 => threeStepSt3.step 0 (zeroPivotEquiv 0) (zeroPivotEquiv 0)

private noncomputable def threeStepDq1 : StrongDual ℝ ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))

private noncomputable def threeStepDq2 : StrongDual ℝ ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))

private noncomputable def threeStepDv1 : StrongDual ℝ ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))

private theorem threeStep_legendre_snd (u : (ℝ × ℝ) × (ℝ × ℝ)) :
    (linearLegendreMap threeStepLagrangian u).2 = u.2.1 • ContinuousLinearMap.fst ℝ ℝ ℝ := by
  have heq : (fun v : ℝ × ℝ ↦ threeStepLagrangian (u.1, v)) =
      fun v : ℝ × ℝ ↦ (1 / 2 : ℝ) * (v.1 * v.1) + u.1.1 * u.1.2 :=
    funext fun v ↦ by simp [threeStepLagrangian, sq]
  have hd : HasFDerivAt (fun v : ℝ × ℝ ↦ (1 / 2 : ℝ) * (v.1 * v.1) + u.1.1 * u.1.2)
      (u.2.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) u.2 :=
    (((hasFDerivAt_fst.mul hasFDerivAt_fst).const_mul (1 / 2 : ℝ)).add_const
      (u.1.1 * u.1.2)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
      simp only [smul_apply, add_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]; ring)
  rw [linearLegendreMap_snd, heq, hd.fderiv]

private theorem threeStep_hessian (u : (ℝ × ℝ) × (ℝ × ℝ)) (w₁ w₂ : ℝ × ℝ) :
    lagrangianHessian threeStepLagrangian u w₁ w₂ = w₁.1 * w₂.1 := by
  let T : (ℝ × ℝ) →L[ℝ] StrongDual ℝ (ℝ × ℝ) :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ)).comp
      (ContinuousLinearMap.fst ℝ ℝ ℝ)
  rw [lagrangianHessian_def, show (fun v ↦ (linearLegendreMap threeStepLagrangian (u.1, v)).2) =
    T from funext fun v ↦ threeStep_legendre_snd _, T.fderiv]; simp [T]

private theorem threeStep_ker (u : (ℝ × ℝ) × (ℝ × ℝ)) :
    hessianKer threeStepLagrangian u = ℝ ∙ ((0 : ℝ), (1 : ℝ)) := by
  ext ⟨z₁, z₂⟩
  simp only [mem_hessianKer_iff, ContinuousLinearMap.ext_iff, zero_apply, threeStep_hessian,
    Submodule.mem_span_singleton, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk.injEq]
  exact ⟨fun h ↦ ⟨z₂, by simpa using (h (1, 0)).symm, rfl⟩, fun ⟨c, hc₁, _⟩ w ↦ by simp [← hc₁]⟩

private theorem threeStep_mixedDeriv (u : (ℝ × ℝ) × (ℝ × ℝ)) :
    lagrangianMixedDeriv threeStepLagrangian u = 0 := by
  rw [lagrangianMixedDeriv_def,
    show (fun q ↦ (linearLegendreMap threeStepLagrangian (q, u.2)).2) =
      fun _ ↦ u.2.1 • ContinuousLinearMap.fst ℝ ℝ ℝ from funext fun q ↦ threeStep_legendre_snd _,
    (hasFDerivAt_const (𝕜 := ℝ) (u.2.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) u.1).fderiv]

private theorem threeStep_force (u : (ℝ × ℝ) × (ℝ × ℝ)) (δq : ℝ × ℝ) :
    solvfForceForm threeStepLagrangian u δq = -(u.1.2 * δq.1 + u.1.1 * δq.2) := by
  have hE (x : (ℝ × ℝ) × (ℝ × ℝ)) :
      lagrangianLinearEnergy threeStepLagrangian x = (1 / 2 : ℝ) * x.2.1 ^ 2 - x.1.1 * x.1.2 := by
    rw [lagrangianLinearEnergy_def, threeStep_legendre_snd, smul_apply,
      ContinuousLinearMap.coe_fst', smul_eq_mul]
    dsimp [threeStepLagrangian]; ring
  have hd : HasFDerivAt (fun q : ℝ × ℝ ↦ lagrangianLinearEnergy threeStepLagrangian (q, u.2))
      (-u.1.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + (-u.1.1) • ContinuousLinearMap.snd ℝ ℝ ℝ) u.1 := by
    simp_rw [hE]
    refine ((hasFDerivAt_const ((1 / 2 : ℝ) * u.2.1 ^ 2) u.1).sub
      (hasFDerivAt_fst.mul hasFDerivAt_snd)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ by simp)
  rw [solvfForceForm_apply, hd.fderiv, lagrangianForceBilin_apply, threeStep_mixedDeriv]; simp; ring

private theorem threeStep_initial_data :
    ContDiff ℝ ∞ threeStepLagrangian ∧
      (∀ u ∈ Set.univ, ∀ᶠ x in 𝓝 u, Module.finrank ℝ (hessianKer threeStepLagrangian x) =
        Module.finrank ℝ (hessianKer threeStepLagrangian u)) ∧
      IsInitialConstraintStageOn threeStepLagrangian Set.univ (threeStepStage 0) := by
  have hL_smooth : ContDiff ℝ ∞ threeStepLagrangian :=
    (contDiff_const.mul ((contDiff_fst.comp contDiff_snd).pow 2)).add
      ((contDiff_fst.comp contDiff_fst).mul (contDiff_snd.comp contDiff_fst))
  have hrankL : ∀ u ∈ Set.univ, ∀ᶠ x in 𝓝 u,
      Module.finrank ℝ (hessianKer threeStepLagrangian x) =
        Module.finrank ℝ (hessianKer threeStepLagrangian u) :=
    fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ by rw [threeStep_ker, threeStep_ker]
  have hP_bar : IsOmegaLBarKerSectionOn threeStepLagrangian Set.univ threeStepP0 := by
    refine isOmegaLBarKerSectionOn_iff.mpr
      ⟨isOpen_univ, differentiableOn_const _, fun u _ ↦ ?_, fun G hG_diff hG u _ ↦ ?_⟩
    · refine (mem_omegaLKer_iff (hL_smooth.contDiffAt.of_le (by simp))).mpr
        ⟨by rw [threeStep_ker]; exact Submodule.subset_span rfl,
         fun w ↦ by simp [threeStepP0, lagrangianForceBilin_apply, threeStep_mixedDeriv,
           threeStep_hessian]⟩
    · rw [mem_vertSubspace_iff, show threeStepP0 = fun _ ↦ (((0 : ℝ), (1 : ℝ)), ((0 : ℝ), (0 : ℝ)))
        from rfl, fst_lieBracket_of_vert isOpen_univ (mem_univ u)
        (hG_diff.differentiableAt (isOpen_univ.mem_nhds (mem_univ u))) (differentiableAt_const _)
        (fun x _ ↦ (mem_vertNullSubspace_iff.mp (isVertNullSectionOn_iff.mp hG x (mem_univ x))).1),
        (hasFDerivAt_const (𝕜 := ℝ) ((0 : ℝ), (1 : ℝ)) u).fderiv, zero_apply]
  have hXbar_smooth : ContDiffOn ℝ ∞ threeStepXbar0 Set.univ :=
    (((contDiff_fst.comp contDiff_snd).prodMk contDiff_const).prodMk
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_const)).contDiffOn
  have hXbar_sol : IsEnergySolutionOn threeStepLagrangian Set.univ threeStepXbar0 :=
    isEnergySolutionOn_iff.mpr fun u hu ↦ by
      have hu1 : u.1.1 = 0 := by
        have h0 := (mem_firstOrderConstraintSet_iff.mp hu).2 (0, 1)
          (by rw [threeStep_ker]; exact Submodule.subset_span rfl)
        rw [threeStep_force] at h0; linarith
      have hXL : constraintOneForm threeStepLagrangian (fun x ↦ (x.2, (x.1.2, 0))) u = 0 := by
        rw [constraintOneForm_eq_zero_iff_solvf (hL_smooth.contDiffAt.of_le (by simp)) rfl]
        intro δq; rw [omegaMqFlat_apply, threeStep_hessian, threeStep_force, hu1]; ring
      have hK : (-u.2.2) • threeStepP0 u ∈ omegaLKer threeStepLagrangian u :=
        Submodule.smul_mem _ _ ((isOmegaLBarKerSectionOn_iff.mp hP_bar).2.2.1 u (mem_univ u))
      rw [show threeStepXbar0 = (fun x ↦ (x.2, (x.1.2, 0))) + fun x ↦ (-x.2.2) • threeStepP0 x from
        funext fun x ↦ by ext <;> simp [threeStepXbar0, threeStepP0],
        constraintOneForm_add_omegaLKer hK, hXL]
  have hXbar_norm : IsVertNullNormalizerOn threeStepLagrangian Set.univ threeStepXbar0 := by
    refine isVertNullNormalizerOn_iff.mpr
      ⟨isOpen_univ, hXbar_smooth.differentiableOn (by simp), fun G hG_diff hG u _ ↦ ?_⟩
    have hGu := hG_diff.differentiableAt (isOpen_univ.mem_nhds (mem_univ u))
    let TX : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) :=
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ _ _)).prod 0).prod
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ _ _)).prod 0)
    have hfX : fderiv ℝ threeStepXbar0 u (G u) = 0 := by
      rcases mem_vertNullSubspace_iff.mp (isVertNullSectionOn_iff.mp hG u (mem_univ u)) with
        ⟨hG1, hG2⟩
      rw [threeStep_ker, Submodule.mem_span_singleton] at hG2; rcases hG2 with ⟨c, hc⟩
      rw [show threeStepXbar0 = TX from funext fun x ↦ by ext <;> simp [threeStepXbar0, TX],
        TX.fderiv, show G u = ((0, 0), c • (0, 1)) from Prod.ext hG1 hc.symm]
      ext <;> simp [TX]
    have hfG1 : (fderiv ℝ G u (threeStepXbar0 u)).1 = 0 := by
      have h0 : fderiv ℝ (fun x ↦ (G x).1) u = 0 := by
        rw [show (fun x ↦ (G x).1) = fun _ ↦ ((0 : ℝ), (0 : ℝ)) from funext fun x ↦
          (mem_vertNullSubspace_iff.mp (isVertNullSectionOn_iff.mp hG x (mem_univ x))).1,
          (hasFDerivAt_const (𝕜 := ℝ) ((0 : ℝ), (0 : ℝ)) u).fderiv]
      simpa using congr_arg (fun T ↦ T (threeStepXbar0 u)) (((ContinuousLinearMap.fst ℝ (ℝ × ℝ)
        (ℝ × ℝ)).hasFDerivAt.comp u hGu.hasFDerivAt).fderiv.symm.trans h0)
    have hfG21 : (fderiv ℝ G u (threeStepXbar0 u)).2.1 = 0 := by
      have h0 : fderiv ℝ (fun x ↦ (G x).2.1) u = 0 := by
        rw [show (fun x ↦ (G x).2.1) = fun _ ↦ (0 : ℝ) from funext fun x ↦ by
          have hx := (mem_vertNullSubspace_iff.mp (isVertNullSectionOn_iff.mp hG x (mem_univ x))).2
          rw [threeStep_ker, Submodule.mem_span_singleton] at hx; rcases hx with ⟨c, hc⟩
          simpa using (Prod.ext_iff.mp hc).1.symm, (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) u).fderiv]
      simpa [threeStepDv1] using congr_arg (fun T ↦ T (threeStepXbar0 u))
        ((threeStepDv1.hasFDerivAt.comp u hGu.hasFDerivAt).fderiv.symm.trans h0)
    rw [VectorField.lieBracket, hfX, sub_zero, mem_vertNullSubspace_iff, threeStep_ker,
      Submodule.mem_span_singleton]
    refine ⟨hfG1, (fderiv ℝ G u (threeStepXbar0 u)).2.2, ?_⟩; ext <;> simp [hfG21]
  exact ⟨hL_smooth, hrankL,
    isInitialConstraintStageOn_of_firstOrder isOpen_univ hL_smooth.contDiffOn hrankL
      (fun _ ↦ contDiffOn_const) (fun _ ↦ hP_bar) hXbar_smooth hXbar_sol hXbar_norm⟩

/-- Non-vacuous 3-step witness on `L((q₁, q₂), (v₁, v₂)) = (1/2) v₁² + q₁ * q₂`. -/
theorem threeStepSingularLagrangian_witness :
    ∃ (L : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (st : ℕ → ConstraintStage (ℝ × ℝ)),
      ContDiffOn ℝ 3 L Set.univ ∧
      IsInitialConstraintStageOn L Set.univ (st 0) ∧
      IsConstraintAlgorithmRunOn Set.univ st 4 ∧
      (∀ u : (ℝ × ℝ) × (ℝ × ℝ),
        constraintCovectorRank (st 0).constraints u = 1 ∧
          constraintCovectorRank (st 1).constraints u = 2 ∧
          constraintCovectorRank (st 2).constraints u = 3 ∧
          constraintCovectorRank (st 3).constraints u = 3) ∧
      ((0, 0), (0, 0)) ∈ constraintLocus Set.univ (st 3).constraints ∧
      IsEulerLagrangeEnergySolutionOn L Set.univ (st 3).drift ∧
      ∀ u ∈ constraintLocus Set.univ (st 3).constraints, ∀ g ∈ (st 3).constraints,
        fderiv ℝ g u ((st 3).drift u) = 0 := by
  obtain ⟨hL_smooth, hrankL, hinit⟩ := threeStep_initial_data
  have h1c : threeStepSt1.activeConstraintCount = 1 := rfl
  have h2c : threeStepSt2.activeConstraintCount = 1 := rfl
  have h2b : threeStepSt2.activeBasisCount = 1 := rfl
  have h3c : threeStepSt3.activeConstraintCount = 0 := rfl
  have hdrift1 : threeStepSt1.drift = threeStepXbar0 := funext fun u ↦ by
    refine (stepNextDrift_def threeStepSt0 0 (zeroPivotEquiv 1) (zeroPivotEquiv 1) u).trans ?_
    rw [Fin.sum_univ_zero, add_zero]
  have hγ1_eq (i : Fin threeStepSt0.activeConstraintCount) :
      threeStepSt0.activeConstraints i = ⇑(-threeStepDq1) := funext fun u ↦ by
    change firstOrderConstraintFun threeStepLagrangian (fun x ↦ (threeStepP0 x).1) u = _
    rw [firstOrderConstraintFun_def, threeStep_force]; simp [threeStepP0, threeStepDq1]
  have hγ2_eq (i : Fin threeStepSt1.activeConstraintCount) :
      threeStepSt1.activeConstraints i = ⇑(-threeStepDv1) := funext fun u ↦ by
    refine (stepNextConstraints_def threeStepSt0 0 _ _ i u).trans ?_
    rw [Fin.sum_univ_zero, sub_zero, hγ1_eq _, (-threeStepDq1).fderiv]
    simp [threeStepXbar0, threeStepDq1, threeStepDv1]
  have hγ3_eq (i : Fin threeStepSt2.activeConstraintCount) :
      threeStepSt2.activeConstraints i = ⇑(-threeStepDq2) := funext fun u ↦ by
    refine (stepNextConstraints_def threeStepSt1 0 _ _ i u).trans ?_
    rw [Fin.sum_univ_zero, sub_zero, hdrift1, hγ2_eq _, (-threeStepDv1).fderiv]
    simp [threeStepXbar0, threeStepDv1, threeStepDq2]
  have hP1_eq (j : Fin threeStepSt1.activeBasisCount) :
      threeStepSt1.activeBasis j = threeStepP0 := funext fun u ↦ by
    refine (stepNextBasis_def threeStepSt0 0 _ _ j u).trans ?_
    rw [Fin.sum_univ_zero, sub_zero]
  have hP2_eq (j : Fin threeStepSt2.activeBasisCount) :
      threeStepSt2.activeBasis j = threeStepP0 := funext fun u ↦ by
    refine (stepNextBasis_def threeStepSt1 0 _ _ j u).trans ?_
    rw [Fin.sum_univ_zero, sub_zero]; exact congr_fun (hP1_eq _) u
  have hΓ0 (u : (ℝ × ℝ) × (ℝ × ℝ)) :
      soelvfConstraintMatrix threeStepSt0.activeConstraints threeStepSt0.activeBasis u = 0 := by
    ext i j; rw [soelvfConstraintMatrix_apply, hγ1_eq i, (-threeStepDq1).fderiv]
    simp [threeStepP0, threeStepDq1]
  have hΓ1 (u : (ℝ × ℝ) × (ℝ × ℝ)) :
      soelvfConstraintMatrix threeStepSt1.activeConstraints threeStepSt1.activeBasis u = 0 := by
    ext i j; rw [soelvfConstraintMatrix_apply, hγ2_eq i, (-threeStepDv1).fderiv, hP1_eq j]
    simp [threeStepP0, threeStepDv1]
  have hΓ2_eq (u : (ℝ × ℝ) × (ℝ × ℝ)) :
      soelvfConstraintMatrix threeStepSt2.activeConstraints threeStepSt2.activeBasis u =
        Matrix.of (fun _ _ ↦ (-1 : ℝ)) := by
    ext i j; rw [soelvfConstraintMatrix_apply, hγ3_eq i, (-threeStepDq2).fderiv, hP2_eq j]
    simp [threeStepP0, threeStepDq2]
  have hrun : IsConstraintAlgorithmRunOn Set.univ threeStepStage 4 := by
    refine isConstraintAlgorithmRunOn_iff.mpr fun k hk ↦ ?_
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · refine ⟨0, zeroPivotEquiv 1, zeroPivotEquiv 1,
        hasConstantRankStepOn_iff.mpr fun u _ ↦ ⟨?_, by simp⟩, rfl⟩
      change (soelvfConstraintMatrix
        threeStepSt0.activeConstraints threeStepSt0.activeBasis u).rank = 0
      rw [hΓ0]; simp
    · refine ⟨0, zeroPivotEquiv _, zeroPivotEquiv _,
        hasConstantRankStepOn_iff.mpr fun u _ ↦ ⟨?_, by simp⟩, rfl⟩
      change (soelvfConstraintMatrix
        threeStepSt1.activeConstraints threeStepSt1.activeBasis u).rank = 0
      rw [hΓ1]; simp
    · refine ⟨1, onePivotEquivOfEq rfl, onePivotEquivOfEq rfl,
        hasConstantRankStepOn_iff.mpr fun u _ ↦ ⟨?_, ?_⟩, rfl⟩
      · change (soelvfConstraintMatrix threeStepSt2.activeConstraints
          threeStepSt2.activeBasis u).rank = 1
        rw [hΓ2_eq]; exact rank_const_neg_one h2c h2b
      · change ((soelvfConstraintMatrix threeStepSt2.activeConstraints
            threeStepSt2.activeBasis u).submatrix
            (onePivotEquivOfEq rfl ∘ Sum.inl) (onePivotEquivOfEq rfl ∘ Sum.inl)).det ≠ 0
        rw [hΓ2_eq, show (Matrix.of (fun _ _ ↦ (-1 : ℝ)) :
            Matrix (Fin threeStepSt2.activeConstraintCount)
              (Fin threeStepSt2.activeBasisCount) ℝ).submatrix
            (onePivotEquivOfEq rfl ∘ Sum.inl) (onePivotEquivOfEq rfl ∘ Sum.inl) =
            Matrix.of (fun _ _ : Fin 1 ↦ (-1 : ℝ)) from rfl, Matrix.det_fin_one]
        norm_num
    · refine ⟨0, zeroPivotEquiv _, zeroPivotEquiv _,
        hasConstantRankStepOn_iff.mpr fun u _ ↦ ⟨?_, by simp⟩, rfl⟩
      change (soelvfConstraintMatrix
        threeStepSt3.activeConstraints threeStepSt3.activeBasis u).rank = 0
      have : IsEmpty (Fin threeStepSt3.activeConstraintCount) := by rw [h3c]; infer_instance
      have h0 : soelvfConstraintMatrix threeStepSt3.activeConstraints threeStepSt3.activeBasis u =
          0 := Matrix.ext fun i ↦ (IsEmpty.false i).elim
      rw [h0, Matrix.rank_zero]
  let G1 : Fin 1 → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun _ x ↦ (-threeStepDq1) x
  let G2 : Fin 2 → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun i x ↦ match i with
    | 0 => (-threeStepDq1) x | 1 => (-threeStepDv1) x
  let G3 : Fin 3 → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun i x ↦ match i with
    | 0 => (-threeStepDq1) x | 1 => (-threeStepDv1) x | 2 => (-threeStepDq2) x
  have hC0 : (threeStepStage 0).constraints = Set.range G1 :=
    (range_const_of_eq_one rfl threeStepSt0.activeConstraints ⇑(-threeStepDq1) hγ1_eq).trans
      (range_const_of_eq_one rfl G1 ⇑(-threeStepDq1) (fun _ ↦ rfl)).symm
  have hC1 : (threeStepStage 1).constraints = Set.range G2 := by
    change threeStepSt0.constraints ∪ Set.range threeStepSt1.activeConstraints = Set.range G2
    rw [show threeStepSt0.constraints = Set.range G1 from hC0,
      range_const_of_eq_one rfl G1 ⇑(-threeStepDq1) (fun _ ↦ rfl),
      range_const_of_eq_one h1c threeStepSt1.activeConstraints ⇑(-threeStepDv1) hγ2_eq]
    ext g; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two, G2]
    tauto
  have hC2 : (threeStepStage 2).constraints = Set.range G3 := by
    change threeStepSt1.constraints ∪ Set.range threeStepSt2.activeConstraints = Set.range G3
    rw [show threeStepSt1.constraints = Set.range G2 from hC1,
      range_const_of_eq_one h2c threeStepSt2.activeConstraints ⇑(-threeStepDq2) hγ3_eq]
    ext g; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (⟨i, rfl⟩ | rfl)
      · fin_cases i <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
      · exact ⟨2, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> [exact Or.inl ⟨0, rfl⟩; exact Or.inl ⟨1, rfl⟩; exact Or.inr rfl]
  have hC3 : (threeStepStage 3).constraints = (threeStepStage 2).constraints := by
    change threeStepSt2.constraints ∪ Set.range threeStepSt3.activeConstraints =
      threeStepSt2.constraints
    have : IsEmpty (Fin threeStepSt3.activeConstraintCount) := by rw [h3c]; infer_instance
    rw [Set.range_eq_empty, Set.union_empty]
  have hli3 : ∀ u, LinearIndependent ℝ (fun i : Fin 3 ↦ fderiv ℝ (G3 i) u) := fun u ↦ by
    have hf3 : (fun i : Fin 3 ↦ fderiv ℝ (G3 i) u) = fun i ↦ match i with
        | 0 => -threeStepDq1 | 1 => -threeStepDv1 | 2 => -threeStepDq2 :=
      funext fun i ↦ by fin_cases i <;> simp [G3]
    rw [hf3, Fintype.linearIndependent_iff]; intro c hc i
    have ev (v) := congr_arg (fun f : StrongDual ℝ ((ℝ × ℝ) × (ℝ × ℝ)) ↦ f v) hc
    have e1 := ev ((1, 0), (0, 0)); have e2 := ev ((0, 0), (1, 0)); have e3 := ev ((0, 1), (0, 0))
    simp only [Fin.sum_univ_three, add_apply, smul_apply, smul_eq_mul, neg_apply, zero_apply,
      threeStepDq1, threeStepDv1, threeStepDq2, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at e1 e2 e3
    fin_cases i <;> dsimp <;> linarith
  have hrank_eq (u : (ℝ × ℝ) × (ℝ × ℝ)) :
      constraintCovectorRank (threeStepStage 0).constraints u = 1 ∧
        constraintCovectorRank (threeStepStage 1).constraints u = 2 ∧
        constraintCovectorRank (threeStepStage 2).constraints u = 3 ∧
        constraintCovectorRank (threeStepStage 3).constraints u = 3 := by
    have hli1 : LinearIndependent ℝ (fun i : Fin 1 ↦ fderiv ℝ (G1 i) u) := by
      rw [show (fun i : Fin 1 ↦ fderiv ℝ (G1 i) u) =
        (fun i : Fin 3 ↦ fderiv ℝ (G3 i) u) ∘ Fin.castLE (m := 3) (by norm_num) from
        funext fun i ↦ by fin_cases i; rfl]
      exact (hli3 u).comp _ (Fin.castLE_injective _)
    have hli2 : LinearIndependent ℝ (fun i : Fin 2 ↦ fderiv ℝ (G2 i) u) := by
      rw [show (fun i : Fin 2 ↦ fderiv ℝ (G2 i) u) =
        (fun i : Fin 3 ↦ fderiv ℝ (G3 i) u) ∘ Fin.castLE (m := 3) (by norm_num) from
        funext fun i ↦ by fin_cases i <;> rfl]
      exact (hli3 u).comp _ (Fin.castLE_injective _)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [constraintCovectorRank_def, constraintCovectorSpan_def, hC0, ← Set.range_comp]
      exact (finrank_span_eq_card hli1).trans (Fintype.card_fin 1)
    · rw [constraintCovectorRank_def, constraintCovectorSpan_def, hC1, ← Set.range_comp]
      exact (finrank_span_eq_card hli2).trans (Fintype.card_fin 2)
    · rw [constraintCovectorRank_def, constraintCovectorSpan_def, hC2, ← Set.range_comp]
      exact (finrank_span_eq_card (hli3 u)).trans (Fintype.card_fin 3)
    · rw [constraintCovectorRank_def, hC3, constraintCovectorSpan_def, hC2, ← Set.range_comp]
      exact (finrank_span_eq_card (hli3 u)).trans (Fintype.card_fin 3)
  have hpres := constraintAlgorithm_soelvf_preservation isOpen_univ
    (hL_smooth.contDiffOn.of_le (by simp)) hrankL hinit hrun (k := 3) (by norm_num)
    (u_rem := fun _ _ ↦ 0) (G₀ := 0) (fun _ ↦ differentiableOn_const 0)
    (fun _ ↦ isVertNullInvariantFunOn_const _ _ isOpen_univ 0)
    (differentiableOn_const 0) (isVertNullSectionOn_iff.mpr fun _ _ ↦ Submodule.zero_mem _)
  rw [show (threeStepStage 3).drift + (fun x ↦ ∑ m : Fin (threeStepStage 3).activeBasisCount,
      (0 : ℝ) • (threeStepStage 3).activeBasis m x) + 0 = (threeStepStage 3).drift from
    funext fun x ↦ by simp] at hpres
  refine ⟨threeStepLagrangian, threeStepStage, hL_smooth.contDiffOn.of_le (by simp), hinit, hrun,
    hrank_eq, ?_, hpres.2.2.1.2.2, fun u hu g hg ↦ hpres.2.2.2.2 u hu (by norm_num) ?_ g hg⟩
  · rw [mem_constraintLocus_iff, hC3, hC2]
    refine ⟨mem_univ _, ?_⟩
    rintro g ⟨i, rfl⟩; fin_cases i <;> simp [G3, threeStepDq1, threeStepDv1, threeStepDq2]
  · exact ((hrank_eq u).2.2.2).trans ((hrank_eq u).2.2.1).symm

end NonVacuityWitness

end Papers.arxiv_2006_02614
