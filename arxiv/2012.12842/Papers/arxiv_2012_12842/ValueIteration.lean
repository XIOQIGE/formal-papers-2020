module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Hibbard, Kirsten Tuggle, Takashi
   Tanaka, "Point-Based Value Iteration and Approximately Optimal Dynamic Sensor Selection for
   Linear-Gaussian Processes", arXiv:2012.12842 (v1), https://arxiv.org/abs/2012.12842. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_12842.Defs
public import Papers.arxiv_2012_12842.MeshQuantizer
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Exact, Modified, Upper, and Finite-Mesh Bellman Operators and Policy Evaluation

Exact and approximate dynamic-programming operators on $B(\mathbb{S}_+^n(\gamma))$ for
infinite-horizon discounted sensor selection (`arXiv:2012.12842v1`, Sections III, IV.A–C, V.A):

- Generic transition-map Bellman operator `stepBellmanOp` over admissible sensor subsets keeping
  the next state in $\mathbb{S}_+^n(\gamma)$ (`feasibleSensorsFor`), with uniform
  $\beta$-contraction, Banach fixed-point package (`stepOptimalValFun`), and `greedyPolicyFor`.
- Exact Bellman operator $T$ (`bellmanOp`), optimal value function $J^*$ (`optimalValFun`),
  policy evaluation operator $T_\pi$ (`policyBellmanOp`) and $J^\pi$ (`policyValFun`), the exact
  bridge `policyValFun_apply_eq_discountedCost` to `discountedCost`, and optimal policy $\pi^*$
  (`optimalPolicy`).
- Repaired invariant-sensor assumption `HasOmegaInvariantSensor` (and uniform variant
  `IsUniformOmegaInvariant`), modified Bellman operator $\bar{T}$ (`modifiedBellmanOp`, fixed
  point $\bar{J}^*$ `modifiedOptimalValFun`), upper Bellman operator $\hat{T}$ (`upperBellmanOp`,
  fixed point $\hat{J}^*$ `upperOptimalValFun`), suboptimal policy $\pi'$ (`suboptimalPolicy`,
  value $J^{\pi'}$ `suboptimalPolicyValFun`), and finite-mesh recursion `meshBellmanOp` /
  `recoverFromMesh` on $\mathbb{M}(\gamma)$.

## Main declarations

- `Papers.«arxiv-2012.12842».feasibleSensorsFor`, `Papers.«arxiv-2012.12842».stepBellmanOp`,
  `Papers.«arxiv-2012.12842».stepOptimalValFun`, `Papers.«arxiv-2012.12842».greedyPolicyFor`.
- `Papers.«arxiv-2012.12842».feasibleSensors`, `Papers.«arxiv-2012.12842».bellmanOp`,
  `Papers.«arxiv-2012.12842».optimalValFun`, `Papers.«arxiv-2012.12842».policyBellmanOp`,
  `Papers.«arxiv-2012.12842».policyValFun`,
  `Papers.«arxiv-2012.12842».policyValFun_apply_eq_discountedCost`,
  `Papers.«arxiv-2012.12842».optimalPolicy`,
  `Papers.«arxiv-2012.12842».discountedCost_optimalPolicy_eq_optimalValFun`,
  `Papers.«arxiv-2012.12842».optimalValFun_le_discountedCost`.
- `Papers.«arxiv-2012.12842».HasOmegaInvariantSensor`,
  `Papers.«arxiv-2012.12842».IsUniformOmegaInvariant`,
  `Papers.«arxiv-2012.12842».exists_isUniformOmegaInvariant_of_contraction`,
  `Papers.«arxiv-2012.12842».hasInvariantPolicy_of_hasOmegaInvariantSensor`.
- `Papers.«arxiv-2012.12842».thetaFeasibleSensors`,
  `Papers.«arxiv-2012.12842».omegaFeasibleSensors`,
  `Papers.«arxiv-2012.12842».modifiedBellmanOp`,
  `Papers.«arxiv-2012.12842».modifiedOptimalValFun`,
  `Papers.«arxiv-2012.12842».upperBellmanOp`, `Papers.«arxiv-2012.12842».upperOptimalValFun`,
  `Papers.«arxiv-2012.12842».suboptimalPolicy`,
  `Papers.«arxiv-2012.12842».suboptimalPolicyValFun`,
  `Papers.«arxiv-2012.12842».meshBellmanOp`, `Papers.«arxiv-2012.12842».recoverFromMesh`,
  `Papers.«arxiv-2012.12842».modifiedBellmanOp_succ_eq_recoverFromMesh`,
  `Papers.«arxiv-2012.12842».tendsto_iterate_meshBellmanOp`.

## Source correspondence

- `ACC_extended_version.tex` (`arXiv:2012.12842v1`):
  - Section III, Eq. `\ref{eq:exact_vi}` (L231), Proposition 1 (`\label{prop1}`, L234–282),
    Eq. `\ref{eq:bellman}` (L247), and L287: `bellmanOp`, `norm_bellmanOp_sub_le`,
    `contractingWith_bellmanOp`, `optimalValFun`, `bellmanOp_optimalValFun`,
    `optimalValFun_eq_inf'`, `eq_optimalValFun_of_fixedPoint`, `tendsto_iterate_bellmanOp`,
    `tendsto_iterate_bellmanOp_norm`, `optimalPolicy`,
    `discountedCost_optimalPolicy_eq_optimalValFun`, `optimalValFun_le_discountedCost`.
  - Section IV.B–C, Eq. `\ref{eq:tbar}` (L369), Eq. `\ref{eq:bellman_j_bar}` (L380),
    Eq. `\ref{eq:finite_vi}` (L385–400), Eq. `\ref{eq:subopt_policy}` (L406), and L414:
    `modifiedBellmanOp`, `modifiedOptimalValFun`, `meshBellmanOp`, `recoverFromMesh`,
    `modifiedBellmanOp_succ_eq_recoverFromMesh`, `tendsto_iterate_meshBellmanOp`,
    `recoverFromMesh_modifiedOptimalValFun`, `suboptimalPolicy`, `suboptimalPolicyValFun`.
  - Section V.A, Eq. `\ref{eq:that}` (L460), Eq. `\ref{eq:bellman_j_hat}` (L466), Assumption 2
    (`\label{asmp2}`, L474–477), Remark 2 (L479–481), and Proposition 2 (`\label{prop2}`,
    L485–530): `HasOmegaInvariantSensor`, `IsUniformOmegaInvariant`,
    `hasInvariantPolicy_of_hasOmegaInvariantSensor`, `upperBellmanOp`, `upperOptimalValFun`,
    and the Proposition 2(i)–(iv) API for `modifiedBellmanOp` and `upperBellmanOp`.

## Formalization notes

- In `ACC_extended_version.tex` (`arXiv:2012.12842v1`), Eq. (20) (L466)
  literally writes $\Theta(f(P, S))$ instead of $\Omega(f(P, S))$, contradicting
  Eq. (19) (L460) and the proof of Proposition 2 (L506–529); repaired here to
  $\Omega(f(P, S))$.
- Literal Assumption 2 (L476) requires $\Omega(f(P, S)) \in \mathbb{M}(\gamma)$,
  which cannot hold for general continuous dynamics because $\mathbb{M}(\gamma)$ is finite while
  $\Omega(f(P, S))$ varies continuously with $P$; repaired to `HasOmegaInvariantSensor` requiring
  $\Omega(f(P, S)) \in \mathbb{S}_+^n(\gamma)$ (and `IsUniformOmegaInvariant` when required
  uniformly across all $S \in \mathrm{admissible}$).
-/

public section

open Filter Matrix
open scoped MatrixOrder NNReal Topology

namespace Papers.arxiv_2012_12842

/-! ### Generic transition-map Bellman operator and Banach fixed-point package -/

section StepBellman

variable {ι κ : Type*} [Fintype ι]

private lemma abs_inf'_le {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) {C : ℝ}
    (h : ∀ a ∈ s, |f a| ≤ C) : |s.inf' hs f| ≤ C := by
  rcases hs with ⟨a₀, ha₀⟩
  refine abs_le.mpr ⟨Finset.le_inf' ⟨a₀, ha₀⟩ f fun a ha ↦ (abs_le.mp (h a ha)).1, ?_⟩
  exact (Finset.inf'_le f ha₀).trans (abs_le.mp (h a₀ ha₀)).2

/-- Subset of `admissible` sensor selections keeping $\Phi(P, S) \in \mathbb{S}_+^n(\gamma)$. -/
noncomputable def feasibleSensorsFor (admissible : Finset (Finset κ)) (γ : ℝ)
    (Φ : Matrix ι ι ℝ → Finset κ → Matrix ι ι ℝ) (P : Matrix ι ι ℝ) : Finset (Finset κ) :=
  @Finset.filter (Finset κ) (fun S ↦ Φ P S ∈ traceBoundedPSD ι γ) (Classical.decPred _)
    admissible

lemma feasibleSensorsFor_def (admissible : Finset (Finset κ)) (γ : ℝ)
    (Φ : Matrix ι ι ℝ → Finset κ → Matrix ι ι ℝ) (P : Matrix ι ι ℝ) :
    feasibleSensorsFor admissible γ Φ P =
      @Finset.filter (Finset κ) (fun S ↦ Φ P S ∈ traceBoundedPSD ι γ) (Classical.decPred _)
        admissible := by rfl

@[simp, grind =]
lemma mem_feasibleSensorsFor_iff {admissible : Finset (Finset κ)} {γ : ℝ}
    {Φ : Matrix ι ι ℝ → Finset κ → Matrix ι ι ℝ} {P : Matrix ι ι ℝ} {S : Finset κ} :
    S ∈ feasibleSensorsFor admissible γ Φ P ↔ S ∈ admissible ∧ Φ P S ∈ traceBoundedPSD ι γ := by
  let _ := Classical.decPred fun S ↦ Φ P S ∈ traceBoundedPSD ι γ
  rw [feasibleSensorsFor_def]
  exact Finset.mem_filter

/-- Every feasible sensor subset belongs to `admissible`. -/
theorem feasibleSensorsFor_subset_admissible (admissible : Finset (Finset κ)) (γ : ℝ)
    (Φ : Matrix ι ι ℝ → Finset κ → Matrix ι ι ℝ) (P : Matrix ι ι ℝ) :
    feasibleSensorsFor admissible γ Φ P ⊆ admissible := fun _ hS ↦
  (mem_feasibleSensorsFor_iff.mp hS).1

/-- When every admissible selection keeps $\Phi(P, S) \in \mathbb{S}_+^n(\gamma)$,
`feasibleSensorsFor` coincides with `admissible`. -/
theorem feasibleSensorsFor_eq_admissible {admissible : Finset (Finset κ)} {γ : ℝ}
    {Φ : Matrix ι ι ℝ → Finset κ → Matrix ι ι ℝ} {P : Matrix ι ι ℝ}
    (h : ∀ S ∈ admissible, Φ P S ∈ traceBoundedPSD ι γ) :
    feasibleSensorsFor admissible γ Φ P = admissible := by
  ext S; simp only [mem_feasibleSensorsFor_iff, and_iff_left_iff_imp]; exact h S

/-- Under forward feasibility of $\Phi$ on $\mathbb{S}_+^n(\gamma)$, `feasibleSensorsFor`
at any $P \in \mathbb{S}_+^n(\gamma)$ is nonempty. -/
theorem nonempty_feasibleSensorsFor {admissible : Finset (Finset κ)} {γ : ℝ}
    {Φ : Matrix ι ι ℝ → Finset κ → Matrix ι ι ℝ}
    (hFeas : ∀ P ∈ traceBoundedPSD ι γ, ∃ S ∈ admissible, Φ P S ∈ traceBoundedPSD ι γ)
    {P : Matrix ι ι ℝ} (hP : P ∈ traceBoundedPSD ι γ) :
    (feasibleSensorsFor admissible γ Φ P).Nonempty := by
  obtain ⟨S, hS, hΦ⟩ := hFeas P hP
  exact ⟨S, mem_feasibleSensorsFor_iff.mpr ⟨hS, hΦ⟩⟩

section StepOps

variable {admissible : Finset (Finset κ)} {γ : ℝ}
  {Φ : Matrix ι ι ℝ → Finset κ → Matrix ι ι ℝ}
  (hFeas : ∀ P ∈ traceBoundedPSD ι γ, ∃ S ∈ admissible, Φ P S ∈ traceBoundedPSD ι γ)

/-- Generic Bellman operator on $B(\mathbb{S}_+^n(\gamma))$ for a transition map $\Phi$:
$J \mapsto (P \mapsto \min_{S \in \mathrm{feasible}(P)} (c(P, S) + \beta J(\Phi(P, S))))$. -/
noncomputable def stepBellmanOp (g : Finset κ → ℝ) (β : ℝ) (J : BoundedValFun ι γ) :
    BoundedValFun ι γ :=
  let gmax : ℝ := if h : admissible.Nonempty then admissible.sup' h (fun S ↦ |g S|) else 0
  mkBoundedValFun
    (fun P ↦
      (feasibleSensorsFor admissible γ Φ P.1).attach.inf'
        (Finset.attach_nonempty_iff.mpr (nonempty_feasibleSensorsFor hFeas P.2))
        fun S ↦ stageCost g P.1 S.1 + β * J ⟨Φ P.1 S.1, (mem_feasibleSensorsFor_iff.mp S.2).2⟩)
    (C := |γ| + gmax + |β| * ‖J‖)
    fun P ↦ by
      refine abs_inf'_le _ _ _ fun S _ ↦ ?_
      have hP := mem_traceBoundedPSD_iff.mp P.2
      have hS := mem_feasibleSensorsFor_iff.mp S.2
      have hadm : admissible.Nonempty := ⟨S.1, hS.1⟩
      have htr : |P.1.trace| ≤ |γ| := by
        rw [abs_of_nonneg hP.1.trace_nonneg]; exact hP.2.trans (le_abs_self γ)
      have hg : |g S.1| ≤ gmax := by
        dsimp only [gmax]; simp only [hadm, ↓reduceDIte]
        exact Finset.le_sup' (fun T ↦ |g T|) hS.1
      have hJ : |β * J ⟨Φ P.1 S.1, hS.2⟩| ≤ |β| * ‖J‖ := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_apply_le_norm J _) (abs_nonneg β)
      calc |stageCost g P.1 S.1 + β * J ⟨Φ P.1 S.1, hS.2⟩|
          ≤ |stageCost g P.1 S.1| + |β * J ⟨Φ P.1 S.1, hS.2⟩| := abs_add_le _ _
        _ ≤ (|P.1.trace| + |g S.1|) + |β| * ‖J‖ := by
          rw [stageCost_apply]; exact add_le_add (abs_add_le _ _) hJ
        _ ≤ |γ| + gmax + |β| * ‖J‖ := add_le_add (add_le_add htr hg) le_rfl

lemma stepBellmanOp_apply (g : Finset κ → ℝ) (β : ℝ) (J : BoundedValFun ι γ)
    (P : traceBoundedPSD ι γ) :
    stepBellmanOp hFeas g β J P =
      (feasibleSensorsFor admissible γ Φ P.1).attach.inf'
        (Finset.attach_nonempty_iff.mpr (nonempty_feasibleSensorsFor hFeas P.2))
        fun S ↦ stageCost g P.1 S.1 + β * J ⟨Φ P.1 S.1, (mem_feasibleSensorsFor_iff.mp S.2).2⟩ :=
  mkBoundedValFun_apply _ _ P

/-- Upper bound on `(stepBellmanOp hFeas g β J) P` from any feasible sensor selection at $P$. -/
theorem stepBellmanOp_le (g : Finset κ → ℝ) (β : ℝ) (J : BoundedValFun ι γ)
    (P : traceBoundedPSD ι γ) {S : Finset κ} (hS : S ∈ admissible)
    (hΦ : Φ P.1 S ∈ traceBoundedPSD ι γ) :
    stepBellmanOp hFeas g β J P ≤ stageCost g P.1 S + β * J ⟨Φ P.1 S, hΦ⟩ := by
  rw [stepBellmanOp_apply]
  exact Finset.inf'_le _ (Finset.mem_attach _ ⟨S, mem_feasibleSensorsFor_iff.mpr ⟨hS, hΦ⟩⟩)

/-- Lower bound on `(stepBellmanOp hFeas g β J) P` from a uniform lower bound over feasible
selections. -/
theorem le_stepBellmanOp (g : Finset κ → ℝ) (β : ℝ) (J : BoundedValFun ι γ)
    (P : traceBoundedPSD ι γ) {r : ℝ}
    (hr : ∀ S ∈ admissible, ∀ hΦ : Φ P.1 S ∈ traceBoundedPSD ι γ,
      r ≤ stageCost g P.1 S + β * J ⟨Φ P.1 S, hΦ⟩) :
    r ≤ stepBellmanOp hFeas g β J P := by
  rw [stepBellmanOp_apply]; refine Finset.le_inf' _ _ fun S _ ↦ ?_
  have hS := mem_feasibleSensorsFor_iff.mp S.2; exact hr S.1 hS.1 hS.2

/-- Attainment of the minimum in `stepBellmanOp` at a feasible sensor selection. -/
theorem exists_mem_feasibleSensorsFor_eq_stepBellmanOp (g : Finset κ → ℝ) (β : ℝ)
    (J : BoundedValFun ι γ) (P : traceBoundedPSD ι γ) :
    ∃ S, ∃ hS : S ∈ feasibleSensorsFor admissible γ Φ P.1,
      stepBellmanOp hFeas g β J P =
        stageCost g P.1 S + β * J ⟨Φ P.1 S, (mem_feasibleSensorsFor_iff.mp hS).2⟩ := by
  obtain ⟨⟨S, hS⟩, _, hmin⟩ := Finset.exists_mem_eq_inf'
    (Finset.attach_nonempty_iff.mpr (nonempty_feasibleSensorsFor hFeas P.2))
    fun S ↦ stageCost g P.1 S.1 + β * J ⟨Φ P.1 S.1, (mem_feasibleSensorsFor_iff.mp S.2).2⟩
  exact ⟨S, hS, by rw [stepBellmanOp_apply, hmin]⟩

/-- Pointwise monotonicity of `stepBellmanOp` for $\beta \ge 0$. -/
theorem stepBellmanOp_mono (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) {J J' : BoundedValFun ι γ}
    (hJJ' : ∀ P, J P ≤ J' P) (P : traceBoundedPSD ι γ) :
    stepBellmanOp hFeas g β J P ≤ stepBellmanOp hFeas g β J' P :=
  le_stepBellmanOp hFeas g β J' P fun _ hS hΦ ↦ (stepBellmanOp_le hFeas g β J P hS hΦ).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hJJ' _) hβ₀))

/-- Lipschitz bound $\|(T_\Phi J) - (T_\Phi J')\|_\infty \le \beta \|J - J'\|_\infty$ for
$\beta \ge 0$. -/
theorem norm_stepBellmanOp_sub_le (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (J J' : BoundedValFun ι γ) :
    ‖stepBellmanOp hFeas g β J - stepBellmanOp hFeas g β J'‖ ≤ β * ‖J - J'‖ := by
  refine norm_sub_le_of_forall_abs_le (mul_nonneg hβ₀ (norm_nonneg _)) fun P ↦ ?_
  have hpt : ∀ (A B : BoundedValFun ι γ),
      stepBellmanOp hFeas g β A P - stepBellmanOp hFeas g β B P ≤ β * ‖A - B‖ := fun A B ↦ by
    rw [sub_le_comm]
    refine le_stepBellmanOp hFeas g β B P fun S hS hΦ ↦ ?_
    have hdiff := (abs_le.mp (abs_sub_apply_le_norm A B ⟨Φ P.1 S, hΦ⟩)).2
    have hmul := mul_le_mul_of_nonneg_left hdiff hβ₀
    linarith [stepBellmanOp_le hFeas g β A P hS hΦ]
  refine abs_le.mpr ⟨?_, hpt J J'⟩
  have hrev := hpt J' J; rw [norm_sub_rev] at hrev; linarith

/-- Contraction property of `stepBellmanOp` with constant $\beta \in [0, 1)$. -/
theorem contractingWith_stepBellmanOp (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ContractingWith ⟨β, hβ₀⟩ (stepBellmanOp hFeas g β) := by
  refine ⟨Subtype.mk_lt_mk.mpr hβ₁, LipschitzWith.of_dist_le_mul fun J J' ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]; exact norm_stepBellmanOp_sub_le hFeas g hβ₀ J J'

/-- Unique fixed point in $B(\mathbb{S}_+^n(\gamma))$ of `stepBellmanOp` for $0 \le \beta < 1$. -/
noncomputable def stepOptimalValFun (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    BoundedValFun ι γ :=
  (contractingWith_stepBellmanOp hFeas g hβ₀ hβ₁).fixedPoint (stepBellmanOp hFeas g β)

/-- Fixed-point equation $T_\Phi J_\Phi^* = J_\Phi^*$ in $B(\mathbb{S}_+^n(\gamma))$. -/
theorem stepBellmanOp_stepOptimalValFun (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    stepBellmanOp hFeas g β (stepOptimalValFun hFeas g hβ₀ hβ₁) =
      stepOptimalValFun hFeas g hβ₀ hβ₁ :=
  (contractingWith_stepBellmanOp hFeas g hβ₀ hβ₁).fixedPoint_isFixedPt

/-- Pointwise Bellman equation for `stepOptimalValFun`. -/
theorem stepOptimalValFun_eq_inf' (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (P : traceBoundedPSD ι γ) :
    stepOptimalValFun hFeas g hβ₀ hβ₁ P =
      (feasibleSensorsFor admissible γ Φ P.1).attach.inf'
        (Finset.attach_nonempty_iff.mpr (nonempty_feasibleSensorsFor hFeas P.2))
        fun S ↦ stageCost g P.1 S.1 +
          β * stepOptimalValFun hFeas g hβ₀ hβ₁
            ⟨Φ P.1 S.1, (mem_feasibleSensorsFor_iff.mp S.2).2⟩ := by
  conv_lhs => rw [← stepBellmanOp_stepOptimalValFun hFeas g hβ₀ hβ₁]
  exact stepBellmanOp_apply hFeas g β _ P

/-- Uniqueness of the fixed point of `stepBellmanOp` in $B(\mathbb{S}_+^n(\gamma))$. -/
theorem eq_stepOptimalValFun_of_fixedPoint (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) {J : BoundedValFun ι γ} (hJ : stepBellmanOp hFeas g β J = J) :
    J = stepOptimalValFun hFeas g hβ₀ hβ₁ :=
  (contractingWith_stepBellmanOp hFeas g hβ₀ hβ₁).fixedPoint_unique hJ

/-- Uniform Banach convergence $(T_\Phi)^k J \to J_\Phi^*$ in $B(\mathbb{S}_+^n(\gamma))$. -/
theorem tendsto_iterate_stepBellmanOp (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (J : BoundedValFun ι γ) :
    Tendsto (fun k ↦ (stepBellmanOp hFeas g β)^[k] J) atTop
      (𝓝 (stepOptimalValFun hFeas g hβ₀ hβ₁)) :=
  (contractingWith_stepBellmanOp hFeas g hβ₀ hβ₁).tendsto_iterate_fixedPoint J

/-- Norm convergence $\|(T_\Phi)^k J - J_\Phi^*\|_\infty \to 0$. -/
theorem tendsto_iterate_stepBellmanOp_norm (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (J : BoundedValFun ι γ) :
    Tendsto (fun k ↦ ‖(stepBellmanOp hFeas g β)^[k] J - stepOptimalValFun hFeas g hβ₀ hβ₁‖)
      atTop (𝓝 0) :=
  tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_iterate_stepBellmanOp hFeas g hβ₀ hβ₁ J)

/-- Upper-bound fixed-point monotonicity: if $T_\Phi U \le U$ pointwise, then $J_\Phi^* \le U$. -/
theorem stepOptimalValFun_le_of_stepBellmanOp_le (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) {U : BoundedValFun ι γ} (hU : ∀ P, stepBellmanOp hFeas g β U P ≤ U P)
    (P : traceBoundedPSD ι γ) :
    stepOptimalValFun hFeas g hβ₀ hβ₁ P ≤ U P := by
  have hiter : ∀ k Q, ((stepBellmanOp hFeas g β)^[k] U) Q ≤ U Q := fun k ↦ by
    induction k with
    | zero => intro Q; simp
    | succ k ih =>
      intro Q; rw [Function.iterate_succ_apply']
      exact (stepBellmanOp_mono hFeas g hβ₀ ih Q).trans (hU Q)
  have htend : Tendsto (fun k ↦ ((stepBellmanOp hFeas g β)^[k] U) P) atTop
      (𝓝 (stepOptimalValFun hFeas g hβ₀ hβ₁ P)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by rw [Real.norm_eq_abs]; exact abs_sub_apply_le_norm _ _ P)
      (tendsto_iterate_stepBellmanOp_norm hFeas g hβ₀ hβ₁ U)
  exact le_of_tendsto htend (Eventually.of_forall fun k ↦ hiter k P)

/-- Lower-bound fixed-point monotonicity: if $L \le T_\Phi L$ pointwise, then $L \le J_\Phi^*$. -/
theorem le_stepOptimalValFun_of_le_stepBellmanOp (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) {L : BoundedValFun ι γ} (hL : ∀ P, L P ≤ stepBellmanOp hFeas g β L P)
    (P : traceBoundedPSD ι γ) :
    L P ≤ stepOptimalValFun hFeas g hβ₀ hβ₁ P := by
  have hiter : ∀ k Q, L Q ≤ ((stepBellmanOp hFeas g β)^[k] L) Q := fun k ↦ by
    induction k with
    | zero => intro Q; simp
    | succ k ih =>
      intro Q; rw [Function.iterate_succ_apply']
      exact (hL Q).trans (stepBellmanOp_mono hFeas g hβ₀ ih Q)
  have htend : Tendsto (fun k ↦ ((stepBellmanOp hFeas g β)^[k] L) P) atTop
      (𝓝 (stepOptimalValFun hFeas g hβ₀ hβ₁ P)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by rw [Real.norm_eq_abs]; exact abs_sub_apply_le_norm _ _ P)
      (tendsto_iterate_stepBellmanOp_norm hFeas g hβ₀ hβ₁ L)
  exact ge_of_tendsto htend (Eventually.of_forall fun k ↦ hiter k P)

/-- Greedy policy minimizing $S \mapsto c(P, S) + \beta J(\Phi(P, S))$ over feasible sensors. -/
noncomputable def greedyPolicyFor (hadm : admissible.Nonempty) (g : Finset κ → ℝ) (β : ℝ)
    (J : BoundedValFun ι γ) : Matrix ι ι ℝ → Finset κ := by
  classical
  exact fun P ↦
    if hP : P ∈ traceBoundedPSD ι γ then
      (Finset.exists_min_image (feasibleSensorsFor admissible γ Φ P)
        (fun S ↦ stageCost g P S +
          β * if hS : Φ P S ∈ traceBoundedPSD ι γ then J ⟨Φ P S, hS⟩ else 0)
        (nonempty_feasibleSensorsFor hFeas hP)).choose
    else hadm.choose

/-- At every $P \in \mathbb{S}_+^n(\gamma)$, `greedyPolicyFor` selects a feasible sensor set. -/
theorem greedyPolicyFor_mem_feasibleSensorsFor (hadm : admissible.Nonempty) (g : Finset κ → ℝ)
    (β : ℝ) (J : BoundedValFun ι γ) {P : Matrix ι ι ℝ} (hP : P ∈ traceBoundedPSD ι γ) :
    greedyPolicyFor hFeas hadm g β J P ∈ feasibleSensorsFor admissible γ Φ P := by
  classical
  dsimp only [greedyPolicyFor]; simp only [hP, ↓reduceDIte]
  exact (Finset.exists_min_image (feasibleSensorsFor admissible γ Φ P) _
    (nonempty_feasibleSensorsFor hFeas hP)).choose_spec.1

/-- `greedyPolicyFor` attains the minimum value of `stepBellmanOp` on
$\mathbb{S}_+^n(\gamma)$. -/
theorem stageCost_add_greedyPolicyFor_eq_stepBellmanOp (hadm : admissible.Nonempty)
    (g : Finset κ → ℝ) (β : ℝ) (J : BoundedValFun ι γ) (P : traceBoundedPSD ι γ) :
    stageCost g P.1 (greedyPolicyFor hFeas hadm g β J P.1) +
        β * J ⟨Φ P.1 (greedyPolicyFor hFeas hadm g β J P.1),
          (mem_feasibleSensorsFor_iff.mp
            (greedyPolicyFor_mem_feasibleSensorsFor hFeas hadm g β J P.2)).2⟩ =
      stepBellmanOp hFeas g β J P := by
  classical
  have hS := mem_feasibleSensorsFor_iff.mp
    (greedyPolicyFor_mem_feasibleSensorsFor hFeas hadm g β J P.2)
  refine le_antisymm ?_ (stepBellmanOp_le hFeas g β J P hS.1 hS.2)
  refine le_stepBellmanOp hFeas g β J P fun S hSadm hΦ ↦ ?_
  have hspec := (Finset.exists_min_image (feasibleSensorsFor admissible γ Φ P.1)
    (fun T ↦ stageCost g P.1 T +
      β * if hT : Φ P.1 T ∈ traceBoundedPSD ι γ then J ⟨Φ P.1 T, hT⟩ else 0)
    (nonempty_feasibleSensorsFor hFeas P.2)).choose_spec.2
    S (mem_feasibleSensorsFor_iff.mpr ⟨hSadm, hΦ⟩)
  have hπ_def : greedyPolicyFor hFeas hadm g β J P.1 =
      (Finset.exists_min_image (feasibleSensorsFor admissible γ Φ P.1)
        (fun T ↦ stageCost g P.1 T +
          β * if hT : Φ P.1 T ∈ traceBoundedPSD ι γ then J ⟨Φ P.1 T, hT⟩ else 0)
        (nonempty_feasibleSensorsFor hFeas P.2)).choose := by
    dsimp only [greedyPolicyFor]; simp only [P.2, ↓reduceDIte]
  rw [← hπ_def] at hspec; simp only [hS.2, hΦ, ↓reduceDIte] at hspec; exact hspec

end StepOps

end StepBellman

/-! ### Exact Bellman operator, policy evaluation, and optimal policy -/

section ExactBellman

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]

/-- Sensor selections $S \in \mathrm{admissible}$ keeping $f(P, S) \in \mathbb{S}_+^n(\gamma)$. -/
noncomputable def feasibleSensors (admissible : Finset (Finset κ)) (γ : ℝ) (A W : Matrix ι ι ℝ)
    (C : Matrix κ ι ℝ) (V : Matrix κ κ ℝ) (P : Matrix ι ι ℝ) : Finset (Finset κ) :=
  feasibleSensorsFor admissible γ (covUpdate A W C V) P

lemma feasibleSensors_def (admissible : Finset (Finset κ)) (γ : ℝ) (A W : Matrix ι ι ℝ)
    (C : Matrix κ ι ℝ) (V : Matrix κ κ ℝ) (P : Matrix ι ι ℝ) :
    feasibleSensors admissible γ A W C V P =
      feasibleSensorsFor admissible γ (covUpdate A W C V) P := by rfl

@[simp, grind =]
lemma mem_feasibleSensors_iff {admissible : Finset (Finset κ)} {γ : ℝ} {A W : Matrix ι ι ℝ}
    {C : Matrix κ ι ℝ} {V : Matrix κ κ ℝ} {P : Matrix ι ι ℝ} {S : Finset κ} :
    S ∈ feasibleSensors admissible γ A W C V P ↔
      S ∈ admissible ∧ covUpdate A W C V P S ∈ traceBoundedPSD ι γ := by
  rw [feasibleSensors_def, mem_feasibleSensorsFor_iff]

section ExactOps

variable {admissible : Finset (Finset κ)} {γ : ℝ} {A W : Matrix ι ι ℝ} {C : Matrix κ ι ℝ}
  {V : Matrix κ κ ℝ} (hadm : admissible.Nonempty)
  (hAsmp1 : HasInvariantPolicy admissible γ A W C V)
include hadm hAsmp1

/-- Nonemptiness of `feasibleSensors` at $P \in \mathbb{S}_+^n(\gamma)$. -/
theorem nonempty_feasibleSensors {P : Matrix ι ι ℝ} (hP : P ∈ traceBoundedPSD ι γ) :
    (feasibleSensors admissible γ A W C V P).Nonempty :=
  nonempty_feasibleSensorsFor ((hasInvariantPolicy_iff hadm).mp hAsmp1) hP

/-- Exact Bellman operator $T : B(\mathbb{S}_+^n(\gamma)) \to B(\mathbb{S}_+^n(\gamma))$. -/
noncomputable def bellmanOp (g : Finset κ → ℝ) (β : ℝ) (J : BoundedValFun ι γ) :
    BoundedValFun ι γ :=
  stepBellmanOp ((hasInvariantPolicy_iff hadm).mp hAsmp1) g β J

lemma bellmanOp_def (g : Finset κ → ℝ) (β : ℝ) (J : BoundedValFun ι γ) :
    bellmanOp hadm hAsmp1 g β J =
      stepBellmanOp ((hasInvariantPolicy_iff hadm).mp hAsmp1) g β J := by rfl

lemma bellmanOp_apply (g : Finset κ → ℝ) (β : ℝ) (J : BoundedValFun ι γ)
    (P : traceBoundedPSD ι γ) :
    bellmanOp hadm hAsmp1 g β J P =
      (feasibleSensors admissible γ A W C V P.1).attach.inf'
        (Finset.attach_nonempty_iff.mpr (nonempty_feasibleSensors hadm hAsmp1 P.2))
        fun S ↦ stageCost g P.1 S.1 +
          β * J ⟨covUpdate A W C V P.1 S.1, (mem_feasibleSensors_iff.mp S.2).2⟩ := by
  rw [bellmanOp_def, stepBellmanOp_apply]; rfl

/-- Upper bound on `(bellmanOp hadm hAsmp1 g β J) P` from any feasible sensor selection. -/
theorem bellmanOp_le (g : Finset κ → ℝ) (β : ℝ) (J : BoundedValFun ι γ)
    (P : traceBoundedPSD ι γ) {S : Finset κ} (hS : S ∈ admissible)
    (hcov : covUpdate A W C V P.1 S ∈ traceBoundedPSD ι γ) :
    bellmanOp hadm hAsmp1 g β J P ≤ stageCost g P.1 S + β * J ⟨covUpdate A W C V P.1 S, hcov⟩ :=
  stepBellmanOp_le ((hasInvariantPolicy_iff hadm).mp hAsmp1) g β J P hS hcov

/-- Lower bound on `(bellmanOp hadm hAsmp1 g β J) P` from a uniform lower bound. -/
theorem le_bellmanOp (g : Finset κ → ℝ) (β : ℝ) (J : BoundedValFun ι γ)
    (P : traceBoundedPSD ι γ) {r : ℝ}
    (hr : ∀ S ∈ admissible, ∀ hcov : covUpdate A W C V P.1 S ∈ traceBoundedPSD ι γ,
      r ≤ stageCost g P.1 S + β * J ⟨covUpdate A W C V P.1 S, hcov⟩) :
    r ≤ bellmanOp hadm hAsmp1 g β J P :=
  le_stepBellmanOp ((hasInvariantPolicy_iff hadm).mp hAsmp1) g β J P hr

/-- Attainment of the minimum in `bellmanOp` at a feasible sensor selection. -/
theorem exists_mem_feasibleSensors_eq_bellmanOp (g : Finset κ → ℝ) (β : ℝ)
    (J : BoundedValFun ι γ) (P : traceBoundedPSD ι γ) :
    ∃ S, ∃ hS : S ∈ feasibleSensors admissible γ A W C V P.1,
      bellmanOp hadm hAsmp1 g β J P =
        stageCost g P.1 S + β * J ⟨covUpdate A W C V P.1 S, (mem_feasibleSensors_iff.mp hS).2⟩ :=
  exists_mem_feasibleSensorsFor_eq_stepBellmanOp ((hasInvariantPolicy_iff hadm).mp hAsmp1) g β J P

/-- Pointwise monotonicity of $T$ for $\beta \ge 0$. -/
theorem bellmanOp_mono (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) {J J' : BoundedValFun ι γ}
    (hJJ' : ∀ P, J P ≤ J' P) (P : traceBoundedPSD ι γ) :
    bellmanOp hadm hAsmp1 g β J P ≤ bellmanOp hadm hAsmp1 g β J' P :=
  stepBellmanOp_mono ((hasInvariantPolicy_iff hadm).mp hAsmp1) g hβ₀ hJJ' P

/-- Contraction inequality $\|TJ - TJ'\|_\infty \le \beta \|J - J'\|_\infty$ for $\beta \ge 0$. -/
theorem norm_bellmanOp_sub_le (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (J J' : BoundedValFun ι γ) :
    ‖bellmanOp hadm hAsmp1 g β J - bellmanOp hadm hAsmp1 g β J'‖ ≤ β * ‖J - J'‖ :=
  norm_stepBellmanOp_sub_le ((hasInvariantPolicy_iff hadm).mp hAsmp1) g hβ₀ J J'

/-- Contraction witness for $T$ when $0 \le \beta < 1$. -/
theorem contractingWith_bellmanOp (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ContractingWith ⟨β, hβ₀⟩ (bellmanOp hadm hAsmp1 g β) :=
  contractingWith_stepBellmanOp ((hasInvariantPolicy_iff hadm).mp hAsmp1) g hβ₀ hβ₁

/-- Optimal value function $J^* \in B(\mathbb{S}_+^n(\gamma))$, the unique fixed point of $T$. -/
noncomputable def optimalValFun (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    BoundedValFun ι γ :=
  stepOptimalValFun ((hasInvariantPolicy_iff hadm).mp hAsmp1) g hβ₀ hβ₁

/-- Fixed-point equation $T J^* = J^*$. -/
theorem bellmanOp_optimalValFun (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    bellmanOp hadm hAsmp1 g β (optimalValFun hadm hAsmp1 g hβ₀ hβ₁) =
      optimalValFun hadm hAsmp1 g hβ₀ hβ₁ :=
  stepBellmanOp_stepOptimalValFun ((hasInvariantPolicy_iff hadm).mp hAsmp1) g hβ₀ hβ₁

/-- Pointwise exact Bellman equation for $J^*$. -/
theorem optimalValFun_eq_inf' (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (P : traceBoundedPSD ι γ) :
    optimalValFun hadm hAsmp1 g hβ₀ hβ₁ P =
      (feasibleSensors admissible γ A W C V P.1).attach.inf'
        (Finset.attach_nonempty_iff.mpr (nonempty_feasibleSensors hadm hAsmp1 P.2))
        fun S ↦ stageCost g P.1 S.1 +
          β * optimalValFun hadm hAsmp1 g hβ₀ hβ₁
            ⟨covUpdate A W C V P.1 S.1, (mem_feasibleSensors_iff.mp S.2).2⟩ := by
  conv_lhs => rw [← bellmanOp_optimalValFun hadm hAsmp1 g hβ₀ hβ₁]
  exact bellmanOp_apply hadm hAsmp1 g β _ P

/-- Uniqueness of the fixed point $J^*$ of $T$. -/
theorem eq_optimalValFun_of_fixedPoint (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {J : BoundedValFun ι γ} (hJ : bellmanOp hadm hAsmp1 g β J = J) :
    J = optimalValFun hadm hAsmp1 g hβ₀ hβ₁ :=
  eq_stepOptimalValFun_of_fixedPoint ((hasInvariantPolicy_iff hadm).mp hAsmp1) g hβ₀ hβ₁ hJ

/-- Uniform convergence $T^k J \to J^*$ in $B(\mathbb{S}_+^n(\gamma))$. -/
theorem tendsto_iterate_bellmanOp (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (J : BoundedValFun ι γ) :
    Tendsto (fun k ↦ (bellmanOp hadm hAsmp1 g β)^[k] J) atTop
      (𝓝 (optimalValFun hadm hAsmp1 g hβ₀ hβ₁)) :=
  tendsto_iterate_stepBellmanOp ((hasInvariantPolicy_iff hadm).mp hAsmp1) g hβ₀ hβ₁ J

/-- Uniform norm convergence $\lim_{k \to \infty} \|T^k J - J^*\|_\infty = 0$. -/
theorem tendsto_iterate_bellmanOp_norm (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (J : BoundedValFun ι γ) :
    Tendsto (fun k ↦ ‖(bellmanOp hadm hAsmp1 g β)^[k] J -
      optimalValFun hadm hAsmp1 g hβ₀ hβ₁‖) atTop (𝓝 0) :=
  tendsto_iterate_stepBellmanOp_norm ((hasInvariantPolicy_iff hadm).mp hAsmp1) g hβ₀ hβ₁ J

end ExactOps

end ExactBellman

/-! ### Policy evaluation $J^\pi$, bridge to `discountedCost`, and optimal policy -/

section PolicyEvaluation

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
variable {admissible : Finset (Finset κ)} {γ : ℝ} {A W : Matrix ι ι ℝ} {C : Matrix κ ι ℝ}
  {V : Matrix κ κ ℝ}

section PolicyOps

variable {π : Matrix ι ι ℝ → Finset κ} (hπ : IsInvariantPolicy admissible γ A W C V π)

/-- Policy-evaluation operator $(T_\pi J)(P) = c(P, \pi(P)) + \beta J(f(P, \pi(P)))$ for
$\pi \in \Pi(\gamma)$. -/
noncomputable def policyBellmanOp (g : Finset κ → ℝ) (β : ℝ) (J : BoundedValFun ι γ) :
    BoundedValFun ι γ :=
  let gmax : ℝ := if h : admissible.Nonempty then admissible.sup' h (fun S ↦ |g S|) else 0
  mkBoundedValFun
    (fun P ↦ stageCost g P.1 (π P.1) +
      β * J ⟨covUpdate A W C V P.1 (π P.1), (isInvariantPolicy_iff.mp hπ P.1 P.2).2⟩)
    (C := |γ| + gmax + |β| * ‖J‖)
    fun P ↦ by
      have hP := mem_traceBoundedPSD_iff.mp P.2
      have hπP := isInvariantPolicy_iff.mp hπ P.1 P.2
      have hadm : admissible.Nonempty := ⟨π P.1, hπP.1⟩
      have htr : |P.1.trace| ≤ |γ| := by
        rw [abs_of_nonneg hP.1.trace_nonneg]; exact hP.2.trans (le_abs_self γ)
      have hg : |g (π P.1)| ≤ gmax := by
        dsimp only [gmax]; simp only [hadm, ↓reduceDIte]
        exact Finset.le_sup' (fun S ↦ |g S|) hπP.1
      have hJ : |β * J ⟨covUpdate A W C V P.1 (π P.1), hπP.2⟩| ≤ |β| * ‖J‖ := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_apply_le_norm J _) (abs_nonneg β)
      calc |stageCost g P.1 (π P.1) + β * J ⟨covUpdate A W C V P.1 (π P.1), hπP.2⟩|
          ≤ |stageCost g P.1 (π P.1)| +
            |β * J ⟨covUpdate A W C V P.1 (π P.1), hπP.2⟩| := abs_add_le _ _
        _ ≤ (|P.1.trace| + |g (π P.1)|) + |β| * ‖J‖ := by
          rw [stageCost_apply]; exact add_le_add (abs_add_le _ _) hJ
        _ ≤ |γ| + gmax + |β| * ‖J‖ := add_le_add (add_le_add htr hg) le_rfl

@[simp, grind =]
lemma policyBellmanOp_apply (g : Finset κ → ℝ) (β : ℝ) (J : BoundedValFun ι γ)
    (P : traceBoundedPSD ι γ) :
    policyBellmanOp hπ g β J P =
      stageCost g P.1 (π P.1) +
        β * J ⟨covUpdate A W C V P.1 (π P.1), (isInvariantPolicy_iff.mp hπ P.1 P.2).2⟩ :=
  mkBoundedValFun_apply _ _ P

/-- Contraction inequality $\|T_\pi J - T_\pi J'\|_\infty \le \beta \|J - J'\|_\infty$ for
$\beta \ge 0$. -/
theorem norm_policyBellmanOp_sub_le (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (J J' : BoundedValFun ι γ) :
    ‖policyBellmanOp hπ g β J - policyBellmanOp hπ g β J'‖ ≤ β * ‖J - J'‖ := by
  refine norm_sub_le_of_forall_abs_le (mul_nonneg hβ₀ (norm_nonneg _)) fun P ↦ ?_
  have hsub : policyBellmanOp hπ g β J P - policyBellmanOp hπ g β J' P =
      β * (J ⟨covUpdate A W C V P.1 (π P.1), (isInvariantPolicy_iff.mp hπ P.1 P.2).2⟩ -
        J' ⟨covUpdate A W C V P.1 (π P.1), (isInvariantPolicy_iff.mp hπ P.1 P.2).2⟩) := by
    simp only [policyBellmanOp_apply]; ring
  rw [hsub, abs_mul, abs_of_nonneg hβ₀]
  exact mul_le_mul_of_nonneg_left (abs_sub_apply_le_norm J J' _) hβ₀

/-- Contraction witness for $T_\pi$ when $0 \le \beta < 1$. -/
theorem contractingWith_policyBellmanOp (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ContractingWith ⟨β, hβ₀⟩ (policyBellmanOp hπ g β) := by
  refine ⟨Subtype.mk_lt_mk.mpr hβ₁, LipschitzWith.of_dist_le_mul fun J J' ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]; exact norm_policyBellmanOp_sub_le hπ g hβ₀ J J'

/-- Pointwise monotonicity of $T_\pi$ for $\beta \ge 0$. -/
theorem policyBellmanOp_mono (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    {J J' : BoundedValFun ι γ} (hJJ' : ∀ P, J P ≤ J' P) (P : traceBoundedPSD ι γ) :
    policyBellmanOp hπ g β J P ≤ policyBellmanOp hπ g β J' P := by
  simp only [policyBellmanOp_apply]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hJJ' _) hβ₀)

/-- Policy value function $J^\pi \in B(\mathbb{S}_+^n(\gamma))$, the unique fixed point of
$T_\pi$ for $0 \le \beta < 1$. -/
noncomputable def policyValFun (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    BoundedValFun ι γ :=
  (contractingWith_policyBellmanOp hπ g hβ₀ hβ₁).fixedPoint (policyBellmanOp hπ g β)

/-- Fixed-point equation $J^\pi(P) = c(P, \pi(P)) + \beta J^\pi(f(P, \pi(P)))$. -/
theorem policyValFun_eq (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (P : traceBoundedPSD ι γ) :
    policyValFun hπ g hβ₀ hβ₁ P =
      stageCost g P.1 (π P.1) +
        β * policyValFun hπ g hβ₀ hβ₁
          ⟨covUpdate A W C V P.1 (π P.1), (isInvariantPolicy_iff.mp hπ P.1 P.2).2⟩ := by
  have hfix : policyBellmanOp hπ g β (policyValFun hπ g hβ₀ hβ₁) = policyValFun hπ g hβ₀ hβ₁ :=
    (contractingWith_policyBellmanOp hπ g hβ₀ hβ₁).fixedPoint_isFixedPt
  conv_lhs => rw [← hfix]
  exact policyBellmanOp_apply hπ g β _ P

/-- Uniqueness of the fixed point $J^\pi$ of $T_\pi$. -/
theorem eq_policyValFun_of_fixedPoint (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {J : BoundedValFun ι γ} (hJ : policyBellmanOp hπ g β J = J) :
    J = policyValFun hπ g hβ₀ hβ₁ :=
  (contractingWith_policyBellmanOp hπ g hβ₀ hβ₁).fixedPoint_unique hJ

/-- Uniform convergence $T_\pi^k J \to J^\pi$ in $B(\mathbb{S}_+^n(\gamma))$. -/
theorem tendsto_iterate_policyBellmanOp (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (J : BoundedValFun ι γ) :
    Tendsto (fun k ↦ (policyBellmanOp hπ g β)^[k] J) atTop (𝓝 (policyValFun hπ g hβ₀ hβ₁)) :=
  (contractingWith_policyBellmanOp hπ g hβ₀ hβ₁).tendsto_iterate_fixedPoint J

end PolicyOps

/-- Shift property of closed-loop covariance trajectories. -/
theorem covTrajectory_add_one (A W : Matrix ι ι ℝ) (C : Matrix κ ι ℝ) (V : Matrix κ κ ℝ)
    (π : Matrix ι ι ℝ → Finset κ) (P₀ : Matrix ι ι ℝ) (t : ℕ) :
    covTrajectory A W C V π P₀ (t + 1) =
      covTrajectory A W C V π (covUpdate A W C V P₀ (π P₀)) t := by
  induction t with
  | zero => simp
  | succ t ih => rw [covTrajectory_succ, ih, covTrajectory_succ]

/-- Finite-horizon partial-sum identity for policy iteration starting from $J_0 = 0$. -/
theorem iterate_policyBellmanOp_zero_apply {π : Matrix ι ι ℝ → Finset κ}
    (hπ : IsInvariantPolicy admissible γ A W C V π) (g : Finset κ → ℝ) (β : ℝ)
    (P : traceBoundedPSD ι γ) (k : ℕ) :
    ((policyBellmanOp hπ g β)^[k] 0) P =
      ∑ t ∈ Finset.range k, β ^ t *
        stageCost g (covTrajectory A W C V π P.1 t) (π (covTrajectory A W C V π P.1 t)) := by
  induction k generalizing P with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', policyBellmanOp_apply, ih, Finset.sum_range_succ',
      covTrajectory_zero, pow_zero, one_mul, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [covTrajectory_add_one, pow_succ', mul_assoc]

/-- Exact equality between $J^\pi(P)$ and the discounted cost series
$\sum_{t=0}^\infty \beta^t c(P_t, \pi(P_t))$. -/
theorem policyValFun_apply_eq_discountedCost {π : Matrix ι ι ℝ → Finset κ}
    (hπ : IsInvariantPolicy admissible γ A W C V π) (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (P : traceBoundedPSD ι γ) :
    policyValFun hπ g hβ₀ hβ₁ P = discountedCost g β A W C V π P.1 := by
  have h1 : Tendsto (fun k ↦ ((policyBellmanOp hπ g β)^[k] 0) P) atTop
      (𝓝 (policyValFun hπ g hβ₀ hβ₁ P)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by rw [Real.norm_eq_abs]; exact abs_sub_apply_le_norm _ _ P)
      (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_iterate_policyBellmanOp hπ g hβ₀ hβ₁ 0))
  have h2 : Tendsto (fun k ↦ ((policyBellmanOp hπ g β)^[k] 0) P) atTop
      (𝓝 (discountedCost g β A W C V π P.1)) := by
    simp_rw [iterate_policyBellmanOp_zero_apply]; rw [discountedCost_def]
    exact (summable_discountedStageCost g hβ₀ hβ₁ hπ P.2).hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique h1 h2

/-- Any greedy policy with respect to `covUpdate` belongs to $\Pi(\gamma)$. -/
theorem isInvariantPolicy_greedyPolicyFor (hadm : admissible.Nonempty)
    (hAsmp1 : HasInvariantPolicy admissible γ A W C V) (g : Finset κ → ℝ) (β : ℝ)
    (J : BoundedValFun ι γ) :
    IsInvariantPolicy admissible γ A W C V
      (greedyPolicyFor ((hasInvariantPolicy_iff hadm).mp hAsmp1) hadm g β J) := by
  rw [isInvariantPolicy_iff]; intro P hP
  exact mem_feasibleSensorsFor_iff.mp
    (greedyPolicyFor_mem_feasibleSensorsFor
      ((hasInvariantPolicy_iff hadm).mp hAsmp1) hadm g β J hP)

/-- Optimal stationary sensor selection policy $\pi^* \in \Pi(\gamma)$ greedy wrt $J^*$. -/
noncomputable def optimalPolicy (hadm : admissible.Nonempty)
    (hAsmp1 : HasInvariantPolicy admissible γ A W C V) (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) : Matrix ι ι ℝ → Finset κ :=
  greedyPolicyFor ((hasInvariantPolicy_iff hadm).mp hAsmp1) hadm g β
    (optimalValFun hadm hAsmp1 g hβ₀ hβ₁)

/-- The optimal policy $\pi^*$ belongs to $\Pi(\gamma)$. -/
theorem isInvariantPolicy_optimalPolicy (hadm : admissible.Nonempty)
    (hAsmp1 : HasInvariantPolicy admissible γ A W C V) (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) :
    IsInvariantPolicy admissible γ A W C V (optimalPolicy hadm hAsmp1 g hβ₀ hβ₁) :=
  isInvariantPolicy_greedyPolicyFor hadm hAsmp1 g β _

/-- Lower bound $J^*(P) \le J^\pi(P)$ for every invariant policy $\pi \in \Pi(\gamma)$. -/
theorem optimalValFun_le_policyValFun (hadm : admissible.Nonempty)
    (hAsmp1 : HasInvariantPolicy admissible γ A W C V) (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) {π : Matrix ι ι ℝ → Finset κ} (hπ : IsInvariantPolicy admissible γ A W C V π)
    (P : traceBoundedPSD ι γ) :
    optimalValFun hadm hAsmp1 g hβ₀ hβ₁ P ≤ policyValFun hπ g hβ₀ hβ₁ P := by
  have hstep : ∀ Q : traceBoundedPSD ι γ,
      optimalValFun hadm hAsmp1 g hβ₀ hβ₁ Q ≤
        policyBellmanOp hπ g β (optimalValFun hadm hAsmp1 g hβ₀ hβ₁) Q := by
    intro Q
    conv_lhs => rw [← bellmanOp_optimalValFun hadm hAsmp1 g hβ₀ hβ₁]
    rw [policyBellmanOp_apply]
    have hπQ := isInvariantPolicy_iff.mp hπ Q.1 Q.2
    exact bellmanOp_le hadm hAsmp1 g β _ Q hπQ.1 hπQ.2
  have hiter : ∀ k Q, optimalValFun hadm hAsmp1 g hβ₀ hβ₁ Q ≤
      ((policyBellmanOp hπ g β)^[k] (optimalValFun hadm hAsmp1 g hβ₀ hβ₁)) Q := fun k ↦ by
    induction k with
    | zero => intro Q; simp
    | succ k ih =>
      intro Q; rw [Function.iterate_succ_apply']
      exact (hstep Q).trans (policyBellmanOp_mono hπ g hβ₀ ih Q)
  have htend : Tendsto
      (fun k ↦ ((policyBellmanOp hπ g β)^[k] (optimalValFun hadm hAsmp1 g hβ₀ hβ₁)) P) atTop
      (𝓝 (policyValFun hπ g hβ₀ hβ₁ P)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by rw [Real.norm_eq_abs]; exact abs_sub_apply_le_norm _ _ P)
      (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_iterate_policyBellmanOp hπ g hβ₀ hβ₁ _))
  exact ge_of_tendsto htend (Eventually.of_forall fun k ↦ hiter k P)

/-- Optimality of $\pi^*$: its discounted cost equals $J^*(P)$ on $\mathbb{S}_+^n(\gamma)$. -/
theorem discountedCost_optimalPolicy_eq_optimalValFun (hadm : admissible.Nonempty)
    (hAsmp1 : HasInvariantPolicy admissible γ A W C V) (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (P : traceBoundedPSD ι γ) :
    discountedCost g β A W C V (optimalPolicy hadm hAsmp1 g hβ₀ hβ₁) P.1 =
      optimalValFun hadm hAsmp1 g hβ₀ hβ₁ P := by
  have hπ := isInvariantPolicy_optimalPolicy hadm hAsmp1 g hβ₀ hβ₁
  have hfix : policyBellmanOp hπ g β (optimalValFun hadm hAsmp1 g hβ₀ hβ₁) =
      optimalValFun hadm hAsmp1 g hβ₀ hβ₁ := by
    ext Q; rw [policyBellmanOp_apply]
    exact (stageCost_add_greedyPolicyFor_eq_stepBellmanOp
      ((hasInvariantPolicy_iff hadm).mp hAsmp1) hadm g β _ Q).trans
      (congrArg (fun J ↦ J Q) (bellmanOp_optimalValFun hadm hAsmp1 g hβ₀ hβ₁))
  rw [← policyValFun_apply_eq_discountedCost hπ g hβ₀ hβ₁ P,
    ← eq_policyValFun_of_fixedPoint hπ g hβ₀ hβ₁ hfix]

/-- Global optimality of $J^*$ over $\Pi(\gamma)$ for discounted sensor-selection cost. -/
theorem optimalValFun_le_discountedCost (hadm : admissible.Nonempty)
    (hAsmp1 : HasInvariantPolicy admissible γ A W C V) (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) {π : Matrix ι ι ℝ → Finset κ} (hπ : IsInvariantPolicy admissible γ A W C V π)
    (P : traceBoundedPSD ι γ) :
    optimalValFun hadm hAsmp1 g hβ₀ hβ₁ P ≤ discountedCost g β A W C V π P.1 := by
  rw [← policyValFun_apply_eq_discountedCost hπ g hβ₀ hβ₁ P]
  exact optimalValFun_le_policyValFun hadm hAsmp1 g hβ₀ hβ₁ hπ P

end PolicyEvaluation

/-! ### Omega-invariance, modified/upper Bellman operators, and finite-mesh value iteration -/

section ApproximateValueIteration

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]

/-- Repaired invariant-sensor condition: for every $P \in \mathbb{S}_+^n(\gamma)$, there exists
$S \in \mathrm{admissible}$ with $\Omega(f(P, S)) \in \mathbb{S}_+^n(\gamma)$. -/
def HasOmegaInvariantSensor (admissible : Finset (Finset κ)) (ε γ : ℝ) (A W : Matrix ι ι ℝ)
    (C : Matrix κ ι ℝ) (V : Matrix κ κ ℝ) : Prop :=
  ∀ P ∈ traceBoundedPSD ι γ, ∃ S ∈ admissible,
    operatorOmega ε (covUpdate A W C V P S) ∈ traceBoundedPSD ι γ

lemma hasOmegaInvariantSensor_def (admissible : Finset (Finset κ)) (ε γ : ℝ)
    (A W : Matrix ι ι ℝ) (C : Matrix κ ι ℝ) (V : Matrix κ κ ℝ) :
    HasOmegaInvariantSensor admissible ε γ A W C V =
      ∀ P ∈ traceBoundedPSD ι γ, ∃ S ∈ admissible,
        operatorOmega ε (covUpdate A W C V P S) ∈ traceBoundedPSD ι γ := by rfl

@[simp, grind =]
lemma hasOmegaInvariantSensor_iff {admissible : Finset (Finset κ)} {ε γ : ℝ}
    {A W : Matrix ι ι ℝ} {C : Matrix κ ι ℝ} {V : Matrix κ κ ℝ} :
    HasOmegaInvariantSensor admissible ε γ A W C V ↔
      ∀ P ∈ traceBoundedPSD ι γ, ∃ S ∈ admissible,
        operatorOmega ε (covUpdate A W C V P S) ∈ traceBoundedPSD ι γ := by rfl

/-- Uniform $\Omega$-invariance on $\mathbb{S}_+^n(\gamma)$ across all
$S \in \mathrm{admissible}$. -/
def IsUniformOmegaInvariant (admissible : Finset (Finset κ)) (ε γ : ℝ) (A W : Matrix ι ι ℝ)
    (C : Matrix κ ι ℝ) (V : Matrix κ κ ℝ) : Prop :=
  ∀ P ∈ traceBoundedPSD ι γ, ∀ S ∈ admissible,
    operatorOmega ε (covUpdate A W C V P S) ∈ traceBoundedPSD ι γ

lemma isUniformOmegaInvariant_def (admissible : Finset (Finset κ)) (ε γ : ℝ) (A W : Matrix ι ι ℝ)
    (C : Matrix κ ι ℝ) (V : Matrix κ κ ℝ) :
    IsUniformOmegaInvariant admissible ε γ A W C V =
      ∀ P ∈ traceBoundedPSD ι γ, ∀ S ∈ admissible,
        operatorOmega ε (covUpdate A W C V P S) ∈ traceBoundedPSD ι γ := by rfl

@[simp, grind =]
lemma isUniformOmegaInvariant_iff {admissible : Finset (Finset κ)} {ε γ : ℝ}
    {A W : Matrix ι ι ℝ} {C : Matrix κ ι ℝ} {V : Matrix κ κ ℝ} :
    IsUniformOmegaInvariant admissible ε γ A W C V ↔
      ∀ P ∈ traceBoundedPSD ι γ, ∀ S ∈ admissible,
        operatorOmega ε (covUpdate A W C V P S) ∈ traceBoundedPSD ι γ := by rfl

/-- Uniform $\Omega$-invariance implies `HasOmegaInvariantSensor` when `admissible` is
nonempty. -/
theorem IsUniformOmegaInvariant.hasOmegaInvariantSensor {admissible : Finset (Finset κ)}
    (hadm : admissible.Nonempty) {ε γ : ℝ} {A W : Matrix ι ι ℝ} {C : Matrix κ ι ℝ}
    {V : Matrix κ κ ℝ} (h : IsUniformOmegaInvariant admissible ε γ A W C V) :
    HasOmegaInvariantSensor admissible ε γ A W C V := by
  obtain ⟨S₀, hS₀⟩ := hadm
  exact fun P hP ↦ ⟨S₀, hS₀, isUniformOmegaInvariant_iff.mp h P hP S₀ hS₀⟩

/-- Sufficient condition for uniform $\Omega$-invariance under strict $2$-norm contraction
$A^\top A \preceq \rho I$ ($\rho < 1$), $W \succ 0$, $V \succ 0$, $\epsilon \ge 0$, and
$\gamma \ge (\mathrm{Tr}(W) + 2 \epsilon n^2) / (1 - \rho)$. -/
theorem isUniformOmegaInvariant_of_contraction {admissible : Finset (Finset κ)} {ε γ : ℝ}
    (hε : 0 ≤ ε) {A W : Matrix ι ι ℝ} (C : Matrix κ ι ℝ) {V : Matrix κ κ ℝ} {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hA : (ρ • (1 : Matrix ι ι ℝ) - Aᵀ * A).PosSemidef)
    (hW : W.PosDef) (hV : V.PosDef)
    (hγ : (W.trace + 2 * ε * (Fintype.card ι : ℝ) ^ 2) / (1 - ρ) ≤ γ) :
    IsUniformOmegaInvariant admissible ε γ A W C V := by
  intro P hP S _
  have hPm := mem_traceBoundedPSD_iff.mp hP
  refine mem_traceBoundedPSD_iff.mpr
    ⟨posSemidef_operatorOmega hε (posSemidef_covUpdate A C hW hV hPm.1 S), ?_⟩
  rw [trace_operatorOmega]
  have hle_prior := trace_le_of_posSemidef_sub (posSemidef_prior_sub_covUpdate A C hW hV hPm.1 S)
  have hconj := trace_conj_le_of_transpose_mul_self_le hA hPm.1
  have hρP := mul_le_mul_of_nonneg_left hPm.2 hρ₀
  have hmul : W.trace + 2 * ε * (Fintype.card ι : ℝ) ^ 2 ≤ γ * (1 - ρ) :=
    (div_le_iff₀ (sub_pos.mpr hρ₁)).mp hγ
  rw [Matrix.trace_add] at hle_prior; linarith

/-- Existence of $\gamma \ge 0$ satisfying `IsUniformOmegaInvariant` for strict $2$-norm
contraction $A^\top A \preceq \rho I$ ($\rho < 1$), $W \succ 0$, $V \succ 0$, $\epsilon \ge 0$. -/
theorem exists_isUniformOmegaInvariant_of_contraction (admissible : Finset (Finset κ))
    {ε : ℝ} (hε : 0 ≤ ε) {A W : Matrix ι ι ℝ} (C : Matrix κ ι ℝ) {V : Matrix κ κ ℝ} {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hA : (ρ • (1 : Matrix ι ι ℝ) - Aᵀ * A).PosSemidef)
    (hW : W.PosDef) (hV : V.PosDef) :
    ∃ γ : ℝ, 0 ≤ γ ∧ IsUniformOmegaInvariant admissible ε γ A W C V := by
  let γ : ℝ := (W.trace + 2 * ε * (Fintype.card ι : ℝ) ^ 2) / (1 - ρ)
  have hγ₀ : 0 ≤ γ := div_nonneg (add_nonneg hW.posSemidef.trace_nonneg (by positivity))
    (sub_pos.mpr hρ₁).le
  exact ⟨γ, hγ₀, isUniformOmegaInvariant_of_contraction hε C hρ₀ hρ₁ hA hW hV le_rfl⟩

/-- Under `HasOmegaInvariantSensor`, every $P \in \mathbb{S}_+^n(\gamma)$ admits
$S \in \mathrm{admissible}$ with $\Theta(f(P, S)) \in \mathbb{M}(\gamma)$. -/
theorem exists_quantizerTheta_mem_traceBoundedMesh_of_hasOmegaInvariantSensor
    {admissible : Finset (Finset κ)} {ε γ : ℝ} (hε : 0 < ε) {A W : Matrix ι ι ℝ}
    {C : Matrix κ ι ℝ} {V : Matrix κ κ ℝ} (hW : W.PosDef) (hV : V.PosDef)
    (hAsmp2 : HasOmegaInvariantSensor admissible ε γ A W C V) {P : Matrix ι ι ℝ}
    (hP : P ∈ traceBoundedPSD ι γ) :
    ∃ S ∈ admissible, quantizerTheta ε (covUpdate A W C V P S) ∈ traceBoundedMesh ι ε γ := by
  obtain ⟨S, hS, hΩ⟩ := hAsmp2 P hP
  exact ⟨S, hS, quantizerTheta_mem_traceBoundedMesh hε
    (posSemidef_covUpdate A C hW hV (mem_traceBoundedPSD_iff.mp hP).1 S) hΩ⟩

/-- Under `HasOmegaInvariantSensor`, every $P \in \mathbb{S}_+^n(\gamma)$ admits
$S \in \mathrm{admissible}$ with $\Theta(f(P, S)) \in \mathbb{S}_+^n(\gamma)$. -/
theorem hasThetaInvariantSensor_of_hasOmegaInvariantSensor {admissible : Finset (Finset κ)}
    {ε γ : ℝ} (hε : 0 < ε) {A W : Matrix ι ι ℝ} {C : Matrix κ ι ℝ} {V : Matrix κ κ ℝ}
    (hW : W.PosDef) (hV : V.PosDef) (hAsmp2 : HasOmegaInvariantSensor admissible ε γ A W C V) :
    ∀ P ∈ traceBoundedPSD ι γ,
      ∃ S ∈ admissible, quantizerTheta ε (covUpdate A W C V P S) ∈ traceBoundedPSD ι γ := by
  intro P hP
  obtain ⟨S, hS, hmesh⟩ :=
    exists_quantizerTheta_mem_traceBoundedMesh_of_hasOmegaInvariantSensor hε hW hV hAsmp2 hP
  exact ⟨S, hS, traceBoundedMesh_subset_traceBoundedPSD hε hmesh⟩

/-- `HasOmegaInvariantSensor` implies `HasInvariantPolicy` for $\epsilon \ge 0$, $W \succ 0$,
$V \succ 0$, and nonempty `admissible`. -/
theorem hasInvariantPolicy_of_hasOmegaInvariantSensor {admissible : Finset (Finset κ)}
    (hadm : admissible.Nonempty) {ε γ : ℝ} (hε : 0 ≤ ε) {A W : Matrix ι ι ℝ} {C : Matrix κ ι ℝ}
    {V : Matrix κ κ ℝ} (hW : W.PosDef) (hV : V.PosDef)
    (hAsmp2 : HasOmegaInvariantSensor admissible ε γ A W C V) :
    HasInvariantPolicy admissible γ A W C V := by
  rw [hasInvariantPolicy_iff hadm]; intro P hP
  obtain ⟨S, hS, hΩ⟩ := hAsmp2 P hP
  have hcov := posSemidef_covUpdate A C hW hV (mem_traceBoundedPSD_iff.mp hP).1 S
  have hsub : (operatorOmega ε (covUpdate A W C V P S) - covUpdate A W C V P S).PosSemidef := by
    rw [operatorOmega_def, add_sub_cancel_left]; exact Matrix.PosSemidef.one.smul (by positivity)
  exact ⟨S, hS, mem_traceBoundedPSD_of_le hcov hsub hΩ⟩

/-- Sensor selections keeping $\Theta(f(P, S)) \in \mathbb{S}_+^n(\gamma)$. -/
noncomputable def thetaFeasibleSensors (admissible : Finset (Finset κ)) (ε γ : ℝ)
    (A W : Matrix ι ι ℝ) (C : Matrix κ ι ℝ) (V : Matrix κ κ ℝ) (P : Matrix ι ι ℝ) :
    Finset (Finset κ) :=
  feasibleSensorsFor admissible γ (fun Q S ↦ quantizerTheta ε (covUpdate A W C V Q S)) P

lemma thetaFeasibleSensors_def (admissible : Finset (Finset κ)) (ε γ : ℝ) (A W : Matrix ι ι ℝ)
    (C : Matrix κ ι ℝ) (V : Matrix κ κ ℝ) (P : Matrix ι ι ℝ) :
    thetaFeasibleSensors admissible ε γ A W C V P =
      feasibleSensorsFor admissible γ (fun Q S ↦ quantizerTheta ε (covUpdate A W C V Q S)) P :=
  by rfl

@[simp, grind =]
lemma mem_thetaFeasibleSensors_iff {admissible : Finset (Finset κ)} {ε γ : ℝ}
    {A W : Matrix ι ι ℝ} {C : Matrix κ ι ℝ} {V : Matrix κ κ ℝ} {P : Matrix ι ι ℝ}
    {S : Finset κ} :
    S ∈ thetaFeasibleSensors admissible ε γ A W C V P ↔
      S ∈ admissible ∧ quantizerTheta ε (covUpdate A W C V P S) ∈ traceBoundedPSD ι γ := by
  rw [thetaFeasibleSensors_def, mem_feasibleSensorsFor_iff]

/-- Nonemptiness of `thetaFeasibleSensors` at $P \in \mathbb{S}_+^n(\gamma)$. -/
theorem nonempty_thetaFeasibleSensors {admissible : Finset (Finset κ)} {ε γ : ℝ} (hε : 0 < ε)
    {A W : Matrix ι ι ℝ} {C : Matrix κ ι ℝ} {V : Matrix κ κ ℝ} (hW : W.PosDef) (hV : V.PosDef)
    (hAsmp2 : HasOmegaInvariantSensor admissible ε γ A W C V) {P : Matrix ι ι ℝ}
    (hP : P ∈ traceBoundedPSD ι γ) :
    (thetaFeasibleSensors admissible ε γ A W C V P).Nonempty :=
  nonempty_feasibleSensorsFor
    (hasThetaInvariantSensor_of_hasOmegaInvariantSensor hε hW hV hAsmp2) hP

/-- Sensor selections keeping $\Omega(f(P, S)) \in \mathbb{S}_+^n(\gamma)$. -/
noncomputable def omegaFeasibleSensors (admissible : Finset (Finset κ)) (ε γ : ℝ)
    (A W : Matrix ι ι ℝ) (C : Matrix κ ι ℝ) (V : Matrix κ κ ℝ) (P : Matrix ι ι ℝ) :
    Finset (Finset κ) :=
  feasibleSensorsFor admissible γ (fun Q S ↦ operatorOmega ε (covUpdate A W C V Q S)) P

lemma omegaFeasibleSensors_def (admissible : Finset (Finset κ)) (ε γ : ℝ) (A W : Matrix ι ι ℝ)
    (C : Matrix κ ι ℝ) (V : Matrix κ κ ℝ) (P : Matrix ι ι ℝ) :
    omegaFeasibleSensors admissible ε γ A W C V P =
      feasibleSensorsFor admissible γ (fun Q S ↦ operatorOmega ε (covUpdate A W C V Q S)) P :=
  by rfl

@[simp, grind =]
lemma mem_omegaFeasibleSensors_iff {admissible : Finset (Finset κ)} {ε γ : ℝ}
    {A W : Matrix ι ι ℝ} {C : Matrix κ ι ℝ} {V : Matrix κ κ ℝ} {P : Matrix ι ι ℝ}
    {S : Finset κ} :
    S ∈ omegaFeasibleSensors admissible ε γ A W C V P ↔
      S ∈ admissible ∧ operatorOmega ε (covUpdate A W C V P S) ∈ traceBoundedPSD ι γ := by
  rw [omegaFeasibleSensors_def, mem_feasibleSensorsFor_iff]

/-- Nonemptiness of `omegaFeasibleSensors` at $P \in \mathbb{S}_+^n(\gamma)$. -/
theorem nonempty_omegaFeasibleSensors {admissible : Finset (Finset κ)} {ε γ : ℝ}
    {A W : Matrix ι ι ℝ} {C : Matrix κ ι ℝ} {V : Matrix κ κ ℝ}
    (hAsmp2 : HasOmegaInvariantSensor admissible ε γ A W C V) {P : Matrix ι ι ℝ}
    (hP : P ∈ traceBoundedPSD ι γ) :
    (omegaFeasibleSensors admissible ε γ A W C V P).Nonempty :=
  nonempty_feasibleSensorsFor (hasOmegaInvariantSensor_iff.mp hAsmp2) hP

/-- Inclusion of $\Omega$-feasible sensors inside $\Theta$-feasible sensors. -/
theorem omegaFeasibleSensors_subset_thetaFeasibleSensors (admissible : Finset (Finset κ))
    {ε : ℝ} (hε : 0 < ε) (γ : ℝ) {A W : Matrix ι ι ℝ} (C : Matrix κ ι ℝ) {V : Matrix κ κ ℝ}
    (hW : W.PosDef) (hV : V.PosDef) {P : Matrix ι ι ℝ} (hP : P.PosSemidef) :
    omegaFeasibleSensors admissible ε γ A W C V P ⊆
      thetaFeasibleSensors admissible ε γ A W C V P := by
  intro S hS; rw [mem_omegaFeasibleSensors_iff] at hS
  exact mem_thetaFeasibleSensors_iff.mpr
    ⟨hS.1, quantizerTheta_mem_traceBoundedPSD hε (posSemidef_covUpdate A C hW hV hP S) hS.2⟩

/-- Inclusion of $\Theta$-feasible sensors inside exact feasible sensors. -/
theorem thetaFeasibleSensors_subset_feasibleSensors (admissible : Finset (Finset κ))
    {ε : ℝ} (hε : 0 < ε) (γ : ℝ) {A W : Matrix ι ι ℝ} (C : Matrix κ ι ℝ) {V : Matrix κ κ ℝ}
    (hW : W.PosDef) (hV : V.PosDef) {P : Matrix ι ι ℝ} (hP : P.PosSemidef) :
    thetaFeasibleSensors admissible ε γ A W C V P ⊆
      feasibleSensors admissible γ A W C V P := by
  intro S hS; rw [mem_thetaFeasibleSensors_iff] at hS
  have hcov := posSemidef_covUpdate A C hW hV hP S
  exact mem_feasibleSensors_iff.mpr
    ⟨hS.1, mem_traceBoundedPSD_of_le hcov (posSemidef_quantizerTheta_sub hε hcov) hS.2⟩

/-- Equivalence of $\mathbb{M}(\gamma)$ and $\mathbb{S}_+^n(\gamma)$ membership on quantized
Kalman covariance updates $\Theta(f(P, S))$. -/
theorem quantizerTheta_covUpdate_mem_traceBoundedMesh_iff {ε γ : ℝ} (hε : 0 < ε)
    {A W : Matrix ι ι ℝ} {C : Matrix κ ι ℝ} {V : Matrix κ κ ℝ} (hW : W.PosDef) (hV : V.PosDef)
    {P : Matrix ι ι ℝ} (hP : P ∈ traceBoundedPSD ι γ) (S : Finset κ) :
    quantizerTheta ε (covUpdate A W C V P S) ∈ traceBoundedMesh ι ε γ ↔
      quantizerTheta ε (covUpdate A W C V P S) ∈ traceBoundedPSD ι γ := by
  refine ⟨fun h ↦ traceBoundedMesh_subset_traceBoundedPSD hε h, fun h ↦ ?_⟩
  have hcov := posSemidef_covUpdate A C hW hV (mem_traceBoundedPSD_iff.mp hP).1 S
  exact mem_traceBoundedMesh_iff.mpr
    ⟨quantizerTheta_mem_covMesh hε hcov, (mem_traceBoundedPSD_iff.mp h).2⟩

section ModifiedOps

variable {admissible : Finset (Finset κ)} {ε γ : ℝ} {A W : Matrix ι ι ℝ} {C : Matrix κ ι ℝ}
  {V : Matrix κ κ ℝ} (hε : 0 < ε) (hW : W.PosDef) (hV : V.PosDef)
  (hAsmp2 : HasOmegaInvariantSensor admissible ε γ A W C V)

/-- Modified Bellman operator
$(\bar{T}J)(P) = \min_S \{ c(P, S) + \beta J(\Theta(f(P, S))) \}$. -/
noncomputable def modifiedBellmanOp (g : Finset κ → ℝ) (β : ℝ) (J : BoundedValFun ι γ) :
    BoundedValFun ι γ :=
  stepBellmanOp (hasThetaInvariantSensor_of_hasOmegaInvariantSensor hε hW hV hAsmp2) g β J

lemma modifiedBellmanOp_def (g : Finset κ → ℝ) (β : ℝ) (J : BoundedValFun ι γ) :
    modifiedBellmanOp hε hW hV hAsmp2 g β J =
      stepBellmanOp (hasThetaInvariantSensor_of_hasOmegaInvariantSensor hε hW hV hAsmp2) g β J :=
  by rfl

lemma modifiedBellmanOp_apply (g : Finset κ → ℝ) (β : ℝ) (J : BoundedValFun ι γ)
    (P : traceBoundedPSD ι γ) :
    modifiedBellmanOp hε hW hV hAsmp2 g β J P =
      (thetaFeasibleSensors admissible ε γ A W C V P.1).attach.inf'
        (Finset.attach_nonempty_iff.mpr (nonempty_thetaFeasibleSensors hε hW hV hAsmp2 P.2))
        fun S ↦ stageCost g P.1 S.1 +
          β * J ⟨quantizerTheta ε (covUpdate A W C V P.1 S.1),
            (mem_thetaFeasibleSensors_iff.mp S.2).2⟩ := by
  rw [modifiedBellmanOp_def, stepBellmanOp_apply]; rfl

/-- Upper bound on `modifiedBellmanOp` from any $\Theta$-feasible sensor selection. -/
theorem modifiedBellmanOp_le (g : Finset κ → ℝ) (β : ℝ) (J : BoundedValFun ι γ)
    (P : traceBoundedPSD ι γ) {S : Finset κ} (hS : S ∈ admissible)
    (hΘ : quantizerTheta ε (covUpdate A W C V P.1 S) ∈ traceBoundedPSD ι γ) :
    modifiedBellmanOp hε hW hV hAsmp2 g β J P ≤
      stageCost g P.1 S + β * J ⟨quantizerTheta ε (covUpdate A W C V P.1 S), hΘ⟩ :=
  stepBellmanOp_le (hasThetaInvariantSensor_of_hasOmegaInvariantSensor hε hW hV hAsmp2) g β J P
    hS hΘ

/-- Lower bound on `modifiedBellmanOp` from a uniform lower bound. -/
theorem le_modifiedBellmanOp (g : Finset κ → ℝ) (β : ℝ) (J : BoundedValFun ι γ)
    (P : traceBoundedPSD ι γ) {r : ℝ}
    (hr : ∀ S ∈ admissible,
      ∀ hΘ : quantizerTheta ε (covUpdate A W C V P.1 S) ∈ traceBoundedPSD ι γ,
      r ≤ stageCost g P.1 S + β * J ⟨quantizerTheta ε (covUpdate A W C V P.1 S), hΘ⟩) :
    r ≤ modifiedBellmanOp hε hW hV hAsmp2 g β J P :=
  le_stepBellmanOp (hasThetaInvariantSensor_of_hasOmegaInvariantSensor hε hW hV hAsmp2) g β J P hr

/-- Pointwise monotonicity of $\bar{T}$ for $\beta \ge 0$. -/
theorem modifiedBellmanOp_mono (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) {J J' : BoundedValFun ι γ}
    (hJJ' : ∀ P, J P ≤ J' P) (P : traceBoundedPSD ι γ) :
    modifiedBellmanOp hε hW hV hAsmp2 g β J P ≤ modifiedBellmanOp hε hW hV hAsmp2 g β J' P :=
  stepBellmanOp_mono (hasThetaInvariantSensor_of_hasOmegaInvariantSensor hε hW hV hAsmp2)
    g hβ₀ hJJ' P

/-- Contraction inequality $\|\bar{T}J - \bar{T}J'\|_\infty \le \beta \|J - J'\|_\infty$ for
$\beta \ge 0$. -/
theorem norm_modifiedBellmanOp_sub_le (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (J J' : BoundedValFun ι γ) :
    ‖modifiedBellmanOp hε hW hV hAsmp2 g β J - modifiedBellmanOp hε hW hV hAsmp2 g β J'‖ ≤
      β * ‖J - J'‖ :=
  norm_stepBellmanOp_sub_le (hasThetaInvariantSensor_of_hasOmegaInvariantSensor hε hW hV hAsmp2)
    g hβ₀ J J'

/-- Contraction witness for $\bar{T}$ when $0 \le \beta < 1$. -/
theorem contractingWith_modifiedBellmanOp (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) : ContractingWith ⟨β, hβ₀⟩ (modifiedBellmanOp hε hW hV hAsmp2 g β) :=
  contractingWith_stepBellmanOp
    (hasThetaInvariantSensor_of_hasOmegaInvariantSensor hε hW hV hAsmp2) g hβ₀ hβ₁

/-- Unique fixed point $\bar{J}^* \in B(\mathbb{S}_+^n(\gamma))$ of $\bar{T}$. -/
noncomputable def modifiedOptimalValFun (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    BoundedValFun ι γ :=
  stepOptimalValFun (hasThetaInvariantSensor_of_hasOmegaInvariantSensor hε hW hV hAsmp2) g hβ₀ hβ₁

/-- Fixed-point equation $\bar{T} \bar{J}^* = \bar{J}^*$. -/
theorem modifiedBellmanOp_modifiedOptimalValFun (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) :
    modifiedBellmanOp hε hW hV hAsmp2 g β (modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁) =
      modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁ :=
  stepBellmanOp_stepOptimalValFun
    (hasThetaInvariantSensor_of_hasOmegaInvariantSensor hε hW hV hAsmp2) g hβ₀ hβ₁

/-- Pointwise fixed-point equation for $\bar{J}^*$. -/
theorem modifiedOptimalValFun_eq_inf' (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (P : traceBoundedPSD ι γ) :
    modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁ P =
      (thetaFeasibleSensors admissible ε γ A W C V P.1).attach.inf'
        (Finset.attach_nonempty_iff.mpr (nonempty_thetaFeasibleSensors hε hW hV hAsmp2 P.2))
        fun S ↦ stageCost g P.1 S.1 +
          β * modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁
            ⟨quantizerTheta ε (covUpdate A W C V P.1 S.1),
              (mem_thetaFeasibleSensors_iff.mp S.2).2⟩ := by
  conv_lhs => rw [← modifiedBellmanOp_modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁]
  exact modifiedBellmanOp_apply hε hW hV hAsmp2 g β _ P

/-- Uniqueness of the fixed point $\bar{J}^*$ of $\bar{T}$. -/
theorem eq_modifiedOptimalValFun_of_fixedPoint (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) {J : BoundedValFun ι γ} (hJ : modifiedBellmanOp hε hW hV hAsmp2 g β J = J) :
    J = modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁ :=
  eq_stepOptimalValFun_of_fixedPoint
    (hasThetaInvariantSensor_of_hasOmegaInvariantSensor hε hW hV hAsmp2) g hβ₀ hβ₁ hJ

/-- Uniform convergence $\bar{T}^k J \to \bar{J}^*$ in $B(\mathbb{S}_+^n(\gamma))$. -/
theorem tendsto_iterate_modifiedBellmanOp (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (J : BoundedValFun ι γ) :
    Tendsto (fun k ↦ (modifiedBellmanOp hε hW hV hAsmp2 g β)^[k] J) atTop
      (𝓝 (modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁)) :=
  tendsto_iterate_stepBellmanOp
    (hasThetaInvariantSensor_of_hasOmegaInvariantSensor hε hW hV hAsmp2) g hβ₀ hβ₁ J

/-- Uniform norm convergence $\lim_{k \to \infty} \|\bar{T}^k J - \bar{J}^*\|_\infty = 0$. -/
theorem tendsto_iterate_modifiedBellmanOp_norm (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (J : BoundedValFun ι γ) :
    Tendsto (fun k ↦ ‖(modifiedBellmanOp hε hW hV hAsmp2 g β)^[k] J -
      modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁‖) atTop (𝓝 0) :=
  tendsto_iterate_stepBellmanOp_norm
    (hasThetaInvariantSensor_of_hasOmegaInvariantSensor hε hW hV hAsmp2) g hβ₀ hβ₁ J

/-- Upper-bound monotonicity for $\bar{J}^*$: if $\bar{T}U \le U$ pointwise, then
$\bar{J}^* \le U$. -/
theorem modifiedOptimalValFun_le_of_le (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {U : BoundedValFun ι γ} (hU : ∀ P, modifiedBellmanOp hε hW hV hAsmp2 g β U P ≤ U P)
    (P : traceBoundedPSD ι γ) :
    modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁ P ≤ U P :=
  stepOptimalValFun_le_of_stepBellmanOp_le
    (hasThetaInvariantSensor_of_hasOmegaInvariantSensor hε hW hV hAsmp2) g hβ₀ hβ₁ hU P

/-- Lower-bound monotonicity for $\bar{J}^*$: if $L \le \bar{T}L$ pointwise, then
$L \le \bar{J}^*$. -/
theorem le_modifiedOptimalValFun_of_le (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    {L : BoundedValFun ι γ} (hL : ∀ P, L P ≤ modifiedBellmanOp hε hW hV hAsmp2 g β L P)
    (P : traceBoundedPSD ι γ) :
    L P ≤ modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁ P :=
  le_stepOptimalValFun_of_le_stepBellmanOp
    (hasThetaInvariantSensor_of_hasOmegaInvariantSensor hε hW hV hAsmp2) g hβ₀ hβ₁ hL P

/-- Suboptimal stationary policy $\pi'$ greedy wrt $\bar{J}^*$ evaluated at $f(P, S)$. -/
noncomputable def suboptimalPolicy (hadm : admissible.Nonempty) (g : Finset κ → ℝ) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) : Matrix ι ι ℝ → Finset κ :=
  greedyPolicyFor
    ((hasInvariantPolicy_iff hadm).mp
      (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε.le hW hV hAsmp2))
    hadm g β (modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁)

/-- The suboptimal policy $\pi'$ belongs to $\Pi(\gamma)$. -/
theorem isInvariantPolicy_suboptimalPolicy (hadm : admissible.Nonempty) (g : Finset κ → ℝ) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    IsInvariantPolicy admissible γ A W C V
      (suboptimalPolicy hε hW hV hAsmp2 hadm g hβ₀ hβ₁) :=
  isInvariantPolicy_greedyPolicyFor hadm
    (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε.le hW hV hAsmp2) g β _

/-- At any $P \in \mathbb{S}_+^n(\gamma)$, $\pi'(P)$ is feasible for the exact update $f$. -/
theorem suboptimalPolicy_mem_feasibleSensors (hadm : admissible.Nonempty) (g : Finset κ → ℝ)
    {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {P : Matrix ι ι ℝ} (hP : P ∈ traceBoundedPSD ι γ) :
    suboptimalPolicy hε hW hV hAsmp2 hadm g hβ₀ hβ₁ P ∈
      feasibleSensors admissible γ A W C V P :=
  greedyPolicyFor_mem_feasibleSensorsFor
    ((hasInvariantPolicy_iff hadm).mp
      (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε.le hW hV hAsmp2))
    hadm g β _ hP

/-- Greedy optimality identity for $\pi'$:
$c(P, \pi'(P)) + \beta \bar{J}^*(f(P, \pi'(P))) = (T\bar{J}^*)(P)$. -/
theorem suboptimalPolicy_min_eq (hadm : admissible.Nonempty) (g : Finset κ → ℝ) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (P : traceBoundedPSD ι γ) :
    stageCost g P.1 (suboptimalPolicy hε hW hV hAsmp2 hadm g hβ₀ hβ₁ P.1) +
        β * modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁
          ⟨covUpdate A W C V P.1 (suboptimalPolicy hε hW hV hAsmp2 hadm g hβ₀ hβ₁ P.1),
            (isInvariantPolicy_iff.mp
              (isInvariantPolicy_suboptimalPolicy hε hW hV hAsmp2 hadm g hβ₀ hβ₁) P.1 P.2).2⟩ =
      bellmanOp hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε.le hW hV hAsmp2)
        g β (modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁) P :=
  stageCost_add_greedyPolicyFor_eq_stepBellmanOp
    ((hasInvariantPolicy_iff hadm).mp
      (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε.le hW hV hAsmp2))
    hadm g β _ P

/-- Pairwise greedy inequality for $\pi'$ against any feasible sensor selection $S$. -/
theorem suboptimalPolicy_le (hadm : admissible.Nonempty) (g : Finset κ → ℝ) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (P : traceBoundedPSD ι γ) {S : Finset κ} (hS : S ∈ admissible)
    (hcov : covUpdate A W C V P.1 S ∈ traceBoundedPSD ι γ) :
    stageCost g P.1 (suboptimalPolicy hε hW hV hAsmp2 hadm g hβ₀ hβ₁ P.1) +
        β * modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁
          ⟨covUpdate A W C V P.1 (suboptimalPolicy hε hW hV hAsmp2 hadm g hβ₀ hβ₁ P.1),
            (isInvariantPolicy_iff.mp
              (isInvariantPolicy_suboptimalPolicy hε hW hV hAsmp2 hadm g hβ₀ hβ₁) P.1 P.2).2⟩ ≤
      stageCost g P.1 S +
        β * modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁ ⟨covUpdate A W C V P.1 S, hcov⟩ := by
  rw [suboptimalPolicy_min_eq]
  exact bellmanOp_le hadm (hasInvariantPolicy_of_hasOmegaInvariantSensor hadm hε.le hW hV hAsmp2)
    g β _ P hS hcov

/-- Value function $J^{\pi'} \in B(\mathbb{S}_+^n(\gamma))$ of the suboptimal policy $\pi'$. -/
noncomputable def suboptimalPolicyValFun (hadm : admissible.Nonempty) (g : Finset κ → ℝ) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) : BoundedValFun ι γ :=
  policyValFun (isInvariantPolicy_suboptimalPolicy hε hW hV hAsmp2 hadm g hβ₀ hβ₁) g hβ₀ hβ₁

lemma suboptimalPolicyValFun_def (hadm : admissible.Nonempty) (g : Finset κ → ℝ) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    suboptimalPolicyValFun hε hW hV hAsmp2 hadm g hβ₀ hβ₁ =
      policyValFun (isInvariantPolicy_suboptimalPolicy hε hW hV hAsmp2 hadm g hβ₀ hβ₁)
        g hβ₀ hβ₁ := by rfl

/-- Fixed-point equation for $J^{\pi'}$. -/
theorem suboptimalPolicyValFun_eq (hadm : admissible.Nonempty) (g : Finset κ → ℝ) {β : ℝ}
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (P : traceBoundedPSD ι γ) :
    suboptimalPolicyValFun hε hW hV hAsmp2 hadm g hβ₀ hβ₁ P =
      stageCost g P.1 (suboptimalPolicy hε hW hV hAsmp2 hadm g hβ₀ hβ₁ P.1) +
        β * suboptimalPolicyValFun hε hW hV hAsmp2 hadm g hβ₀ hβ₁
          ⟨covUpdate A W C V P.1 (suboptimalPolicy hε hW hV hAsmp2 hadm g hβ₀ hβ₁ P.1),
            (isInvariantPolicy_iff.mp
              (isInvariantPolicy_suboptimalPolicy hε hW hV hAsmp2 hadm g hβ₀ hβ₁) P.1 P.2).2⟩ :=
  policyValFun_eq (isInvariantPolicy_suboptimalPolicy hε hW hV hAsmp2 hadm g hβ₀ hβ₁) g hβ₀ hβ₁ P

/-- Exact equality between $J^{\pi'}(P)$ and the discounted cost of $\pi'$. -/
theorem suboptimalPolicyValFun_apply_eq_discountedCost (hadm : admissible.Nonempty)
    (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (P : traceBoundedPSD ι γ) :
    suboptimalPolicyValFun hε hW hV hAsmp2 hadm g hβ₀ hβ₁ P =
      discountedCost g β A W C V (suboptimalPolicy hε hW hV hAsmp2 hadm g hβ₀ hβ₁) P.1 :=
  policyValFun_apply_eq_discountedCost
    (isInvariantPolicy_suboptimalPolicy hε hW hV hAsmp2 hadm g hβ₀ hβ₁) g hβ₀ hβ₁ P

/-- Finite-mesh Bellman operator acting on functions $v : \mathbb{M}(\gamma) \to \mathbb{R}$. -/
noncomputable def meshBellmanOp (g : Finset κ → ℝ) (β : ℝ) (v : traceBoundedMesh ι ε γ → ℝ)
    (Q : traceBoundedMesh ι ε γ) : ℝ :=
  (thetaFeasibleSensors admissible ε γ A W C V Q.1).attach.inf'
    (Finset.attach_nonempty_iff.mpr
      (nonempty_thetaFeasibleSensors hε hW hV hAsmp2
        (traceBoundedMesh_subset_traceBoundedPSD hε Q.2)))
    fun S ↦ stageCost g Q.1 S.1 +
      β * v ⟨quantizerTheta ε (covUpdate A W C V Q.1 S.1),
        (quantizerTheta_covUpdate_mem_traceBoundedMesh_iff hε hW hV
          (traceBoundedMesh_subset_traceBoundedPSD hε Q.2) S.1).mpr
          ((mem_thetaFeasibleSensors_iff.mp S.2).2)⟩

lemma meshBellmanOp_apply (g : Finset κ → ℝ) (β : ℝ) (v : traceBoundedMesh ι ε γ → ℝ)
    (Q : traceBoundedMesh ι ε γ) :
    meshBellmanOp hε hW hV hAsmp2 g β v Q =
      (thetaFeasibleSensors admissible ε γ A W C V Q.1).attach.inf'
        (Finset.attach_nonempty_iff.mpr
          (nonempty_thetaFeasibleSensors hε hW hV hAsmp2
            (traceBoundedMesh_subset_traceBoundedPSD hε Q.2)))
        fun S ↦ stageCost g Q.1 S.1 +
          β * v ⟨quantizerTheta ε (covUpdate A W C V Q.1 S.1),
            (quantizerTheta_covUpdate_mem_traceBoundedMesh_iff hε hW hV
              (traceBoundedMesh_subset_traceBoundedPSD hε Q.2) S.1).mpr
              ((mem_thetaFeasibleSensors_iff.mp S.2).2)⟩ := by rfl

/-- Extend a finite-mesh value function $v : \mathbb{M}(\gamma) \to \mathbb{R}$ to
$B(\mathbb{S}_+^n(\gamma))$ via one Bellman backup step. -/
noncomputable def recoverFromMesh (g : Finset κ → ℝ) (β : ℝ) (v : traceBoundedMesh ι ε γ → ℝ) :
    BoundedValFun ι γ :=
  let vmax : ℝ := sSup (Set.range fun Q : traceBoundedMesh ι ε γ ↦ |v Q|)
  let gmax : ℝ := if h : admissible.Nonempty then admissible.sup' h (fun S ↦ |g S|) else 0
  mkBoundedValFun
    (fun P ↦
      (thetaFeasibleSensors admissible ε γ A W C V P.1).attach.inf'
        (Finset.attach_nonempty_iff.mpr (nonempty_thetaFeasibleSensors hε hW hV hAsmp2 P.2))
        fun S ↦ stageCost g P.1 S.1 +
          β * v ⟨quantizerTheta ε (covUpdate A W C V P.1 S.1),
            (quantizerTheta_covUpdate_mem_traceBoundedMesh_iff hε hW hV P.2 S.1).mpr
              ((mem_thetaFeasibleSensors_iff.mp S.2).2)⟩)
    (C := |γ| + gmax + |β| * vmax)
    fun P ↦ by
      refine abs_inf'_le _ _ _ fun S _ ↦ ?_
      have hP := mem_traceBoundedPSD_iff.mp P.2
      have hS := mem_thetaFeasibleSensors_iff.mp S.2
      have hadm : admissible.Nonempty := ⟨S.1, hS.1⟩
      have htr : |P.1.trace| ≤ |γ| := by
        rw [abs_of_nonneg hP.1.trace_nonneg]; exact hP.2.trans (le_abs_self γ)
      have hg : |g S.1| ≤ gmax := by
        dsimp only [gmax]; simp only [hadm, ↓reduceDIte]
        exact Finset.le_sup' (fun T ↦ |g T|) hS.1
      have _ : Finite (traceBoundedMesh ι ε γ) := (finite_traceBoundedMesh hε).to_subtype
      have hbdd : BddAbove (Set.range fun Q : traceBoundedMesh ι ε γ ↦ |v Q|) :=
        (Set.finite_range _).bddAbove
      let Q : traceBoundedMesh ι ε γ := ⟨quantizerTheta ε (covUpdate A W C V P.1 S.1),
        (quantizerTheta_covUpdate_mem_traceBoundedMesh_iff hε hW hV P.2 S.1).mpr hS.2⟩
      have hv : |v Q| ≤ vmax := le_csSup hbdd (Set.mem_range_self _)
      have hβv : |β * v Q| ≤ |β| * vmax := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hv (abs_nonneg β)
      calc |stageCost g P.1 S.1 + β * v Q|
          ≤ |stageCost g P.1 S.1| + |β * v Q| := abs_add_le _ _
        _ ≤ (|P.1.trace| + |g S.1|) + |β| * vmax := by
          rw [stageCost_apply]; exact add_le_add (abs_add_le _ _) hβv
        _ ≤ |γ| + gmax + |β| * vmax := add_le_add (add_le_add htr hg) le_rfl

lemma recoverFromMesh_apply (g : Finset κ → ℝ) (β : ℝ) (v : traceBoundedMesh ι ε γ → ℝ)
    (P : traceBoundedPSD ι γ) :
    recoverFromMesh hε hW hV hAsmp2 g β v P =
      (thetaFeasibleSensors admissible ε γ A W C V P.1).attach.inf'
        (Finset.attach_nonempty_iff.mpr (nonempty_thetaFeasibleSensors hε hW hV hAsmp2 P.2))
        fun S ↦ stageCost g P.1 S.1 +
          β * v ⟨quantizerTheta ε (covUpdate A W C V P.1 S.1),
            (quantizerTheta_covUpdate_mem_traceBoundedMesh_iff hε hW hV P.2 S.1).mpr
              ((mem_thetaFeasibleSensors_iff.mp S.2).2)⟩ :=
  mkBoundedValFun_apply _ _ P

/-- One step of `modifiedBellmanOp` depends on $J$ only through its restriction to
$\mathbb{M}(\gamma)$. -/
theorem modifiedBellmanOp_eq_recoverFromMesh_restrict (g : Finset κ → ℝ) (β : ℝ)
    (J : BoundedValFun ι γ) :
    modifiedBellmanOp hε hW hV hAsmp2 g β J =
      recoverFromMesh hε hW hV hAsmp2 g β
        (fun Q ↦ J ⟨Q.1, traceBoundedMesh_subset_traceBoundedPSD hε Q.2⟩) := by
  ext P; rw [modifiedBellmanOp_apply, recoverFromMesh_apply]

/-- Restriction of $\bar{T}^k J$ to $\mathbb{M}(\gamma)$ coincides with $k$ iterates of the
finite-mesh Bellman operator. -/
theorem modifiedBellmanOp_iterate_on_mesh (g : Finset κ → ℝ) (β : ℝ) (J : BoundedValFun ι γ)
    (k : ℕ) (Q : traceBoundedMesh ι ε γ) :
    ((modifiedBellmanOp hε hW hV hAsmp2 g β)^[k] J)
        ⟨Q.1, traceBoundedMesh_subset_traceBoundedPSD hε Q.2⟩ =
      ((meshBellmanOp hε hW hV hAsmp2 g β)^[k]
        (fun M ↦ J ⟨M.1, traceBoundedMesh_subset_traceBoundedPSD hε M.2⟩)) Q := by
  induction k generalizing Q with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      modifiedBellmanOp_apply, meshBellmanOp_apply]
    refine Finset.inf'_congr _ rfl fun S _ ↦ ?_
    congr 2; exact ih ⟨quantizerTheta ε (covUpdate A W C V Q.1 S.1), _⟩

/-- Exact reconstruction of $\bar{T}^{k+1} J$ on $\mathbb{S}_+^n(\gamma)$ from the $k$-th
finite-mesh iterate on $\mathbb{M}(\gamma)$. -/
theorem modifiedBellmanOp_succ_eq_recoverFromMesh (g : Finset κ → ℝ) (β : ℝ)
    (J : BoundedValFun ι γ) (k : ℕ) :
    (modifiedBellmanOp hε hW hV hAsmp2 g β)^[k + 1] J =
      recoverFromMesh hε hW hV hAsmp2 g β
        ((meshBellmanOp hε hW hV hAsmp2 g β)^[k]
          (fun M ↦ J ⟨M.1, traceBoundedMesh_subset_traceBoundedPSD hε M.2⟩)) := by
  rw [Function.iterate_succ_apply', modifiedBellmanOp_eq_recoverFromMesh_restrict]
  congr 1; ext Q; exact modifiedBellmanOp_iterate_on_mesh hε hW hV hAsmp2 g β J k Q

/-- Convergence of finite-mesh value iteration to $\bar{J}^*|_{\mathbb{M}(\gamma)}$. -/
theorem tendsto_iterate_meshBellmanOp (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (J : BoundedValFun ι γ) :
    Tendsto
      (fun k ↦ (meshBellmanOp hε hW hV hAsmp2 g β)^[k]
        (fun M ↦ J ⟨M.1, traceBoundedMesh_subset_traceBoundedPSD hε M.2⟩))
      atTop
      (𝓝 fun Q ↦ modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁
        ⟨Q.1, traceBoundedMesh_subset_traceBoundedPSD hε Q.2⟩) := by
  refine tendsto_pi_nhds.mpr fun Q ↦ ?_
  simp_rw [← modifiedBellmanOp_iterate_on_mesh hε hW hV hAsmp2 g β J _ Q]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ by
      rw [Real.norm_eq_abs]
      exact abs_sub_apply_le_norm _ _ ⟨Q.1, traceBoundedMesh_subset_traceBoundedPSD hε Q.2⟩)
    (tendsto_iterate_modifiedBellmanOp_norm hε hW hV hAsmp2 g hβ₀ hβ₁ J)

/-- Exact recovery of $\bar{J}^*$ on $\mathbb{S}_+^n(\gamma)$ from its finite-mesh restriction
$\bar{J}^*|_{\mathbb{M}(\gamma)}$. -/
theorem recoverFromMesh_modifiedOptimalValFun (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) :
    recoverFromMesh hε hW hV hAsmp2 g β
        (fun M ↦ modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁
          ⟨M.1, traceBoundedMesh_subset_traceBoundedPSD hε M.2⟩) =
      modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁ := by
  rw [← modifiedBellmanOp_eq_recoverFromMesh_restrict,
    modifiedBellmanOp_modifiedOptimalValFun hε hW hV hAsmp2 g hβ₀ hβ₁]

end ModifiedOps

section UpperOps

variable {admissible : Finset (Finset κ)} {ε γ : ℝ} {A W : Matrix ι ι ℝ} {C : Matrix κ ι ℝ}
  {V : Matrix κ κ ℝ} (hAsmp2 : HasOmegaInvariantSensor admissible ε γ A W C V)

/-- Upper Bellman operator $(\hat{T}J)(P) = \min_S \{ c(P, S) + \beta J(\Omega(f(P, S))) \}$. -/
noncomputable def upperBellmanOp (g : Finset κ → ℝ) (β : ℝ) (J : BoundedValFun ι γ) :
    BoundedValFun ι γ :=
  stepBellmanOp (hasOmegaInvariantSensor_iff.mp hAsmp2) g β J

lemma upperBellmanOp_def (g : Finset κ → ℝ) (β : ℝ) (J : BoundedValFun ι γ) :
    upperBellmanOp hAsmp2 g β J =
      stepBellmanOp (hasOmegaInvariantSensor_iff.mp hAsmp2) g β J := by rfl

lemma upperBellmanOp_apply (g : Finset κ → ℝ) (β : ℝ) (J : BoundedValFun ι γ)
    (P : traceBoundedPSD ι γ) :
    upperBellmanOp hAsmp2 g β J P =
      (omegaFeasibleSensors admissible ε γ A W C V P.1).attach.inf'
        (Finset.attach_nonempty_iff.mpr (nonempty_omegaFeasibleSensors hAsmp2 P.2))
        fun S ↦ stageCost g P.1 S.1 +
          β * J ⟨operatorOmega ε (covUpdate A W C V P.1 S.1),
            (mem_omegaFeasibleSensors_iff.mp S.2).2⟩ := by
  rw [upperBellmanOp_def, stepBellmanOp_apply]; rfl

/-- Upper bound on `upperBellmanOp` from any $\Omega$-feasible sensor selection. -/
theorem upperBellmanOp_le (g : Finset κ → ℝ) (β : ℝ) (J : BoundedValFun ι γ)
    (P : traceBoundedPSD ι γ) {S : Finset κ} (hS : S ∈ admissible)
    (hΩ : operatorOmega ε (covUpdate A W C V P.1 S) ∈ traceBoundedPSD ι γ) :
    upperBellmanOp hAsmp2 g β J P ≤
      stageCost g P.1 S + β * J ⟨operatorOmega ε (covUpdate A W C V P.1 S), hΩ⟩ :=
  stepBellmanOp_le (hasOmegaInvariantSensor_iff.mp hAsmp2) g β J P hS hΩ

/-- Lower bound on `upperBellmanOp` from a uniform lower bound. -/
theorem le_upperBellmanOp (g : Finset κ → ℝ) (β : ℝ) (J : BoundedValFun ι γ)
    (P : traceBoundedPSD ι γ) {r : ℝ}
    (hr : ∀ S ∈ admissible,
      ∀ hΩ : operatorOmega ε (covUpdate A W C V P.1 S) ∈ traceBoundedPSD ι γ,
      r ≤ stageCost g P.1 S + β * J ⟨operatorOmega ε (covUpdate A W C V P.1 S), hΩ⟩) :
    r ≤ upperBellmanOp hAsmp2 g β J P :=
  le_stepBellmanOp (hasOmegaInvariantSensor_iff.mp hAsmp2) g β J P hr

/-- Pointwise monotonicity of $\hat{T}$ for $\beta \ge 0$. -/
theorem upperBellmanOp_mono (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) {J J' : BoundedValFun ι γ}
    (hJJ' : ∀ P, J P ≤ J' P) (P : traceBoundedPSD ι γ) :
    upperBellmanOp hAsmp2 g β J P ≤ upperBellmanOp hAsmp2 g β J' P :=
  stepBellmanOp_mono (hasOmegaInvariantSensor_iff.mp hAsmp2) g hβ₀ hJJ' P

/-- Contraction inequality $\|\hat{T}J - \hat{T}J'\|_\infty \le \beta \|J - J'\|_\infty$ for
$\beta \ge 0$. -/
theorem norm_upperBellmanOp_sub_le (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (J J' : BoundedValFun ι γ) :
    ‖upperBellmanOp hAsmp2 g β J - upperBellmanOp hAsmp2 g β J'‖ ≤ β * ‖J - J'‖ :=
  norm_stepBellmanOp_sub_le (hasOmegaInvariantSensor_iff.mp hAsmp2) g hβ₀ J J'

/-- Contraction witness for $\hat{T}$ when $0 \le \beta < 1$. -/
theorem contractingWith_upperBellmanOp (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    ContractingWith ⟨β, hβ₀⟩ (upperBellmanOp hAsmp2 g β) :=
  contractingWith_stepBellmanOp (hasOmegaInvariantSensor_iff.mp hAsmp2) g hβ₀ hβ₁

/-- Unique fixed point $\hat{J}^* \in B(\mathbb{S}_+^n(\gamma))$ of $\hat{T}$. -/
noncomputable def upperOptimalValFun (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) :
    BoundedValFun ι γ :=
  stepOptimalValFun (hasOmegaInvariantSensor_iff.mp hAsmp2) g hβ₀ hβ₁

/-- Fixed-point equation $\hat{T} \hat{J}^* = \hat{J}^*$. -/
theorem upperBellmanOp_upperOptimalValFun (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) :
    upperBellmanOp hAsmp2 g β (upperOptimalValFun hAsmp2 g hβ₀ hβ₁) =
      upperOptimalValFun hAsmp2 g hβ₀ hβ₁ :=
  stepBellmanOp_stepOptimalValFun (hasOmegaInvariantSensor_iff.mp hAsmp2) g hβ₀ hβ₁

/-- Pointwise fixed-point equation for $\hat{J}^*$. -/
theorem upperOptimalValFun_eq_inf' (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (P : traceBoundedPSD ι γ) :
    upperOptimalValFun hAsmp2 g hβ₀ hβ₁ P =
      (omegaFeasibleSensors admissible ε γ A W C V P.1).attach.inf'
        (Finset.attach_nonempty_iff.mpr (nonempty_omegaFeasibleSensors hAsmp2 P.2))
        fun S ↦ stageCost g P.1 S.1 +
          β * upperOptimalValFun hAsmp2 g hβ₀ hβ₁
            ⟨operatorOmega ε (covUpdate A W C V P.1 S.1),
              (mem_omegaFeasibleSensors_iff.mp S.2).2⟩ := by
  conv_lhs => rw [← upperBellmanOp_upperOptimalValFun hAsmp2 g hβ₀ hβ₁]
  exact upperBellmanOp_apply hAsmp2 g β _ P

/-- Uniqueness of the fixed point $\hat{J}^*$ of $\hat{T}$. -/
theorem eq_upperOptimalValFun_of_fixedPoint (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) {J : BoundedValFun ι γ} (hJ : upperBellmanOp hAsmp2 g β J = J) :
    J = upperOptimalValFun hAsmp2 g hβ₀ hβ₁ :=
  eq_stepOptimalValFun_of_fixedPoint (hasOmegaInvariantSensor_iff.mp hAsmp2) g hβ₀ hβ₁ hJ

/-- Uniform convergence $\hat{T}^k J \to \hat{J}^*$ in $B(\mathbb{S}_+^n(\gamma))$. -/
theorem tendsto_iterate_upperBellmanOp (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1)
    (J : BoundedValFun ι γ) :
    Tendsto (fun k ↦ (upperBellmanOp hAsmp2 g β)^[k] J) atTop
      (𝓝 (upperOptimalValFun hAsmp2 g hβ₀ hβ₁)) :=
  tendsto_iterate_stepBellmanOp (hasOmegaInvariantSensor_iff.mp hAsmp2) g hβ₀ hβ₁ J

/-- Uniform norm convergence $\lim_{k \to \infty} \|\hat{T}^k J - \hat{J}^*\|_\infty = 0$. -/
theorem tendsto_iterate_upperBellmanOp_norm (g : Finset κ → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (J : BoundedValFun ι γ) :
    Tendsto (fun k ↦ ‖(upperBellmanOp hAsmp2 g β)^[k] J -
      upperOptimalValFun hAsmp2 g hβ₀ hβ₁‖) atTop (𝓝 0) :=
  tendsto_iterate_stepBellmanOp_norm (hasOmegaInvariantSensor_iff.mp hAsmp2) g hβ₀ hβ₁ J

end UpperOps

end ApproximateValueIteration

end Papers.arxiv_2012_12842
