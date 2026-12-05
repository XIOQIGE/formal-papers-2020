module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Khatana, Murti V. Salapaka,
   "DC-DistADMM: ADMM Algorithm for Constrained Distributed Optimization over Directed Graphs",
   arXiv:2003.13742 (v7), https://arxiv.org/abs/2003.13742, DOI:
   https://doi.org/10.1109/TAC.2022.3221856. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2003_13742.Consensus
public import TauCeti.Analysis.Convex.Subdifferential
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Constrained Distributed Optimization Model, Saddle Points, and Algorithm 2 (`DC-DistADMM`)

This module defines the constrained distributed optimization problem (`\label{eq:introprob}`–
`\label{eq:distOpt_indifunc1}`), slack-augmented product space splitting, block-diagonal linear
equality/inequality operator `\mathbf{A}` and right-hand side `\mathbf{b}`, Lagrangian and
augmented Lagrangian (`\label{eq:lag}`–`\label{eq:Aug_Lag_split}`), standing assumptions
(Assumptions 2–5, `\label{ass:constraint_ass}`–`\label{ass:lipschitzgrad_f_strconv}`), saddle-point
optimality, Algorithm 2, and the Rayleigh characterization of
`\nu_{\min}(\mathbf{A}\mathbf{A}^\top)` from `Arxiv_after_final_submission.tex`
(`arXiv:2003.13742v7`).

## Main declarations

- `Papers.arxiv_2003_13742.splitHead`, `Papers.arxiv_2003_13742.splitTail`,
  `Papers.arxiv_2003_13742.joinVec`: continuous linear projections and joining between
  `AgentSpace (p + m)` and `(AgentSpace p, AgentSpace m)`.
- `Papers.arxiv_2003_13742.nonnegOrthant`, `Papers.arxiv_2003_13742.agentConstraintSet`,
  `Papers.arxiv_2003_13742.productConstraintSet`, `Papers.arxiv_2003_13742.globalConstraintSet`,
  `Papers.arxiv_2003_13742.globalObjective`, `Papers.arxiv_2003_13742.agentExtendedObj`,
  `Papers.arxiv_2003_13742.networkFiniteObj`, `Papers.arxiv_2003_13742.networkExtendedObj`:
  slack-augmented objectives and constraints (`\label{eq:introprob}`–`\label{eq:distOpt_const}`).
- `Papers.arxiv_2003_13742.blockDiag`, `Papers.arxiv_2003_13742.stackEqIneqA`,
  `Papers.arxiv_2003_13742.stackEqIneqB`, `Papers.arxiv_2003_13742.minEigAAT`:
  block-diagonal linear constraint operator `\mathbf{A}`, stacked equality/inequality reformulation
  from `(C_i, c_i, D_i, d_i)`, and `\nu_{\min}(\mathbf{A}\mathbf{A}^\top)`.
- `Papers.arxiv_2003_13742.dcLag`, `Papers.arxiv_2003_13742.dcAugLagrangian`,
  `Papers.arxiv_2003_13742.IsDcXUpdate`, `Papers.arxiv_2003_13742.dcMuUpdate`,
  `Papers.arxiv_2003_13742.dcMuUpdateNet`, `Papers.arxiv_2003_13742.StandingConvexProblem`,
  `Papers.arxiv_2003_13742.IsDcSaddlePoint`, `Papers.arxiv_2003_13742.IsDcDistAdmmRun`,
  `Papers.arxiv_2003_13742.IsRestrictedStronglyConvexOn`:
  Algorithm 2 (`\label{alg:distADMM}` with `\lambda_i^0 = 0`, `x_i`-update, `y_i`-update,
  `\lambda_i`-update, and `\mu_i`-update), Assumptions 2–5, and restricted strong convexity.
-/

public section

namespace Papers.arxiv_2003_13742

open Filter Topology Finset Matrix
open scoped InnerProductSpace

/-! ### 1. Slack-augmented space splitting (`ℝ^{p + m} ≅ ℝ^p × ℝ^m`) -/

section SplitJoin

/-- Linear map extracting the decision block `\tilde{x} ∈ ℝ^p` from `x ∈ ℝ^{p + m}`. -/
def splitHeadLM (p m : ℕ) : AgentSpace (p + m) →ₗ[ℝ] AgentSpace p where
  toFun x := WithLp.toLp 2 fun j : Fin p ↦ x (Fin.castAdd m j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Continuous linear map extracting `\tilde{x} ∈ ℝ^p` from `x ∈ ℝ^{p + m}`. -/
noncomputable def splitHead (p m : ℕ) : AgentSpace (p + m) →L[ℝ] AgentSpace p :=
  LinearMap.mkContinuous (splitHeadLM p m) 1 fun x ↦ by
    rw [one_mul]
    have hsq : ‖splitHeadLM p m x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ sq_nonneg _)
    nlinarith [norm_nonneg (splitHeadLM p m x), norm_nonneg x]

@[simp]
theorem splitHead_apply (p m : ℕ) (x : AgentSpace (p + m)) (j : Fin p) :
    splitHead p m x j = x (Fin.castAdd m j) := by
  simp [splitHead, splitHeadLM]; rfl

/-- Linear map extracting the slack block `\tilde{x}_s ∈ ℝ^m` from `x ∈ ℝ^{p + m}`. -/
def splitTailLM (p m : ℕ) : AgentSpace (p + m) →ₗ[ℝ] AgentSpace m where
  toFun x := WithLp.toLp 2 fun j : Fin m ↦ x (Fin.natAdd p j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Continuous linear map extracting `\tilde{x}_s ∈ ℝ^m` from `x ∈ ℝ^{p + m}`. -/
noncomputable def splitTail (p m : ℕ) : AgentSpace (p + m) →L[ℝ] AgentSpace m :=
  LinearMap.mkContinuous (splitTailLM p m) 1 fun x ↦ by
    rw [one_mul]
    have hsq : ‖splitTailLM p m x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ ↦ sq_nonneg _)
    nlinarith [norm_nonneg (splitTailLM p m x), norm_nonneg x]

@[simp]
theorem splitTail_apply (p m : ℕ) (x : AgentSpace (p + m)) (j : Fin m) :
    splitTail p m x j = x (Fin.natAdd p j) := by
  simp [splitTail, splitTailLM]; rfl

/-- Concatenate `u ∈ ℝ^p` and `v ∈ ℝ^m` into `[uᵀ, vᵀ]ᵀ ∈ ℝ^{p + m}`. -/
def joinVec {p m : ℕ} (u : AgentSpace p) (v : AgentSpace m) : AgentSpace (p + m) :=
  WithLp.toLp 2 fun k : Fin (p + m) ↦ if h : k.1 < p then u ⟨k.1, h⟩ else v ⟨k.1 - p, by omega⟩

theorem joinVec_apply {p m : ℕ} (u : AgentSpace p) (v : AgentSpace m) (k : Fin (p + m)) :
    joinVec u v k = if h : k.1 < p then u ⟨k.1, h⟩ else v ⟨k.1 - p, by omega⟩ := by rfl

@[simp]
theorem splitHead_joinVec {p m : ℕ} (u : AgentSpace p) (v : AgentSpace m) :
    splitHead p m (joinVec u v) = u := by
  ext j
  simp [splitHead_apply, joinVec, Fin.castAdd, j.isLt]

@[simp]
theorem splitTail_joinVec {p m : ℕ} (u : AgentSpace p) (v : AgentSpace m) :
    splitTail p m (joinVec u v) = v := by
  ext j
  have hnot : ¬ (p + j.1 < p) := by omega
  simp [splitTail_apply, joinVec, Fin.natAdd, hnot]

@[simp]
theorem joinVec_split {p m : ℕ} (x : AgentSpace (p + m)) :
    joinVec (splitHead p m x) (splitTail p m x) = x := by
  ext k
  dsimp [joinVec]
  split_ifs with h
  · rw [splitHead_apply]; rfl
  · rw [splitTail_apply]
    exact congrArg x (Fin.ext (by simp; omega))

theorem joinVec_add {p m : ℕ} (u₁ u₂ : AgentSpace p) (v₁ v₂ : AgentSpace m) :
    joinVec (u₁ + u₂) (v₁ + v₂) = joinVec u₁ v₁ + joinVec u₂ v₂ := by
  ext k; dsimp [joinVec, PiLp.add_apply]; split_ifs <;> rfl

theorem joinVec_smul {p m : ℕ} (c : ℝ) (u : AgentSpace p) (v : AgentSpace m) :
    joinVec (c • u) (c • v) = c • joinVec u v := by
  ext k; dsimp [joinVec, PiLp.smul_apply]; split_ifs <;> rfl

theorem norm_sq_eq_split {p m : ℕ} (x : AgentSpace (p + m)) :
    ‖x‖ ^ 2 = ‖splitHead p m x‖ ^ 2 + ‖splitTail p m x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_add]
  simp [splitHead_apply, splitTail_apply]

theorem norm_sq_joinVec {p m : ℕ} (u : AgentSpace p) (v : AgentSpace m) :
    ‖joinVec u v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  rw [norm_sq_eq_split, splitHead_joinVec, splitTail_joinVec]

theorem inner_eq_split {p m : ℕ} (x y : AgentSpace (p + m)) :
    ⟪x, y⟫_ℝ = ⟪splitHead p m x, splitHead p m y⟫_ℝ + ⟪splitTail p m x, splitTail p m y⟫_ℝ := by
  simp only [PiLp.inner_apply, splitHead_apply, splitTail_apply, Fin.sum_univ_add]

theorem inner_joinVec {p m : ℕ} (u₁ u₂ : AgentSpace p) (v₁ v₂ : AgentSpace m) :
    ⟪joinVec u₁ v₁, joinVec u₂ v₂⟫_ℝ = ⟪u₁, u₂⟫_ℝ + ⟪v₁, v₂⟫_ℝ := by
  rw [inner_eq_split, splitHead_joinVec, splitHead_joinVec, splitTail_joinVec, splitTail_joinVec]

theorem norm_splitHead_le {p m : ℕ} (x : AgentSpace (p + m)) :
    ‖splitHead p m x‖ ≤ ‖x‖ := by
  have hsq : ‖splitHead p m x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_split]; exact le_add_of_nonneg_right (sq_nonneg _)
  nlinarith [norm_nonneg (splitHead p m x), norm_nonneg x]

theorem norm_splitTail_le {p m : ℕ} (x : AgentSpace (p + m)) :
    ‖splitTail p m x‖ ≤ ‖x‖ := by
  have hsq : ‖splitTail p m x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_split]; exact le_add_of_nonneg_left (sq_nonneg _)
  nlinarith [norm_nonneg (splitTail p m x), norm_nonneg x]

@[simp]
theorem adjoint_splitHead (p m : ℕ) (u : AgentSpace p) :
    (splitHead p m).adjoint u = joinVec u (0 : AgentSpace m) := by
  refine ext_inner_right ℝ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_eq_split, splitHead_joinVec, splitTail_joinVec,
    inner_zero_left, add_zero]

@[simp]
theorem splitHead_zero_eq_id {p : ℕ} (x : AgentSpace (p + 0)) :
    splitHead p 0 x = x := by
  ext j; rw [splitHead_apply]; rfl

theorem joinVec_zero_tail {p : ℕ} (u : AgentSpace p) (v : AgentSpace 0) :
    joinVec u v = u := by
  ext k; simp [joinVec]

end SplitJoin

/-! ### 2. Constraint sets, global/network objectives, and extended-real indicators -/

section ProblemFormulation

/-- Nonnegative orthant `ℝ^m_{≥ 0} = {s ∈ ℝ^m | ∀ j, 0 ≤ s j}`. -/
def nonnegOrthant (m : ℕ) : Set (AgentSpace m) :=
  {s : AgentSpace m | ∀ j : Fin m, 0 ≤ s j}

@[simp]
theorem mem_nonnegOrthant_iff {m : ℕ} {s : AgentSpace m} :
    s ∈ nonnegOrthant m ↔ ∀ j : Fin m, 0 ≤ s j := by rfl

theorem zero_mem_nonnegOrthant (m : ℕ) : (0 : AgentSpace m) ∈ nonnegOrthant m :=
  fun _ ↦ le_rfl

theorem convex_nonnegOrthant (m : ℕ) : Convex ℝ (nonnegOrthant m) := by
  intro x hx y hy a b ha hb _ j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx j)) (mul_nonneg hb (hy j))

theorem isClosed_nonnegOrthant (m : ℕ) : IsClosed (nonnegOrthant m) := by
  have heq : nonnegOrthant m = ⋂ j : Fin m, {s : AgentSpace m | 0 ≤ s j} := by
    ext s; simp
  rw [heq]
  exact isClosed_iInter fun j ↦ isClosed_le continuous_const (EuclideanSpace.proj j).continuous

/-- Local feasible set `X_i × ℝ^m_{≥ 0}` inside `AgentSpace (p + m)`. -/
def agentConstraintSet {p : ℕ} (Xi : Set (AgentSpace p)) (m : ℕ) : Set (AgentSpace (p + m)) :=
  {x : AgentSpace (p + m) | splitHead p m x ∈ Xi ∧ splitTail p m x ∈ nonnegOrthant m}

@[simp]
theorem mem_agentConstraintSet_iff {p : ℕ} {Xi : Set (AgentSpace p)} {m : ℕ}
    {x : AgentSpace (p + m)} :
    x ∈ agentConstraintSet Xi m ↔ splitHead p m x ∈ Xi ∧ splitTail p m x ∈ nonnegOrthant m := by
  rfl

theorem joinVec_mem_agentConstraintSet_iff {p m : ℕ} {Xi : Set (AgentSpace p)}
    {u : AgentSpace p} {v : AgentSpace m} :
    joinVec u v ∈ agentConstraintSet Xi m ↔ u ∈ Xi ∧ v ∈ nonnegOrthant m := by
  rw [mem_agentConstraintSet_iff, splitHead_joinVec, splitTail_joinVec]

theorem convex_agentConstraintSet {p : ℕ} {Xi : Set (AgentSpace p)} (m : ℕ)
    (hX : Convex ℝ Xi) : Convex ℝ (agentConstraintSet Xi m) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, ?_⟩
  · simpa only [map_add, map_smul] using hX hx.1 hy.1 ha hb hab
  · simpa only [map_add, map_smul] using convex_nonnegOrthant m hx.2 hy.2 ha hb hab

theorem isClosed_agentConstraintSet {p : ℕ} {Xi : Set (AgentSpace p)} (m : ℕ)
    (hX : IsClosed Xi) : IsClosed (agentConstraintSet Xi m) :=
  (hX.preimage (splitHead p m).continuous).inter
    ((isClosed_nonnegOrthant m).preimage (splitTail p m).continuous)

/-- Stacked product constraint set `\mathcal{X} × ^n ℝ^m_{≥ 0}` in `NetworkSpace V (p + m)`. -/
def productConstraintSet {V : Type*} {p : ℕ} (X : V → Set (AgentSpace p)) (m : ℕ) :
    Set (NetworkSpace V (p + m)) :=
  {x : NetworkSpace V (p + m) | ∀ i : V, x i ∈ agentConstraintSet (X i) m}

@[simp]
theorem mem_productConstraintSet_iff {V : Type*} {p : ℕ} {X : V → Set (AgentSpace p)} {m : ℕ}
    {x : NetworkSpace V (p + m)} :
    x ∈ productConstraintSet X m ↔ ∀ i : V, x i ∈ agentConstraintSet (X i) m := by rfl

/-- Global set constraint `⋂ i, X i`. -/
def globalConstraintSet {V : Type*} {p : ℕ} (X : V → Set (AgentSpace p)) : Set (AgentSpace p) :=
  ⋂ i : V, X i

@[simp]
theorem mem_globalConstraintSet_iff {V : Type*} {p : ℕ} {X : V → Set (AgentSpace p)}
    {x : AgentSpace p} :
    x ∈ globalConstraintSet X ↔ ∀ i : V, x ∈ X i := by
  simp [globalConstraintSet]

/-- Global objective `\tilde{f}(\tilde{x}) = ∑ i, \tilde{f}_i(\tilde{x})`. -/
def globalObjective {V : Type*} [Fintype V] {p : ℕ}
    (fTilde : V → AgentSpace p → ℝ) (x : AgentSpace p) : ℝ :=
  ∑ i : V, fTilde i x

theorem globalObjective_def {V : Type*} [Fintype V] {p : ℕ}
    (fTilde : V → AgentSpace p → ℝ) (x : AgentSpace p) :
    globalObjective fTilde x = ∑ i : V, fTilde i x := by rfl

/-- Local extended-real objective
`f_i(x_i) = \tilde{f}_i(\tilde{x}_i) + I_{ℝ^m_{≥ 0}}(\tilde{x}_{s_i}) + I_{X_i}(\tilde{x}_i)`
(`Arxiv_after_final_submission.tex:677`). -/
noncomputable def agentExtendedObj {p : ℕ} (fTilde : AgentSpace p → ℝ) (Xi : Set (AgentSpace p))
    (m : ℕ) (x : AgentSpace (p + m)) : EReal :=
  (fTilde (splitHead p m x) : EReal) +
    VariationalAnalysis.charIndicator (agentConstraintSet Xi m) x

theorem agentExtendedObj_of_mem {p : ℕ} {fTilde : AgentSpace p → ℝ} {Xi : Set (AgentSpace p)}
    {m : ℕ} {x : AgentSpace (p + m)} (hx : x ∈ agentConstraintSet Xi m) :
    agentExtendedObj fTilde Xi m x = (fTilde (splitHead p m x) : EReal) := by
  simp [agentExtendedObj, VariationalAnalysis.charIndicator_of_mem hx]

theorem agentExtendedObj_of_notMem {p : ℕ} {fTilde : AgentSpace p → ℝ} {Xi : Set (AgentSpace p)}
    {m : ℕ} {x : AgentSpace (p + m)} (hx : x ∉ agentConstraintSet Xi m) :
    agentExtendedObj fTilde Xi m x = ⊤ := by
  simp [agentExtendedObj, VariationalAnalysis.charIndicator_of_notMem hx]

theorem agentExtendedObj_ne_bot {p : ℕ} (fTilde : AgentSpace p → ℝ) (Xi : Set (AgentSpace p))
    (m : ℕ) (x : AgentSpace (p + m)) : agentExtendedObj fTilde Xi m x ≠ ⊥ := by
  by_cases hx : x ∈ agentConstraintSet Xi m
  · simp [agentExtendedObj_of_mem hx]
  · simp [agentExtendedObj_of_notMem hx]

theorem agentExtendedObj_ne_top_iff {p : ℕ} {fTilde : AgentSpace p → ℝ}
    {Xi : Set (AgentSpace p)} {m : ℕ} {x : AgentSpace (p + m)} :
    agentExtendedObj fTilde Xi m x ≠ ⊤ ↔ x ∈ agentConstraintSet Xi m := by
  by_cases hx : x ∈ agentConstraintSet Xi m
  · simp [agentExtendedObj_of_mem hx, hx]
  · simp [agentExtendedObj_of_notMem hx, hx]

/-- Finite-valued stacked objective `\mathbf{F}(x) = ∑ i, \tilde{f}_i(\tilde{x}_i)`. -/
noncomputable def networkFiniteObj {V : Type*} [Fintype V] {p m : ℕ}
    (fTilde : V → AgentSpace p → ℝ) (x : NetworkSpace V (p + m)) : ℝ :=
  ∑ i : V, fTilde i (splitHead p m (x i))

theorem networkFiniteObj_apply {V : Type*} [Fintype V] {p m : ℕ}
    (fTilde : V → AgentSpace p → ℝ) (x : NetworkSpace V (p + m)) :
    networkFiniteObj fTilde x = ∑ i : V, fTilde i (splitHead p m (x i)) := by rfl

theorem networkFiniteObj_replicateVec_joinVec {V : Type*} [Fintype V] {p m : ℕ}
    (fTilde : V → AgentSpace p → ℝ) (u : AgentSpace p) (v : AgentSpace m) :
    networkFiniteObj fTilde (replicateVec V (joinVec u v)) = globalObjective fTilde u := by
  simp [networkFiniteObj, globalObjective, replicateVec_apply]

/-- Extended-real stacked objective `∑ i, f_i(x_i)`. -/
noncomputable def networkExtendedObj {V : Type*} [Fintype V] {p : ℕ}
    (fTilde : V → AgentSpace p → ℝ) (X : V → Set (AgentSpace p)) (m : ℕ)
    (x : NetworkSpace V (p + m)) : EReal :=
  ∑ i : V, agentExtendedObj (fTilde i) (X i) m (x i)

private lemma ereal_sum_coe {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ∑ i ∈ s, (g i : EReal) = ((∑ i ∈ s, g i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih, EReal.coe_add]

private lemma ereal_sum_ne_bot {ι : Type*} (s : Finset ι) (g : ι → EReal)
    (hg : ∀ i ∈ s, g i ≠ ⊥) : ∑ i ∈ s, g i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.mpr ⟨hg a (Finset.mem_insert_self a s),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)⟩

theorem networkExtendedObj_of_mem {V : Type*} [Fintype V] {p m : ℕ}
    {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
    {x : NetworkSpace V (p + m)} (hx : x ∈ productConstraintSet X m) :
    networkExtendedObj fTilde X m x = (networkFiniteObj fTilde x : EReal) := by
  simp only [networkExtendedObj, networkFiniteObj]
  rw [Finset.sum_congr rfl fun i _ ↦ agentExtendedObj_of_mem (hx i)]
  exact ereal_sum_coe Finset.univ fun i ↦ fTilde i (splitHead p m (x i))

theorem networkExtendedObj_ne_bot {V : Type*} [Fintype V] {p m : ℕ}
    (fTilde : V → AgentSpace p → ℝ) (X : V → Set (AgentSpace p))
    (x : NetworkSpace V (p + m)) : networkExtendedObj fTilde X m x ≠ ⊥ := by
  unfold networkExtendedObj
  exact ereal_sum_ne_bot Finset.univ _ fun i _ ↦ agentExtendedObj_ne_bot _ _ _ _

theorem networkExtendedObj_of_notMem {V : Type*} [Fintype V] {p m : ℕ}
    {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
    {x : NetworkSpace V (p + m)} (hx : x ∉ productConstraintSet X m) :
    networkExtendedObj fTilde X m x = ⊤ := by
  classical
  simp only [mem_productConstraintSet_iff, not_forall] at hx
  obtain ⟨i₀, hi₀⟩ := hx
  unfold networkExtendedObj
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    agentExtendedObj_of_notMem hi₀]
  exact EReal.top_add_of_ne_bot
    (ereal_sum_ne_bot _ _ fun i _ ↦ agentExtendedObj_ne_bot _ _ _ _)

theorem networkExtendedObj_ne_top_iff {V : Type*} [Fintype V] {p m : ℕ}
    {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
    {x : NetworkSpace V (p + m)} :
    networkExtendedObj fTilde X m x ≠ ⊤ ↔ x ∈ productConstraintSet X m := by
  by_cases hx : x ∈ productConstraintSet X m
  · simp [networkExtendedObj_of_mem hx, hx]
  · simp [networkExtendedObj_of_notMem hx, hx]

end ProblemFormulation

/-! ### 3. Block-diagonal linear constraint operator `A`, stacked `(C_i, D_i)`, and `ν_min(A Aᵀ)` -/

section LinearConstraints

/-- Linear map applying `A i` componentwise to `x ∈ NetworkSpace V (p + m)`. -/
def blockDiagLM {V : Type*} {p m r : ℕ}
    (A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)) :
    NetworkSpace V (p + m) →ₗ[ℝ] NetworkSpace V r where
  toFun x := WithLp.toLp 2 fun i : V ↦ A i (x i)
  map_add' x y := PiLp.ext fun i ↦ by simp
  map_smul' c x := PiLp.ext fun i ↦ by simp

/-- Block-diagonal continuous linear map `\mathbf{A} = \mathrm{diag}(A_i)_{i ∈ V}`. -/
noncomputable def blockDiag {V : Type*} [Fintype V] {p m r : ℕ}
    (A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)) :
    NetworkSpace V (p + m) →L[ℝ] NetworkSpace V r :=
  LinearMap.mkContinuous (blockDiagLM A) (∑ i : V, ‖A i‖) fun x ↦ by
    have hnn_sum : 0 ≤ ∑ j : V, ‖A j‖ := sum_nonneg fun j _ ↦ norm_nonneg (A j)
    have hsq : ‖blockDiagLM A x‖ ^ 2 ≤ ((∑ i : V, ‖A i‖) * ‖x‖) ^ 2 := by
      rw [network_norm_sq, mul_pow, network_norm_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi : ‖A i‖ ≤ ∑ j : V, ‖A j‖ :=
        Finset.single_le_sum (fun j _ ↦ norm_nonneg (A j)) (Finset.mem_univ i)
      have hle : ‖blockDiagLM A x i‖ ≤ (∑ j : V, ‖A j‖) * ‖x i‖ := by
        change ‖A i (x i)‖ ≤ (∑ j : V, ‖A j‖) * ‖x i‖
        exact ((A i).le_opNorm (x i)).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
      have hle2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hnn_sum (norm_nonneg _))).2 hle
      simpa [mul_pow] using hle2
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hnn_sum (norm_nonneg _))).1 hsq

@[simp]
theorem blockDiag_apply {V : Type*} [Fintype V] {p m r : ℕ}
    (A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r))
    (x : NetworkSpace V (p + m)) (i : V) :
    blockDiag A x i = A i (x i) := by
  simp [blockDiag, blockDiagLM]

@[simp]
theorem blockDiag_adjoint_apply {V : Type*} [Fintype V] {p m r : ℕ}
    (A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r))
    (mu : NetworkSpace V r) (i : V) :
    (blockDiag A).adjoint mu i = (A i).adjoint (mu i) := by
  classical
  have h : ∀ u : AgentSpace (p + m),
      ⟪(blockDiag A).adjoint mu i, u⟫_ℝ = ⟪(A i).adjoint (mu i), u⟫_ℝ := fun u ↦ by
    let e : NetworkSpace V (p + m) := toNetwork fun j ↦ if j = i then u else 0
    have hl : ⟪(blockDiag A).adjoint mu, e⟫_ℝ = ⟪(blockDiag A).adjoint mu i, u⟫_ℝ := by
      rw [network_inner_eq_sum, Finset.sum_eq_single i]
      · simp [e]
      · intro j _ hji; simp [e, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hr : ⟪mu, blockDiag A e⟫_ℝ = ⟪mu i, A i u⟫_ℝ := by
      rw [network_inner_eq_sum, Finset.sum_eq_single i]
      · simp [e]
      · intro j _ hji; simp [e, hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [← hl, ContinuousLinearMap.adjoint_inner_left, hr,
      ← ContinuousLinearMap.adjoint_inner_left]
  exact ext_inner_right ℝ h

/-- Vertical stacking of `C_i \tilde{x} = c_i` and `D_i \tilde{x} + \tilde{x}_s = d_i` into
`A_i x_i = b_i` (`\label{eq:introprob}`–`\label{eq:introprob_v1}`), avoiding the
`C_i + D_i` sum typo at `Arxiv_after_final_submission.tex:664`. -/
noncomputable def stackEqIneqA {p m₁ m₂ : ℕ}
    (C : AgentSpace p →L[ℝ] AgentSpace m₁) (D : AgentSpace p →L[ℝ] AgentSpace m₂) :
    AgentSpace (p + m₂) →L[ℝ] AgentSpace (m₁ + m₂) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ joinVec (C (splitHead p m₂ x)) (D (splitHead p m₂ x) + splitTail p m₂ x)
      map_add' := fun x y ↦ by simp only [map_add]; rw [← joinVec_add]; congr 1; abel
      map_smul' := fun c x ↦ by
        simp only [map_smul, RingHom.id_apply]; rw [← joinVec_smul]; congr 1; module }
    (‖C‖ + ‖D‖ + 1)
    fun x ↦ by
      have h1 : ‖C (splitHead p m₂ x)‖ ≤ ‖C‖ * ‖x‖ :=
        (C.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_splitHead_le x) (norm_nonneg C))
      have h2 : ‖D (splitHead p m₂ x) + splitTail p m₂ x‖ ≤ (‖D‖ + 1) * ‖x‖ := by
        calc ‖D (splitHead p m₂ x) + splitTail p m₂ x‖
            ≤ ‖D (splitHead p m₂ x)‖ + ‖splitTail p m₂ x‖ := norm_add_le _ _
          _ ≤ ‖D‖ * ‖x‖ + ‖x‖ := add_le_add
              ((D.le_opNorm _).trans
                (mul_le_mul_of_nonneg_left (norm_splitHead_le x) (norm_nonneg D)))
              (norm_splitTail_le x)
          _ = (‖D‖ + 1) * ‖x‖ := by ring
      have hsq : ‖joinVec (C (splitHead p m₂ x)) (D (splitHead p m₂ x) + splitTail p m₂ x)‖ ^ 2 ≤
          ((‖C‖ + ‖D‖ + 1) * ‖x‖) ^ 2 := by
        rw [norm_sq_joinVec]
        have ha : ‖C (splitHead p m₂ x)‖ ^ 2 ≤ (‖C‖ * ‖x‖) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 h1
        have hb : ‖D (splitHead p m₂ x) + splitTail p m₂ x‖ ^ 2 ≤ ((‖D‖ + 1) * ‖x‖) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 h2
        have hcross : 0 ≤ 2 * (‖C‖ * ‖x‖) * ((‖D‖ + 1) * ‖x‖) := by positivity
        nlinarith [show ((‖C‖ + ‖D‖ + 1) * ‖x‖) ^ 2 =
          (‖C‖ * ‖x‖) ^ 2 + ((‖D‖ + 1) * ‖x‖) ^ 2 +
            2 * (‖C‖ * ‖x‖) * ((‖D‖ + 1) * ‖x‖) by ring]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-- Stacked right-hand side `b_i = [c_iᵀ, d_iᵀ]ᵀ`. -/
def stackEqIneqB {m₁ m₂ : ℕ} (c : AgentSpace m₁) (d : AgentSpace m₂) :
    AgentSpace (m₁ + m₂) :=
  joinVec c d

theorem stackEqIneqA_eq_iff {p m₁ m₂ : ℕ}
    (C : AgentSpace p →L[ℝ] AgentSpace m₁) (D : AgentSpace p →L[ℝ] AgentSpace m₂)
    (c : AgentSpace m₁) (d : AgentSpace m₂) (u : AgentSpace p) (s : AgentSpace m₂) :
    stackEqIneqA C D (joinVec u s) = stackEqIneqB c d ↔ C u = c ∧ D u + s = d := by
  simp only [stackEqIneqA, stackEqIneqB, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
    AddHom.coe_mk, splitHead_joinVec, splitTail_joinVec]
  constructor
  · intro h
    exact ⟨by simpa [splitHead_joinVec] using congrArg (splitHead m₁ m₂) h,
      by simpa [splitTail_joinVec] using congrArg (splitTail m₁ m₂) h⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]

/-- Minimum eigenvalue `\nu_{\min}(\mathbf{A}\mathbf{A}^\top)` characterized via the Rayleigh
quotient `inf_{‖μ‖ = 1} ‖\mathbf{A}^\top μ‖^2` (`Arxiv_after_final_submission.tex:1028, 1664`). -/
noncomputable def minEigAAT {V : Type*} [Fintype V] {p m r : ℕ}
    (A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)) : ℝ :=
  sInf {t : ℝ | ∃ μ : NetworkSpace V r, ‖μ‖ = 1 ∧ t = ‖(blockDiag A).adjoint μ‖ ^ 2}

theorem minEigAAT_nonneg {V : Type*} [Fintype V] {p m r : ℕ}
    (A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)) : 0 ≤ minEigAAT A := by
  refine Real.sInf_nonneg fun t ⟨_, _, ht⟩ ↦ ht ▸ sq_nonneg _

theorem minEigAAT_mul_norm_sq_le {V : Type*} [Fintype V] {p m r : ℕ}
    (A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)) (μ : NetworkSpace V r) :
    minEigAAT A * ‖μ‖ ^ 2 ≤ ‖(blockDiag A).adjoint μ‖ ^ 2 := by
  by_cases hμ : μ = 0
  · simp [hμ]
  · have hnorm : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
    set u : NetworkSpace V r := ‖μ‖⁻¹ • μ
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le), inv_mul_cancel₀ hnorm.ne']
    have hmem : ‖(blockDiag A).adjoint u‖ ^ 2 ∈
        {t : ℝ | ∃ ν : NetworkSpace V r, ‖ν‖ = 1 ∧ t = ‖(blockDiag A).adjoint ν‖ ^ 2} :=
      ⟨u, hu, rfl⟩
    have hle : minEigAAT A ≤ ‖(blockDiag A).adjoint u‖ ^ 2 :=
      csInf_le ⟨0, fun t ⟨_, _, ht⟩ ↦ ht ▸ sq_nonneg _⟩ hmem
    have hscale : ‖(blockDiag A).adjoint u‖ ^ 2 = ‖(blockDiag A).adjoint μ‖ ^ 2 / ‖μ‖ ^ 2 := by
      dsimp only [u]
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le), mul_pow, inv_pow,
        div_eq_inv_mul]
    rw [hscale, le_div_iff₀ (sq_pos_of_pos hnorm)] at hle
    exact hle

private lemma exists_unit_networkSpace {V : Type*} [Fintype V] [Nonempty V] {r : ℕ} (hr : 0 < r) :
    ∃ u : NetworkSpace V r, ‖u‖ = 1 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty V›
  let e0 : AgentSpace r := WithLp.toLp 2 fun j : Fin r ↦ if j.1 = 0 then (1 : ℝ) else 0
  have he0_norm : ‖e0‖ = 1 := by
    have hsq : ‖e0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single ⟨0, hr⟩]
      · simp [e0]
      · intro j _ hj
        have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
        simp [e0, hj0]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    nlinarith [norm_nonneg e0]
  let u : NetworkSpace V r := toNetwork fun i ↦ if i = i₀ then e0 else 0
  refine ⟨u, ?_⟩
  have hsq : ‖u‖ ^ 2 = 1 := by
    rw [network_norm_sq, Finset.sum_eq_single i₀]
    · simp [u, he0_norm]
    · intro i _ hi; simp [u, hi]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  nlinarith [norm_nonneg u]

theorem minEigAAT_pos_of_surjective {V : Type*} [Fintype V] [Nonempty V] {p m r : ℕ}
    (hr : 0 < r) {A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)}
    (hsurj : ∀ i : V, Function.Surjective (A i)) :
    0 < minEigAAT A := by
  have hne : (Metric.sphere (0 : NetworkSpace V r) 1).Nonempty := by
    obtain ⟨u, hu⟩ := exists_unit_networkSpace (V := V) hr
    exact ⟨u, by rw [Metric.mem_sphere, dist_zero_right, hu]⟩
  have hcont : Continuous fun μ : NetworkSpace V r ↦ ‖(blockDiag A).adjoint μ‖ ^ 2 :=
    ((blockDiag A).adjoint.continuous.norm).pow 2
  obtain ⟨μ₀, hμ₀_mem, hμ₀_min⟩ := (isCompact_sphere 0 1).exists_isMinOn hne hcont.continuousOn
  have hμ₀_norm : ‖μ₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hμ₀_mem
  have hμ₀_ne : μ₀ ≠ 0 := fun h ↦ by simp [h] at hμ₀_norm
  have hadj_inj : Function.Injective (blockDiag A).adjoint := by
    intro μ₁ μ₂ h
    ext i j
    have hi : (A i).adjoint (μ₁ i) = (A i).adjoint (μ₂ i) := by
      simpa using congrArg (fun z : NetworkSpace V (p + m) ↦ z i) h
    have hinj_i : Function.Injective (A i).adjoint := by
      intro a b hab
      refine ext_inner_left ℝ fun w ↦ ?_
      obtain ⟨v, hv⟩ := hsurj i w
      rw [← hv, ← ContinuousLinearMap.adjoint_inner_right, hab,
        ContinuousLinearMap.adjoint_inner_right]
    exact congrArg (fun z : AgentSpace r ↦ z j) (hinj_i hi)
  have hadj_ne : (blockDiag A).adjoint μ₀ ≠ 0 := fun h ↦
    hμ₀_ne (hadj_inj (h.trans (map_zero _).symm))
  have hpos : 0 < ‖(blockDiag A).adjoint μ₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hadj_ne)
  refine lt_of_lt_of_le hpos (le_csInf ?_ ?_)
  · exact ⟨‖(blockDiag A).adjoint μ₀‖ ^ 2, μ₀, hμ₀_norm, rfl⟩
  · rintro t ⟨μ, hμ, rfl⟩
    exact hμ₀_min (by simpa [Metric.mem_sphere, dist_zero_right] using hμ)

theorem minEigAAT_def {V : Type*} [Fintype V] {p m r : ℕ}
    (A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)) :
    minEigAAT A =
      sInf {t : ℝ | ∃ μ : NetworkSpace V r, ‖μ‖ = 1 ∧ t = ‖(blockDiag A).adjoint μ‖ ^ 2} := by
  rfl

theorem le_minEigAAT_of_norm_sq {V : Type*} [Fintype V] [Nonempty V] {p m r : ℕ}
    (hr : 0 < r) {A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)} {c : ℝ}
    (hc : ∀ μ : NetworkSpace V r, c * ‖μ‖ ^ 2 ≤ ‖(blockDiag A).adjoint μ‖ ^ 2) :
    c ≤ minEigAAT A := by
  obtain ⟨u, hu_norm⟩ := exists_unit_networkSpace (V := V) hr
  rw [minEigAAT_def]
  refine le_csInf ⟨‖(blockDiag A).adjoint u‖ ^ 2, u, hu_norm, rfl⟩ ?_
  rintro t ⟨μ, hμ, rfl⟩
  simpa [hμ] using hc μ

theorem minEigAAT_eq_of_norm_sq {V : Type*} [Fintype V] [Nonempty V] {p m r : ℕ}
    (hr : 0 < r) {A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)} {c : ℝ}
    (hc : ∀ μ : NetworkSpace V r, ‖(blockDiag A).adjoint μ‖ ^ 2 = c * ‖μ‖ ^ 2) :
    minEigAAT A = c := by
  refine le_antisymm ?_ (le_minEigAAT_of_norm_sq hr fun μ ↦ (hc μ).ge)
  obtain ⟨u, hu_norm⟩ := exists_unit_networkSpace (V := V) hr
  simpa [hu_norm, hc u] using minEigAAT_mul_norm_sq_le A u

end LinearConstraints

/-! ### 4. Lagrangian, Algorithm 2 updates, standing assumptions, and saddle points -/

section AlgorithmTwo

/-- Lagrangian `\mathcal{L}(x, y, \lambda, \mu)` (`\label{eq:lag}`,
`Arxiv_after_final_submission.tex:720-721`). -/
noncomputable def dcLag {V : Type*} [Fintype V] {p m r : ℕ}
    (fTilde : V → AgentSpace p → ℝ) (X : V → Set (AgentSpace p))
    (A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)) (b : V → AgentSpace r)
    (x y lam : NetworkSpace V (p + m)) (mu : NetworkSpace V r) : EReal :=
  networkExtendedObj fTilde X m x + epsConsensusIndicator 0 y +
    ((⟪lam, x - y⟫_ℝ + ⟪mu, blockDiag A x - toNetwork b⟫_ℝ : ℝ) : EReal)

theorem dcLag_def {V : Type*} [Fintype V] {p m r : ℕ}
    (fTilde : V → AgentSpace p → ℝ) (X : V → Set (AgentSpace p))
    (A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)) (b : V → AgentSpace r)
    (x y lam : NetworkSpace V (p + m)) (mu : NetworkSpace V r) :
    dcLag fTilde X A b x y lam mu =
      networkExtendedObj fTilde X m x + epsConsensusIndicator 0 y +
        ((⟪lam, x - y⟫_ℝ + ⟪mu, blockDiag A x - toNetwork b⟫_ℝ : ℝ) : EReal) := by rfl

/-- Augmented Lagrangian `\mathcal{L}_\gamma(x, y, \lambda, \mu)` (`\label{eq:Aug_Lag_split}`,
`Arxiv_after_final_submission.tex:724-726`). -/
noncomputable def dcAugLagrangian {V : Type*} [Fintype V] {p m r : ℕ}
    (fTilde : V → AgentSpace p → ℝ) (X : V → Set (AgentSpace p))
    (A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)) (b : V → AgentSpace r)
    (γ : ℝ) (x y lam : NetworkSpace V (p + m)) (mu : NetworkSpace V r) : EReal :=
  dcLag fTilde X A b x y lam mu +
    (((γ / 2) * ‖x - y‖ ^ 2 + (γ / 2) * ‖blockDiag A x - toNetwork b‖ ^ 2 : ℝ) : EReal)

theorem dcAugLagrangian_def {V : Type*} [Fintype V] {p m r : ℕ}
    (fTilde : V → AgentSpace p → ℝ) (X : V → Set (AgentSpace p))
    (A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)) (b : V → AgentSpace r)
    (γ : ℝ) (x y lam : NetworkSpace V (p + m)) (mu : NetworkSpace V r) :
    dcAugLagrangian fTilde X A b γ x y lam mu =
      dcLag fTilde X A b x y lam mu +
        (((γ / 2) * ‖x - y‖ ^ 2 + (γ / 2) * ‖blockDiag A x - toNetwork b‖ ^ 2 : ℝ) : EReal) := by
  rfl

/-- Local `x_i`-subproblem minimizer predicate (`\label{eq:dadmm_x}`, Algorithm 2 line 4,
`Arxiv_after_final_submission.tex:734-735, 878`). -/
def IsDcXUpdate {p m r : ℕ} (fTilde : AgentSpace p → ℝ) (Xi : Set (AgentSpace p))
    (Ai : AgentSpace (p + m) →L[ℝ] AgentSpace r) (bi : AgentSpace r) (γ : ℝ)
    (yi lami : AgentSpace (p + m)) (mui : AgentSpace r) (xNexti : AgentSpace (p + m)) : Prop :=
  xNexti ∈ agentConstraintSet Xi m ∧
    ∀ z ∈ agentConstraintSet Xi m,
      fTilde (splitHead p m xNexti) + ⟪lami, xNexti - yi⟫_ℝ + (γ / 2) * ‖xNexti - yi‖ ^ 2 +
          ⟪mui, Ai xNexti - bi⟫_ℝ + (γ / 2) * ‖Ai xNexti - bi‖ ^ 2 ≤
        fTilde (splitHead p m z) + ⟪lami, z - yi⟫_ℝ + (γ / 2) * ‖z - yi‖ ^ 2 +
          ⟪mui, Ai z - bi⟫_ℝ + (γ / 2) * ‖Ai z - bi‖ ^ 2

theorem isDcXUpdate_def {p m r : ℕ} (fTilde : AgentSpace p → ℝ) (Xi : Set (AgentSpace p))
    (Ai : AgentSpace (p + m) →L[ℝ] AgentSpace r) (bi : AgentSpace r) (γ : ℝ)
    (yi lami : AgentSpace (p + m)) (mui : AgentSpace r) (xNexti : AgentSpace (p + m)) :
    IsDcXUpdate fTilde Xi Ai bi γ yi lami mui xNexti ↔
      xNexti ∈ agentConstraintSet Xi m ∧
        ∀ z ∈ agentConstraintSet Xi m,
          fTilde (splitHead p m xNexti) + ⟪lami, xNexti - yi⟫_ℝ + (γ / 2) * ‖xNexti - yi‖ ^ 2 +
              ⟪mui, Ai xNexti - bi⟫_ℝ + (γ / 2) * ‖Ai xNexti - bi‖ ^ 2 ≤
            fTilde (splitHead p m z) + ⟪lami, z - yi⟫_ℝ + (γ / 2) * ‖z - yi‖ ^ 2 +
              ⟪mui, Ai z - bi⟫_ℝ + (γ / 2) * ‖Ai z - bi‖ ^ 2 := by rfl

/-- Local `μ_i`-dual update `\mu_i^{k+1} = \mu_i^k + \gamma (A_i x_i^{k+1} - b_i)`
(`\label{eq:dadmm_mu}`, Algorithm 2 line 7, `Arxiv_after_final_submission.tex:753, 881`). -/
def dcMuUpdate {p m r : ℕ} (γ : ℝ) (Ai : AgentSpace (p + m) →L[ℝ] AgentSpace r)
    (bi : AgentSpace r) (xNexti : AgentSpace (p + m)) (mui : AgentSpace r) : AgentSpace r :=
  mui + γ • (Ai xNexti - bi)

theorem dcMuUpdate_def {p m r : ℕ} (γ : ℝ) (Ai : AgentSpace (p + m) →L[ℝ] AgentSpace r)
    (bi : AgentSpace r) (xNexti : AgentSpace (p + m)) (mui : AgentSpace r) :
    dcMuUpdate γ Ai bi xNexti mui = mui + γ • (Ai xNexti - bi) := by rfl

/-- Stacked network `μ`-dual update. -/
noncomputable def dcMuUpdateNet {V : Type*} [Fintype V] {p m r : ℕ} (γ : ℝ)
    (A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)) (b : V → AgentSpace r)
    (xNext : NetworkSpace V (p + m)) (mu : NetworkSpace V r) : NetworkSpace V r :=
  mu + γ • (blockDiag A xNext - toNetwork b)

theorem dcMuUpdateNet_def {V : Type*} [Fintype V] {p m r : ℕ} (γ : ℝ)
    (A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)) (b : V → AgentSpace r)
    (xNext : NetworkSpace V (p + m)) (mu : NetworkSpace V r) :
    dcMuUpdateNet γ A b xNext mu = mu + γ • (blockDiag A xNext - toNetwork b) := by rfl

@[simp]
theorem dcMuUpdateNet_apply {V : Type*} [Fintype V] {p m r : ℕ} (γ : ℝ)
    (A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)) (b : V → AgentSpace r)
    (xNext : NetworkSpace V (p + m)) (mu : NetworkSpace V r) (i : V) :
    dcMuUpdateNet γ A b xNext mu i = dcMuUpdate γ (A i) (b i) (xNext i) (mu i) := by
  simp [dcMuUpdateNet, dcMuUpdate]

/-- Standing Assumptions 2–3 (`\label{ass:constraint_ass}`,
`Arxiv_after_final_submission.tex:906-912`): each `X i` is nonempty, closed, bounded, and
convex, and each `\tilde{f}_i : ℝ^p → ℝ` is convex on `ℝ^p`. -/
structure StandingConvexProblem {V : Type*} {p : ℕ}
    (fTilde : V → AgentSpace p → ℝ) (X : V → Set (AgentSpace p)) : Prop where
  constraint_nonempty : ∀ i : V, (X i).Nonempty
  constraint_closed : ∀ i : V, IsClosed (X i)
  constraint_bounded : ∀ i : V, Bornology.IsBounded (X i)
  constraint_convex : ∀ i : V, Convex ℝ (X i)
  obj_convexOn : ∀ i : V, ConvexOn ℝ Set.univ (fTilde i)

/-- Standing Assumption 4 (`\label{ass:prob_ass1}`, `Arxiv_after_final_submission.tex:913-918`):
`(xStar, yStar, lamStar, muStar)` is a saddle point of `dcLag`. -/
structure IsDcSaddlePoint {V : Type*} [Fintype V] {p m r : ℕ}
    (fTilde : V → AgentSpace p → ℝ) (X : V → Set (AgentSpace p))
    (A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)) (b : V → AgentSpace r)
    (xStar yStar lamStar : NetworkSpace V (p + m)) (muStar : NetworkSpace V r) : Prop where
  x_mem : xStar ∈ productConstraintSet X m
  y_mem : yStar ∈ epsConsensusSet 0
  saddle_lower : ∀ (lam : NetworkSpace V (p + m)) (mu : NetworkSpace V r),
    dcLag fTilde X A b xStar yStar lam mu ≤ dcLag fTilde X A b xStar yStar lamStar muStar
  saddle_upper : ∀ (x y : NetworkSpace V (p + m)),
    dcLag fTilde X A b xStar yStar lamStar muStar ≤ dcLag fTilde X A b x y lamStar muStar

/-- Full trajectory of Algorithm 2 (`\label{alg:distADMM}`,
`Arxiv_after_final_submission.tex:866-899`) with explicit initialization `\lambda_i^0 = 0`
(`L875`). -/
structure IsDcDistAdmmRun {V : Type*} [Fintype V] {p m r : ℕ}
    (fTilde : V → AgentSpace p → ℝ) (X : V → Set (AgentSpace p))
    (A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)) (b : V → AgentSpace r)
    (γ : ℝ) (ε : ℕ → ℝ) (x y lam : ℕ → NetworkSpace V (p + m))
    (mu : ℕ → NetworkSpace V r) : Prop where
  gamma_pos : 0 < γ
  eps_pos : ∀ k : ℕ, 0 < ε k
  lam_init : lam 0 = 0
  x_update : ∀ (k : ℕ) (i : V),
    IsDcXUpdate (fTilde i) (X i) (A i) (b i) γ (y k i) (lam k i) (mu k i) (x (k + 1) i)
  y_update : ∀ k : ℕ,
    IsEpsConsensusOutput γ (ε (k + 1)) (x (k + 1)) (lam k) (y (k + 1))
  lam_update : ∀ k : ℕ, lam (k + 1) = dcDualUpdate γ (x (k + 1)) (y (k + 1)) (lam k)
  mu_update : ∀ k : ℕ, mu (k + 1) = dcMuUpdateNet γ A b (x (k + 1)) (mu k)

/-- Definition 8 (`Arxiv_after_final_submission.tex:605-609`): restricted strong convexity of a
differentiable convex function `f : E → ℝ` with respect to `xStar` on `C` with parameter
`σ > 0`. -/
structure IsRestrictedStronglyConvexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (xStar : E) (C : Set E) (σ : ℝ)
    (f : E → ℝ) (g : E → E) : Prop where
  convex_set : Convex ℝ C
  xStar_mem : xStar ∈ C
  convex_obj : ConvexOn ℝ Set.univ f
  sigma_pos : 0 < σ
  hasFDerivAt : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x
  restricted_strong : ∀ x ∈ C, σ * ‖x - xStar‖ ^ 2 ≤ ⟪g x - g xStar, x - xStar⟫_ℝ

end AlgorithmTwo

/-! ### 5. Constraint-set diameter and norm bounds -/

section ConstraintBounds

/-- Maximum set diameter `\mathcal{M} := \max_i \mathrm{diam}(X_i)`
(`Arxiv_after_final_submission.tex:907, 963`). -/
noncomputable def maxConstraintDiam {V : Type*} [Fintype V] {p : ℕ}
    (X : V → Set (AgentSpace p)) : ℝ :=
  by
    classical
    exact if h : Nonempty V then
      Finset.univ.sup' Finset.univ_nonempty fun i : V ↦ Metric.diam (X i)
    else 0

theorem maxConstraintDiam_nonneg {V : Type*} [Fintype V] {p : ℕ}
    (X : V → Set (AgentSpace p)) : 0 ≤ maxConstraintDiam X := by
  classical
  unfold maxConstraintDiam
  split_ifs with h
  · obtain ⟨i₀⟩ := h
    exact le_trans Metric.diam_nonneg (Finset.le_sup' (fun i ↦ Metric.diam (X i))
      (Finset.mem_univ i₀))
  · exact le_rfl

theorem norm_sub_le_maxConstraintDiam {V : Type*} [Fintype V] {p : ℕ}
    {X : V → Set (AgentSpace p)} (hbd : ∀ i : V, Bornology.IsBounded (X i))
    {i : V} {x y : AgentSpace p} (hx : x ∈ X i) (hy : y ∈ X i) :
    ‖x - y‖ ≤ maxConstraintDiam X := by
  classical
  have hne : Nonempty V := ⟨i⟩
  have hdiam : ‖x - y‖ ≤ Metric.diam (X i) := by
    simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem (hbd i) hx hy
  refine hdiam.trans ?_
  unfold maxConstraintDiam
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun j : V ↦ Metric.diam (X j)) (Finset.mem_univ i)

/-- Maximum pointwise norm `sup_{i, x ∈ X_i} ‖x‖` over bounded sets `X_i`. -/
noncomputable def maxConstraintNormBound {V : Type*} [Fintype V] {p : ℕ}
    (X : V → Set (AgentSpace p)) : ℝ :=
  by
    classical
    exact if h : Nonempty V then
      Finset.univ.sup' Finset.univ_nonempty fun i : V ↦ sSup ((fun z : AgentSpace p ↦ ‖z‖) '' X i)
    else 0

theorem maxConstraintNormBound_nonneg {V : Type*} [Fintype V] {p : ℕ}
    {X : V → Set (AgentSpace p)} (hne : ∀ i : V, (X i).Nonempty)
    (hbd : ∀ i : V, Bornology.IsBounded (X i)) :
    0 ≤ maxConstraintNormBound X := by
  classical
  unfold maxConstraintNormBound
  split_ifs with hV
  · obtain ⟨i₀⟩ := hV
    obtain ⟨z₀, hz₀⟩ := hne i₀
    obtain ⟨R, hR⟩ := (hbd i₀).subset_closedBall 0
    have hbdAbove : BddAbove ((fun z : AgentSpace p ↦ ‖z‖) '' X i₀) :=
      ⟨R, fun _ ⟨z, hz, hr⟩ ↦ hr ▸ by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz⟩
    exact le_trans (norm_nonneg z₀) (le_trans (le_csSup hbdAbove ⟨z₀, hz₀, rfl⟩)
      (Finset.le_sup' (fun i : V ↦ sSup ((fun z : AgentSpace p ↦ ‖z‖) '' X i))
        (Finset.mem_univ i₀)))
  · exact le_rfl

theorem norm_le_maxConstraintNormBound {V : Type*} [Fintype V] {p : ℕ}
    {X : V → Set (AgentSpace p)} (hbd : ∀ i : V, Bornology.IsBounded (X i))
    {i : V} {z : AgentSpace p} (hz : z ∈ X i) :
    ‖z‖ ≤ maxConstraintNormBound X := by
  classical
  have hne : Nonempty V := ⟨i⟩
  obtain ⟨R, hR⟩ := (hbd i).subset_closedBall 0
  have hbdAbove : BddAbove ((fun w : AgentSpace p ↦ ‖w‖) '' X i) :=
    ⟨R, fun _ ⟨w, hw, hr⟩ ↦ hr ▸ by simpa [Metric.mem_closedBall, dist_zero_right] using hR hw⟩
  refine le_trans (le_csSup hbdAbove ⟨z, hz, rfl⟩) ?_
  unfold maxConstraintNormBound
  simp only [hne, ↓reduceDIte]
  exact Finset.le_sup' (fun j : V ↦ sSup ((fun w : AgentSpace p ↦ ‖w‖) '' X j))
    (Finset.mem_univ i)

theorem maxConstraintNormBound_le_maxConstraintDiam_of_zero_mem {V : Type*} [Fintype V] {p : ℕ}
    {X : V → Set (AgentSpace p)} (hne : ∀ i : V, (X i).Nonempty)
    (hbd : ∀ i : V, Bornology.IsBounded (X i)) (h0 : ∀ i : V, (0 : AgentSpace p) ∈ X i) :
    maxConstraintNormBound X ≤ maxConstraintDiam X := by
  classical
  unfold maxConstraintNormBound
  split_ifs with hV
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    obtain ⟨z₀, hz₀⟩ := hne i
    refine csSup_le ⟨‖z₀‖, ⟨z₀, hz₀, rfl⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    simpa [sub_zero] using norm_sub_le_maxConstraintDiam hbd hz (h0 i)
  · exact maxConstraintDiam_nonneg X

theorem maxConstraintDiam_le {V : Type*} [Fintype V] {p : ℕ}
    {X : V → Set (AgentSpace p)} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i : V, ∀ x ∈ X i, ∀ y ∈ X i, ‖x - y‖ ≤ B) :
    maxConstraintDiam X ≤ B := by
  classical
  unfold maxConstraintDiam
  split_ifs with hV
  · refine Finset.sup'_le _ _ fun i _ ↦ Metric.diam_le_of_forall_dist_le hB fun x hx y hy ↦ ?_
    simpa [dist_eq_norm] using h i x hx y hy
  · exact hB

theorem maxConstraintNormBound_le {V : Type*} [Fintype V] {p : ℕ}
    {X : V → Set (AgentSpace p)} {B : ℝ} (hB : 0 ≤ B) (hne : ∀ i : V, (X i).Nonempty)
    (h : ∀ i : V, ∀ x ∈ X i, ‖x‖ ≤ B) :
    maxConstraintNormBound X ≤ B := by
  classical
  unfold maxConstraintNormBound
  split_ifs with hV
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    obtain ⟨z₀, hz₀⟩ := hne i
    refine csSup_le ⟨‖z₀‖, ⟨z₀, hz₀, rfl⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact h i z hz
  · exact hB

end ConstraintBounds

end Papers.arxiv_2003_13742
