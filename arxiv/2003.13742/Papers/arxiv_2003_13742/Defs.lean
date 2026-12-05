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

public import PaperLib.Combinatorics.Digraph.Metric
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Consensus Spaces, Digraphs, and Push-Sum Carriers for DC-DistADMM

This module formalizes the Euclidean agent/network spaces, directed graph neighborhoods, primitive
column-stochastic weight compatibility, consensus sets/indicators, push-sum dynamics, distributed
radius trackers, and exact/approximate consensus update primitives from Sections II–III of
Vivek Khatana and Murti V. Salapaka, *"DC-DistADMM: ADMM Algorithm for Constrained Distributed
Optimization over Directed Graphs"*, `arXiv:2003.13742v7` (IEEE Transactions on Automatic Control,
2022; DOI `10.1109/TAC.2022.3221856`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2003_13742.AgentSpace`, `Papers.arxiv_2003_13742.NetworkSpace`:
  agent decision space `EuclideanSpace ℝ (Fin p)` and stacked network space
  `PiLp 2 (fun _ : V ↦ AgentSpace p)` with canonical Euclidean norm.
- `Papers.arxiv_2003_13742.inNeighbors`, `Papers.arxiv_2003_13742.outNeighbors`,
  `Papers.arxiv_2003_13742.IsCompatibleWeightMatrix`:
  directed graph neighborhoods (`G.Adj i j` denoting `(i, j) ∈ E`, a link from `j` to `i`) and
  primitive column-stochastic weight matrices aligned with `G`.
- `Papers.arxiv_2003_13742.epsConsensusSet`, `Papers.arxiv_2003_13742.epsConsensusIndicator`,
  `Papers.arxiv_2003_13742.dcDualUpdate`:
  `ε`-consensus sets, indicator `G_ε`, and `λ`-dual update.
- `Papers.arxiv_2003_13742.pushSumU`, `Papers.arxiv_2003_13742.pushSumV`,
  `Papers.arxiv_2003_13742.pushSumW`, `Papers.arxiv_2003_13742.networkAvg`,
  `Papers.arxiv_2003_13742.radiusSeq`, `Papers.arxiv_2003_13742.hatRadius`:
  push-sum consensus sequences and distributed minimal-ball radius trackers
  (`\label{eq:cons_u}`–`\label{eq:radiushat}`, Algorithm `\label{alg:econs}`).
- `Papers.arxiv_2003_13742.networkMeanVec`, `Papers.arxiv_2003_13742.exactYOpt`,
  `Papers.arxiv_2003_13742.IsEpsConsensusOutput`,
  `Papers.arxiv_2003_13742.consensusError`:
  exact consensus projection and finite-time
  `ε`-consensus approximation error.

## Source correspondence

- `Arxiv_after_final_submission.tex` (`arXiv:2003.13742v7`):
  - Section II.A (`L539-649`): Definitions 1–6, 9–11 on canonical `Digraph`, `Matrix`,
    `EuclideanSpace`, and `\label{ass:graph_ass}`.
  - Section II.B (`L678-694`): `\label{eq:set_C}`.
  - Section III (`L737-901`): `\label{eq:dadmm_y}`–`\label{eq:radiushat}`,
    `\label{eq:cons_opt_initialization}`–`\label{eq:error}`.
-/

public section

namespace Papers.arxiv_2003_13742

open Filter Topology Finset Matrix
open scoped InnerProductSpace

/-! ### 1. Agent and stacked network Euclidean spaces -/

/-- The decision vector space `ℝ^p` of each individual agent, equipped with the standard Euclidean
inner product and `L²` norm. -/
abbrev AgentSpace (p : ℕ) : Type := EuclideanSpace ℝ (Fin p)

/-- The stacked network vector space `(ℝ^p)^V ≅ ℝ^{n p}` over an agent set `V`, equipped with the
`L²` product norm `‖x‖² = ∑ i, ‖x i‖²` and inner product `⟪x, y⟫_ℝ = ∑ i, ⟪x i, y i⟫_ℝ`. -/
abbrev NetworkSpace (V : Type*) (p : ℕ) : Type _ := PiLp 2 fun _ : V ↦ AgentSpace p

section SpaceBasic

variable {V : Type*} {p : ℕ}

/-- Construct a stacked network vector from an agent-indexed family of local vectors in `ℝ^p`. -/
def toNetwork (x : V → AgentSpace p) : NetworkSpace V p :=
  WithLp.toLp 2 x

/-- Definitional unfolding of `toNetwork`. -/
theorem toNetwork_def (x : V → AgentSpace p) : toNetwork x = WithLp.toLp 2 x := by rfl

@[simp]
theorem toNetwork_apply (x : V → AgentSpace p) (i : V) : (toNetwork x) i = x i := by rfl

/-- Replicate a single vector `z ∈ ℝ^p` identically across all agents `[zᵀ, …, zᵀ]ᵀ`. -/
def replicateVec (V : Type*) (z : AgentSpace p) : NetworkSpace V p :=
  WithLp.toLp 2 fun _ : V ↦ z

/-- Definitional unfolding of `replicateVec`. -/
theorem replicateVec_def (V : Type*) (z : AgentSpace p) :
    replicateVec V z = WithLp.toLp 2 fun _ : V ↦ z := by rfl

@[simp]
theorem replicateVec_apply (z : AgentSpace p) (i : V) : (replicateVec V z) i = z := by rfl

/-- Four-point polarization identity (`\label{eq:loc}`, `Arxiv_after_final_submission.tex:922`):
`⟪x₁ - x₂, x₃ - x₄⟫_ℝ = (1/2) (‖x₁ - x₄‖² - ‖x₁ - x₃‖²) + (1/2) (‖x₂ - x₃‖² - ‖x₂ - x₄‖²)`. -/
theorem four_point_inner_identity {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x₁ x₂ x₃ x₄ : E) :
    ⟪x₁ - x₂, x₃ - x₄⟫_ℝ =
      (1 / 2 : ℝ) * (‖x₁ - x₄‖ ^ 2 - ‖x₁ - x₃‖ ^ 2) +
        (1 / 2 : ℝ) * (‖x₂ - x₃‖ ^ 2 - ‖x₂ - x₄‖ ^ 2) := by
  have h14 : ‖x₁ - x₄‖ ^ 2 = ‖(x₁ - x₂) + (x₂ - x₄)‖ ^ 2 := by abel_nf
  have h13 : ‖x₁ - x₃‖ ^ 2 = ‖(x₁ - x₂) + (x₂ - x₃)‖ ^ 2 := by abel_nf
  rw [h14, h13, norm_add_sq_real, norm_add_sq_real]
  have hdiff : ⟪x₁ - x₂, x₂ - x₄⟫_ℝ - ⟪x₁ - x₂, x₂ - x₃⟫_ℝ = ⟪x₁ - x₂, x₃ - x₄⟫_ℝ := by
    rw [← inner_sub_right]
    congr 1
    abel
  linarith

end SpaceBasic

section SpaceFintype

variable {V : Type*} [Fintype V] {p : ℕ}

/-- Squared Euclidean norm of a stacked network vector decomposes as the sum of squared agent
norms: `‖x‖ ^ 2 = ∑ i, ‖x i‖ ^ 2`. -/
theorem network_norm_sq (x : NetworkSpace V p) :
    ‖x‖ ^ 2 = ∑ i : V, ‖x i‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 (fun _ : V ↦ AgentSpace p) x

/-- Inner product of stacked network vectors decomposes as the sum of agent inner products:
`⟪x, y⟫_ℝ = ∑ i, ⟪x i, y i⟫_ℝ`. -/
theorem network_inner_eq_sum (x y : NetworkSpace V p) :
    ⟪x, y⟫_ℝ = ∑ i : V, ⟪x i, y i⟫_ℝ := by rfl

/-- Norm of a replicated vector `[zᵀ, …, zᵀ]ᵀ` equals `√n * ‖z‖`. -/
theorem norm_replicateVec (z : AgentSpace p) :
    ‖replicateVec V z‖ = Real.sqrt (Fintype.card V) * ‖z‖ := by
  have hsq : ‖replicateVec V z‖ ^ 2 = (Real.sqrt (Fintype.card V) * ‖z‖) ^ 2 := by
    rw [network_norm_sq]
    simp [replicateVec_apply, mul_pow, Real.sq_sqrt (Nat.cast_nonneg (Fintype.card V))]
  have hnonneg : 0 ≤ Real.sqrt (Fintype.card V) * ‖z‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg z)
  nlinarith [norm_nonneg (replicateVec V z)]

/-- Every component norm `‖x i‖` is bounded above by the stacked network norm `‖x‖`. -/
theorem norm_agent_le_network (x : NetworkSpace V p) (i : V) :
    ‖x i‖ ≤ ‖x‖ := by
  have hle : ‖x i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [network_norm_sq]
    exact single_le_sum (fun j _ ↦ sq_nonneg ‖x j‖) (mem_univ i)
  nlinarith [norm_nonneg (x i), norm_nonneg x]

end SpaceFintype

/-! ### 2. Directed graphs, neighborhoods, and weight-matrix compatibility -/

section DigraphBasic

variable {V : Type*}

/-- In-neighborhood `N_i^- = {j ≠ i | (i, j) ∈ E}` of agent `i` under the paper's convention
(`Arxiv_after_final_submission.tex:543-546, 575`), where `G.Adj i j` represents the ordered pair
`(i, j) ∈ E` (a directed communication link from agent `j` to agent `i`). Under this convention,
a directed path `(p₁, i), (p₂, p₁), …, (j, p_m)` from `i` to `j` corresponds to `G.reverse.Adj`
steps from `i` to `j`, i.e., `G.Adj` steps from `j` to `i`, and strong connectivity
`G.IsStronglyConnected` is invariant under reversal (`Digraph.isStronglyConnected_reverse_iff`). -/
def inNeighbors (G : Digraph V) (i : V) : Set V :=
  {j : V | G.Adj i j ∧ j ≠ i}

/-- Definitional unfolding of `inNeighbors`. -/
theorem inNeighbors_def (G : Digraph V) (i : V) :
    inNeighbors G i = {j : V | G.Adj i j ∧ j ≠ i} := by rfl

@[simp]
theorem mem_inNeighbors_iff {G : Digraph V} {i j : V} :
    j ∈ inNeighbors G i ↔ G.Adj i j ∧ j ≠ i := by rfl

/-- Out-neighborhood `N_i^+ = {j ≠ i | (j, i) ∈ E}` of agent `i`
(`Arxiv_after_final_submission.tex:579`), consisting of distinct agents receiving directed links
from `i`. -/
def outNeighbors (G : Digraph V) (i : V) : Set V :=
  {j : V | G.Adj j i ∧ j ≠ i}

/-- Definitional unfolding of `outNeighbors`. -/
theorem outNeighbors_def (G : Digraph V) (i : V) :
    outNeighbors G i = {j : V | G.Adj j i ∧ j ≠ i} := by rfl

@[simp]
theorem mem_outNeighbors_iff {G : Digraph V} {i j : V} :
    j ∈ outNeighbors G i ↔ G.Adj j i ∧ j ≠ i := by rfl

end DigraphBasic

section DigraphWeights

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Standing Assumption 1 (`\label{ass:graph_ass}`, `Arxiv_after_final_submission.tex:769-771`)
together with graph compatibility for `P = [p_{ij}]`: `P` is a primitive column-stochastic matrix
whose off-diagonal support is contained in the directed graph `G` (so `p_{ij} = 0` whenever `j ≠ i`
and `j ∉ inNeighbors G i`), matching the local push-sum updates (`\label{eq:cons_u}`–
`\label{eq:cons_v}`). -/
structure IsCompatibleWeightMatrix (G : Digraph V) (P : Matrix V V ℝ) : Prop where
  /-- `P` is column-stochastic: `0 ≤ P i j` and `∑ i, P i j = 1` for every column `j`. -/
  col_stochastic : P ∈ colStochastic ℝ V
  /-- `P` is primitive (`∃ k > 0, ∀ i j, 0 < (P ^ k) i j`). -/
  primitive : P.IsPrimitive
  /-- Off-diagonal positive weights only appear on directed edges `(i, j)` of `G`. -/
  zero_of_not_inNeighbor : ∀ ⦃i j : V⦄, j ≠ i → j ∉ inNeighbors G i → P i j = 0

/-- Under `IsCompatibleWeightMatrix G P`, the weighted sum over `N_i^-` plus diagonal `P i i` equals
the full matrix-vector row sum `∑ j, P i j • u j`. -/
theorem IsCompatibleWeightMatrix.diag_add_sum_inNeighbors_smul
    {G : Digraph V} [DecidableRel G.Adj] {P : Matrix V V ℝ}
    (hP : IsCompatibleWeightMatrix G P) {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (u : V → E) (i : V) :
    P i i • u i + ∑ j ∈ univ.filter (fun j ↦ G.Adj i j ∧ j ≠ i), P i j • u j =
      ∑ j : V, P i j • u j := by
  have hsplit : ∑ j : V, P i j • u j =
      P i i • u i + ∑ j ∈ univ.erase i, P i j • u j := by
    rw [← add_sum_erase univ (fun j ↦ P i j • u j) (mem_univ i)]
  rw [hsplit]
  congr 1
  refine sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
  · rw [mem_filter] at hj
    exact mem_erase.mpr ⟨hj.2.2, mem_univ j⟩
  · rw [mem_erase] at hj
    rw [mem_filter] at hnot
    have hnot_in : j ∉ inNeighbors G i := fun hin ↦
      hnot ⟨mem_univ j, mem_inNeighbors_iff.mp hin⟩
    have hzero : P i j = 0 := hP.zero_of_not_inNeighbor hj.1 hnot_in
    rw [hzero, zero_smul]

end DigraphWeights

/-! ### 3. Consensus constraint set, indicator, and dual update -/

section ConsensusSets

variable {V : Type*} {p : ℕ}

/-- The `ε`-consensus set `\mathcal{C}_ε = {y ∈ NetworkSpace V p | ∀ i j, ‖y i - y j‖ ≤ ε}`
(`\label{eq:set_C}`, `Arxiv_after_final_submission.tex:678-681`; note the TeX formula writes
`2ε` at `L679` and `ε` in `L681`/`L894`, and we parameterize directly by `ε`). -/
def epsConsensusSet (ε : ℝ) : Set (NetworkSpace V p) :=
  {y : NetworkSpace V p | ∀ i j : V, ‖y i - y j‖ ≤ ε}

/-- Definitional unfolding of `epsConsensusSet`. -/
theorem epsConsensusSet_def (ε : ℝ) :
    epsConsensusSet (V := V) (p := p) ε = {y : NetworkSpace V p | ∀ i j : V, ‖y i - y j‖ ≤ ε} := by
  rfl

@[simp]
theorem mem_epsConsensusSet_iff {ε : ℝ} {y : NetworkSpace V p} :
    y ∈ epsConsensusSet ε ↔ ∀ i j : V, ‖y i - y j‖ ≤ ε := by rfl

/-- Any replicated vector `[zᵀ, …, zᵀ]ᵀ` lies in `epsConsensusSet ε` whenever `0 ≤ ε`. -/
theorem replicateVec_mem_epsConsensusSet {ε : ℝ} (hε : 0 ≤ ε) (z : AgentSpace p) :
    replicateVec V z ∈ epsConsensusSet ε := by
  intro i j
  simpa [replicateVec_apply] using hε

/-- `epsConsensusSet ε` is convex for every `ε : ℝ`. -/
theorem convex_epsConsensusSet (ε : ℝ) :
    Convex ℝ (epsConsensusSet (V := V) (p := p) ε) := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb hab i j
  have hdiff : (a • y₁ + b • y₂) i - (a • y₁ + b • y₂) j =
      a • (y₁ i - y₁ j) + b • (y₂ i - y₂ j) := by
    simp only [PiLp.add_apply, PiLp.smul_apply]
    module
  calc ‖(a • y₁ + b • y₂) i - (a • y₁ + b • y₂) j‖
      = ‖a • (y₁ i - y₁ j) + b • (y₂ i - y₂ j)‖ := by rw [hdiff]
    _ ≤ ‖a • (y₁ i - y₁ j)‖ + ‖b • (y₂ i - y₂ j)‖ := norm_add_le _ _
    _ = a * ‖y₁ i - y₁ j‖ + b * ‖y₂ i - y₂ j‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * ε + b * ε := add_le_add (mul_le_mul_of_nonneg_left (hy₁ i j) ha)
        (mul_le_mul_of_nonneg_left (hy₂ i j) hb)
    _ = (a + b) * ε := by ring
    _ = ε := by rw [hab, one_mul]

/-- `epsConsensusSet ε` is closed in the product topology on `NetworkSpace V p`. -/
theorem isClosed_epsConsensusSet (ε : ℝ) :
    IsClosed (epsConsensusSet (V := V) (p := p) ε) := by
  have heq : epsConsensusSet (V := V) (p := p) ε =
      ⋂ i : V, ⋂ j : V, {y : NetworkSpace V p | ‖y i - y j‖ ≤ ε} := by
    ext y
    simp
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_le ?_ continuous_const
  exact ((PiLp.continuous_apply 2 (fun _ : V ↦ AgentSpace p) i).sub
    (PiLp.continuous_apply 2 (fun _ : V ↦ AgentSpace p) j)).norm

/-- Indicator function `G_ε(y) = charIndicator (epsConsensusSet ε) y` (`L689-694`). -/
noncomputable def epsConsensusIndicator (ε : ℝ) (y : NetworkSpace V p) : EReal :=
  VariationalAnalysis.charIndicator (epsConsensusSet ε) y

/-- Definitional unfolding of `epsConsensusIndicator`. -/
theorem epsConsensusIndicator_def (ε : ℝ) (y : NetworkSpace V p) :
    epsConsensusIndicator ε y = VariationalAnalysis.charIndicator (epsConsensusSet ε) y := by rfl

/-- `epsConsensusIndicator ε` evaluates to `0` on `epsConsensusSet ε`. -/
theorem epsConsensusIndicator_of_mem {ε : ℝ} {y : NetworkSpace V p} (hy : y ∈ epsConsensusSet ε) :
    epsConsensusIndicator ε y = 0 :=
  VariationalAnalysis.charIndicator_of_mem hy

/-- `epsConsensusIndicator ε` evaluates to `⊤` outside `epsConsensusSet ε`. -/
theorem epsConsensusIndicator_of_notMem {ε : ℝ} {y : NetworkSpace V p}
    (hy : y ∉ epsConsensusSet ε) :
    epsConsensusIndicator ε y = ⊤ :=
  VariationalAnalysis.charIndicator_of_notMem hy

/-- Dual variable update `λ^{k+1} = λ^k + γ • (x^{k+1} - y^{k+1})` (`\label{eq:dadmm_lam}`,
Algorithm 2 line 6, `L752, 880`). -/
def dcDualUpdate (γ : ℝ) (xNext yNext lam : NetworkSpace V p) : NetworkSpace V p :=
  lam + γ • (xNext - yNext)

/-- Definitional unfolding of `dcDualUpdate`. -/
theorem dcDualUpdate_def (γ : ℝ) (xNext yNext lam : NetworkSpace V p) :
    dcDualUpdate γ xNext yNext lam = lam + γ • (xNext - yNext) := by rfl

@[simp]
theorem dcDualUpdate_apply (γ : ℝ) (xNext yNext lam : NetworkSpace V p) (i : V) :
    (dcDualUpdate γ xNext yNext lam) i = lam i + γ • (xNext i - yNext i) := by rfl

end ConsensusSets

/-! ### 4. Push-sum consensus dynamics and radius tracker (Section III.A) -/

section PushSumConsensus

variable {V : Type*} [Fintype V] {p : ℕ}

/-- Numerator sequence `u_i^k ∈ ℝ^p` of the push-sum consensus protocol (`\label{eq:cons_u}`,
`Arxiv_after_final_submission.tex:764`): `u_i^0 = u₀ i` and `u_i^{k+1} = ∑ j, P i j • u_j^k`
(which equals `P i i • u_i^k + ∑_{j ∈ N_i^-} P i j • u_j^k` under
`IsCompatibleWeightMatrix G P`). -/
def pushSumU (P : Matrix V V ℝ) (u₀ : V → AgentSpace p) : ℕ → V → AgentSpace p
  | 0 => u₀
  | k + 1 => fun i ↦ ∑ j : V, P i j • pushSumU P u₀ k j

@[simp]
theorem pushSumU_zero (P : Matrix V V ℝ) (u₀ : V → AgentSpace p) :
    pushSumU P u₀ 0 = u₀ := by rfl

@[simp]
theorem pushSumU_succ (P : Matrix V V ℝ) (u₀ : V → AgentSpace p) (k : ℕ) (i : V) :
    pushSumU P u₀ (k + 1) i = ∑ j : V, P i j • pushSumU P u₀ k j := by rfl

/-- Scalar weight sequence `v_i^k ∈ ℝ` of the push-sum consensus protocol (`\label{eq:cons_v}`,
`Arxiv_after_final_submission.tex:765, 768`): `v_i^0 = 1` and `v_i^{k+1} = ∑ j, P i j * v_j^k`.
-/
def pushSumV (P : Matrix V V ℝ) : ℕ → V → ℝ
  | 0 => fun _ ↦ 1
  | k + 1 => fun i ↦ ∑ j : V, P i j * pushSumV P k j

@[simp]
theorem pushSumV_zero (P : Matrix V V ℝ) (i : V) :
    pushSumV P 0 i = 1 := by rfl

@[simp]
theorem pushSumV_succ (P : Matrix V V ℝ) (k : ℕ) (i : V) :
    pushSumV P (k + 1) i = ∑ j : V, P i j * pushSumV P k j := by rfl

/-- Ratio estimate sequence `w_i^k ∈ ℝ^p` (`\label{eq:cons_w}`,
`Arxiv_after_final_submission.tex:766-768`): `w_i^0 = u_i^0` and
`w_i^k = (v_i^k)⁻¹ • u_i^k` (with `w_i^0 = 1⁻¹ • u_i^0 = u_i^0`). -/
noncomputable def pushSumW (P : Matrix V V ℝ) (u₀ : V → AgentSpace p) (k : ℕ) (i : V) :
    AgentSpace p :=
  (pushSumV P k i)⁻¹ • pushSumU P u₀ k i

/-- Definitional unfolding of `pushSumW`. -/
theorem pushSumW_def (P : Matrix V V ℝ) (u₀ : V → AgentSpace p) (k : ℕ) (i : V) :
    pushSumW P u₀ k i = (pushSumV P k i)⁻¹ • pushSumU P u₀ k i := by rfl

@[simp]
theorem pushSumW_zero (P : Matrix V V ℝ) (u₀ : V → AgentSpace p) (i : V) :
    pushSumW P u₀ 0 i = u₀ i := by
  simp [pushSumW_def]

/-- Exact network average `\widetilde{u} = (1 / |V|) • ∑ i, u₀ i`
(`Arxiv_after_final_submission.tex:762`). -/
noncomputable def networkAvg (u₀ : V → AgentSpace p) : AgentSpace p :=
  (Fintype.card V : ℝ)⁻¹ • ∑ i : V, u₀ i

/-- Definitional unfolding of `networkAvg`. -/
theorem networkAvg_def (u₀ : V → AgentSpace p) :
    networkAvg u₀ = (Fintype.card V : ℝ)⁻¹ • ∑ i : V, u₀ i := by rfl

/-- Closed in-neighborhood finset `{j : V | j = i ∨ G.Adj i j}` used in the distributed radius
update (`\label{eq:radius}`, Algorithm 1 line 8). -/
noncomputable def closedInNeighborFinset (G : Digraph V) (i : V) : Finset V :=
  @Finset.filter V (fun j ↦ j = i ∨ G.Adj i j) (Classical.decPred _) univ

@[simp]
theorem mem_closedInNeighborFinset_iff {G : Digraph V} {i j : V} :
    j ∈ closedInNeighborFinset G i ↔ j = i ∨ G.Adj i j := by
  simp [closedInNeighborFinset]

/-- `closedInNeighborFinset G i` always contains `i` and is therefore nonempty. -/
theorem closedInNeighborFinset_nonempty (G : Digraph V) (i : V) :
    (closedInNeighborFinset G i).Nonempty :=
  ⟨i, mem_closedInNeighborFinset_iff.mpr (Or.inl rfl)⟩

/-- Distributed radius tracker `R_i^k(s)` starting at step `s` (`\label{eq:radius}`,
`Arxiv_after_final_submission.tex:788-790`): `R_i^0(s) = 0` and
`R_i^{k+1}(s) = max_{j ∈ closedInNeighborFinset G i} (‖w_i^{s+k+1} - w_j^{s+k}‖ + R_j^k(s))`.
Including `j = i` matches Algorithm 1 line 8 (`‖w_i^{k+1} - w_i^k‖`) and makes `R_i^{k+1}(s)`
well-defined on singleton networks and across stagnant shortest-path padding up to upper bound
`D ≥ G.diam`. -/
noncomputable def radiusSeq (G : Digraph V) (w : ℕ → V → AgentSpace p) (s : ℕ) : ℕ → V → ℝ
  | 0 => fun _ ↦ 0
  | k + 1 => fun i ↦
      (closedInNeighborFinset G i).sup' (closedInNeighborFinset_nonempty G i)
        fun j ↦ ‖w (s + k + 1) i - w (s + k) j‖ + radiusSeq G w s k j

@[simp]
theorem radiusSeq_zero (G : Digraph V) (w : ℕ → V → AgentSpace p) (s : ℕ) (i : V) :
    radiusSeq G w s 0 i = 0 := by rfl

/-- Step recurrence for `radiusSeq`. -/
theorem radiusSeq_succ_def (G : Digraph V) (w : ℕ → V → AgentSpace p) (s k : ℕ) (i : V) :
    radiusSeq G w s (k + 1) i =
      (closedInNeighborFinset G i).sup' (closedInNeighborFinset_nonempty G i)
        fun j ↦ ‖w (s + k + 1) i - w (s + k) j‖ + radiusSeq G w s k j := by rfl

/-- Every closed in-neighbor `j` (either `j = i` or `G.Adj i j`) bounds `radiusSeq G w s (k + 1) i`
from below. -/
theorem le_radiusSeq_succ {G : Digraph V} {w : ℕ → V → AgentSpace p} {s k : ℕ} {i j : V}
    (hj : j = i ∨ G.Adj i j) :
    ‖w (s + k + 1) i - w (s + k) j‖ + radiusSeq G w s k j ≤ radiusSeq G w s (k + 1) i := by
  rw [radiusSeq_succ_def]
  exact Finset.le_sup' (f := fun l ↦ ‖w (s + k + 1) i - w (s + k) l‖ + radiusSeq G w s k l)
    (mem_closedInNeighborFinset_iff.mpr hj)

/-- Upper-bound characterization of `radiusSeq G w s (k + 1) i`. -/
theorem radiusSeq_succ_le_iff {G : Digraph V} {w : ℕ → V → AgentSpace p} {s k : ℕ} {i : V}
    {B : ℝ} :
    radiusSeq G w s (k + 1) i ≤ B ↔
      ∀ j : V, (j = i ∨ G.Adj i j) →
        ‖w (s + k + 1) i - w (s + k) j‖ + radiusSeq G w s k j ≤ B := by
  rw [radiusSeq_succ_def, Finset.sup'_le_iff]
  simp only [mem_closedInNeighborFinset_iff]

/-- Sampled epoch radius `\widehat{R}_i^m := R_i^D(m * D)` (`\label{eq:radiushat}`,
`Arxiv_after_final_submission.tex:801-803`). -/
noncomputable def hatRadius (G : Digraph V) (w : ℕ → V → AgentSpace p) (D m : ℕ) (i : V) : ℝ :=
  radiusSeq G w (m * D) D i

/-- Definitional unfolding of `hatRadius`. -/
theorem hatRadius_def (G : Digraph V) (w : ℕ → V → AgentSpace p) (D m : ℕ) (i : V) :
    hatRadius G w D m i = radiusSeq G w (m * D) D i := by rfl

end PushSumConsensus

/-! ### 5. Exact and approximate consensus `y`-update primitives (Section III.B) -/

section ConsensusProjection

variable {V : Type*} [Fintype V] {p : ℕ}

/-- Average vector `(1 / |V|) • ∑ i, z i` of a stacked network vector `z ∈ NetworkSpace V p`. -/
noncomputable def networkMeanVec (z : NetworkSpace V p) : AgentSpace p :=
  (Fintype.card V : ℝ)⁻¹ • ∑ i : V, z i

/-- Definitional unfolding of `networkMeanVec`. -/
theorem networkMeanVec_def (z : NetworkSpace V p) :
    networkMeanVec z = (Fintype.card V : ℝ)⁻¹ • ∑ i : V, z i := by rfl

/-- Exact `y`-subproblem solution `\overline{y}_{[1:n]} = [\overline{y}ᵀ, …, \overline{y}ᵀ]ᵀ` with
`\overline{y} = (1 / n) ∑ i, (x_i^{k+1} + γ⁻¹ • λ_i^k)`
(`Arxiv_after_final_submission.tex:744-747`). -/
noncomputable def exactYOpt (γ : ℝ) (xNext lam : NetworkSpace V p) : NetworkSpace V p :=
  replicateVec V (networkMeanVec (xNext + γ⁻¹ • lam))

/-- Definitional unfolding of `exactYOpt`. -/
theorem exactYOpt_def (γ : ℝ) (xNext lam : NetworkSpace V p) :
    exactYOpt γ xNext lam = replicateVec V (networkMeanVec (xNext + γ⁻¹ • lam)) := by rfl

@[simp]
theorem exactYOpt_apply (γ : ℝ) (xNext lam : NetworkSpace V p) (i : V) :
    (exactYOpt γ xNext lam) i =
      (Fintype.card V : ℝ)⁻¹ • ∑ j : V, (xNext j + γ⁻¹ • lam j) := by
  simp [exactYOpt_def, networkMeanVec_def]

/-- Approximate `ε`-consensus output property for `y^{k+1}` (`L892-896`, Algorithm 2 line 5):
`yNext` satisfies pairwise `ε`-consensus (`∀ i j, ‖yNext i - yNext j‖ ≤ ε`) and each agent's
output is `ε`-close to the exact average `\overline{y}` (`∀ i, ‖yNext i - \overline{y}‖ ≤ ε`). -/
def IsEpsConsensusOutput (γ ε : ℝ) (xNext lam yNext : NetworkSpace V p) : Prop :=
  (∀ i j : V, ‖yNext i - yNext j‖ ≤ ε) ∧
    ∀ i : V, ‖yNext i - networkMeanVec (xNext + γ⁻¹ • lam)‖ ≤ ε

/-- Definitional unfolding of `IsEpsConsensusOutput`. -/
theorem isEpsConsensusOutput_def (γ ε : ℝ) (xNext lam yNext : NetworkSpace V p) :
    IsEpsConsensusOutput γ ε xNext lam yNext ↔
      (∀ i j : V, ‖yNext i - yNext j‖ ≤ ε) ∧
        ∀ i : V, ‖yNext i - networkMeanVec (xNext + γ⁻¹ • lam)‖ ≤ ε := by rfl

/-- Consensus approximation error `e^{k+1} := \overline{y}_{[1:n]} - y^{k+1}_{[1:n]}` so that
`\overline{y}_{[1:n]} = y^{k+1}_{[1:n]} + e^{k+1}` (`\label{eq:error}`, `L897-898`). -/
noncomputable def consensusError (γ : ℝ) (xNext lam yNext : NetworkSpace V p) :
    NetworkSpace V p :=
  exactYOpt γ xNext lam - yNext

/-- Definitional unfolding of `consensusError`. -/
theorem consensusError_def (γ : ℝ) (xNext lam yNext : NetworkSpace V p) :
    consensusError γ xNext lam yNext = exactYOpt γ xNext lam - yNext := by rfl

/-- Decomposition `\overline{y}_{[1:n]} = y^{k+1}_{[1:n]} + e^{k+1}`. -/
theorem exactYOpt_eq_add_consensusError (γ : ℝ) (xNext lam yNext : NetworkSpace V p) :
    exactYOpt γ xNext lam = yNext + consensusError γ xNext lam yNext := by
  simp [consensusError_def]

end ConsensusProjection

end Papers.arxiv_2003_13742
