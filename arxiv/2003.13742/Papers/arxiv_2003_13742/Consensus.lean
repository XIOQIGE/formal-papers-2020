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

public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.Optimization.ADMM.Basic
public import Papers.arxiv_2003_13742.Defs

/-!
# Push-Sum Consensus, Finite-Time `ε`-Consensus Protocol, and Exact `y`-Projection

This module formalizes Section III.A–B and Appendices B–E of Vivek Khatana and Murti V. Salapaka,
*"DC-DistADMM: ADMM Algorithm for Constrained Distributed Optimization over Directed Graphs"*,
`arXiv:2003.13742v7` (IEEE Transactions on Automatic Control, 2022; DOI
`10.1109/TAC.2022.3221856`), under standard Lean axioms:

1. **Graph & weight-matrix properties**:
   - `isStronglyConnected_of_isCompatibleWeightMatrix` shows that a primitive column-stochastic
     weight matrix supported on `G` enforces strong connectivity of `G`.
   - `IsCompatibleWeightMatrix.exists_pos_in_row`, `pushSumV_pos`, `sum_pushSumU_eq`,
     `sum_pushSumV_eq`, `pushSumU_eq_sum_pow_smul`, `pushSumV_eq_sum_pow`, and
     `networkAvg_eq_convexComb_pushSumW`.
2. **Asymptotic push-sum consensus (Theorem 1)**:
   - `tendsto_pushSumW_networkAvg` proves `w_i^k → (1 / n) ∑ j, u_j^0` as `k → ∞` via
     Perron–Frobenius convergence applied to `Pᵀ`.
3. **Ball enclosure & finite-time `ε`-consensus (Lemma 1, Theorem 2, Proposition 1)**:
   - `norm_sub_le_radiusSeq`, `tendsto_hatRadius_zero` and
     `tendsto_hatRadius_iff_tendsto_max_diff`, `exists_hatRadius_lt`,
     `epsConsensus_of_two_mul_hatRadius_le`, and
     `exists_isEpsConsensusOutput_pushSumW`.
   - `strictRadiusSeq_counterexample` exhibits a strongly connected 2-node digraph where strict
     in-neighbor tracking (`\label{eq:radius}` with `\mathcal{N}_i^-` excluding `i`) violates
     `\label{lem:state_inside_ball}`, motivating the closed-in-neighbor definition `radiusSeq`
     matching Algorithm 1 line 8.
4. **Section III.B exact `y`-subproblem projection and approximation error**:
   - `exactYOpt_mem_epsConsensusSet`, `exactYOpt_isAdmmZMin_exact` (exact minimization over `C_0`),
     and `norm_consensusError_le`.
5. **Nontrivial directed-cycle witness**:
   - `consensus_cycleFinThree_witness` on `Digraph.cycleFinThree` (`V = Fin 3`, `p = 2`).

## Source correspondence

- `Arxiv_after_final_submission.tex` (`arXiv:2003.13742v7`):
  - Section III.A (`L761-863`): `\label{ass:graph_ass}`, `\label{prop:finite-time}`.
  - Section III.B (`L737-758, 865-901`): `\label{eq:dadmm_y}`, `\label{eq:error}`.
  - Appendices B–E (`L1198-1304`): `\label{sec:y_exsol}`, `\label{sec:y_sol}`.
-/

public section

namespace Papers.arxiv_2003_13742

open Filter Topology Finset Matrix
open scoped InnerProductSpace

private lemma tendsto_finset_sum' {α ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {l : Filter α} (s : Finset ι) {f : ι → α → M} {a : ι → M}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-! ### 1. Graph connectivity, positivity, mass conservation, and power representations -/

section WeightMatrixAndMass

variable {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}

/-- Every entry of a compatible weight matrix is nonnegative. -/
theorem IsCompatibleWeightMatrix.nonneg {G : Digraph V} {P : Matrix V V ℝ}
    (hP : IsCompatibleWeightMatrix G P) (i j : V) : 0 ≤ P i j :=
  hP.primitive.nonneg i j

/-- Every compatible weight matrix is irreducible. -/
theorem IsCompatibleWeightMatrix.isIrreducible {G : Digraph V} {P : Matrix V V ℝ}
    (hP : IsCompatibleWeightMatrix G P) : P.IsIrreducible :=
  hP.primitive.isIrreducible

/-- Under `IsCompatibleWeightMatrix` (Assumption 1, together with
primitivity), every row `i` of `P` contains at least one strictly positive entry `0 < P i j`. -/
theorem IsCompatibleWeightMatrix.exists_pos_in_row {G : Digraph V} {P : Matrix V V ℝ}
    (hP : IsCompatibleWeightMatrix G P) (i : V) : ∃ j : V, 0 < P i j :=
  ((Matrix.isIrreducible_iff_isStronglyConnected_and_exists_pos hP.nonneg).mp
    hP.isIrreducible).2 i

/-- `IsCompatibleWeightMatrix` implies Assumption 1: `G` is strongly
connected. -/
theorem isStronglyConnected_of_isCompatibleWeightMatrix {G : Digraph V} {P : Matrix V V ℝ}
    (hP : IsCompatibleWeightMatrix G P) : G.IsStronglyConnected := by
  intro u v
  have hsc : P.supportDigraph.IsStronglyConnected :=
    hP.isIrreducible.isStronglyConnected_supportDigraph
  have hreach := hsc u v
  induction hreach with
  | refl => exact .refl
  | @tail x y _ hxy ih =>
    by_cases hyx : y = x
    · exact hyx ▸ ih
    · have hne : P x y ≠ 0 := ne_of_gt hxy
      have hin : y ∈ inNeighbors G x := by
        by_contra hnot
        exact hne (hP.zero_of_not_inNeighbor hyx hnot)
      exact ih.tail (mem_inNeighbors_iff.mp hin).1

/-- Every push-sum scalar weight `v_i^k` stays strictly positive for all `k ≥ 0` under
`IsCompatibleWeightMatrix G P`. -/
theorem pushSumV_pos {G : Digraph V} {P : Matrix V V ℝ} (hP : IsCompatibleWeightMatrix G P) :
    ∀ (k : ℕ) (i : V), 0 < pushSumV P k i
  | 0, i => by simp [pushSumV_zero]
  | k + 1, i => by
    rw [pushSumV_succ]
    obtain ⟨j₀, hj₀⟩ := hP.exists_pos_in_row i
    exact Finset.sum_pos'
      (fun j _ ↦ mul_nonneg (hP.nonneg i j) (pushSumV_pos hP k j).le)
      ⟨j₀, Finset.mem_univ j₀, mul_pos hj₀ (pushSumV_pos hP k j₀)⟩

/-- Mass conservation for the numerator sequence `u_i^k`: `∑ i, u_i^k = ∑ i, u_i^0`. -/
theorem sum_pushSumU_eq {P : Matrix V V ℝ} (hP : P ∈ colStochastic ℝ V) (u₀ : V → AgentSpace p) :
    ∀ k : ℕ, ∑ i : V, pushSumU P u₀ k i = ∑ i : V, u₀ i
  | 0 => by simp [pushSumU_zero]
  | k + 1 => by
    simp_rw [pushSumU_succ]
    rw [Finset.sum_comm]
    have hcol : ∀ j : V, ∑ i : V, P i j • pushSumU P u₀ k j = pushSumU P u₀ k j := fun j ↦ by
      rw [← Finset.sum_smul, Matrix.sum_col_of_mem_colStochastic hP j, one_smul]
    simp_rw [hcol]
    exact sum_pushSumU_eq hP u₀ k

/-- Mass conservation for the scalar weight sequence `v_i^k`: `∑ i, v_i^k = |V|`. -/
theorem sum_pushSumV_eq {P : Matrix V V ℝ} (hP : P ∈ colStochastic ℝ V) :
    ∀ k : ℕ, ∑ i : V, pushSumV P k i = (Fintype.card V : ℝ)
  | 0 => by simp [pushSumV_zero]
  | k + 1 => by
    simp_rw [pushSumV_succ]
    rw [Finset.sum_comm]
    have hcol : ∀ j : V, ∑ i : V, P i j * pushSumV P k j = pushSumV P k j := fun j ↦ by
      rw [← Finset.sum_mul, Matrix.sum_col_of_mem_colStochastic hP j, one_mul]
    simp_rw [hcol]
    exact sum_pushSumV_eq hP k

/-- Sum of the convex-combination weights `v_i^k / |V|` equals `1` on nonempty networks. -/
theorem sum_pushSumV_div_card [Nonempty V] {P : Matrix V V ℝ} (hP : P ∈ colStochastic ℝ V)
    (k : ℕ) :
    ∑ i : V, pushSumV P k i / (Fintype.card V : ℝ) = 1 := by
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← Finset.sum_div, sum_pushSumV_eq hP k, div_self hcard_ne]

/-- Explicit matrix-power representation `u_i^k = ∑ j, (P^k)_{ij} • u_j^0`. -/
theorem pushSumU_eq_sum_pow_smul (P : Matrix V V ℝ) (u₀ : V → AgentSpace p) :
    ∀ (k : ℕ) (i : V), pushSumU P u₀ k i = ∑ j : V, (P ^ k) i j • u₀ j
  | 0, i => by simp [pushSumU_zero, Matrix.one_apply]
  | k + 1, i => by
    rw [pushSumU_succ]
    have hih : ∀ l : V, pushSumU P u₀ k l = ∑ j : V, (P ^ k) l j • u₀ j :=
      fun l ↦ pushSumU_eq_sum_pow_smul P u₀ k l
    simp_rw [hih, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_smul, pow_succ', Matrix.mul_apply]

/-- Explicit matrix-power representation `v_i^k = ∑ j, (P^k)_{ij}`. -/
theorem pushSumV_eq_sum_pow (P : Matrix V V ℝ) :
    ∀ (k : ℕ) (i : V), pushSumV P k i = ∑ j : V, (P ^ k) i j
  | 0, i => by simp [pushSumV_zero, Matrix.one_apply]
  | k + 1, i => by
    rw [pushSumV_succ]
    have hih : ∀ l : V, pushSumV P k l = ∑ j : V, (P ^ k) l j :=
      fun l ↦ pushSumV_eq_sum_pow P k l
    simp_rw [hih, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ', Matrix.mul_apply]

/-- The exact network average `\widetilde{u}` equals the convex combination of the push-sum
estimates `w_i^k` weighted by `v_i^k / |V|`. -/
theorem networkAvg_eq_convexComb_pushSumW [Nonempty V] {G : Digraph V} {P : Matrix V V ℝ}
    (hP : IsCompatibleWeightMatrix G P) (u₀ : V → AgentSpace p) (k : ℕ) :
    networkAvg u₀ = ∑ i : V, (pushSumV P k i / (Fintype.card V : ℝ)) • pushSumW P u₀ k i := by
  have _ : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hterm : ∀ i : V,
      (pushSumV P k i / (Fintype.card V : ℝ)) • pushSumW P u₀ k i =
        (Fintype.card V : ℝ)⁻¹ • pushSumU P u₀ k i := fun i ↦ by
    have hv_ne : pushSumV P k i ≠ 0 := (pushSumV_pos hP k i).ne'
    rw [pushSumW_def, smul_smul]
    congr 1
    field_simp [hv_ne]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.smul_sum,
    sum_pushSumU_eq hP.col_stochastic u₀ k, networkAvg_def]

end WeightMatrixAndMass

/-! ### 2. Asymptotic convergence of push-sum consensus (Theorem 1) -/

section TheoremOne

private lemma isPrimitive_transpose {V : Type*} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}
    (hP : P.IsPrimitive) : (Pᵀ).IsPrimitive := by
  obtain ⟨hnn, k, hk_pos, hk⟩ := hP
  refine ⟨fun i j ↦ hnn j i, k, hk_pos, fun i j ↦ ?_⟩
  rw [← Matrix.transpose_pow, Matrix.transpose_apply]
  exact hk j i

/-- **Theorem 1 (`\label{thm:consensusconv}`, `Arxiv_after_final_submission.tex:774-779`)**: under
Standing Assumption 1 (`IsCompatibleWeightMatrix G P`, which entails strong connectivity
`G.IsStronglyConnected` via `isStronglyConnected_of_isCompatibleWeightMatrix`), every agent's
push-sum estimate `w_i^k` converges to the exact network average
`networkAvg u₀ = (1 / |V|) • ∑ j, u₀ j` as `k → ∞`. -/
theorem tendsto_pushSumW_networkAvg {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {p : ℕ} {G : Digraph V} {P : Matrix V V ℝ} (hP : IsCompatibleWeightMatrix G P)
    (u₀ : V → AgentSpace p) (i : V) :
    Tendsto (fun k ↦ pushSumW P u₀ k i) atTop (𝓝 (networkAvg u₀)) := by
  have hT_sto : Pᵀ ∈ rowStochastic ℝ V :=
    Matrix.transpose_mem_rowStochastic_iff_mem_colStochastic.mpr hP.col_stochastic
  have hT_prim : (Pᵀ).IsPrimitive := isPrimitive_transpose hP.primitive
  have hT_irr : (Pᵀ).IsIrreducible := hT_prim.isIrreducible
  have hT_per : Matrix.matrixPeriod (Pᵀ) = 1 :=
    (Matrix.isPrimitive_iff_isIrreducible_and_matrixPeriod_eq_one.mp hT_prim).2
  obtain ⟨π, ⟨hπ_pos, hπ_sum, hπ_stat⟩, _⟩ :=
    Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic hT_sto hT_irr
  have hT_pow :=
    Matrix.tendsto_pow_of_isIrreducible_rowStochastic_of_matrixPeriod_eq_one
      hT_sto hT_irr hT_per hπ_pos hπ_sum hπ_stat
  have hpow_entry : ∀ j : V, Tendsto (fun k : ℕ ↦ (P ^ k) i j) atTop (𝓝 (π i)) := fun j ↦ by
    have h := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hT_pow j)) i
    simpa only [← Matrix.transpose_pow, Matrix.transpose_apply, Matrix.vecMulVec_apply,
      one_mul] using h
  have hU : Tendsto (fun k : ℕ ↦ pushSumU P u₀ k i) atTop (𝓝 (π i • ∑ j : V, u₀ j)) := by
    have hsum : Tendsto (fun k : ℕ ↦ ∑ j : V, (P ^ k) i j • u₀ j) atTop
        (𝓝 (∑ j : V, π i • u₀ j)) :=
      tendsto_finset_sum' Finset.univ fun j _ ↦ (hpow_entry j).smul_const (u₀ j)
    rw [Finset.smul_sum]
    simpa only [pushSumU_eq_sum_pow_smul] using hsum
  have hV : Tendsto (fun k : ℕ ↦ pushSumV P k i) atTop (𝓝 ((Fintype.card V : ℝ) * π i)) := by
    have hsum : Tendsto (fun k : ℕ ↦ ∑ j : V, (P ^ k) i j) atTop (𝓝 (∑ _j : V, π i)) :=
      tendsto_finset_sum' Finset.univ fun j _ ↦ hpow_entry j
    simpa only [pushSumV_eq_sum_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hsum
  have hV_ne : (Fintype.card V : ℝ) * π i ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (hπ_pos i).ne'
  have hW : Tendsto (fun k : ℕ ↦ pushSumW P u₀ k i) atTop
      (𝓝 (((Fintype.card V : ℝ) * π i)⁻¹ • (π i • ∑ j : V, u₀ j))) := by
    simpa only [pushSumW_def] using (hV.inv₀ hV_ne).smul hU
  have hlim : ((Fintype.card V : ℝ) * π i)⁻¹ • (π i • ∑ j : V, u₀ j) = networkAvg u₀ := by
    rw [smul_smul, networkAvg_def]
    congr 1
    field_simp [(hπ_pos i).ne']
  rwa [hlim] at hW

end TheoremOne

/-! ### 3. Ball enclosure lemma (Lemma 1) -/

section LemmaOne

private lemma arrowWalk_split_first {V : Type*} {G : Digraph V} {i j : V} {k : ℕ}
    (p : TauCeti.ArrowWalk G.AdjHom i j) (hp : p.length = k + 1) :
    ∃ l : V, G.Adj i l ∧ ∃ q : TauCeti.ArrowWalk G.AdjHom l j, q.length = k := by
  induction p generalizing k with
  | nil => simp at hp
  | @cons x y p' e ih =>
    cases p' with
    | nil =>
      refine ⟨y, e.down, TauCeti.ArrowWalk.nil y, ?_⟩
      simp_all
    | @cons a b p'' e' =>
      simp only [Quiver.Path.length_cons, Nat.succ.injEq] at hp
      obtain ⟨l, hil, q, hq⟩ := ih rfl
      exact ⟨l, hil, q.cons e, by simp [hq, hp]⟩

/-- General distance-bounded ball enclosure for arbitrary trajectories `w : ℕ → V → AgentSpace p`:
whenever `G.dist i j ≤ k`, `‖w (s + k) i - w s j‖ ≤ radiusSeq G w s k i`. -/
theorem norm_sub_le_radiusSeq_of_dist_le {V : Type*} [Fintype V] {p : ℕ} {G : Digraph V}
    (hG : G.IsStronglyConnected) (w : ℕ → V → AgentSpace p) (s k : ℕ) {i j : V}
    (hk : G.dist i j ≤ k) :
    ‖w (s + k) i - w s j‖ ≤ radiusSeq G w s k i := by
  induction k generalizing i j with
  | zero =>
    have hdist0 : G.dist i j = 0 := Nat.eq_zero_of_le_zero hk
    have hij : i = j := hG.dist_eq_zero_iff.mp hdist0
    subst hij
    simp [radiusSeq_zero]
  | succ k ih =>
    rcases le_or_gt (G.dist i j) k with hle | hgt
    · have hih := ih hle
      have hstep : ‖w (s + k + 1) i - w (s + k) i‖ + radiusSeq G w s k i ≤
          radiusSeq G w s (k + 1) i :=
        le_radiusSeq_succ (Or.inl rfl)
      have htri : ‖w (s + (k + 1)) i - w s j‖ ≤
          ‖w (s + k + 1) i - w (s + k) i‖ + ‖w (s + k) i - w s j‖ := by
        simpa [add_assoc] using norm_sub_le_norm_sub_add_norm_sub
          (w (s + k + 1) i) (w (s + k) i) (w s j)
      linarith
    · have hdist : G.dist i j = k + 1 := by omega
      obtain ⟨path, _, hlen⟩ := hG.exists_isPath_length_eq_dist i j
      rw [hdist] at hlen
      obtain ⟨l, hil, q, hq⟩ := arrowWalk_split_first path hlen
      have hdlj : G.dist l j ≤ k := hq ▸ hG.dist_le_length q
      have hih := ih hdlj
      have hstep : ‖w (s + k + 1) i - w (s + k) l‖ + radiusSeq G w s k l ≤
          radiusSeq G w s (k + 1) i :=
        le_radiusSeq_succ (Or.inr hil)
      have htri : ‖w (s + (k + 1)) i - w s j‖ ≤
          ‖w (s + k + 1) i - w (s + k) l‖ + ‖w (s + k) l - w s j‖ := by
        simpa [add_assoc] using norm_sub_le_norm_sub_add_norm_sub
          (w (s + k + 1) i) (w (s + k) l) (w s j)
      linarith

/-- **Lemma 1 (`\label{lem:state_inside_ball}`, `Arxiv_after_final_submission.tex:792-797`,
`1217-1236`)**: for ANY trajectory `w : ℕ → V → AgentSpace p` and any diameter upper bound
`D ≥ G.diam` in a strongly connected digraph `G`, every agent state `w s j` lies in the closed
ball centered at `w (D + s) i` of radius `radiusSeq G w s D i`. -/
theorem norm_sub_le_radiusSeq {V : Type*} [Fintype V] {p : ℕ} {G : Digraph V}
    (hG : G.IsStronglyConnected) (w : ℕ → V → AgentSpace p) {D : ℕ} (hD : G.diam ≤ D)
    (s : ℕ) (i j : V) :
    ‖w (D + s) i - w s j‖ ≤ radiusSeq G w s D i := by
  rw [add_comm D s]
  exact norm_sub_le_radiusSeq_of_dist_le hG w s D ((hG.dist_le_diam i j).trans hD)

/-- Epoch form of Lemma 1 for `hatRadius`:
`‖w ((m + 1) * D) i - w (m * D) j‖ ≤ hatRadius G w D m i`. -/
theorem norm_sub_le_hatRadius {V : Type*} [Fintype V] {p : ℕ} {G : Digraph V}
    (hG : G.IsStronglyConnected) (w : ℕ → V → AgentSpace p) {D : ℕ} (hD : G.diam ≤ D)
    (m : ℕ) (i j : V) :
    ‖w ((m + 1) * D) i - w (m * D) j‖ ≤ hatRadius G w D m i := by
  rw [hatRadius_def, show (m + 1) * D = D + m * D by ring]
  exact norm_sub_le_radiusSeq hG w hD (m * D) i j

end LemmaOne

/-! ### 4. Convergence of the distributed radius tracker (Theorem 2) -/

section TheoremTwo

/-- Nonnegativity of `radiusSeq G w s k i`. -/
theorem radiusSeq_nonneg {V : Type*} [Fintype V] {p : ℕ} (G : Digraph V)
    (w : ℕ → V → AgentSpace p) (s : ℕ) : ∀ (k : ℕ) (i : V), 0 ≤ radiusSeq G w s k i
  | 0, i => by simp [radiusSeq_zero]
  | k + 1, i => by
    have hle := le_radiusSeq_succ (G := G) (w := w) (s := s) (k := k) (i := i) (j := i)
      (Or.inl rfl)
    have hnonneg : 0 ≤ ‖w (s + k + 1) i - w (s + k) i‖ + radiusSeq G w s k i :=
      add_nonneg (norm_nonneg _) (radiusSeq_nonneg G w s k i)
    exact hnonneg.trans hle

/-- Nonnegativity of `hatRadius G w D m i`. -/
theorem hatRadius_nonneg {V : Type*} [Fintype V] {p : ℕ} (G : Digraph V)
    (w : ℕ → V → AgentSpace p) (D m : ℕ) (i : V) :
    0 ≤ hatRadius G w D m i := by
  rw [hatRadius_def]
  exact radiusSeq_nonneg G w (m * D) D i

private lemma radiusSeq_le_sum_norm_sub {V : Type*} [Fintype V] {p : ℕ} (G : Digraph V)
    (w : ℕ → V → AgentSpace p) (z : AgentSpace p) (s : ℕ) :
    ∀ (k : ℕ) (i : V),
      radiusSeq G w s k i ≤
        ∑ t ∈ Finset.range k,
          ((∑ a : V, ‖w (s + t + 1) a - z‖) + (∑ b : V, ‖w (s + t) b - z‖))
  | 0, i => by simp [radiusSeq_zero]
  | k + 1, i => by
    rw [radiusSeq_succ_le_iff]
    intro j _
    have h1 : ‖w (s + k + 1) i - w (s + k) j‖ ≤
        (∑ a : V, ‖w (s + k + 1) a - z‖) + (∑ b : V, ‖w (s + k) b - z‖) := by
      have htri : ‖w (s + k + 1) i - w (s + k) j‖ ≤
          ‖w (s + k + 1) i - z‖ + ‖w (s + k) j - z‖ := by
        simpa [norm_sub_rev (w (s + k) j) z] using
          norm_sub_le_norm_sub_add_norm_sub (w (s + k + 1) i) z (w (s + k) j)
      have ha := Finset.single_le_sum (fun a _ ↦ norm_nonneg (w (s + k + 1) a - z))
        (Finset.mem_univ i)
      have hb := Finset.single_le_sum (fun b _ ↦ norm_nonneg (w (s + k) b - z))
        (Finset.mem_univ j)
      linarith
    have h2 := radiusSeq_le_sum_norm_sub G w z s k j
    rw [Finset.sum_range_succ]
    linarith

/-- **Theorem 2, part 1 (`\label{thm:eCons}`, `Arxiv_after_final_submission.tex:805-809`,
`1238-1247`)**: under `IsCompatibleWeightMatrix G P`, the sampled epoch radius `\widehat{R}_i^m`
converges to `0` as `m → ∞` for every agent `i ∈ V`. -/
theorem tendsto_hatRadius_zero {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {p : ℕ}
    {G : Digraph V} {P : Matrix V V ℝ} (hP : IsCompatibleWeightMatrix G P) {D : ℕ}
    (u₀ : V → AgentSpace p) (i : V) :
    Tendsto (fun m ↦ hatRadius G (pushSumW P u₀) D m i) atTop (𝓝 0) := by
  rcases Nat.eq_zero_or_pos D with rfl | hD_pos
  · simp only [hatRadius_def, mul_zero, radiusSeq_zero, tendsto_const_nhds]
  · let w := pushSumW P u₀
    let z := networkAvg u₀
    let bound : ℕ → ℝ := fun m ↦ ∑ t ∈ Finset.range D,
      ((∑ a : V, ‖w (m * D + t + 1) a - z‖) + (∑ b : V, ‖w (m * D + t) b - z‖))
    have hw_zero : ∀ a : V, Tendsto (fun k ↦ ‖w k a - z‖) atTop (𝓝 0) := fun a ↦
      tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_pushSumW_networkAvg hP u₀ a)
    have hbound_zero : Tendsto bound atTop (𝓝 0) := by
      have hsum : Tendsto bound atTop (𝓝 (∑ _t ∈ Finset.range D, ((∑ _a : V, (0 : ℝ)) +
          ∑ _b : V, (0 : ℝ)))) := by
        refine tendsto_finset_sum' (Finset.range D) fun t _ ↦ Tendsto.add ?_ ?_
        · refine tendsto_finset_sum' Finset.univ fun a _ ↦ ?_
          have hidx : Tendsto (fun m : ℕ ↦ m * D + t + 1) atTop atTop :=
            Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by nlinarith⟩
          exact (hw_zero a).comp hidx
        · refine tendsto_finset_sum' Finset.univ fun b _ ↦ ?_
          have hidx : Tendsto (fun m : ℕ ↦ m * D + t) atTop atTop :=
            Filter.tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun m hm ↦ by nlinarith⟩
          exact (hw_zero b).comp hidx
      simpa using hsum
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_zero
      (fun m ↦ hatRadius_nonneg G w D m i)
      (fun m ↦ by
        rw [hatRadius_def]
        exact radiusSeq_le_sum_norm_sub G w z (m * D) D i)

private lemma norm_pushSumW_sub_le_of_forall {V : Type*} [Fintype V] [DecidableEq V] {p : ℕ}
    {G : Digraph V} {P : Matrix V V ℝ} (hP : IsCompatibleWeightMatrix G P)
    (u₀ : V → AgentSpace p) (z : AgentSpace p) (r : ℝ) (t : ℕ)
    (ht : ∀ j : V, ‖pushSumW P u₀ t j - z‖ ≤ r) :
    ∀ (k : ℕ) (i : V), ‖pushSumW P u₀ (t + k) i - z‖ ≤ r
  | 0, i => by simpa using ht i
  | k + 1, i => by
    have hprev : ∀ j : V, ‖pushSumW P u₀ (t + k) j - z‖ ≤ r :=
      norm_pushSumW_sub_le_of_forall hP u₀ z r t ht k
    have hv_pos : 0 < pushSumV P (t + k + 1) i := pushSumV_pos hP (t + k + 1) i
    have hcoeff_sum : ∑ j : V, P i j * pushSumV P (t + k) j = pushSumV P (t + k + 1) i := by
      rw [pushSumV_succ]
    have hvec : pushSumW P u₀ (t + (k + 1)) i - z =
        (pushSumV P (t + k + 1) i)⁻¹ •
          ∑ j : V, (P i j * pushSumV P (t + k) j) • (pushSumW P u₀ (t + k) j - z) := by
      have hmul : ∀ j : V, (P i j * pushSumV P (t + k) j) • (pushSumW P u₀ (t + k) j - z) =
          P i j • pushSumU P u₀ (t + k) j - (P i j * pushSumV P (t + k) j) • z := fun j ↦ by
        have hvj_ne : pushSumV P (t + k) j ≠ 0 := (pushSumV_pos hP (t + k) j).ne'
        rw [smul_sub, ← smul_smul (P i j), pushSumW_def, smul_smul (pushSumV P (t + k) j),
          mul_inv_cancel₀ hvj_ne, one_smul]
      simp_rw [hmul, Finset.sum_sub_distrib, ← Finset.sum_smul, hcoeff_sum]
      rw [← add_assoc, pushSumW_def, smul_sub, pushSumU_succ, smul_smul,
        inv_mul_cancel₀ hv_pos.ne', one_smul]
    rw [hvec, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le)]
    have hsum_le : ‖∑ j : V, (P i j * pushSumV P (t + k) j) •
        (pushSumW P u₀ (t + k) j - z)‖ ≤ pushSumV P (t + k + 1) i * r := by
      calc ‖∑ j : V, (P i j * pushSumV P (t + k) j) • (pushSumW P u₀ (t + k) j - z)‖
          ≤ ∑ j : V, ‖(P i j * pushSumV P (t + k) j) •
              (pushSumW P u₀ (t + k) j - z)‖ := norm_sum_le _ _
        _ = ∑ j : V, (P i j * pushSumV P (t + k) j) * ‖pushSumW P u₀ (t + k) j - z‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hP.nonneg i j)
              (pushSumV_pos hP (t + k) j).le)]
        _ ≤ ∑ j : V, (P i j * pushSumV P (t + k) j) * r :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hprev j)
              (mul_nonneg (hP.nonneg i j) (pushSumV_pos hP (t + k) j).le)
        _ = pushSumV P (t + k + 1) i * r := by rw [← Finset.sum_mul, hcoeff_sum]
    calc (pushSumV P (t + k + 1) i)⁻¹ * ‖∑ j : V, (P i j * pushSumV P (t + k) j) •
            (pushSumW P u₀ (t + k) j - z)‖
        ≤ (pushSumV P (t + k + 1) i)⁻¹ * (pushSumV P (t + k + 1) i * r) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hv_pos.le)
      _ = r := by rw [← mul_assoc, inv_mul_cancel₀ hv_pos.ne', one_mul]

private lemma radiusSeq_pushSumW_le_two_mul_maxDiff {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {p : ℕ} {G : Digraph V} {P : Matrix V V ℝ} (hP : IsCompatibleWeightMatrix G P)
    (u₀ : V → AgentSpace p) (s : ℕ) :
    ∀ (k : ℕ) (i : V),
      radiusSeq G (pushSumW P u₀) s k i ≤
        2 * (k : ℝ) *
          (Finset.univ ×ˢ Finset.univ).sup' (Finset.univ_nonempty.product Finset.univ_nonempty)
            (fun q : V × V ↦ ‖pushSumW P u₀ s q.1 - pushSumW P u₀ s q.2‖)
  | 0, i => by simp [radiusSeq_zero]
  | k + 1, i => by
    obtain ⟨i₀⟩ := ‹Nonempty V›
    set δ : ℝ := (Finset.univ ×ˢ Finset.univ).sup'
      (Finset.univ_nonempty.product Finset.univ_nonempty)
      (fun q : V × V ↦ ‖pushSumW P u₀ s q.1 - pushSumW P u₀ s q.2‖)
    have hball_s : ∀ j : V, ‖pushSumW P u₀ s j - pushSumW P u₀ s i₀‖ ≤ δ := fun j ↦
      Finset.le_sup' (f := fun q : V × V ↦ ‖pushSumW P u₀ s q.1 - pushSumW P u₀ s q.2‖)
        (Finset.mk_mem_product (Finset.mem_univ j) (Finset.mem_univ i₀))
    have hball : ∀ (t : ℕ) (a : V), ‖pushSumW P u₀ (s + t) a - pushSumW P u₀ s i₀‖ ≤ δ :=
      norm_pushSumW_sub_le_of_forall hP u₀ (pushSumW P u₀ s i₀) δ s hball_s
    rw [radiusSeq_succ_le_iff]
    intro j _
    have hstep : ‖pushSumW P u₀ (s + k + 1) i - pushSumW P u₀ (s + k) j‖ ≤ 2 * δ := by
      have htri : ‖pushSumW P u₀ (s + k + 1) i - pushSumW P u₀ (s + k) j‖ ≤
          ‖pushSumW P u₀ (s + (k + 1)) i - pushSumW P u₀ s i₀‖ +
            ‖pushSumW P u₀ (s + k) j - pushSumW P u₀ s i₀‖ := by
        simpa [add_assoc, norm_sub_rev (pushSumW P u₀ (s + k) j) (pushSumW P u₀ s i₀)] using
          norm_sub_le_norm_sub_add_norm_sub
            (pushSumW P u₀ (s + (k + 1)) i) (pushSumW P u₀ s i₀) (pushSumW P u₀ (s + k) j)
      have h1 := hball (k + 1) i
      have h2 := hball k j
      linarith
    have hih := radiusSeq_pushSumW_le_two_mul_maxDiff hP u₀ s k j
    push_cast
    linarith

/-- **Theorem 2, part 2 (`\label{thm:eCons}`, `Arxiv_after_final_submission.tex:810`,
`1248`)**: the sampled epoch radii `hatRadius G (pushSumW P u₀) D m i` converge to `0` for all
`i ∈ V` if and only if the maximum pairwise discrepancy `max_{i, j} ‖w_i^{mD} - w_j^{mD}‖`
converges to `0`. -/
theorem tendsto_hatRadius_iff_tendsto_max_diff {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {p : ℕ} {G : Digraph V} (hG : G.IsStronglyConnected) {P : Matrix V V ℝ}
    (hP : IsCompatibleWeightMatrix G P) {D : ℕ} (hD : G.diam ≤ D) (u₀ : V → AgentSpace p) :
    (∀ i : V, Tendsto (fun m ↦ hatRadius G (pushSumW P u₀) D m i) atTop (𝓝 0)) ↔
      Tendsto (fun m ↦
        (Finset.univ ×ˢ Finset.univ).sup'
          (Finset.univ_nonempty.product Finset.univ_nonempty)
          (fun q : V × V ↦ ‖pushSumW P u₀ (m * D) q.1 - pushSumW P u₀ (m * D) q.2‖))
        atTop (𝓝 0) := by
  let w := pushSumW P u₀
  let maxDiff : ℕ → ℝ := fun m ↦
    (Finset.univ ×ˢ Finset.univ).sup' (Finset.univ_nonempty.product Finset.univ_nonempty)
      (fun q : V × V ↦ ‖w (m * D) q.1 - w (m * D) q.2‖)
  obtain ⟨i₀⟩ := ‹Nonempty V›
  constructor
  · intro hrad
    have hupper : Tendsto (fun m ↦ 2 * hatRadius G w D m i₀) atTop (𝓝 0) := by
      simpa using (hrad i₀).const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun m ↦ ?_)
      (fun m ↦ ?_)
    · exact le_trans (norm_nonneg _)
        (Finset.le_sup' (f := fun q : V × V ↦ ‖w (m * D) q.1 - w (m * D) q.2‖)
          (Finset.mk_mem_product (Finset.mem_univ i₀) (Finset.mem_univ i₀)))
    · refine Finset.sup'_le _ _ fun q _ ↦ ?_
      have htri : ‖w (m * D) q.1 - w (m * D) q.2‖ ≤
          ‖w ((m + 1) * D) i₀ - w (m * D) q.1‖ + ‖w ((m + 1) * D) i₀ - w (m * D) q.2‖ := by
        simpa [norm_sub_rev (w (m * D) q.1) (w ((m + 1) * D) i₀)] using
          norm_sub_le_norm_sub_add_norm_sub
            (w (m * D) q.1) (w ((m + 1) * D) i₀) (w (m * D) q.2)
      have h1 := norm_sub_le_hatRadius hG w hD m i₀ q.1
      have h2 := norm_sub_le_hatRadius hG w hD m i₀ q.2
      linarith
  · intro hmax i
    have hupper : Tendsto (fun m ↦ (2 * (D : ℝ)) * maxDiff m) atTop (𝓝 0) := by
      dsimp only [maxDiff, w]
      simpa using hmax.const_mul (2 * (D : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun m ↦ hatRadius_nonneg G w D m i) (fun m ↦ ?_)
    dsimp only [maxDiff, w]
    rw [hatRadius_def]
    exact radiusSeq_pushSumW_le_two_mul_maxDiff hP u₀ (m * D) D i

end TheoremTwo

/-! ### 5. Finite-time termination and `ε`-consensus guarantees (Proposition 1) -/

section PropositionOne

/-- **Proposition 1, agentwise (`\label{prop:finite-time}`,
`Arxiv_after_final_submission.tex:851-856`)**: for every `ε > 0` and agent `i ∈ V`, the
distributed radius tracker drops strictly below `ε` for all sufficiently large epochs `m ≥ M`. -/
theorem exists_hatRadius_lt {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {p : ℕ}
    {G : Digraph V} {P : Matrix V V ℝ} (hP : IsCompatibleWeightMatrix G P) (D : ℕ)
    (u₀ : V → AgentSpace p) (i : V) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → hatRadius G (pushSumW P u₀) D m i < ε := by
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp (tendsto_hatRadius_zero hP u₀ i) ε hε
  refine ⟨M, fun m hm ↦ ?_⟩
  have hdist := hM m hm
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hatRadius_nonneg G (pushSumW P u₀) D m i)] at hdist

/-- Uniform epoch threshold for Proposition 1 across all agents `i ∈ V`. -/
theorem exists_forall_hatRadius_lt {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {p : ℕ}
    {G : Digraph V} {P : Matrix V V ℝ} (hP : IsCompatibleWeightMatrix G P) (D : ℕ)
    (u₀ : V → AgentSpace p) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ i : V, hatRadius G (pushSumW P u₀) D m i < ε := by
  choose M hM using fun i : V ↦ exists_hatRadius_lt hP D u₀ i hε
  refine ⟨Finset.univ.sup M, fun m hm i ↦ hM i m ?_⟩
  exact le_trans (Finset.le_sup (Finset.mem_univ i)) hm

/-- Whenever some agent `i₀` observes `2 * hatRadius G (pushSumW P u₀) D m i₀ ≤ ε` with
`G.diam ≤ D`, all push-sum states at step `t = m * D` are pairwise `ε`-close AND `ε`-close to
the exact network average `networkAvg u₀`. -/
theorem epsConsensus_of_two_mul_hatRadius_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {p : ℕ} {G : Digraph V} (hG : G.IsStronglyConnected) {P : Matrix V V ℝ}
    (hP : IsCompatibleWeightMatrix G P) {D : ℕ} (hD : G.diam ≤ D)
    (u₀ : V → AgentSpace p) {m : ℕ} {i₀ : V} {ε : ℝ}
    (hR : 2 * hatRadius G (pushSumW P u₀) D m i₀ ≤ ε) :
    (∀ i j : V, ‖pushSumW P u₀ (m * D) i - pushSumW P u₀ (m * D) j‖ ≤ ε) ∧
      ∀ i : V, ‖pushSumW P u₀ (m * D) i - networkAvg u₀‖ ≤ ε := by
  let w := pushSumW P u₀
  have hpair : ∀ i j : V, ‖w (m * D) i - w (m * D) j‖ ≤ ε := fun i j ↦ by
    have htri : ‖w (m * D) i - w (m * D) j‖ ≤
        ‖w ((m + 1) * D) i₀ - w (m * D) i‖ + ‖w ((m + 1) * D) i₀ - w (m * D) j‖ := by
      simpa [norm_sub_rev (w (m * D) i) (w ((m + 1) * D) i₀)] using
        norm_sub_le_norm_sub_add_norm_sub (w (m * D) i) (w ((m + 1) * D) i₀) (w (m * D) j)
    have h1 := norm_sub_le_hatRadius hG w hD m i₀ i
    have h2 := norm_sub_le_hatRadius hG w hD m i₀ j
    linarith
  refine ⟨hpair, fun i ↦ ?_⟩
  let α : V → ℝ := fun j ↦ pushSumV P (m * D) j / (Fintype.card V : ℝ)
  have hα_nonneg : ∀ j : V, 0 ≤ α j := fun j ↦
    div_nonneg (pushSumV_pos hP (m * D) j).le (Nat.cast_nonneg _)
  have hα_sum : ∑ j : V, α j = 1 := sum_pushSumV_div_card hP.col_stochastic (m * D)
  have hdiff : w (m * D) i - networkAvg u₀ = ∑ j : V, α j • (w (m * D) i - w (m * D) j) := by
    dsimp only [w, α]
    rw [networkAvg_eq_convexComb_pushSumW hP u₀ (m * D)]
    have hsum_w : ∑ j : V, (pushSumV P (m * D) j / (Fintype.card V : ℝ)) •
        pushSumW P u₀ (m * D) i = pushSumW P u₀ (m * D) i := by
      rw [← Finset.sum_smul]
      change (∑ j : V, α j) • pushSumW P u₀ (m * D) i = pushSumW P u₀ (m * D) i
      rw [hα_sum, one_smul]
    simp_rw [smul_sub, Finset.sum_sub_distrib]
    rw [hsum_w]
  rw [hdiff]
  calc ‖∑ j : V, α j • (w (m * D) i - w (m * D) j)‖
      ≤ ∑ j : V, ‖α j • (w (m * D) i - w (m * D) j)‖ := norm_sum_le _ _
    _ = ∑ j : V, α j * ‖w (m * D) i - w (m * D) j‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hα_nonneg j)]
    _ ≤ ∑ j : V, α j * ε := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left (hpair i j) (hα_nonneg j)
    _ = ε := by rw [← Finset.sum_mul, hα_sum, one_mul]

/-- Exact link between `networkAvg` on `fun i ↦ xNext i + γ⁻¹ • lam i` and `networkMeanVec`. -/
theorem networkAvg_add_smul_eq_networkMeanVec {V : Type*} [Fintype V] {p : ℕ}
    (γ : ℝ) (xNext lam : NetworkSpace V p) :
    networkAvg (fun i ↦ xNext i + γ⁻¹ • lam i) = networkMeanVec (xNext + γ⁻¹ • lam) := by
  simp [networkAvg_def, networkMeanVec_def]

/-- **Finite-time `ε`-consensus realization (`Arxiv_after_final_submission.tex:888-899`)**:
starting from `u₀ i = x_i^{k+1} + γ⁻¹ λ_i^k`, for every `ε > 0` there exists a finite iteration
`t : ℕ` at which `toNetwork (pushSumW P u₀ t)` satisfies `IsEpsConsensusOutput γ ε xNext lam`. -/
theorem exists_isEpsConsensusOutput_pushSumW {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {p : ℕ} {G : Digraph V} {P : Matrix V V ℝ} (hP : IsCompatibleWeightMatrix G P)
    (γ : ℝ) {ε : ℝ} (hε : 0 < ε) (xNext lam : NetworkSpace V p) :
    ∃ t : ℕ,
      IsEpsConsensusOutput γ ε xNext lam
        (toNetwork (pushSumW P (fun i ↦ xNext i + γ⁻¹ • lam i) t)) := by
  let u₀ : V → AgentSpace p := fun i ↦ xNext i + γ⁻¹ • lam i
  have hG : G.IsStronglyConnected := isStronglyConnected_of_isCompatibleWeightMatrix hP
  obtain ⟨i₀⟩ := ‹Nonempty V›
  obtain ⟨M, hM⟩ := exists_hatRadius_lt hP G.diam u₀ i₀ (half_pos hε)
  have hR : 2 * hatRadius G (pushSumW P u₀) G.diam M i₀ ≤ ε := by
    have hlt := hM M le_rfl
    linarith
  obtain ⟨hpair, havg⟩ := epsConsensus_of_two_mul_hatRadius_le hG hP le_rfl u₀ hR
  refine ⟨M * G.diam, (isEpsConsensusOutput_def _ _ _ _ _).mpr ⟨fun i j ↦ ?_, fun i ↦ ?_⟩⟩
  · simpa [u₀, toNetwork_apply] using hpair i j
  · simpa [u₀, toNetwork_apply, networkAvg_add_smul_eq_networkMeanVec] using havg i

end PropositionOne

/-! ### 6. Section III.B: exact vs. relaxed `y`-subproblem and error bound (`eq:dadmm_y`,
`eq:error`) -/

section SectionThreeB

variable {V : Type*} [Fintype V] {p : ℕ}

/-- `exactYOpt γ xNext lam` is replicated across agents and therefore lies in `epsConsensusSet ε`
for every `ε ≥ 0`. -/
theorem exactYOpt_mem_epsConsensusSet {ε : ℝ} (hε : 0 ≤ ε) (γ : ℝ)
    (xNext lam : NetworkSpace V p) :
    exactYOpt γ xNext lam ∈ epsConsensusSet ε := by
  rw [exactYOpt_def]
  exact replicateVec_mem_epsConsensusSet hε _

/-- Orthogonal projection inequality onto the exact consensus subspace `epsConsensusSet 0`:
for every `y ∈ epsConsensusSet 0`,
`‖(xNext + γ⁻¹ • lam) - exactYOpt γ xNext lam‖ ^ 2 ≤ ‖(xNext + γ⁻¹ • lam) - y‖ ^ 2`. -/
theorem norm_sq_exactYOpt_sub_le (γ : ℝ) (xNext lam : NetworkSpace V p)
    {y : NetworkSpace V p} (hy : y ∈ epsConsensusSet 0) :
    ‖(xNext + γ⁻¹ • lam) - exactYOpt γ xNext lam‖ ^ 2 ≤ ‖(xNext + γ⁻¹ • lam) - y‖ ^ 2 := by
  let z : NetworkSpace V p := xNext + γ⁻¹ • lam
  let zBar : AgentSpace p := networkMeanVec z
  let yBar : NetworkSpace V p := exactYOpt γ xNext lam
  have hyBar_eq : yBar = replicateVec V zBar := exactYOpt_def γ xNext lam
  rcases isEmpty_or_nonempty V with hE | hNE
  · have hsub : Subsingleton (NetworkSpace V p) := inferInstance
    rw [hsub.elim y yBar]
  · obtain ⟨i₀⟩ := hNE
    have hy_const : ∀ i : V, y i = y i₀ := fun i ↦ by
      have h0 : ‖y i - y i₀‖ ≤ 0 := (mem_epsConsensusSet_iff.mp hy) i i₀
      exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
    have hinner : ⟪z - yBar, yBar - y⟫_ℝ = 0 := by
      rw [network_inner_eq_sum]
      have hterm : ∀ i : V, ⟪(z - yBar) i, (yBar - y) i⟫_ℝ = ⟪z i - zBar, zBar - y i₀⟫_ℝ :=
        fun i ↦ by simp [yBar, hyBar_eq, hy_const i]
      simp_rw [hterm, ← sum_inner]
      have hsum_zero : ∑ i : V, (z i - zBar) = 0 := by
        have hcard_ne : (Fintype.card V : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨i₀, Finset.mem_univ i₀⟩)
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          ← Nat.cast_smul_eq_nsmul ℝ (Fintype.card V) zBar,
          show zBar = (Fintype.card V : ℝ)⁻¹ • ∑ i : V, z i from networkMeanVec_def z,
          smul_smul, mul_inv_cancel₀ hcard_ne, one_smul, sub_self]
      rw [hsum_zero, inner_zero_left]
    have hsplit : z - y = (z - yBar) + (yBar - y) := by abel
    rw [hsplit, norm_add_sq_real, hinner, mul_zero, add_zero]
    linarith [sq_nonneg ‖yBar - y‖]

/-- **Exact `y`-update optimality (`\label{eq:dadmm_y}`, `Arxiv_after_final_submission.tex:738-741`,
`1198-1214`)** on `epsConsensusSet 0`: when `γ > 0`, `exactYOpt γ xNext lam` is an exact ADMM
`z`-minimizer of `epsConsensusIndicator 0`. -/
theorem exactYOpt_isAdmmZMin_exact {γ : ℝ} (hγ : 0 < γ) (xNext lam : NetworkSpace V p) :
    ADMM.IsAdmmZMin (epsConsensusIndicator 0)
      (ContinuousLinearMap.id ℝ (NetworkSpace V p))
      (-ContinuousLinearMap.id ℝ (NetworkSpace V p))
      0 γ xNext lam (exactYOpt γ xNext lam) := by
  let z : NetworkSpace V p := xNext + γ⁻¹ • lam
  let yBar : NetworkSpace V p := exactYOpt γ xNext lam
  have hyBar_mem : yBar ∈ epsConsensusSet 0 := exactYOpt_mem_epsConsensusSet le_rfl γ xNext lam
  have hsq : ∀ u : NetworkSpace V p,
      ⟪lam, (-ContinuousLinearMap.id ℝ (NetworkSpace V p)) u⟫_ℝ +
          (γ / 2) * ‖(ContinuousLinearMap.id ℝ (NetworkSpace V p)) xNext +
            (-ContinuousLinearMap.id ℝ (NetworkSpace V p)) u - 0‖ ^ 2 =
        (γ / 2) * ‖z - u‖ ^ 2 - (⟪lam, xNext⟫_ℝ + (γ / 2) * ‖γ⁻¹ • lam‖ ^ 2) := fun u ↦ by
    simp only [neg_apply, ContinuousLinearMap.id_apply, sub_zero, inner_neg_right,
      ← sub_eq_add_neg]
    have hdiff : z - u = (xNext - u) + γ⁻¹ • lam := by simp only [z]; abel
    rw [hdiff, norm_add_sq_real (xNext - u) (γ⁻¹ • lam), real_inner_smul_right, inner_sub_left]
    have hmul : γ * (γ⁻¹ * ⟪xNext, lam⟫_ℝ) = ⟪lam, xNext⟫_ℝ := by
      rw [real_inner_comm]; field_simp [hγ.ne']
    have hmul2 : γ * (γ⁻¹ * ⟪u, lam⟫_ℝ) = ⟪lam, u⟫_ℝ := by
      rw [real_inner_comm]; field_simp [hγ.ne']
    linarith
  rw [ADMM.isAdmmZMin_iff]
  intro w
  by_cases hw : w ∈ epsConsensusSet 0
  · rw [epsConsensusIndicator_of_mem hyBar_mem, epsConsensusIndicator_of_mem hw, zero_add,
      zero_add, EReal.coe_le_coe_iff, hsq yBar, hsq w]
    have hle := norm_sq_exactYOpt_sub_le γ xNext lam hw
    have hγ2 : 0 ≤ γ / 2 := by positivity
    linarith [mul_le_mul_of_nonneg_left hle hγ2]
  · rw [epsConsensusIndicator_of_notMem hw, EReal.top_add_coe]
    exact le_top

/-- **Section III.B approximation error bound (`\label{eq:error}`,
`Arxiv_after_final_submission.tex:897-898`)**: any `IsEpsConsensusOutput γ ε xNext lam yNext`
satisfies `‖consensusError γ xNext lam yNext‖ ≤ Real.sqrt (Fintype.card V) * ε`. -/
theorem norm_consensusError_le {γ ε : ℝ} {xNext lam yNext : NetworkSpace V p}
    (hy : IsEpsConsensusOutput γ ε xNext lam yNext) :
    ‖consensusError γ xNext lam yNext‖ ≤ Real.sqrt (Fintype.card V) * ε := by
  have hy' := (isEpsConsensusOutput_def _ _ _ _ _).mp hy
  rcases isEmpty_or_nonempty V with hE | hNE
  · have hcard : Fintype.card V = 0 := Fintype.card_eq_zero
    have hnorm_sq : ‖consensusError γ xNext lam yNext‖ ^ 2 = 0 := by
      rw [network_norm_sq, Finset.univ_eq_empty, Finset.sum_empty]
    have hnorm0 : ‖consensusError γ xNext lam yNext‖ = 0 := sq_eq_zero_iff.mp hnorm_sq
    rw [hnorm0, hcard]
    simp
  · obtain ⟨i₀⟩ := hNE
    have hε_nonneg : 0 ≤ ε :=
      le_trans (norm_nonneg _) (hy'.2 i₀)
    have hsq : ‖consensusError γ xNext lam yNext‖ ^ 2 ≤
        (Real.sqrt (Fintype.card V) * ε) ^ 2 := by
      rw [network_norm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc ∑ i : V, ‖(consensusError γ xNext lam yNext) i‖ ^ 2
          ≤ ∑ _i : V, ε ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hi : ‖(consensusError γ xNext lam yNext) i‖ ≤ ε := by
              rw [consensusError_def, PiLp.sub_apply, exactYOpt_def, replicateVec_apply,
                norm_sub_rev]
              exact hy'.2 i
            exact sq_le_sq' (by linarith [norm_nonneg ((consensusError γ xNext lam yNext) i)]) hi
        _ = (Fintype.card V : ℝ) * ε ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hnonneg : 0 ≤ Real.sqrt (Fintype.card V) * ε :=
      mul_nonneg (Real.sqrt_nonneg _) hε_nonneg
    nlinarith [norm_nonneg (consensusError γ xNext lam yNext)]

end SectionThreeB

/-! ### 7. Non-degenerate directed-cycle consensus witness (`V = Fin 3`, `p = 2`) -/

section CycleWitness

/-- Lazy column-stochastic weight matrix compatible with `Digraph.cycleFinThree`:
each node puts weight `1/2` on itself and `1/2` on its unique in-neighbor `i + 1` in
`Digraph.cycleFinThree` (where `cycleFinThree.Adj i j ↔ j = i + 1`). -/
noncomputable def cycleFinThreeWeight : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(1 / 2 : ℝ), 1 / 2, 0], ![0, 1 / 2, 1 / 2], ![1 / 2, 0, 1 / 2]]

/-- `cycleFinThreeWeight` is compatible with `Digraph.cycleFinThree`: column-stochastic,
primitive (with `(cycleFinThreeWeight ^ 2) i j > 0` for all `i, j`), and supported on
`inNeighbors Digraph.cycleFinThree`. -/
theorem cycleFinThreeWeight_isCompatible :
    IsCompatibleWeightMatrix Digraph.cycleFinThree cycleFinThreeWeight := by
  have hnn : ∀ i j : Fin 3, 0 ≤ cycleFinThreeWeight i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [cycleFinThreeWeight]
  have hcol : cycleFinThreeWeight ∈ colStochastic ℝ (Fin 3) := by
    rw [Matrix.mem_colStochastic]
    refine ⟨hnn, ?_⟩
    ext j
    fin_cases j <;> norm_num [cycleFinThreeWeight, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  have hprim : cycleFinThreeWeight.IsPrimitive := by
    refine ⟨hnn, 2, by decide, fun i j ↦ ?_⟩
    rw [sq]
    fin_cases i <;> fin_cases j <;>
      norm_num [cycleFinThreeWeight, Matrix.mul_apply, Fin.sum_univ_three]
  have hsupp : ∀ ⦃i j : Fin 3⦄, j ≠ i → j ∉ inNeighbors Digraph.cycleFinThree i →
      cycleFinThreeWeight i j = 0 := by
    intro i j hne hnot
    rw [mem_inNeighbors_iff, Digraph.cycleFinThree_adj] at hnot
    fin_cases i <;> fin_cases j <;> simp at hne hnot ⊢ <;> norm_num [cycleFinThreeWeight]
  exact ⟨hcol, hprim, hsupp⟩

/-- Concrete non-degenerate consensus witness on the directed 3-cycle `Digraph.cycleFinThree` in
`ℝ²`: `cycleFinThreeWeight` satisfies `IsCompatibleWeightMatrix`,
`cycleFinThree.IsStronglyConnected` with `cycleFinThree.diam = 2`, the push-sum estimates
`pushSumW` converge to `networkAvg u₀ = (1, 1)`, the sampled epoch radii `hatRadius` with
`D = 2` converge to `0`, and `IsEpsConsensusOutput` is achieved in finite time for every
`ε > 0`. -/
theorem consensus_cycleFinThree_witness :
    let u₀ : Fin 3 → AgentSpace 2 := fun i ↦
      if i = 0 then WithLp.toLp 2 ![1, 0]
      else if i = 1 then WithLp.toLp 2 ![0, 2]
      else WithLp.toLp 2 ![2, 1]
    IsCompatibleWeightMatrix Digraph.cycleFinThree cycleFinThreeWeight ∧
      Digraph.cycleFinThree.IsStronglyConnected ∧
      Digraph.cycleFinThree.diam = 2 ∧
      networkAvg u₀ = WithLp.toLp 2 ![1, 1] ∧
      (∀ i : Fin 3,
        Tendsto (fun k ↦ pushSumW cycleFinThreeWeight u₀ k i) atTop (𝓝 (networkAvg u₀))) ∧
      (∀ i : Fin 3,
        Tendsto (fun m ↦ hatRadius Digraph.cycleFinThree (pushSumW cycleFinThreeWeight u₀) 2 m i)
          atTop (𝓝 0)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ t : ℕ,
        IsEpsConsensusOutput 1 ε (toNetwork u₀) 0
          (toNetwork (pushSumW cycleFinThreeWeight u₀ t))) := by
  intro u₀
  have hcomp := cycleFinThreeWeight_isCompatible
  have hsc : Digraph.cycleFinThree.IsStronglyConnected :=
    isStronglyConnected_of_isCompatibleWeightMatrix hcomp
  have hdiam : Digraph.cycleFinThree.diam = 2 :=
    Digraph.cycleFinThree_metric_witness.2.2.1
  have havg : networkAvg u₀ = WithLp.toLp 2 ![1, 1] := by
    rw [networkAvg_def]
    ext k
    fin_cases k <;> simp [u₀, Fin.sum_univ_three] <;> norm_num
  have hconv : ∀ i : Fin 3,
      Tendsto (fun k ↦ pushSumW cycleFinThreeWeight u₀ k i) atTop (𝓝 (networkAvg u₀)) :=
    fun i ↦ tendsto_pushSumW_networkAvg hcomp u₀ i
  have hrad : ∀ i : Fin 3,
      Tendsto (fun m ↦ hatRadius Digraph.cycleFinThree (pushSumW cycleFinThreeWeight u₀) 2 m i)
        atTop (𝓝 0) :=
    fun i ↦ tendsto_hatRadius_zero hcomp u₀ i
  have heps : ∀ ε : ℝ, 0 < ε → ∃ t : ℕ,
      IsEpsConsensusOutput 1 ε (toNetwork u₀) 0
        (toNetwork (pushSumW cycleFinThreeWeight u₀ t)) := by
    intro ε hε
    simpa [toNetwork_apply] using
      exists_isEpsConsensusOutput_pushSumW hcomp 1 hε (toNetwork u₀) 0
  exact ⟨hcomp, hsc, hdiam, havg, hconv, hrad, heps⟩

end CycleWitness

/-! ### 8. Counterexample to strict-in-neighbor radius update -/

section StrictRadiusErratum

/-- Literal strict-in-neighbor radius tracker `R_i^k(s)` using `inNeighbors G i` (excluding `i`,
per Definition 5 `Arxiv_after_final_submission.tex:575` and `\label{eq:radius}`, `789`). -/
noncomputable def strictRadiusSeq {V : Type*} [Fintype V] {p : ℕ} (G : Digraph V)
    (w : ℕ → V → AgentSpace p) (s : ℕ) : ℕ → V → ℝ
  | 0 => fun _ ↦ 0
  | k + 1 => fun i ↦
      sSup ((fun j : V ↦ ‖w (s + k + 1) i - w (s + k) j‖ + strictRadiusSeq G w s k j) ''
        inNeighbors G i)

/-- Definitional unfolding of `strictRadiusSeq` at `0`. -/
@[simp]
theorem strictRadiusSeq_zero {V : Type*} [Fintype V] {p : ℕ} (G : Digraph V)
    (w : ℕ → V → AgentSpace p) (s : ℕ) (i : V) :
    strictRadiusSeq G w s 0 i = 0 := by rfl

/-- Step recurrence for `strictRadiusSeq`. -/
theorem strictRadiusSeq_succ_def {V : Type*} [Fintype V] {p : ℕ} (G : Digraph V)
    (w : ℕ → V → AgentSpace p) (s k : ℕ) (i : V) :
    strictRadiusSeq G w s (k + 1) i =
      sSup ((fun j : V ↦ ‖w (s + k + 1) i - w (s + k) j‖ + strictRadiusSeq G w s k j) ''
        inNeighbors G i) := by rfl

/-- **Counterexample to literal Lemma 1 under strict
`inNeighbors`**: on the loopless complete 2-node digraph (`G.IsStronglyConnected`, `G.diam ≤ 1`),
with compatible primitive column-stochastic weight matrix `P = [[1/10, 9/10], [9/10, 1/10]]` and
`u₀ = (0, 1)`, `w 0 0` lies strictly outside the closed ball centered at `w (1 + 0) 0` of radius
`strictRadiusSeq G w 0 1 0` (`0.9 > 0.1`). -/
theorem strictRadiusSeq_counterexample :
    let G : Digraph (Fin 2) := ⟨fun i j ↦ i ≠ j⟩
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 10, 9 / 10], ![9 / 10, 1 / 10]]
    let u₀ : Fin 2 → AgentSpace 1 := fun i ↦ WithLp.toLp 2 ![if i = 0 then (0 : ℝ) else 1]
    let w := pushSumW P u₀
    G.IsStronglyConnected ∧ IsCompatibleWeightMatrix G P ∧ G.diam ≤ 1 ∧
      strictRadiusSeq G w 0 1 0 < ‖w (1 + 0) 0 - w 0 0‖ := by
  dsimp only
  let G : Digraph (Fin 2) := ⟨fun i j ↦ i ≠ j⟩
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 10, 9 / 10], ![9 / 10, 1 / 10]]
  let u₀ : Fin 2 → AgentSpace 1 := fun i ↦ WithLp.toLp 2 ![if i = 0 then (0 : ℝ) else 1]
  let w := pushSumW P u₀
  have hsc : G.IsStronglyConnected := fun i j ↦ by
    fin_cases i <;> fin_cases j
    · exact .refl
    · exact .single (by decide)
    · exact .single (by decide)
    · exact .refl
  have hnn : ∀ i j : Fin 2, 0 ≤ P i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [P]
  have hcomp : IsCompatibleWeightMatrix G P := by
    refine ⟨Matrix.mem_colStochastic.mpr ⟨hnn, by
        ext j; fin_cases j <;> norm_num [P, Matrix.vecMul, dotProduct, Fin.sum_univ_two]⟩,
      ⟨hnn, 1, Nat.one_pos, fun i j ↦ ?_⟩, fun i j hne hnot ↦ ?_⟩
    · rw [pow_one]; fin_cases i <;> fin_cases j <;> norm_num [P]
    · exact False.elim (hnot (mem_inNeighbors_iff.mpr ⟨hne.symm, hne⟩))
  have hdiam : G.diam ≤ 1 := (hsc.diam_le_iff).mpr fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp [Digraph.dist_self]
    · exact hsc.dist_le_of_adj hij
  have hv10 : pushSumV P 1 0 = 1 := by
    rw [pushSumV_succ, Fin.sum_univ_two]
    norm_num [P, pushSumV_zero]
  have hw10 : w 1 0 = WithLp.toLp 2 ![9 / 10] := by
    ext j
    fin_cases j
    simp only [w, pushSumW_def, hv10, inv_one, one_smul, pushSumU_succ, Fin.sum_univ_two,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u₀, P]
    norm_num
  have hnorm1 : ‖w 1 0 - w 0 1‖ = 1 / 10 := by
    have hsq : ‖w 1 0 - w 0 1‖ ^ 2 = (1 / 10 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp only [PiLp.sub_apply, hw10, w, pushSumW_zero, u₀]
      norm_num
    nlinarith [norm_nonneg (w 1 0 - w 0 1)]
  have hnorm0 : ‖w (1 + 0) 0 - w 0 0‖ = 9 / 10 := by
    have hsq : ‖w (1 + 0) 0 - w 0 0‖ ^ 2 = (9 / 10 : ℝ) ^ 2 := by
      rw [add_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp only [PiLp.sub_apply, hw10, w, pushSumW_zero, u₀]
      norm_num
    nlinarith [norm_nonneg (w (1 + 0) 0 - w 0 0)]
  have himg : (fun j : Fin 2 ↦ ‖w (0 + 0 + 1) 0 - w (0 + 0) j‖ + strictRadiusSeq G w 0 0 j) ''
      inNeighbors G 0 = {1 / 10} := by
    ext r
    simp only [Set.mem_image, Set.mem_singleton_iff, mem_inNeighbors_iff]
    constructor
    · rintro ⟨j, ⟨hj, _⟩, rfl⟩
      fin_cases j
      · exact False.elim (hj rfl)
      · simpa [strictRadiusSeq_zero] using hnorm1
    · rintro rfl
      refine ⟨1, ⟨by decide, by decide⟩, ?_⟩
      simpa [strictRadiusSeq_zero] using hnorm1
  refine ⟨hsc, hcomp, hdiam, ?_⟩
  rw [strictRadiusSeq_succ_def, himg, csSup_singleton, hnorm0]
  norm_num

end StrictRadiusErratum

end Papers.arxiv_2003_13742
