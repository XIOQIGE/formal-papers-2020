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

public import Papers.arxiv_2003_13742.OptDefs
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import TauCeti.Analysis.Convex.Subdifferential

/-!
# Problem Equivalences, First-Order Optimality, and Saddle Points (Sections II.B & IV.A)

This module formalizes the constrained problem reformulations (`\label{eq:introprob}`–
`\label{eq:distOpt_indifunc1}`) and the first-order optimality and saddle-point conditions from
Sections II.B and IV.A of Vivek Khatana and Murti V. Salapaka, *"DC-DistADMM: ADMM Algorithm for
Constrained Distributed Optimization over Directed Graphs"*, `arXiv:2003.13742v7` (IEEE
Transactions on Automatic Control, 2022; DOI `10.1109/TAC.2022.3221856`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2003_13742.replicateVec_mem_productConstraintSet_iff`,
  `Papers.arxiv_2003_13742.eq_introprob_v1_iff_distOpt_indifunc1`,
  `Papers.arxiv_2003_13742.eq_introprob_iff_stackEqIneq`,
  `Papers.arxiv_2003_13742.eq_introprob_eqOnly_iff`:
  equivalence between the global constrained problem, the slack-augmented
  formulation, and the consensus-replicated formulation.
- `Papers.arxiv_2003_13742.isDcXUpdate_subgrad_ineq`,
  `Papers.arxiv_2003_13742.isDcXUpdate_mem_subdifferential`,
  `Papers.arxiv_2003_13742.isDcDistAdmmRun_x_subgrad`,
  `Papers.arxiv_2003_13742.isDcDistAdmmRun_x_subgrad_ineq`:
  variational inequality and subdifferential optimality conditions for local `x`-updates with
  linear constraints `A_i x_i = b_i`.
- `Papers.arxiv_2003_13742.ball_replicateVec_subset_epsConsensusSet`,
  `Papers.arxiv_2003_13742.replicateVec_mem_interior_epsConsensusSet`,
  `Papers.arxiv_2003_13742.subdifferential_epsConsensusIndicator_replicateVec`,
  `Papers.arxiv_2003_13742.mem_subdifferential_epsConsensusIndicator_zero_iff`,
  `Papers.arxiv_2003_13742.sum_dcDualUpdate_eq_sum_consensusError`,
  `Papers.arxiv_2003_13742.networkMeanVec_dcDualUpdate_eq`,
  `Papers.arxiv_2003_13742.dcDualUpdate_exactYOpt_mem_subdiff_consensusZero`,
  `Papers.arxiv_2003_13742.mean_dcDualUpdate_mem_subdiff_consensusZero`:
  interiority of replicated vectors in `epsConsensusSet ε` for `ε > 0`, exact consensus
  normal-cone characterization, and the `\label{eq:iteroptcond3}` dual subdifferential inclusion.
- `Papers.arxiv_2003_13742.isDcSaddlePoint_props`,
  `Papers.arxiv_2003_13742.isDcSaddlePoint_of_kkt`,
  `Papers.arxiv_2003_13742.isDcSaddlePoint_iff_kkt`,
  `Papers.arxiv_2003_13742.isDcSaddlePoint_globalMin`,
  `Papers.arxiv_2003_13742.isDcSaddlePoint_subgrad_ineq`:
  KKT saddle-point characterization (`\label{eq:xsolnoptcond}`–`\label{eq:eqconst_opt}`) and
  optimality for the global problem.
- `Papers.arxiv_2003_13742.dcLyapunov`, `Papers.arxiv_2003_13742.dc_step_lyapunov_le`,
  `Papers.arxiv_2003_13742.norm_x_bounded_of_summable`:
  quadratic Lyapunov energy, one-step Lyapunov inequality, and
  uniform `x`-iterate boundedness for arbitrary `(p, m, r)` under `Summable ε`.

## Source correspondence

- `Arxiv_after_final_submission.tex` (`arXiv:2003.13742v7`):
  - Section II.B (`L650-695`): `\label{eq:introprob}`–`\label{eq:distOpt_indifunc1}`.
  - Section IV.A (`L927-946`): `\label{eq:xsolnoptcond}`–`\label{eq:eqconst_opt}` and
    `\label{eq:iteroptcond1}`–`\label{eq:iteroptcond3}`.
  - Appendix H (`L1402-1443`): `\label{eq:for_seq_convg}` one-step Lyapunov inequality.
-/

public section

namespace Papers.arxiv_2003_13742

open Filter Topology Finset
open scoped InnerProductSpace

/-! ### 1. Problem reformulations (`\label{eq:introprob}`–`\label{eq:distOpt_indifunc1}`) -/

section ProblemEquivalence

/-- A replicated slack-augmented vector `replicateVec V (joinVec u s)` belongs to
`productConstraintSet X m` if and only if `u ∈ globalConstraintSet X` and
`s ∈ nonnegOrthant m`. -/
theorem replicateVec_mem_productConstraintSet_iff {V : Type*} [Nonempty V] {p m : ℕ}
    (X : V → Set (AgentSpace p)) (u : AgentSpace p) (s : AgentSpace m) :
    replicateVec V (joinVec u s) ∈ productConstraintSet X m ↔
      u ∈ globalConstraintSet X ∧ s ∈ nonnegOrthant m := by
  simp only [mem_productConstraintSet_iff, replicateVec_apply, joinVec_mem_agentConstraintSet_iff,
    mem_globalConstraintSet_iff]
  obtain ⟨i₀⟩ := ‹Nonempty V›
  exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, (h i₀).2⟩, fun ⟨hu, hs⟩ i ↦ ⟨hu i, hs⟩⟩

/-- When `x ∈ productConstraintSet X m` and `y ∈ epsConsensusSet 0`, the extended-real objective
`networkExtendedObj fTilde X m x + epsConsensusIndicator 0 y` reduces to the finite real value
`networkFiniteObj fTilde x`. -/
theorem networkExtendedObj_add_epsConsensusIndicator_of_feasible {V : Type*} [Fintype V] {p m : ℕ}
    {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
    {x y : NetworkSpace V (p + m)} (hx : x ∈ productConstraintSet X m)
    (hy : y ∈ epsConsensusSet 0) :
    networkExtendedObj fTilde X m x + epsConsensusIndicator 0 y =
      (networkFiniteObj fTilde x : EReal) := by
  rw [networkExtendedObj_of_mem hx, epsConsensusIndicator_of_mem hy, add_zero]

private lemma eq_replicateVec_of_mem_epsConsensusZero {V : Type*} {d : ℕ}
    {y : NetworkSpace V d} (hy : y ∈ epsConsensusSet 0) :
    ∃ y₀ : AgentSpace d, y = replicateVec V y₀ := by
  by_cases hV : Nonempty V
  · obtain ⟨i₀⟩ := hV
    refine ⟨y i₀, ?_⟩
    ext i j
    have hi : y i = y i₀ :=
      sub_eq_zero.mp (norm_le_zero_iff.mp ((mem_epsConsensusSet_iff.mp hy) i i₀))
    rw [replicateVec_apply, hi]
  · rw [not_nonempty_iff] at hV
    exact ⟨0, by ext i; exact False.elim (hV.false i)⟩

/-- Direct witness-extraction equivalence between feasibility in `\label{eq:distOpt_indifunc1}` and
feasibility of a replicated point `joinVec u s` in `\label{eq:introprob}`. -/
theorem distOpt_indifunc1_feasible_iff_exists_global {V : Type*} [Fintype V] [Nonempty V]
    {p m r : ℕ} (fTilde : V → AgentSpace p → ℝ) (X : V → Set (AgentSpace p))
    (A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)) (b : V → AgentSpace r)
    {x y : NetworkSpace V (p + m)} :
    (x ∈ productConstraintSet X m ∧ y ∈ epsConsensusSet 0 ∧ x = y ∧
        blockDiag A x = toNetwork b) ↔
      ∃ (u : AgentSpace p) (s : AgentSpace m),
        x = replicateVec V (joinVec u s) ∧ y = x ∧
          u ∈ globalConstraintSet X ∧ s ∈ nonnegOrthant m ∧
          (∀ i : V, A i (joinVec u s) = b i) ∧
          globalObjective fTilde u = networkFiniteObj fTilde x := by
  constructor
  · rintro ⟨hx, hy, hxy, hAx⟩
    obtain ⟨x₀, hx₀⟩ := eq_replicateVec_of_mem_epsConsensusZero (hxy ▸ hy)
    refine ⟨splitHead p m x₀, splitTail p m x₀, ?_, hxy.symm, ?_, ?_, ?_, ?_⟩
    · simpa [joinVec_split] using hx₀
    · rw [mem_globalConstraintSet_iff]
      intro i
      have hxi := mem_productConstraintSet_iff.mp hx i
      rw [hx₀, replicateVec_apply, mem_agentConstraintSet_iff] at hxi
      exact hxi.1
    · obtain ⟨i₀⟩ := ‹Nonempty V›
      have hxi := mem_productConstraintSet_iff.mp hx i₀
      rw [hx₀, replicateVec_apply, mem_agentConstraintSet_iff] at hxi
      exact hxi.2
    · intro i
      have hAi := congrArg (fun z : NetworkSpace V r ↦ z i) hAx
      simpa [blockDiag_apply, toNetwork_apply, hx₀, replicateVec_apply, joinVec_split] using hAi
    · conv_rhs => rw [hx₀, ← joinVec_split x₀]
      rw [networkFiniteObj_replicateVec_joinVec]
  · rintro ⟨u, s, rfl, rfl, hu, hs, hA, _⟩
    refine ⟨(replicateVec_mem_productConstraintSet_iff X u s).mpr ⟨hu, hs⟩,
      replicateVec_mem_epsConsensusSet le_rfl _, rfl, ?_⟩
    ext i j
    simpa [blockDiag_apply, toNetwork_apply, replicateVec_apply] using
      congrArg (fun v : AgentSpace r ↦ v j) (hA i)

/-- Equivalence between the global constrained problem and the
consensus-replicated distributed formulation at any objective
value `val : ℝ`. -/
theorem eq_introprob_v1_iff_distOpt_indifunc1 {V : Type*} [Fintype V] [Nonempty V] {p m r : ℕ}
    (fTilde : V → AgentSpace p → ℝ) (X : V → Set (AgentSpace p))
    (A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)) (b : V → AgentSpace r) (val : ℝ) :
    (∃ (u : AgentSpace p) (s : AgentSpace m),
        u ∈ globalConstraintSet X ∧ s ∈ nonnegOrthant m ∧
          (∀ i : V, A i (joinVec u s) = b i) ∧ globalObjective fTilde u = val) ↔
      (∃ (x y : NetworkSpace V (p + m)),
        x ∈ productConstraintSet X m ∧ y ∈ epsConsensusSet 0 ∧ x = y ∧
          blockDiag A x = toNetwork b ∧ networkFiniteObj fTilde x = val) := by
  constructor
  · rintro ⟨u, s, hu, hs, hA, hobj⟩
    refine ⟨replicateVec V (joinVec u s), replicateVec V (joinVec u s),
      (replicateVec_mem_productConstraintSet_iff X u s).mpr ⟨hu, hs⟩,
      replicateVec_mem_epsConsensusSet le_rfl _, rfl, ?_, ?_⟩
    · ext i j
      simpa [blockDiag_apply, toNetwork_apply, replicateVec_apply] using
        congrArg (fun v : AgentSpace r ↦ v j) (hA i)
    · simpa [networkFiniteObj_replicateVec_joinVec] using hobj
  · rintro ⟨x, y, hx, hy, hxy, hAx, hobj⟩
    obtain ⟨u, s, _, _, hu, hs, hA, heq⟩ :=
      (distOpt_indifunc1_feasible_iff_exists_global fTilde X A b).mp ⟨hx, hy, hxy, hAx⟩
    exact ⟨u, s, hu, hs, hA, heq.trans hobj⟩

/-- Exact slack-variable reformulation (`\label{eq:introprob}` to `stackEqIneqA`/`stackEqIneqB`):
when agents have equality constraints `C i u = c i` and a shared inequality constraint `D u ≤ d`,
`u` is globally feasible if and only if there exists a nonnegative slack `s ∈ nonnegOrthant m₂`
making `replicateVec V (joinVec u s) ∈ productConstraintSet X m₂` and
`stackEqIneqA (C i) D (joinVec u s) = stackEqIneqB (c i) d` for all `i`. -/
theorem eq_introprob_iff_stackEqIneq {V : Type*} [Nonempty V] {p m₁ m₂ : ℕ}
    (X : V → Set (AgentSpace p))
    (C : V → AgentSpace p →L[ℝ] AgentSpace m₁)
    (D : AgentSpace p →L[ℝ] AgentSpace m₂)
    (c : V → AgentSpace m₁) (d : AgentSpace m₂) (u : AgentSpace p) :
    (u ∈ globalConstraintSet X ∧ (∀ i : V, C i u = c i) ∧ (∀ j : Fin m₂, D u j ≤ d j)) ↔
      ∃ s ∈ nonnegOrthant m₂,
        replicateVec V (joinVec u s) ∈ productConstraintSet X m₂ ∧
          ∀ i : V, stackEqIneqA (C i) D (joinVec u s) = stackEqIneqB (c i) d := by
  constructor
  · rintro ⟨hu, hC, hD⟩
    refine ⟨d - D u, mem_nonnegOrthant_iff.mpr fun j ↦ sub_nonneg.mpr (hD j),
      (replicateVec_mem_productConstraintSet_iff X u (d - D u)).mpr
        ⟨hu, mem_nonnegOrthant_iff.mpr fun j ↦ sub_nonneg.mpr (hD j)⟩,
      fun i ↦ (stackEqIneqA_eq_iff (C i) D (c i) d u (d - D u)).mpr ⟨hC i, add_sub_cancel _ _⟩⟩
  · rintro ⟨s, hs, hprod, hstack⟩
    have hu : u ∈ globalConstraintSet X :=
      ((replicateVec_mem_productConstraintSet_iff X u s).mp hprod).1
    obtain ⟨i₀⟩ := ‹Nonempty V›
    have hCi : ∀ i : V, C i u = c i := fun i ↦
      ((stackEqIneqA_eq_iff (C i) D (c i) d u s).mp (hstack i)).1
    have hDs : D u + s = d :=
      ((stackEqIneqA_eq_iff (C i₀) D (c i₀) d u s).mp (hstack i₀)).2
    refine ⟨hu, hCi, fun j ↦ ?_⟩
    have hj : D u j + s j = d j := congrArg (fun v : AgentSpace m₂ ↦ v j) hDs
    linarith [mem_nonnegOrthant_iff.mp hs j]

/-- Exact equality-only specialization (`m = 0`) of `\label{eq:introprob}` for arbitrary local
equality constraints `(C i, c i)`. -/
theorem eq_introprob_eqOnly_iff {V : Type*} [Fintype V] {p m₁ : ℕ}
    (X : V → Set (AgentSpace p))
    (C : V → AgentSpace p →L[ℝ] AgentSpace m₁) (c : V → AgentSpace m₁)
    (u : AgentSpace p) :
    (u ∈ globalConstraintSet X ∧ ∀ i : V, C i u = c i) ↔
      replicateVec V (joinVec u (0 : AgentSpace 0)) ∈ productConstraintSet X 0 ∧
        blockDiag (fun i ↦ (C i).comp (splitHead p 0))
          (replicateVec V (joinVec u (0 : AgentSpace 0))) = toNetwork c := by
  constructor
  · rintro ⟨hu, hC⟩
    refine ⟨mem_productConstraintSet_iff.mpr fun i ↦ ?_, ?_⟩
    · rw [replicateVec_apply, joinVec_mem_agentConstraintSet_iff]
      exact ⟨mem_globalConstraintSet_iff.mp hu i, zero_mem_nonnegOrthant 0⟩
    · ext i j
      simp only [blockDiag_apply, ContinuousLinearMap.comp_apply, replicateVec_apply,
        splitHead_joinVec, toNetwork_apply]
      exact congrArg (fun v : AgentSpace m₁ ↦ v j) (hC i)
  · rintro ⟨hprod, hblk⟩
    refine ⟨mem_globalConstraintSet_iff.mpr fun i ↦ ?_, fun i ↦ ?_⟩
    · have hxi := mem_productConstraintSet_iff.mp hprod i
      rw [replicateVec_apply, joinVec_mem_agentConstraintSet_iff] at hxi
      exact hxi.1
    · have hbi := congrArg (fun z : NetworkSpace V m₁ ↦ z i) hblk
      simpa [blockDiag_apply, replicateVec_apply, joinVec_zero_tail, toNetwork_apply] using hbi

/-- Index of agent `i`'s `j`-th slack coordinate inside the stacked global slack vector
`ℝ^{|V| * m₂}` via `Fintype.equivFin V`. -/
noncomputable def agentSlackIndex {V : Type*} [Fintype V] (m₂ : ℕ) (i : V) (j : Fin m₂) :
    Fin (Fintype.card V * m₂) :=
  ⟨(Fintype.equivFin V i).1 * m₂ + j.1, by
    have hi : (Fintype.equivFin V i).1 < Fintype.card V := (Fintype.equivFin V i).isLt
    have hj : j.1 < m₂ := j.isLt
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right m₂ hi)⟩

private lemma agentSlackIndex_injective {V : Type*} [Fintype V] (m₂ : ℕ) (i : V) :
    Function.Injective (agentSlackIndex m₂ i) := by
  intro j₁ j₂ h
  have hval := congrArg Fin.val h
  dsimp [agentSlackIndex] at hval
  exact Fin.ext (by omega)

/-- Linear map extracting agent `i`'s `m₂`-dimensional slack block from a global slack vector
`s ∈ ℝ^{|V| * m₂}` via `Fintype.equivFin V`. -/
noncomputable def agentSlackProjLM {V : Type*} [Fintype V] (m₂ : ℕ) (i : V) :
    AgentSpace (Fintype.card V * m₂) →ₗ[ℝ] AgentSpace m₂ where
  toFun s := WithLp.toLp 2 fun j : Fin m₂ ↦ s (agentSlackIndex m₂ i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Continuous linear map extracting agent `i`'s `m₂`-dimensional slack block from a global slack
vector `s ∈ ℝ^{|V| * m₂}`. -/
noncomputable def agentSlackProj {V : Type*} [Fintype V] (m₂ : ℕ) (i : V) :
    AgentSpace (Fintype.card V * m₂) →L[ℝ] AgentSpace m₂ :=
  LinearMap.mkContinuous (agentSlackProjLM m₂ i) 1 fun s ↦ by
    rw [one_mul]
    have hsq : ‖agentSlackProjLM m₂ i s‖ ^ 2 ≤ ‖s‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      calc
        ∑ j : Fin m₂, ‖(agentSlackProjLM m₂ i s) j‖ ^ 2
            = ∑ k ∈ Finset.univ.image (agentSlackIndex m₂ i), ‖s k‖ ^ 2 := by
              rw [Finset.sum_image]
              · rfl
              · intro a _ b _ hab
                exact agentSlackIndex_injective m₂ i hab
        _ ≤ ∑ k : Fin (Fintype.card V * m₂), ‖s k‖ ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    nlinarith [norm_nonneg (agentSlackProjLM m₂ i s), norm_nonneg s]

@[simp]
theorem agentSlackProj_apply {V : Type*} [Fintype V] (m₂ : ℕ) (i : V)
    (s : AgentSpace (Fintype.card V * m₂)) (j : Fin m₂) :
    agentSlackProj m₂ i s j = s (agentSlackIndex m₂ i j) := by
  simp [agentSlackProj, agentSlackProjLM]; rfl

/-- Continuous linear map projecting `(u, s) ∈ ℝ^{p + |V| * m₂}` to `(u, s_i) ∈ ℝ^{p + m₂}`
for agent `i`. -/
noncomputable def splitAgentAug {V : Type*} [Fintype V] (p m₂ : ℕ) (i : V) :
    AgentSpace (p + Fintype.card V * m₂) →L[ℝ] AgentSpace (p + m₂) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        joinVec (splitHead p (Fintype.card V * m₂) x)
          (agentSlackProj m₂ i (splitTail p (Fintype.card V * m₂) x))
      map_add' := fun x y ↦ by simp only [map_add]; rw [← joinVec_add]
      map_smul' := fun c x ↦ by simp only [map_smul, RingHom.id_apply]; rw [← joinVec_smul] }
    1
    fun x ↦ by
      rw [one_mul]
      have hproj_norm : ‖agentSlackProj m₂ i‖ ≤ 1 :=
        LinearMap.mkContinuous_norm_le _ zero_le_one _
      have htail : ‖agentSlackProj m₂ i (splitTail p (Fintype.card V * m₂) x)‖ ≤
          ‖splitTail p (Fintype.card V * m₂) x‖ := by
        simpa using ((agentSlackProj m₂ i).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hproj_norm (norm_nonneg _))
      have hsq : ‖joinVec (splitHead p (Fintype.card V * m₂) x)
          (agentSlackProj m₂ i (splitTail p (Fintype.card V * m₂) x))‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [norm_sq_joinVec, norm_sq_eq_split x]
        exact add_le_add le_rfl ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 htail)
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

@[simp]
theorem splitAgentAug_joinVec {V : Type*} [Fintype V] (p m₂ : ℕ) (i : V)
    (u : AgentSpace p) (s : AgentSpace (Fintype.card V * m₂)) :
    splitAgentAug p m₂ i (joinVec u s) = joinVec u (agentSlackProj m₂ i s) := by
  simp [splitAgentAug]

private lemma div_lt_of_lt_mul_right {a b c : ℕ} (h : a < b * c) : a / c < b :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm b c ▸ h)

private noncomputable def joinAgentSlacks {V : Type*} [Fintype V] {m₂ : ℕ}
    (t : V → AgentSpace m₂) : AgentSpace (Fintype.card V * m₂) :=
  WithLp.toLp 2 fun k : Fin (Fintype.card V * m₂) ↦
    have hm₂ : 0 < m₂ := Nat.pos_of_ne_zero fun h ↦ by simpa [h] using k.isLt
    t ((Fintype.equivFin V).symm ⟨k.1 / m₂, div_lt_of_lt_mul_right k.isLt⟩)
      ⟨k.1 % m₂, Nat.mod_lt k.1 hm₂⟩

private lemma agentSlackProj_joinAgentSlacks {V : Type*} [Fintype V] {m₂ : ℕ}
    (t : V → AgentSpace m₂) (i : V) :
    agentSlackProj m₂ i (joinAgentSlacks t) = t i := by
  ext j
  rw [agentSlackProj_apply]
  dsimp [joinAgentSlacks, agentSlackIndex]
  have hj : j.1 < m₂ := j.isLt
  have hdiv : ((Fintype.equivFin V i).1 * m₂ + j.1) / m₂ = (Fintype.equivFin V i).1 := by
    rw [add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt hj), Nat.div_eq_of_lt hj, zero_add]
  have hmod : ((Fintype.equivFin V i).1 * m₂ + j.1) % m₂ = j.1 := by
    rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj]
  have hfin : (⟨((Fintype.equivFin V i).1 * m₂ + j.1) / m₂,
      div_lt_of_lt_mul_right (agentSlackIndex m₂ i j).isLt⟩ : Fin (Fintype.card V)) =
      Fintype.equivFin V i := Fin.ext hdiv
  rw [hfin, Equiv.symm_apply_apply]
  exact congrArg (t i) (Fin.ext hmod)

/-- Agent-indexed slack reformulation of `\label{eq:introprob}`: arbitrary agent-dependent
equality constraints `C i u = c i` and inequality constraints `D i u ≤ d i` stack into a global
slack vector `s ∈ ℝ^{|V| * m₂}_{≥ 0}` and block-diagonal linear constraints
`A_i (u, s) = b_i` where `A_i` extracts agent `i`'s slack block `s_i`. -/
theorem eq_introprob_iff_agent_slacks {V : Type*} [Fintype V] {p m₁ m₂ : ℕ}
    (X : V → Set (AgentSpace p))
    (C : V → (AgentSpace p →L[ℝ] AgentSpace m₁)) (c : V → AgentSpace m₁)
    (D : V → (AgentSpace p →L[ℝ] AgentSpace m₂)) (d : V → AgentSpace m₂) :
    ∃ (A : V → (AgentSpace (p + Fintype.card V * m₂) →L[ℝ] AgentSpace (m₁ + m₂)))
      (b : V → AgentSpace (m₁ + m₂)),
      ∀ u : AgentSpace p,
        (u ∈ globalConstraintSet X ∧ (∀ i : V, C i u = c i) ∧
            (∀ (i : V) (j : Fin m₂), D i u j ≤ d i j)) ↔
          ∃ s ∈ nonnegOrthant (Fintype.card V * m₂),
            replicateVec V (joinVec u s) ∈ productConstraintSet X (Fintype.card V * m₂) ∧
              blockDiag A (replicateVec V (joinVec u s)) = toNetwork b := by
  refine ⟨fun i ↦ (stackEqIneqA (C i) (D i)).comp (splitAgentAug p m₂ i),
    fun i ↦ stackEqIneqB (c i) (d i), fun u ↦ ?_⟩
  constructor
  · rintro ⟨hu, hC, hD⟩
    have hs_mem : (joinAgentSlacks fun i ↦ d i - D i u) ∈ nonnegOrthant (Fintype.card V * m₂) := by
      rw [mem_nonnegOrthant_iff]
      intro k
      dsimp [joinAgentSlacks]
      exact sub_nonneg.mpr (hD _ _)
    refine ⟨joinAgentSlacks fun i ↦ d i - D i u, hs_mem, ?_, ?_⟩
    · rw [mem_productConstraintSet_iff]
      intro i
      rw [replicateVec_apply, joinVec_mem_agentConstraintSet_iff]
      exact ⟨mem_globalConstraintSet_iff.mp hu i, hs_mem⟩
    · ext i j
      simp only [blockDiag_apply, ContinuousLinearMap.comp_apply, replicateVec_apply,
        splitAgentAug_joinVec, toNetwork_apply]
      have hAi : stackEqIneqA (C i) (D i)
          (joinVec u (agentSlackProj m₂ i (joinAgentSlacks fun k ↦ d k - D k u))) =
          stackEqIneqB (c i) (d i) := by
        rw [stackEqIneqA_eq_iff, agentSlackProj_joinAgentSlacks]
        exact ⟨hC i, add_sub_cancel _ _⟩
      exact congrArg (fun v : AgentSpace (m₁ + m₂) ↦ v j) hAi
  · rintro ⟨s, hs, hprod, hblk⟩
    have hu : u ∈ globalConstraintSet X := by
      rw [mem_globalConstraintSet_iff]
      intro i
      have hxi := mem_productConstraintSet_iff.mp hprod i
      rw [replicateVec_apply, joinVec_mem_agentConstraintSet_iff] at hxi
      exact hxi.1
    have hCi : ∀ i : V, C i u = c i ∧ D i u + agentSlackProj m₂ i s = d i := by
      intro i
      have hbi : stackEqIneqA (C i) (D i) (joinVec u (agentSlackProj m₂ i s)) =
          stackEqIneqB (c i) (d i) := by
        simpa [blockDiag_apply, replicateVec_apply, splitAgentAug_joinVec, toNetwork_apply] using
          congrArg (fun z : NetworkSpace V (m₁ + m₂) ↦ z i) hblk
      exact (stackEqIneqA_eq_iff (C i) (D i) (c i) (d i) u (agentSlackProj m₂ i s)).mp hbi
    refine ⟨hu, fun i ↦ (hCi i).1, fun i j ↦ ?_⟩
    have hj : D i u j + s (agentSlackIndex m₂ i j) = d i j := by
      simpa [agentSlackProj_apply] using
        congrArg (fun v : AgentSpace m₂ ↦ v j) (hCi i).2
    linarith [mem_nonnegOrthant_iff.mp hs (agentSlackIndex m₂ i j)]

end ProblemEquivalence

/-! ### 2. Local `x`-update optimality -/

section LocalSubgrad

/-- First-order variational inequality for a local `x_i`-subproblem minimizer (`\label{eq:dadmm_x}`
with convex `fTilde` on `Xi`): for any `z ∈ agentConstraintSet Xi m`,
`fTilde (splitHead p m xNexti) + ⟪-(lami + Ai.adjoint mui + γ • (xNexti - yi) +
  γ • Ai.adjoint (Ai xNexti - bi)), z - xNexti⟫_ℝ ≤ fTilde (splitHead p m z)`. -/
theorem isDcXUpdate_subgrad_ineq {p m r : ℕ} {fTilde : AgentSpace p → ℝ}
    {Xi : Set (AgentSpace p)} {Ai : AgentSpace (p + m) →L[ℝ] AgentSpace r}
    {bi : AgentSpace r} {γ : ℝ} {yi lami xNexti z : AgentSpace (p + m)} {mui : AgentSpace r}
    (hconv : ConvexOn ℝ Xi fTilde) (hupd : IsDcXUpdate fTilde Xi Ai bi γ yi lami mui xNexti)
    (hz : z ∈ agentConstraintSet Xi m) :
    fTilde (splitHead p m xNexti) +
        ⟪-(lami + Ai.adjoint mui + γ • (xNexti - yi) +
            γ • Ai.adjoint (Ai xNexti - bi)), z - xNexti⟫_ℝ ≤
      fTilde (splitHead p m z) := by
  have hupd' := (isDcXUpdate_def fTilde Xi Ai bi γ yi lami mui xNexti).mp hupd
  set g : AgentSpace (p + m) :=
    lami + Ai.adjoint mui + γ • (xNexti - yi) + γ • Ai.adjoint (Ai xNexti - bi)
  set d := fTilde (splitHead p m z) - fTilde (splitHead p m xNexti) + ⟪g, z - xNexti⟫_ℝ
  suffices hd : 0 ≤ d by
    rw [inner_neg_left]
    dsimp only [d] at hd
    linarith
  by_contra hlt
  push Not at hlt
  set q := ‖z - xNexti‖ ^ 2 + ‖Ai (z - xNexti)‖ ^ 2
  have hden_pos : 0 < |γ| * q + 1 := by positivity
  set t := min 1 (-d / (|γ| * q + 1))
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos (neg_pos.mpr hlt) hden_pos)
  have ht1 : t ≤ 1 := min_le_left _ _
  set w : AgentSpace (p + m) := (1 - t) • xNexti + t • z
  have hw_mem : w ∈ agentConstraintSet Xi m :=
    convex_agentConstraintSet m hconv.1 hupd'.1 hz (sub_nonneg.mpr ht1) ht_pos.le
      (sub_add_cancel 1 t)
  have hw_conv : fTilde (splitHead p m w) ≤
      (1 - t) * fTilde (splitHead p m xNexti) + t * fTilde (splitHead p m z) := by
    have h := hconv.2 (mem_agentConstraintSet_iff.mp hupd'.1).1
      (mem_agentConstraintSet_iff.mp hz).1 (sub_nonneg.mpr ht1) ht_pos.le (sub_add_cancel 1 t)
    simpa only [w, map_add, map_smul, smul_eq_mul] using h
  have hmin := hupd'.2 w hw_mem
  have hw_sub : w - xNexti = t • (z - xNexti) := by
    dsimp only [w]
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hwy : w - yi = (xNexti - yi) + t • (z - xNexti) := by
    calc w - yi = (xNexti - yi) + (w - xNexti) := by abel
      _ = (xNexti - yi) + t • (z - xNexti) := by rw [hw_sub]
  have hAw : Ai w - bi = (Ai xNexti - bi) + t • Ai (z - xNexti) := by
    calc Ai w - bi = (Ai xNexti - bi) + Ai (w - xNexti) := by rw [map_sub]; abel
      _ = (Ai xNexti - bi) + t • Ai (z - xNexti) := by rw [hw_sub, map_smul]
  rw [hwy, hAw, norm_add_sq_real, norm_add_sq_real, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    norm_smul, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow, mul_pow] at hmin
  have hadj_mu : ⟪mui, Ai (z - xNexti)⟫_ℝ = ⟪Ai.adjoint mui, z - xNexti⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left]
  have hadj_A : ⟪Ai xNexti - bi, Ai (z - xNexti)⟫_ℝ =
      ⟪Ai.adjoint (Ai xNexti - bi), z - xNexti⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left]
  have hinner_d : t * d = t * (fTilde (splitHead p m z) - fTilde (splitHead p m xNexti)) +
      t * ⟪lami, z - xNexti⟫_ℝ + t * ⟪Ai.adjoint mui, z - xNexti⟫_ℝ +
      γ * (t * ⟪xNexti - yi, z - xNexti⟫_ℝ) +
      γ * (t * ⟪Ai.adjoint (Ai xNexti - bi), z - xNexti⟫_ℝ) := by
    dsimp only [d, g]
    rw [inner_add_left, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left]
    ring
  rw [hadj_mu, hadj_A] at hmin
  have hdiv : 0 ≤ d + (γ / 2) * t * q := nonneg_of_mul_nonneg_right (by
    have : 0 ≤ t * d + (γ / 2) * t ^ 2 * q := by
      dsimp only [q]
      linarith
    linarith [show t * d + (γ / 2) * t ^ 2 * q = t * (d + (γ / 2) * t * q) by ring]) ht_pos
  have htc : t * (|γ| * q + 1) ≤ -d := (le_div_iff₀ hden_pos).mp (min_le_right _ _)
  have hgam : (γ / 2) * t * q ≤ (|γ| / 2) * t * q := by
    nlinarith [div_le_div_of_nonneg_right (le_abs_self γ) (by norm_num : (0 : ℝ) ≤ 2),
      show 0 ≤ t * q by dsimp only [q]; positivity]
  nlinarith [ht_pos.le]

/-- Subdifferential optimality condition for `IsDcXUpdate` (`\label{eq:iteroptcond1}`,
`Arxiv_after_final_submission.tex:938-939`):
`-(lami + Ai.adjoint mui + γ • (xNexti - yi) + γ • Ai.adjoint (Ai xNexti - bi)) ∈ ∂ f_i(xNexti)`. -/
theorem isDcXUpdate_mem_subdifferential {p m r : ℕ} {fTilde : AgentSpace p → ℝ}
    {Xi : Set (AgentSpace p)} {Ai : AgentSpace (p + m) →L[ℝ] AgentSpace r}
    {bi : AgentSpace r} {γ : ℝ} {yi lami xNexti : AgentSpace (p + m)} {mui : AgentSpace r}
    (hconv : ConvexOn ℝ Xi fTilde) (hupd : IsDcXUpdate fTilde Xi Ai bi γ yi lami mui xNexti) :
    -(lami + Ai.adjoint mui + γ • (xNexti - yi) + γ • Ai.adjoint (Ai xNexti - bi)) ∈
      TauCeti.subdifferential (innerₗ (AgentSpace (p + m)))
        (agentExtendedObj fTilde Xi m) xNexti := by
  have hupd' := (isDcXUpdate_def fTilde Xi Ai bi γ yi lami mui xNexti).mp hupd
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨agentExtendedObj_ne_bot _ _ _ _, agentExtendedObj_ne_top_iff.mpr hupd'.1, fun z ↦ ?_⟩
  rw [agentExtendedObj_of_mem hupd'.1]
  by_cases hz : z ∈ agentConstraintSet Xi m
  · rw [agentExtendedObj_of_mem hz, ← EReal.coe_add, EReal.coe_le_coe_iff]
    change fTilde (splitHead p m xNexti) +
        ⟪z - xNexti, -(lami + Ai.adjoint mui + γ • (xNexti - yi) +
          γ • Ai.adjoint (Ai xNexti - bi))⟫_ℝ ≤
      fTilde (splitHead p m z)
    rw [real_inner_comm]
    exact isDcXUpdate_subgrad_ineq hconv hupd hz
  · rw [agentExtendedObj_of_notMem hz]
    exact le_top

section RunFirstOrder

variable {V : Type*} [Fintype V] {p m r : ℕ}
  {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
  {A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)} {b : V → AgentSpace r}
  {γ : ℝ} {ε : ℕ → ℝ} {x y lam : ℕ → NetworkSpace V (p + m)} {mu : ℕ → NetworkSpace V r}

private lemma admm_dual_subgrad_eq (hrun : IsDcDistAdmmRun fTilde X A b γ ε x y lam mu)
    (k : ℕ) (i : V) :
    lam (k + 1) i + γ • (y (k + 1) i - y k i) + (A i).adjoint (mu (k + 1) i) =
      lam k i + (A i).adjoint (mu k i) + γ • (x (k + 1) i - y k i) +
        γ • (A i).adjoint (A i (x (k + 1) i) - b i) := by
  rw [hrun.lam_update k, dcDualUpdate_apply, hrun.mu_update k, dcMuUpdateNet_apply,
    dcMuUpdate_def, map_add, map_smul]
  module

/-- Subdifferential optimality condition along `IsDcDistAdmmRun` (`\label{eq:iteroptcond2}`,
`Arxiv_after_final_submission.tex:940`):
`-(lam (k + 1) i + γ • (y (k + 1) i - y k i) + (A i).adjoint (mu (k + 1) i)) ∈ ∂ f_i(x (k +
  1) i)`. -/
theorem isDcDistAdmmRun_x_subgrad (hprob : StandingConvexProblem fTilde X)
    (hrun : IsDcDistAdmmRun fTilde X A b γ ε x y lam mu) (k : ℕ) (i : V) :
    -(lam (k + 1) i + γ • (y (k + 1) i - y k i) + (A i).adjoint (mu (k + 1) i)) ∈
      TauCeti.subdifferential (innerₗ (AgentSpace (p + m)))
        (agentExtendedObj (fTilde i) (X i) m) (x (k + 1) i) := by
  have hconv : ConvexOn ℝ (X i) (fTilde i) :=
    (hprob.obj_convexOn i).subset (Set.subset_univ _) (hprob.constraint_convex i)
  have hsub := isDcXUpdate_mem_subdifferential hconv (hrun.x_update k i)
  rwa [admm_dual_subgrad_eq hrun k i]

/-- Explicit subgradient inequality along `IsDcDistAdmmRun` for any feasible point
`z ∈ agentConstraintSet (X i) m`. -/
theorem isDcDistAdmmRun_x_subgrad_ineq (hprob : StandingConvexProblem fTilde X)
    (hrun : IsDcDistAdmmRun fTilde X A b γ ε x y lam mu) (k : ℕ) (i : V)
    {z : AgentSpace (p + m)} (hz : z ∈ agentConstraintSet (X i) m) :
    fTilde i (splitHead p m (x (k + 1) i)) +
        ⟪-(lam (k + 1) i + γ • (y (k + 1) i - y k i) + (A i).adjoint (mu (k + 1) i)),
          z - x (k + 1) i⟫_ℝ ≤
      fTilde i (splitHead p m z) := by
  have hconv : ConvexOn ℝ (X i) (fTilde i) :=
    (hprob.obj_convexOn i).subset (Set.subset_univ _) (hprob.constraint_convex i)
  have hineq := isDcXUpdate_subgrad_ineq hconv (hrun.x_update k i) hz
  rwa [admm_dual_subgrad_eq hrun k i]

end RunFirstOrder

end LocalSubgrad

/-! ### 3. Consensus indicator subdifferential and `\label{eq:iteroptcond3}` -/

section ConsensusIndicatorSubdiff

/-- The open Euclidean ball of radius `ε / 2` around any replicated vector `replicateVec V z` is
contained in `epsConsensusSet ε`. -/
theorem ball_replicateVec_subset_epsConsensusSet {V : Type*} [Fintype V] {d : ℕ}
    {ε : ℝ} (z : AgentSpace d) :
    Metric.ball (replicateVec V z) (ε / 2) ⊆ epsConsensusSet (V := V) (p := d) ε := by
  intro w hw
  rw [Metric.mem_ball, dist_eq_norm] at hw
  rw [mem_epsConsensusSet_iff]
  intro i j
  have hcomp : ∀ u : V, ‖w u - z‖ < ε / 2 := fun u ↦ by
    simpa [PiLp.sub_apply, replicateVec_apply] using (norm_agent_le_network _ u).trans_lt hw
  calc ‖w i - w j‖ = ‖(w i - z) - (w j - z)‖ := by congr 1; abel
    _ ≤ ‖w i - z‖ + ‖w j - z‖ := norm_sub_le _ _
    _ ≤ ε := by linarith [hcomp i, hcomp j]

/-- For `0 < ε`, every replicated vector `replicateVec V z` lies in the topological interior of
`epsConsensusSet ε`. -/
theorem replicateVec_mem_interior_epsConsensusSet {V : Type*} [Finite V] {d : ℕ}
    {ε : ℝ} (hε : 0 < ε) (z : AgentSpace d) :
    replicateVec V z ∈ interior (epsConsensusSet (V := V) (p := d) ε) := by
  let _ : Fintype V := Fintype.ofFinite V
  exact mem_interior.mpr ⟨Metric.ball (replicateVec V z) (ε / 2),
    ball_replicateVec_subset_epsConsensusSet z, Metric.isOpen_ball,
    Metric.mem_ball_self (half_pos hε)⟩

/-- For `0 < ε`, the subdifferential of `epsConsensusIndicator ε` at any replicated vector
`replicateVec V z` is the singleton `{0}`. -/
theorem subdifferential_epsConsensusIndicator_replicateVec {V : Type*} [Fintype V] {d : ℕ}
    {ε : ℝ} (hε : 0 < ε) (z : AgentSpace d) :
    TauCeti.subdifferential (innerₗ (NetworkSpace V d))
      (epsConsensusIndicator (V := V) (p := d) ε) (replicateVec V z) = {0} := by
  ext g
  rw [show epsConsensusIndicator (V := V) (p := d) ε =
      VariationalAnalysis.charIndicator (epsConsensusSet (V := V) (p := d) ε) from
    funext fun w ↦ epsConsensusIndicator_def ε w,
    VariationalAnalysis.mem_subdifferential_charIndicator_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hg⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_contra hg0
    have hnorm_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    set t := ε / (4 * ‖g‖)
    have ht_pos : 0 < t := div_pos hε (by positivity)
    have hball : replicateVec V z + t • g ∈ Metric.ball (replicateVec V z) (ε / 2) := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le,
        show t * ‖g‖ = ε / 4 by dsimp [t]; field_simp [hnorm_pos.ne']]
      linarith
    have hle := hg (replicateVec V z + t • g) (ball_replicateVec_subset_epsConsensusSet z hball)
    change ⟪replicateVec V z + t • g - replicateVec V z, g⟫_ℝ ≤ 0 at hle
    rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hle
    linarith [show 0 < t * ‖g‖ ^ 2 by positivity]
  · rw [h]
    exact ⟨interior_subset (replicateVec_mem_interior_epsConsensusSet hε z),
      fun w _ ↦ by change ⟪w - replicateVec V z, 0⟫_ℝ ≤ 0; simp⟩

/-- Exact characterization of the subdifferential of `epsConsensusIndicator 0`:
`g ∈ ∂ I_{C_0}(y)` if and only if `y ∈ epsConsensusSet 0` and `∑ i, g i = 0`. -/
theorem mem_subdifferential_epsConsensusIndicator_zero_iff {V : Type*} [Fintype V] {d : ℕ}
    {y g : NetworkSpace V d} :
    g ∈ TauCeti.subdifferential (innerₗ (NetworkSpace V d)) (epsConsensusIndicator 0) y ↔
      y ∈ epsConsensusSet 0 ∧ ∑ i : V, g i = 0 := by
  rw [show epsConsensusIndicator (V := V) (p := d) 0 =
      VariationalAnalysis.charIndicator (epsConsensusSet (V := V) (p := d) 0) from
    funext fun w ↦ epsConsensusIndicator_def 0 w,
    VariationalAnalysis.mem_subdifferential_charIndicator_iff]
  constructor
  · rintro ⟨hy, hg⟩
    refine ⟨hy, ?_⟩
    set s := ∑ i : V, g i
    have hmem : y + replicateVec V s ∈ epsConsensusSet 0 :=
      mem_epsConsensusSet_iff.mpr fun i j ↦ by
        have hdiff : (y + replicateVec V s) i - (y + replicateVec V s) j = y i - y j := by
          simp only [PiLp.add_apply, replicateVec_apply]
          abel
        rw [hdiff]
        exact (mem_epsConsensusSet_iff.mp hy) i j
    have hle := hg (y + replicateVec V s) hmem
    change ⟪y + replicateVec V s - y, g⟫_ℝ ≤ 0 at hle
    rw [add_sub_cancel_left, network_inner_eq_sum] at hle
    simp_rw [replicateVec_apply] at hle
    rw [← inner_sum] at hle
    exact real_inner_self_nonpos.mp hle
  · rintro ⟨hy, hsum⟩
    refine ⟨hy, fun w hw ↦ ?_⟩
    change ⟪w - y, g⟫_ℝ ≤ 0
    by_cases hV : Nonempty V
    · obtain ⟨i₀⟩ := hV
      have hconst : ∀ i : V, (w - y) i = (w - y) i₀ := fun i ↦ by
        have hwi : w i = w i₀ :=
          sub_eq_zero.mp (norm_le_zero_iff.mp ((mem_epsConsensusSet_iff.mp hw) i i₀))
        have hyi : y i = y i₀ :=
          sub_eq_zero.mp (norm_le_zero_iff.mp ((mem_epsConsensusSet_iff.mp hy) i i₀))
        simp [PiLp.sub_apply, hwi, hyi]
      rw [network_inner_eq_sum]
      simp_rw [hconst]
      rw [← inner_sum, hsum, inner_zero_right]
    · rw [not_nonempty_iff] at hV
      rw [network_inner_eq_sum]
      simp [Finset.univ_eq_empty]

/-- Sum form of the dual update identity: summing `dcDualUpdate` over all agents yields
`∑ i, (dcDualUpdate γ xNext yNext lam) i = γ • ∑ i, (consensusError γ xNext lam yNext) i`. -/
theorem sum_dcDualUpdate_eq_sum_consensusError {V : Type*} [Fintype V] {d : ℕ}
    {γ : ℝ} (hγ : γ ≠ 0) (xNext lam yNext : NetworkSpace V d) :
    ∑ i : V, (dcDualUpdate γ xNext yNext lam) i =
      γ • ∑ i : V, (consensusError γ xNext lam yNext) i := by
  by_cases hV : Nonempty V
  · have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsum_ybar : ∑ _i : V, networkMeanVec (xNext + γ⁻¹ • lam) =
        ∑ i : V, (xNext i + γ⁻¹ • lam i) := by
      rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, networkMeanVec_def, smul_smul,
        mul_inv_cancel₀ hcard, one_smul]
      simp_rw [PiLp.add_apply, PiLp.smul_apply]
    rw [show ∑ i : V, (consensusError γ xNext lam yNext) i =
        ∑ i : V, (xNext i + γ⁻¹ • lam i) - ∑ i : V, yNext i by
        simp_rw [consensusError_def, PiLp.sub_apply, exactYOpt_def, replicateVec_apply,
          sum_sub_distrib, hsum_ybar], smul_sub, smul_sum, smul_sum,
      show ∑ i : V, (dcDualUpdate γ xNext yNext lam) i =
        ∑ i : V, (lam i + γ • xNext i) - ∑ i : V, γ • yNext i by
        simp_rw [dcDualUpdate_apply, smul_sub, ← add_sub_assoc, sum_sub_distrib]]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [smul_add, smul_smul, mul_inv_cancel₀ hγ, one_smul, add_comm]
  · rw [not_nonempty_iff] at hV
    simp

/-- Mean form of the dual update identity: the network mean of `dcDualUpdate` equals
`γ • networkMeanVec (consensusError γ xNext lam yNext)`. -/
theorem networkMeanVec_dcDualUpdate_eq {V : Type*} [Fintype V] {d : ℕ}
    {γ : ℝ} (hγ : γ ≠ 0) (xNext lam yNext : NetworkSpace V d) :
    networkMeanVec (dcDualUpdate γ xNext yNext lam) =
      γ • networkMeanVec (consensusError γ xNext lam yNext) := by
  rw [networkMeanVec_def, networkMeanVec_def, sum_dcDualUpdate_eq_sum_consensusError hγ, smul_comm]

/-- At the exact consensus projection `exactYOpt γ xNext lam`, the dual vector
`\overline{λ} = dcDualUpdate γ xNext (exactYOpt γ xNext lam) lam` sums to `0`. -/
theorem sum_dcDualUpdate_exactYOpt_eq_zero {V : Type*} [Fintype V] {d : ℕ}
    {γ : ℝ} (hγ : γ ≠ 0) (xNext lam : NetworkSpace V d) :
    ∑ i : V, (dcDualUpdate γ xNext (exactYOpt γ xNext lam) lam) i = 0 := by
  rw [sum_dcDualUpdate_eq_sum_consensusError hγ, consensusError_def, sub_self]
  simp

/-- Subdifferential optimality for the exact `y`-update (`\label{eq:iteroptcond3}`,
`Arxiv_after_final_submission.tex:941-942`):
`\overline{λ}^{k+1} = λ^k + γ (x^{k+1} - \overline{y}^{k+1}) ∈ ∂ I_{C_0}(\overline{y}^{k+1})`. -/
theorem dcDualUpdate_exactYOpt_mem_subdiff_consensusZero {V : Type*} [Fintype V] {d : ℕ}
    {γ : ℝ} (hγ : γ ≠ 0) (xNext lam : NetworkSpace V d) :
    dcDualUpdate γ xNext (exactYOpt γ xNext lam) lam ∈
      TauCeti.subdifferential (innerₗ (NetworkSpace V d)) (epsConsensusIndicator 0)
        (exactYOpt γ xNext lam) :=
  mem_subdifferential_epsConsensusIndicator_zero_iff.mpr
    ⟨exactYOpt_mem_epsConsensusSet le_rfl γ xNext lam,
      sum_dcDualUpdate_exactYOpt_eq_zero hγ xNext lam⟩

/-- Dual-average subdifferential inclusion at `exactYOpt γ xNext lam`:
the replicated network mean of `\overline{λ} = dcDualUpdate γ xNext (exactYOpt γ xNext lam) lam`
vanishes and lies in `∂ I_{C_0}(exactYOpt γ xNext lam)`. -/
theorem mean_dcDualUpdate_mem_subdiff_consensusZero {V : Type*} [Fintype V] {d : ℕ}
    {γ : ℝ} (hγ : γ ≠ 0) (xNext lam : NetworkSpace V d) :
    replicateVec V (networkMeanVec (dcDualUpdate γ xNext (exactYOpt γ xNext lam) lam)) ∈
      TauCeti.subdifferential (innerₗ (NetworkSpace V d)) (epsConsensusIndicator 0)
        (exactYOpt γ xNext lam) := by
  refine mem_subdifferential_epsConsensusIndicator_zero_iff.mpr
    ⟨exactYOpt_mem_epsConsensusSet le_rfl γ xNext lam, ?_⟩
  rw [networkMeanVec_def, sum_dcDualUpdate_exactYOpt_eq_zero hγ xNext lam, smul_zero]
  simp

end ConsensusIndicatorSubdiff

/-! ### 4. Saddle-point characterization (`\label{eq:xsolnoptcond}`–`\label{eq:eqconst_opt}`) -/

section SaddleFirstOrder

private lemma dcLag_of_mem {V : Type*} [Fintype V] {p m r : ℕ}
    {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
    {A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)} {b : V → AgentSpace r}
    {x y lam : NetworkSpace V (p + m)} {mu : NetworkSpace V r}
    (hx : x ∈ productConstraintSet X m) (hy : y ∈ epsConsensusSet 0) :
    dcLag fTilde X A b x y lam mu =
      ((networkFiniteObj fTilde x + ⟪lam, x - y⟫_ℝ +
        ⟪mu, blockDiag A x - toNetwork b⟫_ℝ : ℝ) : EReal) := by
  rw [dcLag_def, networkExtendedObj_of_mem hx, epsConsensusIndicator_of_mem hy, add_zero,
    ← EReal.coe_add, add_assoc]

/-- Necessary first-order KKT and primal-feasibility conditions satisfied by any saddle point
`IsDcSaddlePoint fTilde X A b xStar yStar lamStar muStar` (`\label{eq:xsolnoptcond}`–
`\label{eq:eqconst_opt}`, `Arxiv_after_final_submission.tex:930-934`). -/
theorem isDcSaddlePoint_props {V : Type*} [Fintype V] {p m r : ℕ}
    {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
    {A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)} {b : V → AgentSpace r}
    {xStar yStar lamStar : NetworkSpace V (p + m)} {muStar : NetworkSpace V r}
    (hsad : IsDcSaddlePoint fTilde X A b xStar yStar lamStar muStar) :
    xStar = yStar ∧
      (∃ x₀ : AgentSpace (p + m), xStar = replicateVec V x₀) ∧
      blockDiag A xStar = toNetwork b ∧
      ∑ i : V, lamStar i = 0 ∧
      lamStar ∈ TauCeti.subdifferential (innerₗ (NetworkSpace V (p + m)))
        (epsConsensusIndicator 0) yStar ∧
      (∀ i : V, -(lamStar i + (A i).adjoint (muStar i)) ∈
        TauCeti.subdifferential (innerₗ (AgentSpace (p + m)))
          (agentExtendedObj (fTilde i) (X i) m) (xStar i)) ∧
      (xStar ∈ productConstraintSet X m ∧
        ∀ z ∈ productConstraintSet X m ∩ epsConsensusSet 0,
          blockDiag A z = toNetwork b →
            networkFiniteObj fTilde xStar ≤ networkFiniteObj fTilde z) := by
  classical
  have hx_mem := hsad.x_mem
  have hy_mem := hsad.y_mem
  have hlower : ∀ (lam : NetworkSpace V (p + m)) (mu : NetworkSpace V r),
      ⟪lam, xStar - yStar⟫_ℝ + ⟪mu, blockDiag A xStar - toNetwork b⟫_ℝ ≤
        ⟪lamStar, xStar - yStar⟫_ℝ + ⟪muStar, blockDiag A xStar - toNetwork b⟫_ℝ := by
    intro lam mu
    have h := hsad.saddle_lower lam mu
    rw [dcLag_of_mem hx_mem hy_mem, dcLag_of_mem hx_mem hy_mem, EReal.coe_le_coe_iff] at h
    linarith
  have hxy : xStar = yStar := by
    have h := hlower (lamStar + (xStar - yStar)) muStar
    rw [inner_add_left] at h
    exact sub_eq_zero.mp (real_inner_self_nonpos.mp (by linarith))
  have hAx : blockDiag A xStar = toNetwork b := by
    have h := hlower lamStar (muStar + (blockDiag A xStar - toNetwork b))
    rw [inner_add_left] at h
    exact sub_eq_zero.mp (real_inner_self_nonpos.mp (by linarith))
  obtain ⟨x₀, hx₀⟩ := eq_replicateVec_of_mem_epsConsensusZero (hxy ▸ hy_mem)
  have hlag_star : dcLag fTilde X A b xStar yStar lamStar muStar =
      (networkFiniteObj fTilde xStar : EReal) := by
    rw [dcLag_of_mem hx_mem hy_mem, hAx, hxy, sub_self, sub_self, inner_zero_right,
      inner_zero_right, add_zero, add_zero]
  have hlamG : lamStar ∈ TauCeti.subdifferential (innerₗ (NetworkSpace V (p + m)))
      (epsConsensusIndicator 0) yStar := by
    rw [show epsConsensusIndicator (V := V) (p := p + m) 0 =
        VariationalAnalysis.charIndicator (epsConsensusSet (V := V) (p := p + m) 0) from
      funext fun w ↦ epsConsensusIndicator_def 0 w,
      VariationalAnalysis.mem_subdifferential_charIndicator_iff]
    refine ⟨hy_mem, fun w hw ↦ ?_⟩
    have h := hsad.saddle_upper xStar w
    rw [hlag_star, dcLag_of_mem hx_mem hw, hAx, sub_self, inner_zero_right, add_zero,
      EReal.coe_le_coe_iff] at h
    change ⟪w - yStar, lamStar⟫_ℝ ≤ 0
    rw [real_inner_comm, ← hxy]
    have hsub : w - xStar = -(xStar - w) := by abel
    rw [hsub, inner_neg_right]
    linarith
  have hsum_lam : ∑ i : V, lamStar i = 0 :=
    (mem_subdifferential_epsConsensusIndicator_zero_iff.mp hlamG).2
  have hx_sub : ∀ i : V, -(lamStar i + (A i).adjoint (muStar i)) ∈
      TauCeti.subdifferential (innerₗ (AgentSpace (p + m)))
        (agentExtendedObj (fTilde i) (X i) m) (xStar i) := by
    intro i
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨agentExtendedObj_ne_bot _ _ _ _,
      agentExtendedObj_ne_top_iff.mpr (mem_productConstraintSet_iff.mp hx_mem i), fun z ↦ ?_⟩
    rw [agentExtendedObj_of_mem (mem_productConstraintSet_iff.mp hx_mem i)]
    by_cases hz : z ∈ agentConstraintSet (X i) m
    · rw [agentExtendedObj_of_mem hz, ← EReal.coe_add, EReal.coe_le_coe_iff]
      let xPert : NetworkSpace V (p + m) := toNetwork fun j ↦ if j = i then z else xStar j
      have hxPert_mem : xPert ∈ productConstraintSet X m := by
        rw [mem_productConstraintSet_iff]
        intro j
        by_cases hji : j = i
        · subst hji; simpa [xPert, toNetwork_apply] using hz
        · simpa [xPert, toNetwork_apply, hji] using mem_productConstraintSet_iff.mp hx_mem j
      have h := hsad.saddle_upper xPert yStar
      rw [hlag_star, dcLag_of_mem hxPert_mem hy_mem, EReal.coe_le_coe_iff, ← hxy, ← hAx] at h
      have hdiff_obj : networkFiniteObj fTilde xPert - networkFiniteObj fTilde xStar =
          fTilde i (splitHead p m z) - fTilde i (splitHead p m (xStar i)) := by
        simp only [networkFiniteObj_apply]
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
        · simp [xPert, toNetwork_apply]
        · intro j _ hji; simp [xPert, toNetwork_apply, hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hdiff_lam : ⟪lamStar, xPert - xStar⟫_ℝ = ⟪lamStar i, z - xStar i⟫_ℝ := by
        rw [network_inner_eq_sum, Finset.sum_eq_single i]
        · simp [xPert, toNetwork_apply, PiLp.sub_apply]
        · intro j _ hji; simp [xPert, toNetwork_apply, PiLp.sub_apply, hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hdiff_mu : ⟪muStar, blockDiag A xPert - blockDiag A xStar⟫_ℝ =
          ⟪(A i).adjoint (muStar i), z - xStar i⟫_ℝ := by
        rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_left, network_inner_eq_sum,
          Finset.sum_eq_single i]
        · simp [xPert, toNetwork_apply, PiLp.sub_apply, blockDiag_adjoint_apply]
        · intro j _ hji; simp [xPert, toNetwork_apply, PiLp.sub_apply, hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      change fTilde i (splitHead p m (xStar i)) +
          ⟪z - xStar i, -(lamStar i + (A i).adjoint (muStar i))⟫_ℝ ≤
        fTilde i (splitHead p m z)
      rw [inner_neg_right, inner_add_right, real_inner_comm (lamStar i),
        real_inner_comm ((A i).adjoint (muStar i))]
      linarith
    · rw [agentExtendedObj_of_notMem hz]; exact le_top
  have hmin : ∀ z ∈ productConstraintSet X m ∩ epsConsensusSet 0,
      blockDiag A z = toNetwork b →
        networkFiniteObj fTilde xStar ≤ networkFiniteObj fTilde z := by
    intro z ⟨hzX, hzC⟩ hzA
    have h := hsad.saddle_upper z z
    rw [hlag_star, dcLag_of_mem hzX hzC, sub_self, inner_zero_right, hzA, sub_self,
      inner_zero_right, add_zero, add_zero, EReal.coe_le_coe_iff] at h
    exact h
  exact ⟨hxy, ⟨x₀, hx₀⟩, hAx, hsum_lam, hlamG, hx_sub, ⟨hx_mem, hmin⟩⟩

/-- Converse KKT sufficiency: primal feasibility together with the subdifferential conditions
(`\label{eq:xsolnoptcond}`–`\label{eq:eqconst_opt}`) yields a saddle point
`IsDcSaddlePoint fTilde X A b xStar yStar lamStar muStar`. -/
theorem isDcSaddlePoint_of_kkt {V : Type*} [Fintype V] {p m r : ℕ}
    {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
    {A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)} {b : V → AgentSpace r}
    {xStar yStar lamStar : NetworkSpace V (p + m)} {muStar : NetworkSpace V r}
    (hxy : xStar = yStar) (hAx : blockDiag A xStar = toNetwork b)
    (hlam : lamStar ∈ TauCeti.subdifferential (innerₗ (NetworkSpace V (p + m)))
      (epsConsensusIndicator 0) yStar)
    (hxsub : ∀ i : V, -(lamStar i + (A i).adjoint (muStar i)) ∈
      TauCeti.subdifferential (innerₗ (AgentSpace (p + m)))
        (agentExtendedObj (fTilde i) (X i) m) (xStar i)) :
    IsDcSaddlePoint fTilde X A b xStar yStar lamStar muStar := by
  have hx_mem : xStar ∈ productConstraintSet X m := mem_productConstraintSet_iff.mpr fun i ↦
    agentExtendedObj_ne_top_iff.mp (TauCeti.ne_top_of_mem_subdifferential
      (innerₗ (AgentSpace (p + m))) (hxsub i))
  have hy_mem : yStar ∈ epsConsensusSet 0 :=
    (mem_subdifferential_epsConsensusIndicator_zero_iff.mp hlam).1
  refine ⟨hx_mem, hy_mem, fun lam mu ↦ ?_, fun x y ↦ ?_⟩
  · rw [dcLag_of_mem hx_mem hy_mem, dcLag_of_mem hx_mem hy_mem, hAx, hxy, sub_self, sub_self,
      inner_zero_right, inner_zero_right, inner_zero_right, inner_zero_right]
  · rw [dcLag_of_mem hx_mem hy_mem, hAx, hxy, sub_self, sub_self, inner_zero_right,
      inner_zero_right, add_zero, add_zero]
    by_cases hx : x ∈ productConstraintSet X m
    · by_cases hy : y ∈ epsConsensusSet 0
      · rw [dcLag_of_mem hx hy, EReal.coe_le_coe_iff]
        have hsum_x : networkFiniteObj fTilde xStar +
            ⟪x - xStar, -(lamStar + (blockDiag A).adjoint muStar)⟫_ℝ ≤
            networkFiniteObj fTilde x := by
          rw [networkFiniteObj_apply, networkFiniteObj_apply, network_inner_eq_sum,
            ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi := TauCeti.add_le_of_mem_subdifferential (innerₗ (AgentSpace (p + m)))
            (hxsub i) (x i)
          rw [agentExtendedObj_of_mem (mem_productConstraintSet_iff.mp hx_mem i),
            agentExtendedObj_of_mem (mem_productConstraintSet_iff.mp hx i),
            ← EReal.coe_add, EReal.coe_le_coe_iff] at hi
          change fTilde i (splitHead p m (xStar i)) +
              ⟪x i - xStar i, -(lamStar i + (A i).adjoint (muStar i))⟫_ℝ ≤
            fTilde i (splitHead p m (x i)) at hi
          simpa only [PiLp.sub_apply, PiLp.neg_apply, PiLp.add_apply,
            blockDiag_adjoint_apply] using hi
        have hlam_mem := hlam
        rw [show epsConsensusIndicator (V := V) (p := p + m) 0 =
            VariationalAnalysis.charIndicator (epsConsensusSet (V := V) (p := p + m) 0) from
          funext fun w ↦ epsConsensusIndicator_def 0 w,
          VariationalAnalysis.mem_subdifferential_charIndicator_iff] at hlam_mem
        have hy_le : ⟪y - yStar, lamStar⟫_ℝ ≤ 0 := hlam_mem.2 y hy
        have hinner_eq : ⟪x - xStar, -(lamStar + (blockDiag A).adjoint muStar)⟫_ℝ =
            -(⟪lamStar, x - xStar⟫_ℝ + ⟪muStar, blockDiag A x - toNetwork b⟫_ℝ) := by
          rw [inner_neg_right, inner_add_right, real_inner_comm lamStar,
            ContinuousLinearMap.adjoint_inner_right, map_sub, hAx, real_inner_comm muStar]
        have hsplit : ⟪lamStar, x - y⟫_ℝ = ⟪lamStar, x - xStar⟫_ℝ + ⟪lamStar, xStar - y⟫_ℝ := by
          rw [← inner_add_right, sub_add_sub_cancel]
        have hxy_le : 0 ≤ ⟪lamStar, xStar - y⟫_ℝ := by
          rw [hxy, real_inner_comm, show yStar - y = -(y - yStar) by abel, inner_neg_left]
          linarith
        rw [hinner_eq] at hsum_x
        rw [hxy] at hsum_x hsplit hxy_le
        linarith
      · rw [dcLag_def, networkExtendedObj_of_mem hx, epsConsensusIndicator_of_notMem hy,
          EReal.coe_add_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        exact le_top
    · have hne : epsConsensusIndicator 0 y ≠ ⊥ := by
        rw [epsConsensusIndicator_def]
        exact VariationalAnalysis.charIndicator_ne_bot _ _
      rw [dcLag_def, networkExtendedObj_of_notMem hx, EReal.top_add_of_ne_bot hne,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top

/-- Full KKT equivalence for `IsDcSaddlePoint` (`\label{eq:xsolnoptcond}`–
`\label{eq:eqconst_opt}`). -/
theorem isDcSaddlePoint_iff_kkt {V : Type*} [Fintype V] {p m r : ℕ}
    (fTilde : V → AgentSpace p → ℝ) (X : V → Set (AgentSpace p))
    (A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)) (b : V → AgentSpace r)
    (xStar yStar lamStar : NetworkSpace V (p + m)) (muStar : NetworkSpace V r) :
    IsDcSaddlePoint fTilde X A b xStar yStar lamStar muStar ↔
      xStar = yStar ∧
        blockDiag A xStar = toNetwork b ∧
        lamStar ∈ TauCeti.subdifferential (innerₗ (NetworkSpace V (p + m)))
          (epsConsensusIndicator 0) yStar ∧
        ∀ i : V, -(lamStar i + (A i).adjoint (muStar i)) ∈
          TauCeti.subdifferential (innerₗ (AgentSpace (p + m)))
            (agentExtendedObj (fTilde i) (X i) m) (xStar i) := by
  constructor
  · intro hsad
    obtain ⟨hxy, _, hAx, _, hlam, hxsub, _⟩ := isDcSaddlePoint_props hsad
    exact ⟨hxy, hAx, hlam, hxsub⟩
  · rintro ⟨hxy, hAx, hlam, hxsub⟩
    exact isDcSaddlePoint_of_kkt hxy hAx hlam hxsub

/-- Any saddle point `IsDcSaddlePoint fTilde X A b xStar yStar lamStar muStar` yields a global
minimizer `(u₀, s₀)` of `\label{eq:introprob}` with `xStar = replicateVec V (joinVec u₀ s₀)`. -/
theorem isDcSaddlePoint_globalMin {V : Type*} [Fintype V] {p m r : ℕ}
    {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
    {A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)} {b : V → AgentSpace r}
    {xStar yStar lamStar : NetworkSpace V (p + m)} {muStar : NetworkSpace V r}
    (hsad : IsDcSaddlePoint fTilde X A b xStar yStar lamStar muStar) :
    ∃ u₀ ∈ globalConstraintSet X, ∃ s₀ ∈ nonnegOrthant m,
      xStar = replicateVec V (joinVec u₀ s₀) ∧
      (∀ i : V, A i (joinVec u₀ s₀) = b i) ∧
      ∀ u ∈ globalConstraintSet X, ∀ s ∈ nonnegOrthant m,
        (∀ i : V, A i (joinVec u s) = b i) →
          globalObjective fTilde u₀ ≤ globalObjective fTilde u := by
  obtain ⟨_, ⟨x₀, hx₀⟩, hAx, _, _, _, hx_feas, hmin⟩ := isDcSaddlePoint_props hsad
  by_cases hV : Nonempty V
  · let _ : Nonempty V := hV
    obtain ⟨i₀⟩ := hV
    refine ⟨splitHead p m x₀, mem_globalConstraintSet_iff.mpr fun i ↦ ?_,
      splitTail p m x₀, ?_, ?_, fun i ↦ ?_, fun u hu s hs hA ↦ ?_⟩
    · have hxi := mem_productConstraintSet_iff.mp hx_feas i
      rw [hx₀, replicateVec_apply, mem_agentConstraintSet_iff] at hxi
      exact hxi.1
    · have hxi := mem_productConstraintSet_iff.mp hx_feas i₀
      rw [hx₀, replicateVec_apply, mem_agentConstraintSet_iff] at hxi
      exact hxi.2
    · simpa [joinVec_split] using hx₀
    · have hAi := congrArg (fun z : NetworkSpace V r ↦ z i) hAx
      simpa [blockDiag_apply, toNetwork_apply, hx₀, replicateVec_apply, joinVec_split] using hAi
    · let z : NetworkSpace V (p + m) := replicateVec V (joinVec u s)
      have hzX : z ∈ productConstraintSet X m :=
        (replicateVec_mem_productConstraintSet_iff X u s).mpr ⟨hu, hs⟩
      have hzC : z ∈ epsConsensusSet 0 := replicateVec_mem_epsConsensusSet le_rfl _
      have hzA : blockDiag A z = toNetwork b := by
        ext i j
        simpa [z, blockDiag_apply, toNetwork_apply, replicateVec_apply] using
          congrArg (fun v : AgentSpace r ↦ v j) (hA i)
      have hle := hmin z ⟨hzX, hzC⟩ hzA
      rw [hx₀, ← joinVec_split x₀, networkFiniteObj_replicateVec_joinVec,
        networkFiniteObj_replicateVec_joinVec] at hle
      exact hle
  · rw [not_nonempty_iff] at hV
    refine ⟨0, mem_globalConstraintSet_iff.mpr fun i ↦ False.elim (hV.false i),
      0, zero_mem_nonnegOrthant m, by ext i; exact False.elim (hV.false i),
      fun i ↦ False.elim (hV.false i), fun u _ _ _ _ ↦ ?_⟩
    simp [globalObjective_def, Finset.univ_eq_empty]

/-- Subgradient lower bound at any `z ∈ productConstraintSet X m` around a saddle point
`(xStar, yStar, lamStar, muStar)`. -/
theorem isDcSaddlePoint_subgrad_ineq {V : Type*} [Fintype V] {p m r : ℕ}
    {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
    {A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)} {b : V → AgentSpace r}
    {xStar yStar lamStar : NetworkSpace V (p + m)} {muStar : NetworkSpace V r}
    (hsad : IsDcSaddlePoint fTilde X A b xStar yStar lamStar muStar)
    {z : NetworkSpace V (p + m)} (hz : z ∈ productConstraintSet X m) :
    networkFiniteObj fTilde xStar ≤
      networkFiniteObj fTilde z + ⟪lamStar, z - xStar⟫_ℝ +
        ⟪muStar, blockDiag A z - toNetwork b⟫_ℝ := by
  obtain ⟨hxy, _, hAx, _, _, _, _⟩ := isDcSaddlePoint_props hsad
  have h := hsad.saddle_upper z yStar
  rw [dcLag_of_mem hsad.x_mem hsad.y_mem, dcLag_of_mem hz hsad.y_mem, hAx, hxy, sub_self,
    sub_self, inner_zero_right, inner_zero_right, add_zero, add_zero,
    EReal.coe_le_coe_iff] at h
  rw [← hxy] at h
  linarith

/-- Adjoint form of `isDcSaddlePoint_subgrad_ineq` for any `z ∈ productConstraintSet X m`. -/
theorem isDcSaddlePoint_subgrad_adjoint_ineq {V : Type*} [Fintype V] {p m r : ℕ}
    {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
    {A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)} {b : V → AgentSpace r}
    {xStar yStar lamStar : NetworkSpace V (p + m)} {muStar : NetworkSpace V r}
    (hsad : IsDcSaddlePoint fTilde X A b xStar yStar lamStar muStar)
    {z : NetworkSpace V (p + m)} (hz : z ∈ productConstraintSet X m) :
    networkFiniteObj fTilde xStar ≤
      networkFiniteObj fTilde z + ⟪lamStar + (blockDiag A).adjoint muStar, z - xStar⟫_ℝ := by
  obtain ⟨_, _, hAx, _, _, _, _⟩ := isDcSaddlePoint_props hsad
  have h := isDcSaddlePoint_subgrad_ineq hsad hz
  rwa [← hAx, ← map_sub, ← ContinuousLinearMap.adjoint_inner_left, add_assoc,
    ← inner_add_left] at h

end SaddleFirstOrder

/-! ### 5. Lyapunov energy, one-step inequality, and uniform iterate bound -/

section LyapunovStep

private lemma inner_replicateVec_eq_zero_of_sum_eq_zero {V : Type*} [Fintype V] {d : ℕ}
    (z : AgentSpace d) {w : NetworkSpace V d} (hw : ∑ i : V, w i = 0) :
    ⟪replicateVec V z, w⟫_ℝ = 0 := by
  rw [network_inner_eq_sum]; simp_rw [replicateVec_apply]; rw [← inner_sum, hw, inner_zero_right]

/-- Norm bound `‖u‖ ≤ √(M / c) + ‖v‖` from `c * ‖u - v‖ ^ 2 ≤ M` with `0 < c`. -/
theorem norm_sub_le_of_mul_sq {E : Type*} [NormedAddCommGroup E] {u v : E} {c M : ℝ}
    (hc : 0 < c) (h : c * ‖u - v‖ ^ 2 ≤ M) : ‖u‖ ≤ Real.sqrt (M / c) + ‖v‖ := by
  have hnorm : ‖u - v‖ ≤ Real.sqrt (M / c) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt ((le_div_iff₀ hc).mpr (by linarith))
  exact (by simpa using norm_add_le (u - v) v : ‖u‖ ≤ ‖u - v‖ + ‖v‖).trans (add_le_add hnorm le_rfl)

section BasicLyapunov
variable {V : Type*} [Fintype V] {p m r : ℕ}

/-- Quadratic Lyapunov energy `a_k = (γ / 2) ‖y - y^*‖² + (1 / (2γ)) ‖λ - λ^*‖² +
(1 / (2γ)) ‖μ - μ^*‖²` (`Arxiv_after_final_submission.tex:1451`). -/
noncomputable def dcLyapunov (γ : ℝ) (yStar lamStar : NetworkSpace V (p + m))
    (muStar : NetworkSpace V r) (y lam : NetworkSpace V (p + m)) (mu : NetworkSpace V r) : ℝ :=
  (γ / 2) * ‖y - yStar‖ ^ 2 + (1 / (2 * γ)) * ‖lam - lamStar‖ ^ 2 +
    (1 / (2 * γ)) * ‖mu - muStar‖ ^ 2

/-- Definitional unfolding of `dcLyapunov`. -/
theorem dcLyapunov_def (γ : ℝ) (yStar lamStar : NetworkSpace V (p + m))
    (muStar : NetworkSpace V r) (y lam : NetworkSpace V (p + m)) (mu : NetworkSpace V r) :
    dcLyapunov γ yStar lamStar muStar y lam mu = (γ / 2) * ‖y - yStar‖ ^ 2 +
      (1 / (2 * γ)) * ‖lam - lamStar‖ ^ 2 + (1 / (2 * γ)) * ‖mu - muStar‖ ^ 2 := by rfl

@[simp, grind =]
theorem dcLyapunov_self (γ : ℝ) (yStar lamStar : NetworkSpace V (p + m))
    (muStar : NetworkSpace V r) :
    dcLyapunov γ yStar lamStar muStar yStar lamStar muStar = 0 := by simp [dcLyapunov_def]

/-- Nonnegativity of `dcLyapunov` when `0 ≤ γ`. -/
theorem dcLyapunov_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (yStar lamStar : NetworkSpace V (p + m))
    (muStar : NetworkSpace V r) (y lam : NetworkSpace V (p + m)) (mu : NetworkSpace V r) :
    0 ≤ dcLyapunov γ yStar lamStar muStar y lam mu := by rw [dcLyapunov_def]; positivity

end BasicLyapunov

section StepAndBounded

variable {V : Type*} [Fintype V] {p m r : ℕ}
  {fTilde : V → AgentSpace p → ℝ} {X : V → Set (AgentSpace p)}
  {A : V → (AgentSpace (p + m) →L[ℝ] AgentSpace r)} {b : V → AgentSpace r}
  {γ : ℝ} {ε : ℕ → ℝ} {x y lam : ℕ → NetworkSpace V (p + m)} {mu : ℕ → NetworkSpace V r}
  {xStar yStar lamStar : NetworkSpace V (p + m)} {muStar : NetworkSpace V r}

/-- Primal `x`-subproblem objective difference inequality along an `IsDcDistAdmmRun`. -/
theorem admm_x_obj_diff_le (hprob : StandingConvexProblem fTilde X)
    (hsad : IsDcSaddlePoint fTilde X A b xStar yStar lamStar muStar)
    (hrun : IsDcDistAdmmRun fTilde X A b γ ε x y lam mu) (k : ℕ) :
    networkFiniteObj fTilde (x (k + 1)) - networkFiniteObj fTilde xStar ≤
      ⟪lam (k + 1), xStar - x (k + 1)⟫_ℝ + γ * ⟪xStar - x (k + 1), y (k + 1) - y k⟫_ℝ +
        ⟪mu (k + 1), toNetwork b - blockDiag A (x (k + 1))⟫_ℝ := by
  obtain ⟨_, _, hAx, _, _, _, hxStar_mem, _⟩ := isDcSaddlePoint_props hsad
  have hsum : networkFiniteObj fTilde (x (k + 1)) - networkFiniteObj fTilde xStar ≤
      ∑ i : V, ⟪lam (k + 1) i + γ • (y (k + 1) i - y k i) +
        (A i).adjoint (mu (k + 1) i), xStar i - x (k + 1) i⟫_ℝ := by
    rw [networkFiniteObj_apply, networkFiniteObj_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := isDcDistAdmmRun_x_subgrad_ineq hprob hrun k i
      (mem_productConstraintSet_iff.mp hxStar_mem i)
    rw [inner_neg_left] at hi; linarith
  have h1 : ∑ i : V, ⟪lam (k + 1) i, xStar i - x (k + 1) i⟫_ℝ =
      ⟪lam (k + 1), xStar - x (k + 1)⟫_ℝ := by
    rw [network_inner_eq_sum]; rfl
  have h2 : ∑ i : V, ⟪γ • (y (k + 1) i - y k i), xStar i - x (k + 1) i⟫_ℝ =
      γ * ⟪xStar - x (k + 1), y (k + 1) - y k⟫_ℝ := by
    simp_rw [real_inner_smul_left, ← Finset.mul_sum]; congr 1; rw [real_inner_comm,
      network_inner_eq_sum]; rfl
  have h3 : ∑ i : V, ⟪(A i).adjoint (mu (k + 1) i), xStar i - x (k + 1) i⟫_ℝ =
      ⟪mu (k + 1), toNetwork b - blockDiag A (x (k + 1))⟫_ℝ := by
    simp_rw [ContinuousLinearMap.adjoint_inner_left]; rw [← hAx, network_inner_eq_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [PiLp.sub_apply, map_sub, blockDiag_apply]
  simp_rw [inner_add_left, Finset.sum_add_distrib] at hsum; linarith

/-- Consensus-indicator monotonicity along `exactYOpt` and `consensusError`. -/
theorem lambar_y_consensus_mono
    (hsad : IsDcSaddlePoint fTilde X A b xStar yStar lamStar muStar)
    (hrun : IsDcDistAdmmRun fTilde X A b γ ε x y lam mu) (k : ℕ) :
    0 ≤ ⟪lam (k + 1), y (k + 1) - yStar⟫_ℝ +
      ⟪consensusError γ (x (k + 1)) (lam k) (y (k + 1)),
        lam (k + 1) - γ • (exactYOpt γ (x (k + 1)) (lam k) - yStar)⟫_ℝ := by
  set ybar := exactYOpt γ (x (k + 1)) (lam k)
  set e1 := consensusError γ (x (k + 1)) (lam k) (y (k + 1))
  set lambar := dcDualUpdate γ (x (k + 1)) ybar (lam k)
  have h := TauCeti.add_le_of_mem_subdifferential (innerₗ (NetworkSpace V (p + m)))
    (dcDualUpdate_exactYOpt_mem_subdiff_consensusZero hrun.gamma_pos.ne' (x (k + 1)) (lam k)) yStar
  rw [epsConsensusIndicator_of_mem (exactYOpt_mem_epsConsensusSet le_rfl γ (x (k + 1)) (lam k)),
    epsConsensusIndicator_of_mem hsad.y_mem, zero_add, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h
  change ⟪yStar - ybar, lambar⟫_ℝ ≤ 0 at h
  rw [real_inner_comm, show yStar - ybar = -(ybar - yStar) by abel, inner_neg_right] at h
  have hlam_e : lambar = lam (k + 1) - γ • e1 := by
    dsimp [lambar, e1]; rw [hrun.lam_update k, dcDualUpdate_def, dcDualUpdate_def,
      consensusError_def]
    module
  have hy_e : ybar - yStar = (y (k + 1) - yStar) + e1 := by
    dsimp [e1]; rw [consensusError_def]; abel
  rw [hlam_e, inner_sub_left, real_inner_smul_left, hy_e, inner_add_right,
    show ⟪lam (k + 1), e1⟫_ℝ = ⟪e1, lam (k + 1)⟫_ℝ from real_inner_comm _ _, ← hy_e] at h
  rw [inner_sub_right e1, real_inner_smul_right]; linarith

/-- Four-point Lyapunov difference identity for arbitrary dual probes `(lam', mu')`. -/
theorem four_point_lyapunov_comb (hγ : γ ≠ 0) (k : ℕ)
    (hlam_eq : lam (k + 1) - lam k = γ • (x (k + 1) - y (k + 1)))
    (x₀ lam' : NetworkSpace V (p + m)) (mu' : NetworkSpace V r) :
    (1 / γ) * ⟪lam' - lam (k + 1), lam (k + 1) - lam k⟫_ℝ +
        (1 / γ) * ⟪mu' - mu (k + 1), mu (k + 1) - mu k⟫_ℝ +
        γ * ⟪x₀ - x (k + 1), y (k + 1) - y k⟫_ℝ =
      dcLyapunov γ x₀ lam' mu' (y k) (lam k) (mu k) -
        (dcLyapunov γ x₀ lam' mu' (y (k + 1)) (lam (k + 1)) (mu (k + 1)) +
          (γ / 2) * ‖x (k + 1) - y k‖ ^ 2 + (1 / (2 * γ)) * ‖mu (k + 1) - mu k‖ ^ 2) := by
  have h4lam := four_point_inner_identity lam' (lam (k + 1)) (lam (k + 1)) (lam k)
  have h4mu := four_point_inner_identity mu' (mu (k + 1)) (mu (k + 1)) (mu k)
  have h4y := four_point_inner_identity x₀ (x (k + 1)) (y (k + 1)) (y k)
  simp only [sub_self, norm_zero, zero_pow two_ne_zero, zero_sub, norm_sub_rev lam',
    norm_sub_rev mu', norm_sub_rev x₀] at h4lam h4mu h4y
  have hnorm_sq : ‖lam (k + 1) - lam k‖ ^ 2 = γ ^ 2 * ‖x (k + 1) - y (k + 1)‖ ^ 2 := by
    rw [hlam_eq, ← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq]; ring
  rw [h4lam, h4mu, h4y, hnorm_sq, dcLyapunov_def, dcLyapunov_def]; field_simp [hγ]; ring

/-- One-step Lyapunov inequality (`\label{eq:for_seq_convg}`,
`Arxiv_after_final_submission.tex:1402-1443`) for arbitrary `(p, m, r)`, `A`, `b`, `mu`. -/
theorem dc_step_lyapunov_le (hprob : StandingConvexProblem fTilde X)
    (hsad : IsDcSaddlePoint fTilde X A b xStar yStar lamStar muStar)
    (hrun : IsDcDistAdmmRun fTilde X A b γ ε x y lam mu) (k : ℕ) :
    dcLyapunov γ xStar lamStar muStar (y (k + 1)) (lam (k + 1)) (mu (k + 1)) +
        (γ / 2) * ‖x (k + 1) - y k‖ ^ 2 + (1 / (2 * γ)) * ‖mu (k + 1) - mu k‖ ^ 2 ≤
      dcLyapunov γ xStar lamStar muStar (y k) (lam k) (mu k) +
        ⟪consensusError γ (x (k + 1)) (lam k) (y (k + 1)), lam (k + 1) - lamStar⟫_ℝ -
        γ * ⟪consensusError γ (x (k + 1)) (lam k) (y (k + 1)),
            exactYOpt γ (x (k + 1)) (lam k) - yStar⟫_ℝ := by
  obtain ⟨hxy, _, _, _, hlam_sad, _, _, _⟩ := isDcSaddlePoint_props hsad
  have hγ := hrun.gamma_pos; have hx_up := admm_x_obj_diff_le hprob hsad hrun k
  have hx_sad := isDcSaddlePoint_subgrad_ineq hsad (mem_productConstraintSet_iff.mpr fun i ↦
    ((isDcXUpdate_def _ _ _ _ _ _ _ _ _).mp (hrun.x_update k i)).1)
  have hy_mono1 := lambar_y_consensus_mono hsad hrun k
  set ybar := exactYOpt γ (x (k + 1)) (lam k)
  set e1 := consensusError γ (x (k + 1)) (lam k) (y (k + 1))
  have hy_mono2 : ⟪lamStar, ybar - yStar⟫_ℝ ≤ 0 := by
    have h := TauCeti.add_le_of_mem_subdifferential (innerₗ (NetworkSpace V (p + m))) hlam_sad ybar
    rw [epsConsensusIndicator_of_mem hsad.y_mem,
      epsConsensusIndicator_of_mem (exactYOpt_mem_epsConsensusSet le_rfl γ (x (k + 1)) (lam k)),
      zero_add, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h
    change ⟪ybar - yStar, lamStar⟫_ℝ ≤ 0 at h; rwa [real_inner_comm] at h
  have hy_split : ⟪lamStar, ybar - yStar⟫_ℝ = ⟪lamStar, y (k + 1) - yStar⟫_ℝ + ⟪e1, lamStar⟫_ℝ := by
    rw [show ybar - yStar = (y (k + 1) - yStar) + e1 by dsimp [e1]; rw [consensusError_def]; abel,
      inner_add_right, real_inner_comm lamStar e1]
  have hlam_eq : lam (k + 1) - lam k = γ • (x (k + 1) - y (k + 1)) := by
    rw [hrun.lam_update k, dcDualUpdate_def]; abel
  have hlam_comb : ⟪lamStar, x (k + 1) - xStar⟫_ℝ + ⟪lam (k + 1), xStar - x (k + 1)⟫_ℝ +
      ⟪lam (k + 1), y (k + 1) - yStar⟫_ℝ - ⟪lamStar, y (k + 1) - yStar⟫_ℝ =
      (1 / γ) * ⟪lamStar - lam (k + 1), lam (k + 1) - lam k⟫_ℝ := by
    have ha : ⟪lamStar, x (k + 1) - xStar⟫_ℝ - ⟪lamStar, y (k + 1) - yStar⟫_ℝ =
        ⟪lamStar, x (k + 1) - y (k + 1)⟫_ℝ := by rw [← hxy, ← inner_sub_right]; congr 1; abel
    have hb : ⟪lam (k + 1), xStar - x (k + 1)⟫_ℝ + ⟪lam (k + 1), y (k + 1) - yStar⟫_ℝ =
        -⟪lam (k + 1), x (k + 1) - y (k + 1)⟫_ℝ := by
      rw [← hxy, ← inner_add_right, show xStar - x (k + 1) + (y (k + 1) - xStar) =
        -(x (k + 1) - y (k + 1)) by abel, inner_neg_right]
    have hc : ⟪lamStar, x (k + 1) - y (k + 1)⟫_ℝ - ⟪lam (k + 1), x (k + 1) - y (k + 1)⟫_ℝ =
        (1 / γ) * ⟪lamStar - lam (k + 1), lam (k + 1) - lam k⟫_ℝ := by
      rw [← inner_sub_left, hlam_eq, real_inner_smul_right]; field_simp [hγ.ne']
    linarith
  have hmu_comb : ⟪muStar, blockDiag A (x (k + 1)) - toNetwork b⟫_ℝ +
      ⟪mu (k + 1), toNetwork b - blockDiag A (x (k + 1))⟫_ℝ =
      (1 / γ) * ⟪muStar - mu (k + 1), mu (k + 1) - mu k⟫_ℝ := by
    rw [show toNetwork b - blockDiag A (x (k + 1)) = -(blockDiag A (x (k + 1)) - toNetwork b) by
      abel, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left,
      show mu (k + 1) - mu k = γ • (blockDiag A (x (k + 1)) - toNetwork b) by
        rw [hrun.mu_update k, dcMuUpdateNet_def]; abel, real_inner_smul_right]; field_simp [hγ.ne']
  have herr_eq : ⟪e1, lam (k + 1) - γ • (ybar - yStar)⟫_ℝ - ⟪e1, lamStar⟫_ℝ =
      ⟪e1, lam (k + 1) - lamStar⟫_ℝ - γ * ⟪e1, ybar - yStar⟫_ℝ := by
    simp only [inner_sub_right, real_inner_smul_right]; ring
  have hcomb : 0 ≤ (1 / γ) * ⟪lamStar - lam (k + 1), lam (k + 1) - lam k⟫_ℝ +
      (1 / γ) * ⟪muStar - mu (k + 1), mu (k + 1) - mu k⟫_ℝ +
      γ * ⟪xStar - x (k + 1), y (k + 1) - y k⟫_ℝ +
      ⟪e1, lam (k + 1) - lamStar⟫_ℝ - γ * ⟪e1, ybar - yStar⟫_ℝ := by linarith
  rw [four_point_lyapunov_comb hγ.ne' k hlam_eq xStar lamStar muStar] at hcomb; linarith

/-- Under Assumptions 2–4 and `Summable ε` (for arbitrary `p, m, r ≥ 0`), the primal iterates
`x (k + 1) i` remain uniformly bounded in norm. -/
theorem norm_x_bounded_of_summable (hprob : StandingConvexProblem fTilde X)
    (hsad : IsDcSaddlePoint fTilde X A b xStar yStar lamStar muStar)
    (hrun : IsDcDistAdmmRun fTilde X A b γ ε x y lam mu) (hsum₁ : Summable ε) :
    ∃ B_x : ℝ, ∀ (k : ℕ) (i : V), ‖x (k + 1) i‖ ≤ B_x := by
  have hγ := hrun.gamma_pos
  obtain ⟨hxy, _, _, _, _, _, _, _⟩ := isDcSaddlePoint_props hsad
  let a : ℕ → ℝ := fun k ↦ dcLyapunov γ xStar lamStar muStar (y k) (lam k) (mu k)
  let c : ℕ → ℝ := fun k ↦ 2 * Real.sqrt (2 * γ * Fintype.card V) * ε (k + 1)
  have ha_nn : ∀ k : ℕ, 0 ≤ a k := fun k ↦ dcLyapunov_nonneg hγ.le _ _ _ _ _ _
  have hc_nn : ∀ k : ℕ, 0 ≤ c k := fun k ↦ mul_nonneg (by positivity) (hrun.eps_pos (k + 1)).le
  have hstep_c : ∀ k : ℕ,
      a (k + 1) + (γ / 2) * ‖x (k + 1) - y k‖ ^ 2 ≤ a k + c k * Real.sqrt (a (k + 1)) := by
    intro k
    have hstep := dc_step_lyapunov_le hprob hsad hrun k
    set e1 := consensusError γ (x (k + 1)) (lam k) (y (k + 1))
    have hy_eq : exactYOpt γ (x (k + 1)) (lam k) - yStar = (y (k + 1) - xStar) + e1 := by
      dsimp [e1]; rw [← hxy, consensusError_def]; abel
    have herr_y : -γ * ⟪e1, exactYOpt γ (x (k + 1)) (lam k) - yStar⟫_ℝ ≤
        γ * ‖e1‖ * ‖y (k + 1) - xStar‖ := by
      rw [hy_eq, inner_add_right, real_inner_self_eq_norm_sq]
      have hcs : -⟪e1, y (k + 1) - xStar⟫_ℝ ≤ ‖e1‖ * ‖y (k + 1) - xStar‖ := by
        rw [← inner_neg_left]; exact (real_inner_le_norm _ _).trans_eq (by rw [norm_neg])
      nlinarith [hγ.le, sq_nonneg ‖e1‖]
    have ha1 : a (k + 1) = (γ / 2) * ‖y (k + 1) - xStar‖ ^ 2 + (1 / (2 * γ)) *
        ‖lam (k + 1) - lamStar‖ ^ 2 + (1 / (2 * γ)) * ‖mu (k + 1) - muStar‖ ^ 2 :=
      dcLyapunov_def _ _ _ _ _ _ _
    have hpy : 0 ≤ (γ / 2) * ‖y (k + 1) - xStar‖ ^ 2 := by positivity
    have hpl : 0 ≤ (1 / (2 * γ)) * ‖lam (k + 1) - lamStar‖ ^ 2 := by positivity
    have hpm : 0 ≤ (1 / (2 * γ)) * ‖mu (k + 1) - muStar‖ ^ 2 := by positivity
    have hrt : ∀ {t : ℝ}, 0 ≤ t → t ^ 2 ≤ 2 * γ * a (k + 1) →
        t ≤ Real.sqrt (2 * γ) * Real.sqrt (a (k + 1)) := fun {t} ht hsq ↦ by
      rw [← Real.sqrt_sq ht, ← Real.sqrt_mul (by positivity)]; exact Real.sqrt_le_sqrt hsq
    have hlam_bd := hrt (norm_nonneg _) (by
      rw [show ‖lam (k + 1) - lamStar‖ ^ 2 = (2 * γ) * ((1 / (2 * γ)) *
        ‖lam (k + 1) - lamStar‖ ^ 2) by field_simp [hγ.ne']]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have hy_bd := hrt (mul_nonneg hγ.le (norm_nonneg _)) (by
      rw [show (γ * ‖y (k + 1) - xStar‖) ^ 2 = (2 * γ) * ((γ / 2) *
        ‖y (k + 1) - xStar‖ ^ 2) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have hcomb : ‖e1‖ * ‖lam (k + 1) - lamStar‖ + γ * ‖e1‖ * ‖y (k + 1) - xStar‖ ≤
        c k * Real.sqrt (a (k + 1)) := by
      rw [mul_assoc γ, mul_left_comm γ ‖e1‖, ← mul_add]
      have hsum_bd : ‖lam (k + 1) - lamStar‖ + γ * ‖y (k + 1) - xStar‖ ≤
          2 * Real.sqrt (2 * γ) * Real.sqrt (a (k + 1)) := by linarith
      exact (mul_le_mul (norm_consensusError_le (hrun.y_update k)) hsum_bd (by positivity)
        (mul_nonneg (Real.sqrt_nonneg _) (hrun.eps_pos (k + 1)).le)).trans_eq
        (by dsimp [c]; rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * γ)]; ring)
    linarith [real_inner_le_norm e1 (lam (k + 1) - lamStar),
      show 0 ≤ (1 / (2 * γ)) * ‖mu (k + 1) - mu k‖ ^ 2 by positivity]
  have hsqrt_step : ∀ k : ℕ, Real.sqrt (a (k + 1)) ≤ Real.sqrt (a k) + c k := fun k ↦ by
    have hle : Real.sqrt (a (k + 1)) ^ 2 ≤ Real.sqrt (a k) ^ 2 + c k * Real.sqrt (a (k + 1)) := by
      rw [Real.sq_sqrt (ha_nn (k + 1)), Real.sq_sqrt (ha_nn k)]
      linarith [hstep_c k, show 0 ≤ (γ / 2) * ‖x (k + 1) - y k‖ ^ 2 by positivity]
    have hroot := Real.sqrt_le_sqrt
      (by nlinarith [mul_nonneg (hc_nn k) (Real.sqrt_nonneg (a k))] :
        (Real.sqrt (a (k + 1)) - c k / 2) ^ 2 ≤ (Real.sqrt (a k) + c k / 2) ^ 2)
    rw [Real.sqrt_sq_eq_abs,
      Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (div_nonneg (hc_nn k) zero_le_two))] at hroot
    linarith [le_abs_self (Real.sqrt (a (k + 1)) - c k / 2)]
  have hc_sum : Summable c := ((summable_nat_add_iff 1).mpr hsum₁).mul_left _
  set R_L : ℝ := Real.sqrt (a 0) + ∑' j : ℕ, c j
  have hR_nn : 0 ≤ R_L := add_nonneg (Real.sqrt_nonneg _) (tsum_nonneg hc_nn)
  have hsqrt_bd : ∀ k : ℕ, Real.sqrt (a k) ≤ R_L := fun k ↦ by
    have hind : ∀ k : ℕ, Real.sqrt (a k) ≤ Real.sqrt (a 0) + ∑ j ∈ Finset.range k, c j :=
        fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ]; linarith [hsqrt_step k]
    exact (hind k).trans (add_le_add le_rfl (hc_sum.sum_le_tsum (Finset.range k) fun j _ ↦
      hc_nn j))
  have ha_bd : ∀ k : ℕ, a k ≤ R_L ^ 2 := fun k ↦ by
    rw [← Real.sq_sqrt (ha_nn k)]
    exact sq_le_sq' (by linarith [Real.sqrt_nonneg (a k), hR_nn]) (hsqrt_bd k)
  refine ⟨Real.sqrt ((2 * R_L ^ 2) / (γ / 2)) + Real.sqrt (R_L ^ 2 / (γ / 2)) +
    ‖xStar‖, fun k i ↦ ?_⟩
  have hck_le : c k ≤ R_L :=
    (hc_sum.le_tsum k fun j _ ↦ hc_nn j).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))
  have hxy_sq : (γ / 2) * ‖x (k + 1) - y k‖ ^ 2 ≤ 2 * R_L ^ 2 := by
    have := mul_le_mul hck_le (hsqrt_bd (k + 1)) (Real.sqrt_nonneg _) hR_nn
    linarith [hstep_c k, ha_bd k, ha_nn (k + 1)]
  have hy_sq : (γ / 2) * ‖y k - xStar‖ ^ 2 ≤ R_L ^ 2 := by
    have hly : dcLyapunov γ xStar lamStar muStar (y k) (lam k) (mu k) ≤ R_L ^ 2 := ha_bd k
    rw [dcLyapunov_def] at hly
    linarith [show 0 ≤ (1 / (2 * γ)) * ‖lam k - lamStar‖ ^ 2 by positivity,
      show 0 ≤ (1 / (2 * γ)) * ‖mu k - muStar‖ ^ 2 by positivity]
  exact (norm_agent_le_network (x (k + 1)) i).trans ((norm_sub_le_of_mul_sq (half_pos hγ)
    hxy_sq).trans ((add_le_add le_rfl (norm_sub_le_of_mul_sq (half_pos hγ) hy_sq)).trans_eq
    (add_assoc _ _ _).symm))

end StepAndBounded

end LyapunovStep

end Papers.arxiv_2003_13742
