module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad M. Baharloo, Jalal Arabneydi, and
   Amir G. Aghdam, "Near-Optimal Control Strategy in Leader-Follower Networks: A Case Study for
   Linear Quadratic Mean-Field Teams", arXiv:2012.00260 (v1), https://arxiv.org/abs/2012.00260.
   Original paper copyright (c) 2020 Mohammad M. Baharloo, Jalal Arabneydi, and Amir G. Aghdam,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Probability.LinearQuadraticGaussian.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Leader-Follower Mean-Field Team Model, Information Structure, and Cost Functional

Formalization of Section II and Section III system matrices and
positivity assumptions of Baharloo, Arabneydi, and Aghdam,
*Near-Optimal Control Strategy in Leader-Follower Networks: A Case Study for Linear Quadratic
Mean-Field Teams* (`arXiv:2012.00260v1`).

## Main declarations

- **System & cost matrices**: `Papers.arxiv_2012_00260.LeaderFollowerModel`,
  `LeaderFollowerModel.barA`, `LeaderFollowerModel.barB`, `LeaderFollowerModel.barQ`,
  `LeaderFollowerModel.barR`, `LeaderFollowerModel.IsSymmetricCost`,
  `LeaderFollowerModel.SatisfiesPosAssump`, `LeaderFollowerModel.IsLeaderless`.
- **Communication graph**: `Papers.arxiv_2012_00260.leaderFollowerStarGraph`,
  `Papers.arxiv_2012_00260.connected_leaderFollowerStarGraph`,
  `Papers.arxiv_2012_00260.ncard_edgeSet_leaderFollowerStarGraph`,
  `Papers.arxiv_2012_00260.le_ncard_edgeSet_of_connected`.
- **Primitive random variables & noise assumptions**: `Papers.arxiv_2012_00260.PrimitiveVars`,
  `Papers.arxiv_2012_00260.PrimIdx`, `PrimitiveVars.family`,
  `Papers.arxiv_2012_00260.IsPrimitiveIndep`,
  `Papers.arxiv_2012_00260.SatisfiesNoiseAssump`.
- **Dynamics, strategies, cost, and Problem 1**: `Papers.arxiv_2012_00260.leaderRollout`,
  `Papers.arxiv_2012_00260.followerRollout`, `Papers.arxiv_2012_00260.DecentralizedStrategy`,
  `Papers.arxiv_2012_00260.MemorylessStrategy`, `MemorylessStrategy.toDecentralized`,
  `Papers.arxiv_2012_00260.closedLoopLeaderState`,
  `Papers.arxiv_2012_00260.closedLoopFollowerState`,
  `Papers.arxiv_2012_00260.closedLoopLeaderControl`,
  `Papers.arxiv_2012_00260.closedLoopFollowerControl`,
  `Papers.arxiv_2012_00260.state_eq_sysRollout_of_step`,
  `Papers.arxiv_2012_00260.IsAdmissibleStrategy`, `Papers.arxiv_2012_00260.stageCost`,
  `Papers.arxiv_2012_00260.processTeamCost`, `Papers.arxiv_2012_00260.teamCost`,
  `Papers.arxiv_2012_00260.IsEpsOptimalStrategyFamily`.

## Source correspondence

- `Finalextended.tex` (`arXiv:2012.00260v1`), Section II:
  - `\label{eq:dynamics-leader}`, `\label{eq:dynamics-followers}`: `leaderRollout`,
    `followerRollout`, `closedLoopLeaderState`, `closedLoopFollowerState`.
  - `\label{eq:leader-inf. structre}`, `\label{eq:follower-inf. structre}`: `DecentralizedStrategy`,
    `MemorylessStrategy`, `MemorylessStrategy.toDecentralized`.
  - Remark 1: `leaderFollowerStarGraph`, `connected_leaderFollowerStarGraph`,
    `ncard_edgeSet_leaderFollowerStarGraph`, `le_ncard_edgeSet_of_connected`.
  - `\label{eq:per-step}`, `\label{remark:leaderless}`: `stageCost`,
    `processTeamCost`, `teamCost`, `IsEpsOptimalStrategyFamily`, `LeaderFollowerModel.IsLeaderless`.
- Section III:
  - `\label{assump:positive}`, `\label{assump:noise}`: `LeaderFollowerModel.barA`,
    `LeaderFollowerModel.barB`, `LeaderFollowerModel.barQ`, `LeaderFollowerModel.barR`,
    `LeaderFollowerModel.SatisfiesPosAssump`, `SatisfiesNoiseAssump`.

## Formalization Notes

None.
-/

@[expose] public section
open scoped Matrix
namespace Papers.arxiv_2012_00260
open ProbabilityTheory

/-! ### Section 1: System and cost matrices -/
section SystemModel
/-- Discrete-time finite-horizon linear-quadratic leader-follower mean-field team model parameters
over state index type `dx` and control index type `du`, indexed by `t : ℕ`. -/
@[ext]
structure LeaderFollowerModel (dx du : Type*) where
  /-- Leader autonomous state transition matrix $A^0_t$. -/
  a0 : ℕ → Matrix dx dx ℝ
  /-- Leader control input matrix $B^0_t$. -/
  b0 : ℕ → Matrix dx du ℝ
  /-- Mean-field coupling matrix $D^0_t$ in the leader dynamics. -/
  d0 : ℕ → Matrix dx dx ℝ
  /-- Follower individual state transition matrix $A_t$. -/
  a : ℕ → Matrix dx dx ℝ
  /-- Follower control input matrix $B_t$. -/
  b : ℕ → Matrix dx du ℝ
  /-- Mean-field coupling matrix $D_t$ in the follower dynamics. -/
  d : ℕ → Matrix dx dx ℝ
  /-- Leader-state coupling matrix $E_t$ in the follower dynamics. -/
  e : ℕ → Matrix dx dx ℝ
  /-- Leader quadratic state cost matrix $Q^0_t$. -/
  q0 : ℕ → Matrix dx dx ℝ
  /-- Quadratic penalty matrix $F_t$ on $\bar{x}_t - x^0_t$. -/
  f : ℕ → Matrix dx dx ℝ
  /-- Leader quadratic control cost matrix $R^0_t$. -/
  r0 : ℕ → Matrix du du ℝ
  /-- Follower individual quadratic state cost matrix $Q_t$. -/
  q : ℕ → Matrix dx dx ℝ
  /-- Follower-leader tracking quadratic penalty matrix $P_t$. -/
  p : ℕ → Matrix dx dx ℝ
  /-- Follower quadratic control cost matrix $R_t$. -/
  r : ℕ → Matrix du du ℝ
  /-- Inter-follower consensus quadratic penalty matrix $H_t$. -/
  h : ℕ → Matrix dx dx ℝ

variable {dx du : Type*}

/-- Aggregate state transition block matrix $\bar{A}_t$ for $(x^0_t, \bar{x}_t)$. -/
def LeaderFollowerModel.barA (M : LeaderFollowerModel dx du) (t : ℕ) :
    Matrix (dx ⊕ dx) (dx ⊕ dx) ℝ := Matrix.fromBlocks (M.a0 t) (M.d0 t) (M.e t) (M.a t + M.d t)
/-- Definitional formula for `LeaderFollowerModel.barA`. -/
lemma LeaderFollowerModel.barA_def (M : LeaderFollowerModel dx du) (t : ℕ) :
    M.barA t = Matrix.fromBlocks (M.a0 t) (M.d0 t) (M.e t) (M.a t + M.d t) := rfl
/-- Aggregate control input block matrix $\bar{B}_t$ for $(u^0_t, \bar{u}_t)$. -/
def LeaderFollowerModel.barB (M : LeaderFollowerModel dx du) (t : ℕ) :
    Matrix (dx ⊕ dx) (du ⊕ du) ℝ := Matrix.fromBlocks (M.b0 t) 0 0 (M.b t)
/-- Definitional formula for `LeaderFollowerModel.barB`. -/
lemma LeaderFollowerModel.barB_def (M : LeaderFollowerModel dx du) (t : ℕ) :
    M.barB t = Matrix.fromBlocks (M.b0 t) 0 0 (M.b t) := rfl
/-- Aggregate state cost block matrix $\bar{Q}_t$ for $(x^0_t, \bar{x}_t)$. -/
def LeaderFollowerModel.barQ (M : LeaderFollowerModel dx du) (t : ℕ) :
    Matrix (dx ⊕ dx) (dx ⊕ dx) ℝ :=
  Matrix.fromBlocks (M.q0 t + M.p t + M.f t) (-M.p t - M.f t) (-M.p t - M.f t)
    (M.q t + M.p t + M.f t)
/-- Definitional formula for `LeaderFollowerModel.barQ`. -/
lemma LeaderFollowerModel.barQ_def (M : LeaderFollowerModel dx du) (t : ℕ) :
    M.barQ t = Matrix.fromBlocks (M.q0 t + M.p t + M.f t) (-M.p t - M.f t) (-M.p t - M.f t)
      (M.q t + M.p t + M.f t) := rfl
/-- Aggregate control cost block matrix $\bar{R}_t$ for $(u^0_t, \bar{u}_t)$. -/
def LeaderFollowerModel.barR (M : LeaderFollowerModel dx du) (t : ℕ) :
    Matrix (du ⊕ du) (du ⊕ du) ℝ := Matrix.fromBlocks (M.r0 t) 0 0 (M.r t)
/-- Definitional formula for `LeaderFollowerModel.barR`. -/
lemma LeaderFollowerModel.barR_def (M : LeaderFollowerModel dx du) (t : ℕ) :
    M.barR t = Matrix.fromBlocks (M.r0 t) 0 0 (M.r t) := rfl

/-- Symmetry predicate for all seven cost matrices at every active time `t ∈ Finset.Icc 1 T`. -/
def LeaderFollowerModel.IsSymmetricCost (M : LeaderFollowerModel dx du) (T : ℕ) : Prop :=
  ∀ t ∈ Finset.Icc 1 T, (M.q0 t).IsSymm ∧ (M.f t).IsSymm ∧ (M.r0 t).IsSymm ∧
    (M.q t).IsSymm ∧ (M.p t).IsSymm ∧ (M.r t).IsSymm ∧ (M.h t).IsSymm
/-- Definitional unfolding of `LeaderFollowerModel.IsSymmetricCost`. -/
lemma LeaderFollowerModel.isSymmetricCost_def (M : LeaderFollowerModel dx du) (T : ℕ) :
    M.IsSymmetricCost T = (∀ t ∈ Finset.Icc 1 T, (M.q0 t).IsSymm ∧ (M.f t).IsSymm ∧
      (M.r0 t).IsSymm ∧ (M.q t).IsSymm ∧ (M.p t).IsSymm ∧ (M.r t).IsSymm ∧ (M.h t).IsSymm) := rfl
/-- Characterization of `LeaderFollowerModel.IsSymmetricCost`. -/
@[simp, grind =] lemma LeaderFollowerModel.isSymmetricCost_iff (M : LeaderFollowerModel dx du)
    (T : ℕ) : M.IsSymmetricCost T ↔ ∀ t ∈ Finset.Icc 1 T, (M.q0 t).IsSymm ∧ (M.f t).IsSymm ∧
      (M.r0 t).IsSymm ∧ (M.q t).IsSymm ∧ (M.p t).IsSymm ∧ (M.r t).IsSymm ∧ (M.h t).IsSymm :=
  Iff.rfl

/-- Symmetry of the aggregate state cost matrix `M.barQ t` under `M.IsSymmetricCost T`. -/
theorem LeaderFollowerModel.isSymm_barQ (M : LeaderFollowerModel dx du) {T t : ℕ}
    (hSymm : M.IsSymmetricCost T) (ht : t ∈ Finset.Icc 1 T) : (M.barQ t).IsSymm := by
  rcases hSymm t ht with ⟨hq0, hf, _, hq, hp, _, _⟩; rw [LeaderFollowerModel.barQ_def]
  refine Matrix.IsSymm.fromBlocks ((hq0.add hp).add hf) ?_ ((hq.add hp).add hf)
  rw [Matrix.transpose_sub, Matrix.transpose_neg, hp.eq, hf.eq]

/-- Symmetry of the aggregate control cost matrix `M.barR t` under `M.IsSymmetricCost T`. -/
theorem LeaderFollowerModel.isSymm_barR (M : LeaderFollowerModel dx du) {T t : ℕ}
    (hSymm : M.IsSymmetricCost T) (ht : t ∈ Finset.Icc 1 T) : (M.barR t).IsSymm := by
  rcases hSymm t ht with ⟨_, _, hr0, _, _, hr, _⟩; rw [LeaderFollowerModel.barR_def]
  exact Matrix.IsSymm.fromBlocks hr0 Matrix.transpose_zero hr

/-- Symmetry of `M.q t + M.p t + M.h t` under `M.IsSymmetricCost T`. -/
theorem LeaderFollowerModel.isSymm_q_add_p_add_h (M : LeaderFollowerModel dx du) {T t : ℕ}
    (hSymm : M.IsSymmetricCost T) (ht : t ∈ Finset.Icc 1 T) : (M.q t + M.p t + M.h t).IsSymm := by
  rcases hSymm t ht with ⟨_, _, _, hq, hp, _, hh⟩; exact (hq.add hp).add hh

/-- Positivity assumption on the cost matrices over `Finset.Icc 1 T`: symmetry of all cost
matrices, positive semidefiniteness of `Q_t + P_t + H_t` and `barQ_t`, and positive definiteness
of `R_t` and `R^0_t`. -/
def LeaderFollowerModel.SatisfiesPosAssump (M : LeaderFollowerModel dx du) (T : ℕ) : Prop :=
  M.IsSymmetricCost T ∧ ∀ t ∈ Finset.Icc 1 T, (M.q t + M.p t + M.h t).PosSemidef ∧
    (M.barQ t).PosSemidef ∧ (M.r t).PosDef ∧ (M.r0 t).PosDef
/-- Definitional unfolding of `LeaderFollowerModel.SatisfiesPosAssump`. -/
lemma LeaderFollowerModel.satisfiesPosAssump_def (M : LeaderFollowerModel dx du) (T : ℕ) :
    M.SatisfiesPosAssump T = (M.IsSymmetricCost T ∧ ∀ t ∈ Finset.Icc 1 T,
      (M.q t + M.p t + M.h t).PosSemidef ∧ (M.barQ t).PosSemidef ∧
        (M.r t).PosDef ∧ (M.r0 t).PosDef) := rfl
/-- Characterization of `LeaderFollowerModel.SatisfiesPosAssump`. -/
@[simp, grind =] lemma LeaderFollowerModel.satisfiesPosAssump_iff (M : LeaderFollowerModel dx du)
    (T : ℕ) : M.SatisfiesPosAssump T ↔ M.IsSymmetricCost T ∧ ∀ t ∈ Finset.Icc 1 T,
      (M.q t + M.p t + M.h t).PosSemidef ∧ (M.barQ t).PosSemidef ∧
        (M.r t).PosDef ∧ (M.r0 t).PosDef := Iff.rfl

/-- Positive definiteness of `M.barR t` for `t ∈ Finset.Icc 1 T` under `M.SatisfiesPosAssump T`. -/
theorem LeaderFollowerModel.posDef_barR [Finite du] (M : LeaderFollowerModel dx du) {T t : ℕ}
    (hPos : M.SatisfiesPosAssump T) (ht : t ∈ Finset.Icc 1 T) : (M.barR t).PosDef := by
  have := Fintype.ofFinite du
  rcases hPos.2 t ht with ⟨_, _, hr, hr0⟩
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (M.isSymm_barR hPos.1 ht)) fun v hv ↦ ?_
  rw [LeaderFollowerModel.barR_def, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
    Matrix.zero_mulVec, add_zero, zero_add]
  have hv_split : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by ext (j | j) <;> rfl
  have hdot : star v ⬝ᵥ Sum.elim (M.r0 t *ᵥ (v ∘ Sum.inl)) (M.r t *ᵥ (v ∘ Sum.inr)) =
      star (v ∘ Sum.inl) ⬝ᵥ (M.r0 t *ᵥ (v ∘ Sum.inl)) +
        star (v ∘ Sum.inr) ⬝ᵥ (M.r t *ᵥ (v ∘ Sum.inr)) := by
    rw [hv_split]
    exact Matrix.dotProduct_block (Sum.elim (star (v ∘ Sum.inl)) (star (v ∘ Sum.inr))) _
  rw [hdot]
  by_cases h1 : v ∘ Sum.inl = 0
  · have h2 : v ∘ Sum.inr ≠ 0 := fun h20 ↦ hv <| by
      ext (j | j); exacts [congrFun h1 j, congrFun h20 j]
    rw [h1, Matrix.mulVec_zero, star_zero, dotProduct_zero, zero_add]
    exact hr.dotProduct_mulVec_pos h2
  · exact lt_add_of_pos_of_le (hr0.dotProduct_mulVec_pos h1)
      (hr.posSemidef.dotProduct_mulVec_nonneg _)

/-- Leaderless specialization predicate over the horizon `Finset.Icc 1 T`: the leader control,
mean-field feedback, and quadratic state-cost matrices vanish (`B^0_t = 0`, `D^0_t = 0`,
`Q^0_t = 0`). -/
def LeaderFollowerModel.IsLeaderless (M : LeaderFollowerModel dx du) (T : ℕ) : Prop :=
  ∀ t ∈ Finset.Icc 1 T, M.b0 t = 0 ∧ M.d0 t = 0 ∧ M.q0 t = 0
/-- Definitional unfolding of `LeaderFollowerModel.IsLeaderless`. -/
lemma LeaderFollowerModel.isLeaderless_def (M : LeaderFollowerModel dx du) (T : ℕ) :
    M.IsLeaderless T = (∀ t ∈ Finset.Icc 1 T, M.b0 t = 0 ∧ M.d0 t = 0 ∧ M.q0 t = 0) := rfl
/-- Characterization of `LeaderFollowerModel.IsLeaderless`. -/
@[simp, grind =] lemma LeaderFollowerModel.isLeaderless_iff (M : LeaderFollowerModel dx du)
    (T : ℕ) :
    M.IsLeaderless T ↔ ∀ t ∈ Finset.Icc 1 T, M.b0 t = 0 ∧ M.d0 t = 0 ∧ M.q0 t = 0 := Iff.rfl

end SystemModel

/-! ### Section 2: Star communication graph and connectivity edge bound -/
section CommunicationGraph
/-- Star communication graph on `Option (Fin n)` with leader `none` and `n` followers `some i`,
having undirected edges precisely between `none` and each `some i`. -/
def leaderFollowerStarGraph (n : ℕ) : SimpleGraph (Option (Fin n)) where
  Adj u v := (u = none ∧ v.isSome) ∨ (v = none ∧ u.isSome)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp at h⟩
/-- Adjacency characterization for `leaderFollowerStarGraph`. -/
@[simp, grind =] lemma leaderFollowerStarGraph_adj (n : ℕ) (u v : Option (Fin n)) :
    (leaderFollowerStarGraph n).Adj u v ↔ (u = none ∧ v.isSome) ∨ (v = none ∧ u.isSome) := Iff.rfl
/-- For every `n : ℕ`, `leaderFollowerStarGraph n` is connected. -/
theorem connected_leaderFollowerStarGraph (n : ℕ) : (leaderFollowerStarGraph n).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨none, fun w ↦ ?_⟩
  cases w <;> [exact SimpleGraph.Reachable.refl none; exact SimpleGraph.Adj.reachable (by simp)]
/-- The star graph on `Option (Fin n)` has exactly `n` edges. -/
theorem ncard_edgeSet_leaderFollowerStarGraph (n : ℕ) :
    Nat.card (leaderFollowerStarGraph n).edgeSet = n := by
  let f : Fin n → (leaderFollowerStarGraph n).edgeSet :=
    fun i ↦ ⟨s(none, some i), by simp [SimpleGraph.mem_edgeSet]⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun i j hij ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val hij) with ⟨_, h⟩ | ⟨h, _⟩
      · exact Option.some.inj h
      · cases h
    · induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeSet, leaderFollowerStarGraph_adj] at he
      rcases he with ⟨rfl, hv⟩ | ⟨rfl, hu⟩
      · cases v <;> [simp at hv; exact ⟨_, rfl⟩]
      · cases u <;> [simp at hu; exact ⟨_, Subtype.ext Sym2.eq_swap⟩]
  rw [Nat.card_congr (Equiv.ofBijective f hf_bij).symm, Nat.card_fin]
/-- Any connected simple graph on `Option (Fin n)` has at least `n` edges. -/
theorem le_ncard_edgeSet_of_connected {n : ℕ} (G : SimpleGraph (Option (Fin n)))
    (hG : G.Connected) : n ≤ Nat.card G.edgeSet := by
  have hcard := hG.card_vert_le_card_edgeSet_add_one
  have hvert : Nat.card (Option (Fin n)) = n + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]
  omega
end CommunicationGraph

/-! ### Section 3: Primitive random variables and noise assumptions -/
section PrimitiveVariables
open MeasureTheory
/-- Collection of primitive random variables on a sample space `Ω` for one leader and `n`
followers over `dx`: initial states `x^0_1`, `x^i_1` and process noises `w^0_t`, `w^i_t`. -/
@[ext]
structure PrimitiveVars (Ω dx : Type*) (n : ℕ) where
  /-- Leader initial state $x^0_1(\omega)$. -/
  x0Init : Ω → dx → ℝ
  /-- Follower initial states $x^i_1(\omega)$ for $i \in \mathrm{Fin}\,n$. -/
  xInit : Fin n → Ω → dx → ℝ
  /-- Leader process noise $w^0_t(\omega)$ at step $t$. -/
  w0 : ℕ → Ω → dx → ℝ
  /-- Follower process noises $w^i_t(\omega)$ at step $t$ for $i \in \mathrm{Fin}\,n$. -/
  w : ℕ → Fin n → Ω → dx → ℝ
/-- Index type for the primitive random variables across the initial step and time steps
`1, ..., T`: `Sum.inl` indexes initial states (`none` for leader, `some i` for follower `i`),
and `Sum.inr (s, opt)` indexes noises at time `s.1 + 1`. -/
abbrev PrimIdx (T n : ℕ) : Type := Option (Fin n) ⊕ (Fin T × Option (Fin n))
/-- Combined family of primitive random variables indexed by `PrimIdx T n` for horizon `T`. -/
def PrimitiveVars.family {Ω dx : Type*} {n : ℕ} (prim : PrimitiveVars Ω dx n) (T : ℕ) :
    PrimIdx T n → Ω → dx → ℝ
  | Sum.inl none => prim.x0Init
  | Sum.inl (some i) => prim.xInit i
  | Sum.inr (s, none) => prim.w0 (s.1 + 1)
  | Sum.inr (s, some i) => prim.w (s.1 + 1) i
/-- Evaluation of `PrimitiveVars.family` on the leader initial state. -/
@[simp, grind =] lemma PrimitiveVars.family_inl_none {Ω dx : Type*} {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T : ℕ) : prim.family T (Sum.inl none) = prim.x0Init := rfl
/-- Evaluation of `PrimitiveVars.family` on follower `i`'s initial state. -/
@[simp, grind =] lemma PrimitiveVars.family_inl_some {Ω dx : Type*} {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T : ℕ) (i : Fin n) :
    prim.family T (Sum.inl (some i)) = prim.xInit i := rfl
/-- Evaluation of `PrimitiveVars.family` on leader noise at time `s.1 + 1`. -/
@[simp, grind =] lemma PrimitiveVars.family_inr_none {Ω dx : Type*} {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T : ℕ) (s : Fin T) :
    prim.family T (Sum.inr (s, none)) = prim.w0 (s.1 + 1) := rfl
/-- Evaluation of `PrimitiveVars.family` on follower `i`'s noise at time `s.1 + 1`. -/
@[simp, grind =] lemma PrimitiveVars.family_inr_some {Ω dx : Type*} {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T : ℕ) (s : Fin T) (i : Fin n) :
    prim.family T (Sum.inr (s, some i)) = prim.w (s.1 + 1) i := rfl

/-- Mutual independence of the primitive random variables `{x^0_1, x^i_1, w^0_t, w^i_t}` over
the horizon `t ∈ Finset.Icc 1 T`. -/
def IsPrimitiveIndep {Ω dx : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T : ℕ) : Prop := iIndepFun (prim.family T) P
/-- Definitional unfolding of `IsPrimitiveIndep`. -/
lemma isPrimitiveIndep_def {Ω dx : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T : ℕ) :
    IsPrimitiveIndep P prim T = iIndepFun (prim.family T) P := rfl
/-- Characterization of `IsPrimitiveIndep`. -/
@[simp, grind =] lemma isPrimitiveIndep_iff {Ω dx : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (prim : PrimitiveVars Ω dx n) (T : ℕ) :
    IsPrimitiveIndep P prim T ↔ iIndepFun (prim.family T) P := Iff.rfl

/-- Second-order i.i.d. noise and initial-state assumption over horizon `Finset.Icc 1 T`. -/
def SatisfiesNoiseAssump {Ω dx : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T : ℕ) (μx : dx → ℝ) (SigmaX SigmaW : Matrix dx dx ℝ) :
    Prop :=
  (∀ i j : Fin n, IdentDistrib (prim.xInit i) (prim.xInit j) P P) ∧
    (∀ i : Fin n, (∀ k : dx, MemLp (fun ω ↦ prim.xInit i ω k) 2 P) ∧
      vecMean P (prim.xInit i) = μx ∧ vecCov P (prim.xInit i) = SigmaX) ∧
    (∀ t₁ ∈ Finset.Icc 1 T, ∀ t₂ ∈ Finset.Icc 1 T, ∀ i j : Fin n,
      IdentDistrib (prim.w t₁ i) (prim.w t₂ j) P P) ∧
    (∀ t ∈ Finset.Icc 1 T, ∀ i : Fin n, (∀ k : dx, MemLp (fun ω ↦ prim.w t i ω k) 2 P) ∧
      vecMean P (prim.w t i) = 0 ∧ vecCov P (prim.w t i) = SigmaW) ∧
    (∀ k : dx, MemLp (fun ω ↦ prim.x0Init ω k) 2 P) ∧
    (∀ t ∈ Finset.Icc 1 T,
      (∀ k : dx, MemLp (fun ω ↦ prim.w0 t ω k) 2 P) ∧ vecMean P (prim.w0 t) = 0)
/-- Definitional unfolding of `SatisfiesNoiseAssump`. -/
lemma satisfiesNoiseAssump_def {Ω dx : Type*} [MeasurableSpace Ω] (P : Measure Ω) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T : ℕ) (μx : dx → ℝ) (SigmaX SigmaW : Matrix dx dx ℝ) :
    SatisfiesNoiseAssump P prim T μx SigmaX SigmaW =
      ((∀ i j : Fin n, IdentDistrib (prim.xInit i) (prim.xInit j) P P) ∧
        (∀ i : Fin n, (∀ k : dx, MemLp (fun ω ↦ prim.xInit i ω k) 2 P) ∧
          vecMean P (prim.xInit i) = μx ∧ vecCov P (prim.xInit i) = SigmaX) ∧
        (∀ t₁ ∈ Finset.Icc 1 T, ∀ t₂ ∈ Finset.Icc 1 T, ∀ i j : Fin n,
          IdentDistrib (prim.w t₁ i) (prim.w t₂ j) P P) ∧
        (∀ t ∈ Finset.Icc 1 T, ∀ i : Fin n, (∀ k : dx, MemLp (fun ω ↦ prim.w t i ω k) 2 P) ∧
          vecMean P (prim.w t i) = 0 ∧ vecCov P (prim.w t i) = SigmaW) ∧
        (∀ k : dx, MemLp (fun ω ↦ prim.x0Init ω k) 2 P) ∧
        (∀ t ∈ Finset.Icc 1 T,
          (∀ k : dx, MemLp (fun ω ↦ prim.w0 t ω k) 2 P) ∧ vecMean P (prim.w0 t) = 0)) := rfl
/-- Characterization of `SatisfiesNoiseAssump`. -/
@[simp, grind =] lemma satisfiesNoiseAssump_iff {Ω dx : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n : ℕ} (prim : PrimitiveVars Ω dx n) (T : ℕ) (μx : dx → ℝ)
    (SigmaX SigmaW : Matrix dx dx ℝ) :
    SatisfiesNoiseAssump P prim T μx SigmaX SigmaW ↔
      (∀ i j : Fin n, IdentDistrib (prim.xInit i) (prim.xInit j) P P) ∧
        (∀ i : Fin n, (∀ k : dx, MemLp (fun ω ↦ prim.xInit i ω k) 2 P) ∧
          vecMean P (prim.xInit i) = μx ∧ vecCov P (prim.xInit i) = SigmaX) ∧
        (∀ t₁ ∈ Finset.Icc 1 T, ∀ t₂ ∈ Finset.Icc 1 T, ∀ i j : Fin n,
          IdentDistrib (prim.w t₁ i) (prim.w t₂ j) P P) ∧
        (∀ t ∈ Finset.Icc 1 T, ∀ i : Fin n, (∀ k : dx, MemLp (fun ω ↦ prim.w t i ω k) 2 P) ∧
          vecMean P (prim.w t i) = 0 ∧ vecCov P (prim.w t i) = SigmaW) ∧
        (∀ k : dx, MemLp (fun ω ↦ prim.x0Init ω k) 2 P) ∧
        (∀ t ∈ Finset.Icc 1 T,
          (∀ k : dx, MemLp (fun ω ↦ prim.w0 t ω k) 2 P) ∧ vecMean P (prim.w0 t) = 0) := Iff.rfl

end PrimitiveVariables

/-! ### Section 4: Open-loop rollout, decentralized strategies, closed-loop trajectories -/
section DynamicsAndStrategies
open MeasureTheory
section OpenLoop
variable {Ω dx du : Type*} [Fintype dx] [Fintype du]
/-- Joint open-loop state rollout `(x^0_t, (x^i_t)_{i=1}^n)` starting at $t = 1$ from
`(prim.x0Init, prim.xInit)` under control processes `u0` and `u`. -/
noncomputable def sysRollout (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (u0 : ℕ → Ω → du → ℝ) (u : ℕ → Fin n → Ω → du → ℝ) :
    ℕ → Ω → (dx → ℝ) × (Fin n → dx → ℝ)
  | 0 => fun ω ↦ (prim.x0Init ω, fun i ↦ prim.xInit i ω)
  | 1 => fun ω ↦ (prim.x0Init ω, fun i ↦ prim.xInit i ω)
  | t + 2 => fun ω ↦
      let prev := sysRollout M prim u0 u (t + 1) ω
      let xBar := ensembleMean prev.2
      (M.a0 (t + 1) *ᵥ prev.1 + M.b0 (t + 1) *ᵥ u0 (t + 1) ω + M.d0 (t + 1) *ᵥ xBar +
          prim.w0 (t + 1) ω,
        fun i ↦ M.a (t + 1) *ᵥ prev.2 i + M.b (t + 1) *ᵥ u (t + 1) i ω +
          M.d (t + 1) *ᵥ xBar + M.e (t + 1) *ᵥ prev.1 + prim.w (t + 1) i ω)

/-- Open-loop leader state trajectory $x^0_t$ under controls `u0` and `u`. -/
noncomputable def leaderRollout (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (u0 : ℕ → Ω → du → ℝ) (u : ℕ → Fin n → Ω → du → ℝ)
    (t : ℕ) (ω : Ω) : dx → ℝ := (sysRollout M prim u0 u t ω).1
/-- Open-loop follower state trajectory $x^i_t$ under controls `u0` and `u`. -/
noncomputable def followerRollout (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (u0 : ℕ → Ω → du → ℝ) (u : ℕ → Fin n → Ω → du → ℝ)
    (t : ℕ) (i : Fin n) (ω : Ω) : dx → ℝ := (sysRollout M prim u0 u t ω).2 i

/-- Initial value of `leaderRollout` at `t = 1`. -/
@[simp, grind =] lemma leaderRollout_one (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (u0 : ℕ → Ω → du → ℝ) (u : ℕ → Fin n → Ω → du → ℝ) (ω : Ω) :
    leaderRollout M prim u0 u 1 ω = prim.x0Init ω := rfl
/-- Initial value of `followerRollout` at `t = 1`. -/
@[simp, grind =] lemma followerRollout_one (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (u0 : ℕ → Ω → du → ℝ) (u : ℕ → Fin n → Ω → du → ℝ)
    (i : Fin n) (ω : Ω) : followerRollout M prim u0 u 1 i ω = prim.xInit i ω := rfl
/-- One-step transition of `leaderRollout` for `1 ≤ t`. -/
@[simp, grind =] lemma leaderRollout_succ (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (u0 : ℕ → Ω → du → ℝ) (u : ℕ → Fin n → Ω → du → ℝ)
    {t : ℕ} (ht : 1 ≤ t) (ω : Ω) : leaderRollout M prim u0 u (t + 1) ω =
      M.a0 t *ᵥ leaderRollout M prim u0 u t ω + M.b0 t *ᵥ u0 t ω +
        M.d0 t *ᵥ ensembleMean (fun i ↦ followerRollout M prim u0 u t i ω) + prim.w0 t ω := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht; rfl
/-- One-step transition of `followerRollout` for `1 ≤ t`. -/
@[simp, grind =] lemma followerRollout_succ (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (u0 : ℕ → Ω → du → ℝ) (u : ℕ → Fin n → Ω → du → ℝ)
    {t : ℕ} (ht : 1 ≤ t) (i : Fin n) (ω : Ω) : followerRollout M prim u0 u (t + 1) i ω =
      M.a t *ᵥ followerRollout M prim u0 u t i ω + M.b t *ᵥ u t i ω +
        M.d t *ᵥ ensembleMean (fun j ↦ followerRollout M prim u0 u t j ω) +
        M.e t *ᵥ leaderRollout M prim u0 u t ω + prim.w t i ω := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht; rfl

end OpenLoop

/-- Decentralized causal control strategy for one leader and `n` followers: at time `t`, the
leader observes its history `(x^0_1, ..., x^0_t) : Fin t → dx → ℝ`, and follower `i` observes
its local state `x^i_t` together with the leader history `(x^0_1, ..., x^0_t)`. -/
@[ext]
structure DecentralizedStrategy (dx du : Type*) (n : ℕ) where
  /-- Leader causal control law $g^0_t(x^0_{1:t})$. -/
  g0 : (t : ℕ) → (Fin t → dx → ℝ) → (du → ℝ)
  /-- Follower causal control law $g^i_t(x^i_t, x^0_{1:t})$. -/
  gi : Fin n → (t : ℕ) → (dx → ℝ) → (Fin t → dx → ℝ) → (du → ℝ)

/-- Memoryless decentralized control strategy: at time `t`, the leader acts on `x^0_t` and
follower `i` acts on `(x^i_t, x^0_t)`. -/
@[ext]
structure MemorylessStrategy (dx du : Type*) (n : ℕ) where
  /-- Memoryless leader control law $g^0_t(x^0_t)$. -/
  g0 : ℕ → (dx → ℝ) → (du → ℝ)
  /-- Memoryless follower control law $g^i_t(x^i_t, x^0_t)$. -/
  gi : Fin n → ℕ → (dx → ℝ) → (dx → ℝ) → (du → ℝ)

/-- Embed a `MemorylessStrategy` as a `DecentralizedStrategy` by reading `hist ⟨t - 1, _⟩` when
`0 < t`, and defaulting to `0` at `t = 0`. -/
def MemorylessStrategy.toDecentralized {dx du : Type*} {n : ℕ}
    (gm : MemorylessStrategy dx du n) : DecentralizedStrategy dx du n where
  g0 t hist := if h : 0 < t then gm.g0 t (hist ⟨t - 1, Nat.sub_lt h Nat.zero_lt_one⟩) else 0
  gi i t xi hist :=
    if h : 0 < t then gm.gi i t xi (hist ⟨t - 1, Nat.sub_lt h Nat.zero_lt_one⟩) else 0
/-- Evaluation of `(gm.toDecentralized).g0` at `t` with `1 ≤ t`. -/
@[simp, grind =] lemma MemorylessStrategy.toDecentralized_g0 {dx du : Type*} {n : ℕ}
    (gm : MemorylessStrategy dx du n) {t : ℕ} (ht : 1 ≤ t) (hist : Fin t → dx → ℝ) :
    gm.toDecentralized.g0 t hist = gm.g0 t (hist ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩) := by
  have hpos : 0 < t := ht; simp [MemorylessStrategy.toDecentralized, hpos]
/-- Evaluation of `(gm.toDecentralized).gi` at `t` with `1 ≤ t`. -/
@[simp, grind =] lemma MemorylessStrategy.toDecentralized_gi {dx du : Type*} {n : ℕ}
    (gm : MemorylessStrategy dx du n) (i : Fin n) {t : ℕ} (ht : 1 ≤ t) (xi : dx → ℝ)
    (hist : Fin t → dx → ℝ) : gm.toDecentralized.gi i t xi hist =
      gm.gi i t xi (hist ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩) := by
  have hpos : 0 < t := ht; simp [MemorylessStrategy.toDecentralized, hpos]

section ClosedLoop

variable {Ω dx du : Type*} [Fintype dx] [Fintype du]

/-- Joint closed-loop state trajectory `(x^0_t, (x^i_t)_{i=1}^n)` generated by a decentralized
strategy `g` from `prim`, defined recursively from $t = 1$. -/
noncomputable def closedLoopState (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (g : DecentralizedStrategy dx du n) :
    (t : ℕ) → Ω → (dx → ℝ) × (Fin n → dx → ℝ)
  | 0 => fun ω ↦ (prim.x0Init ω, fun i ↦ prim.xInit i ω)
  | 1 => fun ω ↦ (prim.x0Init ω, fun i ↦ prim.xInit i ω)
  | t + 2 => fun ω ↦
      let prev := closedLoopState M prim g (t + 1) ω
      let xBar := ensembleMean prev.2
      let hist : Fin (t + 1) → dx → ℝ := fun s ↦ (closedLoopState M prim g (s.1 + 1) ω).1
      (M.a0 (t + 1) *ᵥ prev.1 + M.b0 (t + 1) *ᵥ g.g0 (t + 1) hist + M.d0 (t + 1) *ᵥ xBar +
          prim.w0 (t + 1) ω,
        fun i ↦ M.a (t + 1) *ᵥ prev.2 i + M.b (t + 1) *ᵥ g.gi i (t + 1) (prev.2 i) hist +
          M.d (t + 1) *ᵥ xBar + M.e (t + 1) *ᵥ prev.1 + prim.w (t + 1) i ω)
termination_by t => t

/-- Closed-loop leader state trajectory $x^0_t$ under strategy `g`. -/
noncomputable def closedLoopLeaderState (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (g : DecentralizedStrategy dx du n) (t : ℕ) (ω : Ω) :
    dx → ℝ := (closedLoopState M prim g t ω).1
/-- Closed-loop follower state trajectory $x^i_t$ under strategy `g`. -/
noncomputable def closedLoopFollowerState (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (g : DecentralizedStrategy dx du n) (t : ℕ) (i : Fin n)
    (ω : Ω) : dx → ℝ := (closedLoopState M prim g t ω).2 i
/-- Closed-loop leader control action $u^0_t = g^0_t(x^0_{1:t})$ under strategy `g`. -/
noncomputable def closedLoopLeaderControl (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (g : DecentralizedStrategy dx du n) (t : ℕ) (ω : Ω) :
    du → ℝ := g.g0 t (fun s : Fin t ↦ closedLoopLeaderState M prim g (s.1 + 1) ω)
/-- Definitional evaluation of `closedLoopLeaderControl`. -/
lemma closedLoopLeaderControl_def (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (g : DecentralizedStrategy dx du n) (t : ℕ) (ω : Ω) :
    closedLoopLeaderControl M prim g t ω =
      g.g0 t (fun s : Fin t ↦ closedLoopLeaderState M prim g (s.1 + 1) ω) := rfl
/-- Closed-loop follower control action $u^i_t = g^i_t(x^i_t, x^0_{1:t})$ under strategy `g`. -/
noncomputable def closedLoopFollowerControl (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (g : DecentralizedStrategy dx du n) (t : ℕ) (i : Fin n)
    (ω : Ω) : du → ℝ :=
  g.gi i t (closedLoopFollowerState M prim g t i ω)
    (fun s : Fin t ↦ closedLoopLeaderState M prim g (s.1 + 1) ω)
/-- Definitional evaluation of `closedLoopFollowerControl`. -/
lemma closedLoopFollowerControl_def (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (g : DecentralizedStrategy dx du n) (t : ℕ) (i : Fin n)
    (ω : Ω) : closedLoopFollowerControl M prim g t i ω =
      g.gi i t (closedLoopFollowerState M prim g t i ω)
        (fun s : Fin t ↦ closedLoopLeaderState M prim g (s.1 + 1) ω) := rfl

/-- Initial closed-loop leader state at `t = 1`. -/
@[simp, grind =] lemma closedLoopLeaderState_one (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (g : DecentralizedStrategy dx du n) (ω : Ω) :
    closedLoopLeaderState M prim g 1 ω = prim.x0Init ω := by
  rw [closedLoopLeaderState, closedLoopState.eq_2]
/-- Initial closed-loop follower state at `t = 1`. -/
@[simp, grind =] lemma closedLoopFollowerState_one (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (g : DecentralizedStrategy dx du n) (i : Fin n) (ω : Ω) :
    closedLoopFollowerState M prim g 1 i ω = prim.xInit i ω := by
  rw [closedLoopFollowerState, closedLoopState.eq_2]
/-- One-step transition of `closedLoopLeaderState` for `1 ≤ t`. -/
@[simp, grind =] lemma closedLoopLeaderState_succ (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (g : DecentralizedStrategy dx du n) {t : ℕ} (ht : 1 ≤ t)
    (ω : Ω) : closedLoopLeaderState M prim g (t + 1) ω =
      M.a0 t *ᵥ closedLoopLeaderState M prim g t ω +
        M.b0 t *ᵥ closedLoopLeaderControl M prim g t ω +
        M.d0 t *ᵥ ensembleMean (fun i ↦ closedLoopFollowerState M prim g t i ω) +
        prim.w0 t ω := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [closedLoopLeaderState, closedLoopState.eq_3]; rfl
/-- One-step transition of `closedLoopFollowerState` for `1 ≤ t`. -/
@[simp, grind =] lemma closedLoopFollowerState_succ (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (g : DecentralizedStrategy dx du n) {t : ℕ} (ht : 1 ≤ t)
    (i : Fin n) (ω : Ω) : closedLoopFollowerState M prim g (t + 1) i ω =
      M.a t *ᵥ closedLoopFollowerState M prim g t i ω +
        M.b t *ᵥ closedLoopFollowerControl M prim g t i ω +
        M.d t *ᵥ ensembleMean (fun j ↦ closedLoopFollowerState M prim g t j ω) +
        M.e t *ᵥ closedLoopLeaderState M prim g t ω + prim.w t i ω := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rw [closedLoopFollowerState, closedLoopState.eq_3]; rfl

/-- Equivalence of any trajectory recursion matching the initial values and one-step dynamics
with `sysRollout M prim u0 u`. -/
theorem state_eq_sysRollout_of_step {n : ℕ} (M : LeaderFollowerModel dx du)
    (prim : PrimitiveVars Ω dx n) (u0 : ℕ → Ω → du → ℝ) (u : ℕ → Fin n → Ω → du → ℝ)
    (S : ℕ → Ω → (dx → ℝ) × (Fin n → dx → ℝ))
    (h0 : ∀ ω, S 0 ω = (prim.x0Init ω, fun i ↦ prim.xInit i ω))
    (h1 : ∀ ω, S 1 ω = (prim.x0Init ω, fun i ↦ prim.xInit i ω))
    (hsucc : ∀ t, 1 ≤ t → ∀ ω, S (t + 1) ω =
      (M.a0 t *ᵥ (S t ω).1 + M.b0 t *ᵥ u0 t ω + M.d0 t *ᵥ ensembleMean (S t ω).2 + prim.w0 t ω,
        fun i ↦ M.a t *ᵥ (S t ω).2 i + M.b t *ᵥ u t i ω + M.d t *ᵥ ensembleMean (S t ω).2 +
          M.e t *ᵥ (S t ω).1 + prim.w t i ω)) (t : ℕ) (ω : Ω) :
    S t ω = sysRollout M prim u0 u t ω := by
  induction t with
  | zero => exact h0 ω
  | succ t ih =>
    cases t with
    | zero => exact h1 ω
    | succ k => rw [hsucc (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) ω, ih]; rfl

/-- `closedLoopLeaderState` agrees with `leaderRollout` driven by the closed-loop controls. -/
theorem closedLoopLeaderState_eq_leaderRollout (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (g : DecentralizedStrategy dx du n) (t : ℕ) (ω : Ω) :
    closedLoopLeaderState M prim g t ω = leaderRollout M prim (closedLoopLeaderControl M prim g)
      (closedLoopFollowerControl M prim g) t ω :=
  congrArg Prod.fst <| state_eq_sysRollout_of_step M prim _ _ (closedLoopState M prim g)
    (fun ω ↦ by rw [closedLoopState.eq_1]) (fun ω ↦ by rw [closedLoopState.eq_2])
    (fun _ hs ω ↦ Prod.ext (closedLoopLeaderState_succ M prim g hs ω)
      (funext fun i ↦ closedLoopFollowerState_succ M prim g hs i ω)) t ω

/-- `closedLoopFollowerState` agrees with `followerRollout` driven by the closed-loop controls. -/
theorem closedLoopFollowerState_eq_followerRollout (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (g : DecentralizedStrategy dx du n) (t : ℕ) (i : Fin n)
    (ω : Ω) : closedLoopFollowerState M prim g t i ω =
      followerRollout M prim (closedLoopLeaderControl M prim g)
        (closedLoopFollowerControl M prim g) t i ω :=
  congrFun (congrArg Prod.snd <| state_eq_sysRollout_of_step M prim _ _ (closedLoopState M prim g)
    (fun ω ↦ by rw [closedLoopState.eq_1]) (fun ω ↦ by rw [closedLoopState.eq_2])
    (fun _ hs ω ↦ Prod.ext (closedLoopLeaderState_succ M prim g hs ω)
      (funext fun j ↦ closedLoopFollowerState_succ M prim g hs j ω)) t ω) i

/-- Under a memoryless strategy `gm`, `closedLoopLeaderControl` reduces to
`gm.g0 t (closedLoopLeaderState ... t ω)` for `1 ≤ t`. -/
@[simp, grind =] lemma closedLoopLeaderControl_memoryless (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (gm : MemorylessStrategy dx du n) {t : ℕ} (ht : 1 ≤ t)
    (ω : Ω) : closedLoopLeaderControl M prim gm.toDecentralized t ω =
      gm.g0 t (closedLoopLeaderState M prim gm.toDecentralized t ω) := by
  rw [closedLoopLeaderControl_def, gm.toDecentralized_g0 ht]
  simp [Nat.sub_add_cancel ht]

/-- Under a memoryless strategy `gm`, `closedLoopFollowerControl` reduces to
`gm.gi i t (closedLoopFollowerState ... t i ω) (closedLoopLeaderState ... t ω)` for `1 ≤ t`. -/
@[simp, grind =] lemma closedLoopFollowerControl_memoryless (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (gm : MemorylessStrategy dx du n) {t : ℕ} (ht : 1 ≤ t)
    (i : Fin n) (ω : Ω) : closedLoopFollowerControl M prim gm.toDecentralized t i ω =
      gm.gi i t (closedLoopFollowerState M prim gm.toDecentralized t i ω)
        (closedLoopLeaderState M prim gm.toDecentralized t ω) := by
  rw [closedLoopFollowerControl_def, gm.toDecentralized_gi i ht]
  simp [Nat.sub_add_cancel ht]

end ClosedLoop

/-- Admissibility of a decentralized strategy `g` over horizon `Finset.Icc 1 T`: measurability of
all control laws and coordinatewise $L^2(P)$ integrability of the induced closed-loop controls. -/
def IsAdmissibleStrategy {Ω dx du : Type*} [Fintype dx] [Fintype du] [MeasurableSpace Ω]
    (P : Measure Ω) (M : LeaderFollowerModel dx du) {n : ℕ} (prim : PrimitiveVars Ω dx n)
    (T : ℕ) (g : DecentralizedStrategy dx du n) : Prop :=
  ∀ t ∈ Finset.Icc 1 T, Measurable (g.g0 t) ∧
    (∀ i : Fin n, Measurable (Function.uncurry (g.gi i t))) ∧
    (∀ j : du, MemLp (fun ω ↦ closedLoopLeaderControl M prim g t ω j) 2 P) ∧
    ∀ (i : Fin n) (j : du), MemLp (fun ω ↦ closedLoopFollowerControl M prim g t i ω j) 2 P
/-- Definitional unfolding of `IsAdmissibleStrategy`. -/
lemma isAdmissibleStrategy_def {Ω dx du : Type*} [Fintype dx] [Fintype du] [MeasurableSpace Ω]
    (P : Measure Ω) (M : LeaderFollowerModel dx du) {n : ℕ} (prim : PrimitiveVars Ω dx n)
    (T : ℕ) (g : DecentralizedStrategy dx du n) :
    IsAdmissibleStrategy P M prim T g = (∀ t ∈ Finset.Icc 1 T, Measurable (g.g0 t) ∧
      (∀ i : Fin n, Measurable (Function.uncurry (g.gi i t))) ∧
      (∀ j : du, MemLp (fun ω ↦ closedLoopLeaderControl M prim g t ω j) 2 P) ∧
      ∀ (i : Fin n) (j : du),
        MemLp (fun ω ↦ closedLoopFollowerControl M prim g t i ω j) 2 P) := rfl
/-- Characterization of `IsAdmissibleStrategy`. -/
@[simp, grind =] lemma isAdmissibleStrategy_iff {Ω dx du : Type*} [Fintype dx] [Fintype du]
    [MeasurableSpace Ω] (P : Measure Ω) (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T : ℕ) (g : DecentralizedStrategy dx du n) :
    IsAdmissibleStrategy P M prim T g ↔ ∀ t ∈ Finset.Icc 1 T, Measurable (g.g0 t) ∧
      (∀ i : Fin n, Measurable (Function.uncurry (g.gi i t))) ∧
      (∀ j : du, MemLp (fun ω ↦ closedLoopLeaderControl M prim g t ω j) 2 P) ∧
      ∀ (i : Fin n) (j : du),
        MemLp (fun ω ↦ closedLoopFollowerControl M prim g t i ω j) 2 P := Iff.rfl

section CostAndProblem
variable {Ω dx du : Type*} [Fintype dx] [Fintype du]
/-- Per-step network quadratic cost at time `t` for leader state `x0`, follower states `x`,
leader action `u0`, and follower actions `u`. -/
noncomputable def stageCost (M : LeaderFollowerModel dx du) {n : ℕ} (t : ℕ) (x0 : dx → ℝ)
    (x : Fin n → dx → ℝ) (u0 : du → ℝ) (u : Fin n → du → ℝ) : ℝ :=
  let xBar := ensembleMean x
  x0 ⬝ᵥ (M.q0 t *ᵥ x0) + (xBar - x0) ⬝ᵥ (M.f t *ᵥ (xBar - x0)) + u0 ⬝ᵥ (M.r0 t *ᵥ u0) +
    (n : ℝ)⁻¹ * ∑ i : Fin n,
      (x i ⬝ᵥ (M.q t *ᵥ x i) + (x i - x0) ⬝ᵥ (M.p t *ᵥ (x i - x0)) + u i ⬝ᵥ (M.r t *ᵥ u i)) +
    (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ⬝ᵥ (M.h t *ᵥ (x i - x j))
/-- Definitional formula for `stageCost`. -/
lemma stageCost_def (M : LeaderFollowerModel dx du) {n : ℕ} (t : ℕ) (x0 : dx → ℝ)
    (x : Fin n → dx → ℝ) (u0 : du → ℝ) (u : Fin n → du → ℝ) : stageCost M t x0 x u0 u =
      x0 ⬝ᵥ (M.q0 t *ᵥ x0) + (ensembleMean x - x0) ⬝ᵥ (M.f t *ᵥ (ensembleMean x - x0)) +
        u0 ⬝ᵥ (M.r0 t *ᵥ u0) + (n : ℝ)⁻¹ * ∑ i : Fin n, (x i ⬝ᵥ (M.q t *ᵥ x i) +
          (x i - x0) ⬝ᵥ (M.p t *ᵥ (x i - x0)) + u i ⬝ᵥ (M.r t *ᵥ u i)) +
        (2 * (n : ℝ) ^ 2)⁻¹ * ∑ i : Fin n, ∑ j : Fin n,
          (x i - x j) ⬝ᵥ (M.h t *ᵥ (x i - x j)) := rfl
/-- Expected finite-horizon team cost over `t ∈ Finset.Icc 1 T` induced by `(u0, u)`. -/
noncomputable def processTeamCost [MeasurableSpace Ω] (P : Measure Ω)
    (M : LeaderFollowerModel dx du) {n : ℕ} (prim : PrimitiveVars Ω dx n) (T : ℕ)
    (u0 : ℕ → Ω → du → ℝ) (u : ℕ → Fin n → Ω → du → ℝ) : ℝ :=
  ∫ ω, ∑ t ∈ Finset.Icc 1 T, stageCost M t (leaderRollout M prim u0 u t ω)
    (fun i ↦ followerRollout M prim u0 u t i ω) (u0 t ω) (fun i ↦ u t i ω) ∂P
/-- Definitional formula for `processTeamCost`. -/
lemma processTeamCost_def [MeasurableSpace Ω] (P : Measure Ω) (M : LeaderFollowerModel dx du)
    {n : ℕ} (prim : PrimitiveVars Ω dx n) (T : ℕ) (u0 : ℕ → Ω → du → ℝ)
    (u : ℕ → Fin n → Ω → du → ℝ) : processTeamCost P M prim T u0 u = ∫ ω, ∑ t ∈ Finset.Icc 1 T,
      stageCost M t (leaderRollout M prim u0 u t ω) (fun i ↦ followerRollout M prim u0 u t i ω)
        (u0 t ω) (fun i ↦ u t i ω) ∂P := rfl
/-- Expected finite-horizon team cost $J_T(\mathbf{g})$ under decentralized strategy `g`. -/
noncomputable def teamCost [MeasurableSpace Ω] (P : Measure Ω) (M : LeaderFollowerModel dx du)
    {n : ℕ} (prim : PrimitiveVars Ω dx n) (T : ℕ) (g : DecentralizedStrategy dx du n) : ℝ :=
  ∫ ω, ∑ t ∈ Finset.Icc 1 T, stageCost M t (closedLoopLeaderState M prim g t ω)
    (fun i ↦ closedLoopFollowerState M prim g t i ω) (closedLoopLeaderControl M prim g t ω)
    (fun i ↦ closedLoopFollowerControl M prim g t i ω) ∂P
/-- Definitional formula for `teamCost`. -/
lemma teamCost_def [MeasurableSpace Ω] (P : Measure Ω) (M : LeaderFollowerModel dx du) {n : ℕ}
    (prim : PrimitiveVars Ω dx n) (T : ℕ) (g : DecentralizedStrategy dx du n) :
    teamCost P M prim T g = ∫ ω, ∑ t ∈ Finset.Icc 1 T,
      stageCost M t (closedLoopLeaderState M prim g t ω)
        (fun i ↦ closedLoopFollowerState M prim g t i ω) (closedLoopLeaderControl M prim g t ω)
        (fun i ↦ closedLoopFollowerControl M prim g t i ω) ∂P := rfl
/-- `teamCost` under strategy `g` coincides with `processTeamCost` at closed-loop controls. -/
theorem teamCost_eq_processTeamCost [MeasurableSpace Ω] (P : Measure Ω)
    (M : LeaderFollowerModel dx du) {n : ℕ} (prim : PrimitiveVars Ω dx n) (T : ℕ)
    (g : DecentralizedStrategy dx du n) :
    teamCost P M prim T g = processTeamCost P M prim T (closedLoopLeaderControl M prim g)
      (closedLoopFollowerControl M prim g) := by
  rw [teamCost_def, processTeamCost_def]
  congr 1; funext ω; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [closedLoopLeaderState_eq_leaderRollout]
  congr 1; funext i; exact closedLoopFollowerState_eq_followerRollout M prim g t i ω
/-- Asymptotic $\varepsilon(n)$-optimality predicate over a sequence of $n$-follower networks. -/
def IsEpsOptimalStrategyFamily (M : LeaderFollowerModel dx du) (T : ℕ)
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (prim : ∀ n, PrimitiveVars (Ω n) dx n)
    (gStar : ∀ n, DecentralizedStrategy dx du n) (ε : ℕ → ℝ) : Prop :=
  (∀ n, 0 < n → 0 ≤ ε n) ∧ Filter.Tendsto ε Filter.atTop (nhds 0) ∧
    ∀ n, 0 < n → IsAdmissibleStrategy (P n) M (prim n) T (gStar n) ∧
      ∀ g : DecentralizedStrategy dx du n, IsAdmissibleStrategy (P n) M (prim n) T g →
        teamCost (P n) M (prim n) T (gStar n) ≤ teamCost (P n) M (prim n) T g + ε n
/-- Definitional unfolding of `IsEpsOptimalStrategyFamily`. -/
lemma isEpsOptimalStrategyFamily_def (M : LeaderFollowerModel dx du) (T : ℕ)
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (prim : ∀ n, PrimitiveVars (Ω n) dx n) (gStar : ∀ n, DecentralizedStrategy dx du n)
    (ε : ℕ → ℝ) : IsEpsOptimalStrategyFamily M T Ω P prim gStar ε =
      ((∀ n, 0 < n → 0 ≤ ε n) ∧ Filter.Tendsto ε Filter.atTop (nhds 0) ∧
        ∀ n, 0 < n → IsAdmissibleStrategy (P n) M (prim n) T (gStar n) ∧
          ∀ g : DecentralizedStrategy dx du n, IsAdmissibleStrategy (P n) M (prim n) T g →
            teamCost (P n) M (prim n) T (gStar n) ≤ teamCost (P n) M (prim n) T g + ε n) := rfl
/-- Characterization of `IsEpsOptimalStrategyFamily`. -/
@[simp, grind =] lemma isEpsOptimalStrategyFamily_iff (M : LeaderFollowerModel dx du) (T : ℕ)
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (prim : ∀ n, PrimitiveVars (Ω n) dx n) (gStar : ∀ n, DecentralizedStrategy dx du n)
    (ε : ℕ → ℝ) : IsEpsOptimalStrategyFamily M T Ω P prim gStar ε ↔
      (∀ n, 0 < n → 0 ≤ ε n) ∧ Filter.Tendsto ε Filter.atTop (nhds 0) ∧
        ∀ n, 0 < n → IsAdmissibleStrategy (P n) M (prim n) T (gStar n) ∧
          ∀ g : DecentralizedStrategy dx du n, IsAdmissibleStrategy (P n) M (prim n) T g →
            teamCost (P n) M (prim n) T (gStar n) ≤
              teamCost (P n) M (prim n) T g + ε n := Iff.rfl

end CostAndProblem
end DynamicsAndStrategies

end Papers.arxiv_2012_00260
