module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Jia, B. M. Shali, H. J. van Waarde, M.
   K. Camlibel, H. L. Trentelman, "Scalable controllability analysis of structured networks",
   arXiv:2012.09087 (v1), https://arxiv.org/abs/2012.09087v1. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_09087.ScalableControllability

import Mathlib.Tactic.Ring

/-!
# Twenty-Eight-State Mechanical Network Example and Scalable Controllability Verification

This module formalizes the leading $7$-node, $28$-state actuated mass-spring-damper mechanical
network example, its closed-loop dynamic controller realizations, interconnection topology,
graph-theoretic color-change classification walkthrough, and scalable standard-node controllability
verification from "Scalable controllability analysis of structured networks" (J. Jia, B. M. Shali,
H. J. van Waarde, M. K. Camlibel, and H. L. Trentelman, `arXiv:2012.09087v1`), proved under
standard Lean axioms.

## Main declarations

* `msdPlantX`, `msdPlantY`, `msdPlantZ`, `msdPlant_dynamics`: $2$-state mass-spring-damper plant
  matrices and second-order mechanical state-space equation compatibility.
* `msdClosedLoopA`, `msdClosedLoopB`, `msdClosedLoopC`,
  `msdClosedLoopA_submatrix_finSumFinEquiv`, `msdClosedLoop_mulVec`: $4$-state closed-loop node
  matrices obtained by coupling a mass-spring-damper plant with a $2$-state dynamic controller.
* `mechNode`, `mechW`, `mechH`, `starEdges_mechW`, `qmarkEdges_mechW`, `starEdges_mechH`,
  `qmarkEdges_mechH`: the $7$ four-state SISO node systems and $7 \times 7$ / $7 \times 4$
  structured interconnection pattern matrices with their directed-edge supports.
* `msdClosedLoop_nodeOne_mem_patternClass`, `mechControllerK`, `mechControllerL`,
  `mechControllerM`, `msdClosedLoop_mechController_mem_patternClass`,
  `exists_positive_msd_realization_mechNode`: physical mass-spring-damper + dynamic-controller
  realizations inhabiting `(mechNode k)` for node $1$ and all $7$ nodes.
* `starEdges_stackedGraphMatrix_mechNode_zero`, `colorStep_mechNode_zero_empty`,
  `colorStep_mechNode_zero_step_one`, `colorStep_mechNode_zero_fixed`,
  `derivedSet_stackedGraphMatrix_mechNode_zero`, `satisfiesS1_mechNode_zero`,
  `satisfiesCondition_mechNode_zero_C1`: step-by-step color-change walkthrough on node $1$.
* `isUnitStar_mechNode`, `isStronglyStructurallyControllable_mechNode`, `mechCondA`,
  `mechCondDiagA`, `satisfiesCondition_mechNode`, `satisfiesCondition_diagModify_mechNode`,
  `hasFullRowRank_reduced_mechCondA`, `hasFullRowRank_reduced_mechCondDiagA`,
  `isSisoNetworkControllable_mechNetwork`, `isControllable_mechStructuredNetwork`,
  `isControllable_mechNetwork_physical_realization`: scalable reduction from dimension $28$ to
  dimensions $12$ and $10$ and strong structural controllability of the mechanical network.

## Source correspondence

* Section III, Example 2 (, `\eqref{eq:intstruc_W}`, `\eqref{eq:controller}`,
  `\eqref{eq:node_sys}`, lines 379–490) and Figure 1 (, `f_topology.tex`):
  `msdPlantX`, `msdPlantY`, `msdPlantZ`, `msdPlant_dynamics`, `msdClosedLoopA`, `msdClosedLoopB`,
  `msdClosedLoopC`, `msdClosedLoopA_submatrix_finSumFinEquiv`, `msdClosedLoop_mulVec`, `mechNode`,
  `mechW`, `mechH`, `starEdges_mechW`, `qmarkEdges_mechW`, `starEdges_mechH`, `qmarkEdges_mechH`,
  `msdClosedLoop_nodeOne_mem_patternClass`, `msdClosedLoop_mechController_mem_patternClass`,
  `exists_positive_msd_realization_mechNode`.
* Section V, Example 20 (, `\eqref{A1B1C1}`, lines 1025–1063), Figure 2
  (, `f_ABWC.tex`), and Figure 3 (, `f_re_Net.tex`):
  `isPatternIndependent_mechNode_zero_inputRow`, `isUnitStar_mechNode`,
  `isStronglyStructurallyControllable_mechNode`, `mechCondA`, `mechCondDiagA`,
  `card_mechNetwork_dimensions`, `satisfiesCondition_mechNode`,
  `satisfiesCondition_diagModify_mechNode`, `hasFullRowRank_reduced_mechCondA`,
  `hasFullRowRank_reduced_mechCondDiagA`, `isSisoNetworkControllable_mechNetwork`,
  `isControllable_mechStructuredNetwork`, `isControllable_mechNetwork_physical_realization`.
* Section VI, Example 22 (, lines 1091–1098) and Figure 4 (,
  `f_A_1.tex`): `stackedGraphMatrix_mechNode_zero`, `starEdges_stackedGraphMatrix_mechNode_zero`,
  `qmarkEdges_stackedGraphMatrix_mechNode_zero`, `colorStep_mechNode_zero_empty`,
  `colorStep_mechNode_zero_step_one`, `colorStep_mechNode_zero_fixed`,
  `derivedSet_stackedGraphMatrix_mechNode_zero`, `satisfiesS1_mechNode_zero`,
  `satisfiesCondition_mechNode_zero_C1`.

## Formalization Notes

None in the scope of this module.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2012_09087

/-! ### 1. Actuated mass-spring-damper plant and closed-loop dynamic controller -/

/-- Two-state mass-spring-damper plant state matrix $X = \begin{bmatrix} 0 & 1 \\
-\ell/m & -c/m \end{bmatrix}$ for physical mass `mass`, damping constant `damp`, and spring
constant `spring`. -/
noncomputable def msdPlantX (mass damp spring : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![-spring / mass, -damp / mass]]

/-- Definitional unfolding of `msdPlantX`. -/
theorem msdPlantX_def (mass damp spring : ℝ) :
    msdPlantX mass damp spring = Matrix.of ![![0, 1], ![-spring / mass, -damp / mass]] := rfl

/-- Two-state mass-spring-damper force-input matrix $Y = \begin{bmatrix} 0 \\ 1/m \end{bmatrix}$
for physical mass `mass`. -/
noncomputable def msdPlantY (mass : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![0], ![1 / mass]]

/-- Definitional unfolding of `msdPlantY`. -/
theorem msdPlantY_def (mass : ℝ) :
    msdPlantY mass = Matrix.of ![![0], ![1 / mass]] := rfl

/-- Two-state mass-spring-damper position-output matrix
$Z = \begin{bmatrix} 1 & 0 \end{bmatrix}$. -/
def msdPlantZ : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of ![![1, 0]]

/-- Definitional unfolding of `msdPlantZ`. -/
theorem msdPlantZ_def : msdPlantZ = Matrix.of ![![1, 0]] := rfl

/-- First-order state-space realization of the scalar mass-spring-damper balance
$f = m \ddot{p} + c \dot{p} + \ell p$ with state vector $\xi = [p, \dot{p}]^\top$ for nonzero
mass $m \neq 0$. -/
theorem msdPlant_dynamics {mass damp spring pos vel accel force : ℝ} (hmass : mass ≠ 0)
    (hforce : force = mass * accel + damp * vel + spring * pos) :
    msdPlantX mass damp spring *ᵥ ![pos, vel] + msdPlantY mass *ᵥ ![force] = ![vel, accel] ∧
      (msdPlantZ *ᵥ ![pos, vel]) 0 = pos := by
  refine ⟨?_, by simp [msdPlantZ, Matrix.mulVec, dotProduct]⟩
  ext i
  fin_cases i
  · simp [msdPlantX, msdPlantY]
  · simp only [msdPlantX, msdPlantY, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, hforce]
    calc -spring / mass * pos + -damp / mass * vel +
          1 / mass * (mass * accel + damp * vel + spring * pos)
        = mass * accel / mass := by ring
      _ = accel := mul_div_cancel_left₀ accel hmass

/-- Four-state closed-loop state matrix $A = \begin{bmatrix} X & Y M \\ L Z & K \end{bmatrix}$ of a
mass-spring-damper plant coupled with a two-state dynamic controller $(K, L, M)$, indexed on
`Fin 4` via `finSumFinEquiv`. -/
noncomputable def msdClosedLoopA (mass damp spring : ℝ) (K : Matrix (Fin 2) (Fin 2) ℝ)
    (L : Matrix (Fin 2) (Fin 1) ℝ) (M : Matrix (Fin 1) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  (Matrix.fromBlocks (msdPlantX mass damp spring) (msdPlantY mass * M) (L * msdPlantZ) K).reindex
    finSumFinEquiv finSumFinEquiv

/-- Four-state closed-loop input matrix $B = \begin{bmatrix} Y \\ 0 \end{bmatrix}$ indexed on
`Fin 4` via `finSumFinEquiv`. -/
noncomputable def msdClosedLoopB (mass : ℝ) : Matrix (Fin 4) (Fin 1) ℝ :=
  (Matrix.fromRows (msdPlantY mass) (0 : Matrix (Fin 2) (Fin 1) ℝ)).reindex
    finSumFinEquiv (Equiv.refl (Fin 1))

/-- Four-state closed-loop output matrix $C = \begin{bmatrix} Z & 0 \end{bmatrix}$ indexed on
`Fin 4` via `finSumFinEquiv`. -/
def msdClosedLoopC : Matrix (Fin 1) (Fin 4) ℝ :=
  (Matrix.fromCols msdPlantZ (0 : Matrix (Fin 1) (Fin 2) ℝ)).reindex
    (Equiv.refl (Fin 1)) finSumFinEquiv

/-- Exact block-matrix decomposition of `msdClosedLoopA` along `finSumFinEquiv`. -/
@[simp] theorem msdClosedLoopA_submatrix_finSumFinEquiv (mass damp spring : ℝ)
    (K : Matrix (Fin 2) (Fin 2) ℝ) (L : Matrix (Fin 2) (Fin 1) ℝ)
    (M : Matrix (Fin 1) (Fin 2) ℝ) :
    (msdClosedLoopA mass damp spring K L M).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks (msdPlantX mass damp spring) (msdPlantY mass * M) (L * msdPlantZ) K := by
  ext x y; simp [msdClosedLoopA]

/-- Exact block-row decomposition of `msdClosedLoopB` along `finSumFinEquiv`. -/
@[simp] theorem msdClosedLoopB_submatrix_finSumFinEquiv (mass : ℝ) :
    (msdClosedLoopB mass).submatrix finSumFinEquiv id =
      Matrix.fromRows (msdPlantY mass) (0 : Matrix (Fin 2) (Fin 1) ℝ) := by
  ext x y; simp [msdClosedLoopB]

/-- Exact block-column decomposition of `msdClosedLoopC` along `finSumFinEquiv`. -/
@[simp] theorem msdClosedLoopC_submatrix_finSumFinEquiv :
    msdClosedLoopC.submatrix id finSumFinEquiv =
      Matrix.fromCols msdPlantZ (0 : Matrix (Fin 1) (Fin 2) ℝ) := by
  ext x y; simp [msdClosedLoopC]

/-- Explicit $4 \times 4$ coordinate formula for `msdClosedLoopA`. -/
theorem msdClosedLoopA_eq_of (mass damp spring : ℝ) (K : Matrix (Fin 2) (Fin 2) ℝ)
    (L : Matrix (Fin 2) (Fin 1) ℝ) (M : Matrix (Fin 1) (Fin 2) ℝ) :
    msdClosedLoopA mass damp spring K L M = Matrix.of ![
      ![0, 1, 0, 0], ![-spring / mass, -damp / mass, 1 / mass * M 0 0, 1 / mass * M 0 1],
      ![L 0 0, 0, K 0 0, K 0 1], ![L 1 0, 0, K 1 0, K 1 1]] := by
  ext i j
  obtain ⟨s, rfl⟩ := (finSumFinEquiv (m := 2) (n := 2)).surjective i
  obtain ⟨t, rfl⟩ := (finSumFinEquiv (m := 2) (n := 2)).surjective j
  have h := congr_fun₂ (msdClosedLoopA_submatrix_finSumFinEquiv mass damp spring K L M) s t
  dsimp at h; rw [h]
  rcases s with i | i <;> rcases t with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [msdPlantX, msdPlantY, msdPlantZ, Matrix.vecMul, Matrix.mul_apply] <;> rfl

/-- Explicit $4 \times 1$ coordinate formula for `msdClosedLoopB`. -/
theorem msdClosedLoopB_eq_of (mass : ℝ) :
    msdClosedLoopB mass = Matrix.of ![![0], ![1 / mass], ![0], ![0]] := by
  ext i j
  obtain ⟨s, rfl⟩ := (finSumFinEquiv (m := 2) (n := 2)).surjective i
  have h := congr_fun₂ (msdClosedLoopB_submatrix_finSumFinEquiv mass) s j
  dsimp at h; rw [h, Fin.eq_zero j]
  rcases s with i | i <;> fin_cases i <;> simp [msdPlantY] <;> rfl

/-- Explicit $1 \times 4$ coordinate formula for `msdClosedLoopC`. -/
theorem msdClosedLoopC_eq_of :
    msdClosedLoopC = Matrix.of ![![1, 0, 0, 0]] := by
  ext i j
  obtain ⟨t, rfl⟩ := (finSumFinEquiv (m := 2) (n := 2)).surjective j
  have h := congr_fun₂ msdClosedLoopC_submatrix_finSumFinEquiv i t
  dsimp at h; rw [h, Fin.eq_zero i]
  rcases t with j | j <;> fin_cases j <;> simp [msdPlantZ] <;> rfl

/-- Closed-loop state-space dynamics identity: stacking plant state `ξ` and controller state `ω`
via `finSumFinEquiv` turns the feedback interconnection $\dot{\xi} = X \xi + Y(M \omega + v)$,
$\dot{\omega} = K \omega + L(Z \xi)$, $y = Z \xi$ into $(A x + B v, C x)$. -/
theorem msdClosedLoop_mulVec (mass damp spring : ℝ) (K : Matrix (Fin 2) (Fin 2) ℝ)
    (L : Matrix (Fin 2) (Fin 1) ℝ) (M : Matrix (Fin 1) (Fin 2) ℝ)
    (ξ ω : Fin 2 → ℝ) (v : Fin 1 → ℝ) :
    let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
    let x : Fin 4 → ℝ := Sum.elim ξ ω ∘ e.symm
    (msdClosedLoopA mass damp spring K L M *ᵥ x + msdClosedLoopB mass *ᵥ v) ∘ e =
        Sum.elim (msdPlantX mass damp spring *ᵥ ξ + msdPlantY mass *ᵥ (M *ᵥ ω + v))
          (K *ᵥ ω + L *ᵥ (msdPlantZ *ᵥ ξ)) ∧
      msdClosedLoopC *ᵥ x = msdPlantZ *ᵥ ξ := by
  intro e x
  have hsum : ∀ f : Fin 4 → ℝ, (∑ j : Fin 4, f j) = ∑ s : Fin 2 ⊕ Fin 2, f (e s) :=
    fun f ↦ (e.sum_comp f).symm
  constructor
  · ext (i | i) <;> fin_cases i <;>
      simp [e, x, msdClosedLoopA, msdClosedLoopB, Matrix.mulVec, dotProduct, hsum,
        Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.mul_apply] <;> ring
  · ext i; rw [Fin.eq_zero i]
    simp [e, x, msdClosedLoopC, Matrix.mulVec, dotProduct, hsum, Fintype.sum_sum_type,
      Fin.sum_univ_two]

/-! ### 2. Seven-node structured mechanical network, topology, and physical realizations -/

/-- Common $4 \times 1$ input pattern matrix $\mathcal{B}_k = [0, \ast, 0, 0]^\top$ of the seven
mechanical node systems. -/
def mechNodeB : PatternMatrix (Fin 4) (Fin 1) :=
  Matrix.of ![![0], ![.star], ![0], ![0]]

/-- Common $1 \times 4$ output pattern matrix $\mathcal{C}_k = [\ast, 0, 0, 0]$ of the seven
mechanical node systems. -/
def mechNodeC : PatternMatrix (Fin 1) (Fin 4) :=
  Matrix.of ![![.star, 0, 0, 0]]

/-- State dynamics pattern matrix $\mathcal{A}_1 = \mathcal{A}_4 = \mathcal{A}_7$ of mechanical
nodes `0`, `3`, and `6`. -/
def mechNodeA1 : PatternMatrix (Fin 4) (Fin 4) :=
  Matrix.of ![![0, .star, 0, 0], ![.star, .star, .star, 0],
    ![0, 0, 0, .star], ![.star, 0, 0, 0]]

/-- State dynamics pattern matrix $\mathcal{A}_2$ of mechanical node `1`. -/
def mechNodeA2 : PatternMatrix (Fin 4) (Fin 4) :=
  Matrix.of ![![0, .star, 0, 0], ![.star, .star, .qmark, .star],
    ![.star, 0, 0, 0], ![0, 0, .star, 0]]

/-- State dynamics pattern matrix $\mathcal{A}_3 = \mathcal{A}_5$ of mechanical nodes `2` and
`4`. -/
def mechNodeA3 : PatternMatrix (Fin 4) (Fin 4) :=
  Matrix.of ![![0, .star, 0, 0], ![.star, .star, 0, 0],
    ![.star, 0, 0, .star], ![0, 0, .star, 0]]

/-- State dynamics pattern matrix $\mathcal{A}_6$ of mechanical node `5`. -/
def mechNodeA6 : PatternMatrix (Fin 4) (Fin 4) :=
  Matrix.of ![![0, .star, 0, 0], ![.star, .star, 0, 0],
    ![0, 0, .star, .star], ![.star, 0, 0, 0]]

/-- The seven $4$-dimensional SISO structured node systems of the mechanical network. -/
def mechNode : Fin 7 → SisoNode 4 :=
  ![{ A := mechNodeA1, B := mechNodeB, C := mechNodeC },
    { A := mechNodeA2, B := mechNodeB, C := mechNodeC },
    { A := mechNodeA3, B := mechNodeB, C := mechNodeC },
    { A := mechNodeA1, B := mechNodeB, C := mechNodeC },
    { A := mechNodeA3, B := mechNodeB, C := mechNodeC },
    { A := mechNodeA6, B := mechNodeB, C := mechNodeC },
    { A := mechNodeA1, B := mechNodeB, C := mechNodeC }]

/-- Every node in `mechNode` has input pattern matrix `mechNodeB`. -/
@[simp] theorem mechNode_B (k : Fin 7) : (mechNode k).B = mechNodeB := by
  fin_cases k <;> rfl

/-- Every node in `mechNode` has output pattern matrix `mechNodeC`. -/
@[simp] theorem mechNode_C (k : Fin 7) : (mechNode k).C = mechNodeC := by
  fin_cases k <;> rfl

/-- Nodes `0`, `3`, and `6` ($1$, $4$, and $7$ in $1$-indexed notation) share identical state
pattern matrices, as do nodes `2` and `4` ($3$ and $5$ in $1$-indexed notation). -/
theorem mechNode_shared_patterns :
    (mechNode 0).A = (mechNode 3).A ∧ (mechNode 0).A = (mechNode 6).A ∧
      (mechNode 2).A = (mechNode 4).A :=
  ⟨rfl, rfl, rfl⟩

/-- The $7 \times 7$ node-to-node coupling pattern matrix $\mathcal{W}$ of the mechanical
network. -/
def mechW : PatternMatrix (Fin 7) (Fin 7) :=
  Matrix.of ![
    ![0, 0, .star, 0, 0, 0, 0],
    ![0, .qmark, 0, 0, 0, 0, 0],
    ![.star, 0, 0, 0, 0, 0, 0],
    ![.star, .star, 0, .star, .star, .qmark, 0],
    ![0, 0, 0, 0, 0, 0, .star],
    ![0, 0, 0, 0, 0, .star, .star],
    ![0, 0, 0, 0, 0, .star, 0]]

/-- The $7 \times 4$ external-input coupling pattern matrix $\mathcal{H}$ of the mechanical
network. -/
def mechH : PatternMatrix (Fin 7) (Fin 4) :=
  Matrix.of ![![.star, 0, 0, 0], ![0, .star, 0, 0], ![0, 0, 0, .qmark],
    ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, .star], ![0, 0, .star, 0]]

/-- Exact directed $\ast$-edge set of the coupling pattern matrix `mechW` ($10$ directed links in
$0$-indexed node coordinates). -/
theorem starEdges_mechW : starEdges mechW =
    ({(2, 0), (0, 2), (0, 3), (1, 3), (3, 3), (4, 3), (6, 4), (5, 5), (6, 5), (5, 6)} :
      Finset (Fin 7 × Fin 7)) := by decide

/-- Exact directed $?$-edge set of the coupling pattern matrix `mechW` (self-loop at node `1` and
edge `5 → 3` in $0$-indexed node coordinates). -/
theorem qmarkEdges_mechW :
    qmarkEdges mechW = ({(1, 1), (5, 3)} : Finset (Fin 7 × Fin 7)) := by decide

/-- Exact directed $\ast$-edge set of the external-input pattern matrix `mechH` (`0 → 0`, `1 → 1`,
`2 → 6`, `3 → 5` in $0$-indexed coordinates). -/
theorem starEdges_mechH :
    starEdges mechH = ({(0, 0), (1, 1), (2, 6), (3, 5)} : Finset (Fin 7 × Fin 7)) := by decide

/-- Exact directed $?$-edge set of the external-input pattern matrix `mechH` (`3 → 2` in
$0$-indexed coordinates). -/
theorem qmarkEdges_mechH :
    qmarkEdges mechH = ({(3, 2)} : Finset (Fin 7 × Fin 7)) := by decide

/-- For any nonzero mass `mass ≠ 0`, `msdClosedLoopB mass` realizes `(mechNode k).B` for every node
`k : Fin 7`. -/
theorem msdClosedLoopB_mem_patternClass {mass : ℝ} (hmass : mass ≠ 0) (k : Fin 7) :
    msdClosedLoopB mass ∈ patternClass (mechNode k).B := by
  rw [msdClosedLoopB_eq_of, mechNode_B, mem_patternClass_iff]
  intro i j; rw [Fin.eq_zero j]
  fin_cases i <;> simp [mechNodeB, hmass]

/-- The position-measurement matrix `msdClosedLoopC` realizes `(mechNode k).C` for every node
`k : Fin 7`. -/
theorem msdClosedLoopC_mem_patternClass (k : Fin 7) :
    msdClosedLoopC ∈ patternClass (mechNode k).C := by
  rw [msdClosedLoopC_eq_of, mechNode_C, mem_patternClass_iff]
  intro i j; rw [Fin.eq_zero i]
  fin_cases j <;> simp [mechNodeC]

/-- Physical realization theorem for the first mechanical node system: for all nonzero physical
parameters `mass ≠ 0`, `damp ≠ 0`, `spring ≠ 0` and nonzero controller gains `k₁ ≠ 0`, `l₁ ≠ 0`,
`m₁ ≠ 0`, the closed-loop matrices with $K_1 = \begin{bmatrix} 0 & k_1 \\ 0 & 0 \end{bmatrix}$,
$L_1 = \begin{bmatrix} 0 \\ l_1 \end{bmatrix}$, and $M_1 = \begin{bmatrix} m_1 & 0 \end{bmatrix}$
belong to the pattern classes of `(mechNode 0).A`, `(mechNode 0).B`, and `(mechNode 0).C`. -/
theorem msdClosedLoop_nodeOne_mem_patternClass {mass damp spring k₁ l₁ m₁ : ℝ}
    (hmass : mass ≠ 0) (hdamp : damp ≠ 0) (hspring : spring ≠ 0)
    (hk₁ : k₁ ≠ 0) (hl₁ : l₁ ≠ 0) (hm₁ : m₁ ≠ 0) :
    msdClosedLoopA mass damp spring (Matrix.of ![![0, k₁], ![0, 0]])
        (Matrix.of ![![0], ![l₁]]) (Matrix.of ![![m₁, 0]]) ∈ patternClass (mechNode 0).A ∧
      msdClosedLoopB mass ∈ patternClass (mechNode 0).B ∧
      msdClosedLoopC ∈ patternClass (mechNode 0).C := by
  refine ⟨?_, msdClosedLoopB_mem_patternClass hmass 0, msdClosedLoopC_mem_patternClass 0⟩
  rw [msdClosedLoopA_eq_of, mem_patternClass_iff]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [mechNode, mechNodeA1, hmass, hdamp, hspring, hk₁, hl₁, hm₁]

/-- Physical realization of the second mechanical node system with an unconstrained real gain
`m₂₁ : ℝ` (witnessing both zero and nonzero values at the `?` entry) and nonzero gains
`k₂ ≠ 0`, `l₂ ≠ 0`, `m₂₂ ≠ 0`. -/
theorem msdClosedLoop_nodeTwo_mem_patternClass {mass damp spring k₂ l₂ m₂₁ m₂₂ : ℝ}
    (hmass : mass ≠ 0) (hdamp : damp ≠ 0) (hspring : spring ≠ 0)
    (hk₂ : k₂ ≠ 0) (hl₂ : l₂ ≠ 0) (hm₂₂ : m₂₂ ≠ 0) :
    msdClosedLoopA mass damp spring (Matrix.of ![![0, 0], ![k₂, 0]])
        (Matrix.of ![![l₂], ![0]]) (Matrix.of ![![m₂₁, m₂₂]]) ∈ patternClass (mechNode 1).A := by
  rw [msdClosedLoopA_eq_of, mem_patternClass_iff]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [mechNode, mechNodeA2, hmass, hdamp, hspring, hk₂, hl₂, hm₂₂]

/-- Concrete dynamic-controller state matrices $K_k \in \mathbb{R}^{2 \times 2}$ realizing each of
the seven mechanical node systems. -/
def mechControllerK : Fin 7 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![Matrix.of ![![0, 1], ![0, 0]], Matrix.of ![![0, 0], ![1, 0]],
    Matrix.of ![![0, 1], ![1, 0]], Matrix.of ![![0, 1], ![0, 0]],
    Matrix.of ![![0, 1], ![1, 0]], Matrix.of ![![1, 1], ![0, 0]],
    Matrix.of ![![0, 1], ![0, 0]]]

/-- Concrete dynamic-controller input matrices $L_k \in \mathbb{R}^{2 \times 1}$ realizing each of
the seven mechanical node systems. -/
def mechControllerL : Fin 7 → Matrix (Fin 2) (Fin 1) ℝ :=
  ![Matrix.of ![![0], ![1]], Matrix.of ![![1], ![0]], Matrix.of ![![1], ![0]],
    Matrix.of ![![0], ![1]], Matrix.of ![![1], ![0]], Matrix.of ![![0], ![1]],
    Matrix.of ![![0], ![1]]]

/-- Concrete dynamic-controller output matrices $M_k \in \mathbb{R}^{1 \times 2}$ realizing each of
the seven mechanical node systems. -/
def mechControllerM : Fin 7 → Matrix (Fin 1) (Fin 2) ℝ :=
  ![Matrix.of ![![1, 0]], Matrix.of ![![0, 1]], Matrix.of ![![0, 0]],
    Matrix.of ![![1, 0]], Matrix.of ![![0, 0]], Matrix.of ![![0, 0]],
    Matrix.of ![![1, 0]]]

/-- For every node `k : Fin 7` and every triple of nonzero physical parameters `mass ≠ 0`,
`damp ≠ 0`, `spring ≠ 0`, the closed-loop system formed with `(mechControllerK k,
mechControllerL k, mechControllerM k)` belongs to `(mechNode k)`'s pattern classes. -/
theorem msdClosedLoop_mechController_mem_patternClass {mass damp spring : ℝ}
    (hmass : mass ≠ 0) (hdamp : damp ≠ 0) (hspring : spring ≠ 0) (k : Fin 7) :
    msdClosedLoopA mass damp spring (mechControllerK k) (mechControllerL k) (mechControllerM k) ∈
        patternClass (mechNode k).A ∧
      msdClosedLoopB mass ∈ patternClass (mechNode k).B ∧
      msdClosedLoopC ∈ patternClass (mechNode k).C := by
  refine ⟨?_, msdClosedLoopB_mem_patternClass hmass k, msdClosedLoopC_mem_patternClass k⟩
  rw [msdClosedLoopA_eq_of, mem_patternClass_iff]
  intro i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [mechNode, mechNodeA1, mechNodeA2, mechNodeA3, mechNodeA6,
      mechControllerK, mechControllerL, mechControllerM, hmass, hdamp, hspring]

/-- Every node `mechNode k` (`k : Fin 7`) admits a concrete physical mass-spring-damper + dynamic
controller realization with strictly positive mass, damping, and spring constants. -/
theorem exists_positive_msd_realization_mechNode (k : Fin 7) :
    ∃ (mass damp spring : ℝ) (K : Matrix (Fin 2) (Fin 2) ℝ)
      (L : Matrix (Fin 2) (Fin 1) ℝ) (M : Matrix (Fin 1) (Fin 2) ℝ),
      0 < mass ∧ 0 < damp ∧ 0 < spring ∧
      msdClosedLoopA mass damp spring K L M ∈ patternClass (mechNode k).A ∧
      msdClosedLoopB mass ∈ patternClass (mechNode k).B ∧
      msdClosedLoopC ∈ patternClass (mechNode k).C :=
  ⟨1, 1, 1, mechControllerK k, mechControllerL k, mechControllerM k,
    zero_lt_one, zero_lt_one, zero_lt_one,
    msdClosedLoop_mechController_mem_patternClass one_ne_zero one_ne_zero one_ne_zero k⟩

/-! ### 3. Graph-theoretic color-change walkthrough on the first node system -/

/-- Every node in `mechNode` satisfies the single-$\ast$ input/output condition `IsUnitStar`. -/
theorem isUnitStar_mechNode (k : Fin 7) : (mechNode k).IsUnitStar := by
  rw [SisoNode.isUnitStar_def, mechNode_B, mechNode_C, hasUnitStarCols_def, hasUnitStarRows_def]
  refine ⟨fun j ↦ Fin.eq_zero j ▸ ⟨1, rfl, fun i hi ↦ ?_⟩,
    fun i ↦ Fin.eq_zero i ▸ ⟨0, rfl, fun j hj ↦ ?_⟩⟩
  · fin_cases i <;> first | contradiction | rfl
  · fin_cases j <;> first | contradiction | rfl

/-- The unique input $\ast$-index of every mechanical node `mechNode k` is `1 : Fin 4` (the second
state coordinate). -/
@[simp] theorem inputIdx_mechNode (k : Fin 7) :
    (mechNode k).inputIdx (isUnitStar_mechNode k) = 1 :=
  ((mechNode k).eq_inputIdx_of_star (isUnitStar_mechNode k) (by rw [mechNode_B]; rfl)).symm

/-- The unique output $\ast$-index of every mechanical node `mechNode k` is `0 : Fin 4` (the first
state coordinate). -/
@[simp] theorem outputIdx_mechNode (k : Fin 7) :
    (mechNode k).outputIdx (isUnitStar_mechNode k) = 0 :=
  ((mechNode k).eq_outputIdx_of_star (isUnitStar_mechNode k) (by rw [mechNode_C]; rfl)).symm

/-- Explicit $5 \times 4$ stacked pattern matrix $\mathrm{col}(\mathcal{A}_1, \mathcal{C}_1)$ of
the first mechanical node system. -/
theorem stackedGraphMatrix_mechNode_zero :
    (mechNode 0).stackedGraphMatrix = Matrix.of ![![0, .star, 0, 0], ![.star, .star, .star, 0],
      ![0, 0, 0, .star], ![.star, 0, 0, 0], ![.star, 0, 0, 0]] := by
  ext i j; fin_cases i
  · exact ((mechNode 0).stackedGraphMatrix_apply_castSucc 0 j).trans (by fin_cases j <;> rfl)
  · exact ((mechNode 0).stackedGraphMatrix_apply_castSucc 1 j).trans (by fin_cases j <;> rfl)
  · exact ((mechNode 0).stackedGraphMatrix_apply_castSucc 2 j).trans (by fin_cases j <;> rfl)
  · exact ((mechNode 0).stackedGraphMatrix_apply_castSucc 3 j).trans (by fin_cases j <;> rfl)
  · exact ((mechNode 0).stackedGraphMatrix_apply_last j).trans (by fin_cases j <;> rfl)

/-- Exact $\ast$-edge set of $G(\mathrm{col}(\mathcal{A}_1, \mathcal{C}_1))$ on `Fin 5`:
`{(0, 1), (0, 3), (1, 0), (1, 1), (3, 2), (2, 1), (0, 4)}` in $0$-indexed vertex coordinates. -/
theorem starEdges_stackedGraphMatrix_mechNode_zero :
    starEdges (mechNode 0).stackedGraphMatrix =
      ({(0, 1), (0, 3), (1, 0), (1, 1), (3, 2), (2, 1), (0, 4)} : Finset (Fin 5 × Fin 5)) := by
  rw [stackedGraphMatrix_mechNode_zero]; decide

/-- The stacked pattern graph $G(\mathrm{col}(\mathcal{A}_1, \mathcal{C}_1))$ has no $?$-edges. -/
theorem qmarkEdges_stackedGraphMatrix_mechNode_zero :
    qmarkEdges (mechNode 0).stackedGraphMatrix = ∅ := by
  rw [stackedGraphMatrix_mechNode_zero]; decide

/-- First synchronous step of `colorStep` on $G(\mathrm{col}(\mathcal{A}_1, \mathcal{C}_1))$:
starting from all white vertices `∅`, vertex `2` forces `1` and vertex `3` forces `2`, yielding
`{1, 2}` (`{2, 3}` in $1$-indexed coordinates). -/
theorem colorStep_mechNode_zero_empty :
    colorStep (mechNode 0).stackedGraphMatrix ∅ = ({1, 2} : Finset (Fin 5)) := by
  rw [stackedGraphMatrix_mechNode_zero]; decide

/-- Second synchronous step of `colorStep` on $G(\mathrm{col}(\mathcal{A}_1, \mathcal{C}_1))$:
from `{1, 2}`, vertex `1` has unique white out-neighbor `0` along `(1, 0)`, yielding `{0, 1, 2}`
(`{1, 2, 3}` in $1$-indexed coordinates). -/
theorem colorStep_mechNode_zero_step_one :
    colorStep (mechNode 0).stackedGraphMatrix ({1, 2} : Finset (Fin 5)) =
      ({0, 1, 2} : Finset (Fin 5)) := by rw [stackedGraphMatrix_mechNode_zero]; decide

/-- Fixed-point termination of `colorStep` on $G(\mathrm{col}(\mathcal{A}_1, \mathcal{C}_1))$ at
`{0, 1, 2}`: vertex `0` retains two white out-neighbors `3` and `4`, so no further color changes
occur. -/
theorem colorStep_mechNode_zero_fixed :
    colorStep (mechNode 0).stackedGraphMatrix ({0, 1, 2} : Finset (Fin 5)) =
      ({0, 1, 2} : Finset (Fin 5)) := by rw [stackedGraphMatrix_mechNode_zero]; decide

/-- The derived set of $G(\mathrm{col}(\mathcal{A}_1, \mathcal{C}_1))$ equals `{0, 1, 2}`
(`{1, 2, 3}` in $1$-indexed coordinates). -/
theorem derivedSet_stackedGraphMatrix_mechNode_zero :
    derivedSet (mechNode 0).stackedGraphMatrix = ({0, 1, 2} : Finset (Fin 5)) := by
  rw [stackedGraphMatrix_mechNode_zero]; decide

/-- Direct pattern-independence verification via `isPatternIndependent_iff_mem_derivedSet`: the
input row $[\ast\;\ast\;\ast\;0]$ of `(mechNode 0).A` is independent of the complementary $4 \times
4$ block $\mathrm{col}(\mathcal{A}_{1,2}, \mathcal{C}_1)$. -/
theorem isPatternIndependent_mechNode_zero_inputRow :
    IsPatternIndependent (Matrix.of ![![.star, .star, .star, 0]])
      (Matrix.of ![![0, .star, 0, 0], ![0, 0, 0, .star],
        ![.star, 0, 0, 0], ![.star, 0, 0, 0]]) := by
  rw [isPatternIndependent_iff_mem_derivedSet]; decide

/-- Graph-theoretic deduction that `(mechNode 0)` satisfies `(S1)` via
`SisoNode.satisfiesS1_iff_mem_derivedSet` and `derivedSet_stackedGraphMatrix_mechNode_zero`. -/
theorem satisfiesS1_mechNode_zero :
    (mechNode 0).SatisfiesS1 (isUnitStar_mechNode 0) := by
  rw [SisoNode.satisfiesS1_iff_mem_derivedSet, inputIdx_mechNode,
    derivedSet_stackedGraphMatrix_mechNode_zero]
  have hv : SisoNode.stateVertex (1 : Fin 4) = (1 : Fin 5) := Fin.ext rfl
  rw [hv]; decide

/-- Graph-theoretic deduction that `(mechNode 0)` satisfies classification condition `.C1`. -/
theorem satisfiesCondition_mechNode_zero_C1 :
    (mechNode 0).SatisfiesCondition (isUnitStar_mechNode 0) .C1 :=
  (SisoNode.satisfiesCondition_C1 (mechNode 0) (isUnitStar_mechNode 0)).mpr
    satisfiesS1_mechNode_zero

/-! ### 4. Scalable reduction and controllability of the $28$-state mechanical network -/

/-- Full row rank of $[\mathcal{A}_k\;\mathcal{B}_k]$ for all seven mechanical node systems. -/
theorem hasFullRowRank_mechNode (k : Fin 7) :
    HasFullRowRank (Matrix.fromCols (mechNode k).A (mechNode k).B) := by
  fin_cases k <;> exact (hasFullRowRank_iff_rowDerivedSet_eq_univ _).mpr (by decide)

/-- Full row rank of $[\bar{\mathcal{A}}_k\;\mathcal{B}_k]$ for all seven mechanical node
systems. -/
theorem hasFullRowRank_diagModify_mechNode (k : Fin 7) :
    HasFullRowRank (Matrix.fromCols (diagModify (mechNode k).A) (mechNode k).B) := by
  fin_cases k <;> exact (hasFullRowRank_iff_rowDerivedSet_eq_univ _).mpr (by decide)

/-- Every individual mechanical node system `((mechNode k).A, (mechNode k).B)` is strongly
structurally controllable. -/
theorem isStronglyStructurallyControllable_mechNode (k : Fin 7) :
    IsStronglyStructurallyControllable (mechNode k).A (mechNode k).B :=
  (isStronglyStructurallyControllable_iff_hasFullRowRank _ _).mpr
    ⟨hasFullRowRank_mechNode k, hasFullRowRank_diagModify_mechNode k⟩

/-- Classification vector of `(mechNode k)` (`k : Fin 7`), reducing state dimensions $(4, 4, 4, 4,
4, 4, 4)$ to standard dimensions $(2, 2, 1, 2, 1, 2, 2)$ of total dimension $12$. -/
def mechCondA : Fin 7 → NodeCondition := ![.C1, .C1, .C3, .C1, .C3, .C6, .C1]

/-- Classification vector of `(mechNode k).diagModify` (`k : Fin 7`), reducing state dimensions
$(4, 4, 4, 4, 4, 4, 4)$ to standard dimensions $(1, 1, 2, 1, 2, 2, 1)$ of total dimension $10$. -/
def mechCondDiagA : Fin 7 → NodeCondition := ![.C5, .C5, .C6, .C5, .C6, .C6, .C5]

/-- The unreduced $7$-node mechanical network has total state-space dimension $28$, while the two
reduced standard-node networks have state-space dimensions $12$ and $10$. -/
theorem card_mechNetwork_dimensions :
    Fintype.card (Σ _ : Fin 7, Fin 4) = 28 ∧
      Fintype.card (Σ k : Fin 7, Fin (mechCondA k).stdDim) = 12 ∧
      Fintype.card (Σ k : Fin 7, Fin (mechCondDiagA k).stdDim) = 10 := by decide

private lemma mechNode_B_one_eq_star (k : Fin 7) : (mechNode k).B 1 0 = .star := by
  rw [mechNode_B]; rfl

/-- Single-graph fast classification of `(mechNode k)` matches `mechCondA k` for every `k`. -/
theorem fastConditionA_mechNode (k : Fin 7) :
    fastConditionA mechNode (fun _ ↦ 1) k = mechCondA k := by fin_cases k <;> decide

/-- Single-graph fast classification of `(mechNode k).diagModify` matches `mechCondDiagA k` for
every `k`. -/
theorem fastConditionDiagA_mechNode (k : Fin 7) :
    fastConditionDiagA mechNode (fun _ ↦ 1) k = mechCondDiagA k := by fin_cases k <;> decide

/-- Each mechanical node system `(mechNode k)` satisfies condition `mechCondA k`. -/
theorem satisfiesCondition_mechNode (k : Fin 7) :
    (mechNode k).SatisfiesCondition (isUnitStar_mechNode k) (mechCondA k) := by
  rw [← (mechNode k).conditionOf_eq_iff (isUnitStar_mechNode k) (hasFullRowRank_mechNode k),
    ← fastConditionA_eq_conditionOf isUnitStar_mechNode hasFullRowRank_mechNode
      mechNode_B_one_eq_star k, fastConditionA_mechNode]

/-- Each diagonally modified mechanical node system `(mechNode k).diagModify` satisfies condition
`mechCondDiagA k`. -/
theorem satisfiesCondition_diagModify_mechNode (k : Fin 7) :
    ((mechNode k).diagModify).SatisfiesCondition
      (((mechNode k).isUnitStar_diagModify_iff).mpr (isUnitStar_mechNode k))
      (mechCondDiagA k) := by
  rw [← ((mechNode k).diagModify).conditionOf_eq_iff _ (hasFullRowRank_diagModify_mechNode k),
    ← fastConditionDiagA_eq_conditionOf isUnitStar_mechNode hasFullRowRank_diagModify_mechNode
      mechNode_B_one_eq_star k, fastConditionDiagA_mechNode]

/-- The $12 \times 16$ reduced standard-node augmented pattern matrix
$[\hat{\mathcal{A}} + \hat{\mathcal{B}}\mathcal{W}\hat{\mathcal{C}}\;\;
\hat{\mathcal{B}}\mathcal{H}]$ has full row rank. -/
theorem hasFullRowRank_reduced_mechCondA :
    HasFullRowRank (sisoAugmentedMatrix (fun k ↦ standardNode (mechCondA k)) mechW mechH) :=
  (hasFullRowRank_iff_rowDerivedSet_eq_univ _).mpr (by decide)

/-- The $10 \times 14$ reduced diagonally modified standard-node augmented pattern matrix
$[\hat{\bar{\mathcal{A}}} + \hat{\bar{\mathcal{B}}}\mathcal{W}\hat{\bar{\mathcal{C}}}\;\;
\hat{\bar{\mathcal{B}}}\mathcal{H}]$ has full row rank. -/
theorem hasFullRowRank_reduced_mechCondDiagA :
    HasFullRowRank (sisoAugmentedMatrix (fun k ↦ standardNode (mechCondDiagA k)) mechW mechH) :=
  (hasFullRowRank_iff_rowDerivedSet_eq_univ _).mpr (by decide)

/-- Main concrete scalable controllability theorem: the $7$-node, $28$-state structured mechanical
network `(mechNode, mechW, mechH)` is strongly structurally controllable. -/
theorem isSisoNetworkControllable_mechNetwork :
    IsSisoNetworkControllable mechNode mechW mechH :=
  (isSisoNetworkControllable_iff_standardNode_family isUnitStar_mechNode
    isStronglyStructurallyControllable_mechNode satisfiesCondition_mechNode
    satisfiesCondition_diagModify_mechNode mechW mechH).mpr
    ⟨hasFullRowRank_reduced_mechCondA, hasFullRowRank_reduced_mechCondDiagA⟩

/-- Strong structural controllability of the $28$-state mechanical `StructuredNetwork`
`sisoStructuredNetwork mechNode mechW mechH`. -/
theorem isControllable_mechStructuredNetwork :
    (sisoStructuredNetwork mechNode mechW mechH).IsControllable :=
  (sisoStructuredNetwork_isControllable_iff mechNode mechW mechH).mpr
    isSisoNetworkControllable_mechNetwork

/-- Physical realization controllability corollary: for any seven actuated mass-spring-damper
plants with arbitrary nonzero masses, damping constants, and spring constants coupled via
`(mechControllerK, mechControllerL, mechControllerM)` over any coupling matrix `W ∈ patternClass
mechW` and external input matrix `H ∈ patternClass mechH`, the resulting $28$-state interconnected
linear control system is controllable. -/
theorem isControllable_mechNetwork_physical_realization {mass damp spring : Fin 7 → ℝ}
    (hmass : ∀ k, mass k ≠ 0) (hdamp : ∀ k, damp k ≠ 0) (hspring : ∀ k, spring k ≠ 0)
    {W : Matrix (Fin 7) (Fin 7) ℝ} (hW : W ∈ patternClass mechW)
    {H : Matrix (Fin 7) (Fin 4) ℝ} (hH : H ∈ patternClass mechH) :
    let A := Matrix.blockDiagonal' fun k ↦ msdClosedLoopA (mass k) (damp k) (spring k)
      (mechControllerK k) (mechControllerL k) (mechControllerM k)
    let B := Matrix.blockDiagonal' fun k ↦ msdClosedLoopB (mass k)
    let C := Matrix.blockDiagonal' fun _ : Fin 7 ↦ msdClosedLoopC
    Matrix.IsControllable
      (A + B * W.submatrix Sigma.fst Sigma.fst * C) (B * H.submatrix Sigma.fst id) := by
  intro A B C
  let net := sisoStructuredNetwork mechNode mechW mechH
  have hmem := fun k ↦ msdClosedLoop_mechController_mem_patternClass (hmass k) (hdamp k)
    (hspring k) k
  have hA : A ∈ patternClass net.blockA :=
    net.blockA_def ▸ blockDiagonal'_mem_patternClass_iff.mpr fun k ↦ (hmem k).1
  have hB : B ∈ patternClass net.blockB :=
    net.blockB_def ▸ blockDiagonal'_mem_patternClass_iff.mpr fun k ↦ (hmem k).2.1
  have hC : C ∈ patternClass net.blockC :=
    net.blockC_def ▸ blockDiagonal'_mem_patternClass_iff.mpr fun k ↦ (hmem k).2.2
  have hW' : W.submatrix Sigma.fst Sigma.fst ∈ patternClass net.W :=
    mem_patternClass_iff.mpr fun x y ↦ sisoStructuredNetwork_W_apply mechNode mechW mechH x y ▸
      (mem_patternClass_iff.mp hW) x.1 y.1
  have hH' : H.submatrix Sigma.fst id ∈ patternClass net.H :=
    mem_patternClass_iff.mpr fun x l ↦ sisoStructuredNetwork_H_apply mechNode mechW mechH x l ▸
      (mem_patternClass_iff.mp hH) x.1 l
  exact isControllable_mechStructuredNetwork A hA B hB C hC _ hW' _ hH'

end Papers.arxiv_2012_09087
