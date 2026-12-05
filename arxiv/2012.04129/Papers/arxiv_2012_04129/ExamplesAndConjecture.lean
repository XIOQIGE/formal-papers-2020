/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter Ashwin and Claire M. Postlethwaite, "Excitable Networks for Finite State Computation with
Continuous Time Recurrent Neural Networks", arXiv:2012.04129v1, https://arxiv.org/abs/2012.04129.
Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2012_04129.MainTheorem

import Mathlib.Tactic.FinCases

/-!
# Network Examples and Almost-Complete Realisation Conjecture (Sections 3.2–3.4 & 4)

This module formalizes the three network examples from Sections 3.2–3.4 and Conjecture 1
from Section 4 of Peter Ashwin and Claire M. Postlethwaite (`arXiv:2012.04129`):

1. **Three-vertex cycle (Section 3.2, Eq. (19))**: `threeCycleGraph`,
   admissibility and sink-freeness, equivalence of the explicit 3-node ODE `threeNodeField`
   with `ctrnnField`, and $\mathbb{Z}_3$-cyclic shift equivariance.
2. **Four-node Kirk–Silber network (Section 3.3, Eqs. (20)–(21))**:
   `kirkSilberGraph`, equivalence of `kirkSilberField` with `ctrnnJField`, reduction on active
   coordinates `(J₂, J₃, J₄)` along the boundary face `J₁ = 0` (`kirkSilberField_cons_zero_succ`),
   and transverse suppression of co-active `(0, 1, 1) + O(ε)` interior equilibria when
   `w_s + max 0 w_{p_3} + w_t / 2 ≤ θ` with `w_t ≤ 0`
   (`not_exists_kirkSilber_sub3_coactive_of_wt_lt`).
   (Genuine interior equilibria in `(0, 1)³` and `(0, 1)⁴` are proved in `KirkSilberEquilibria`.)
3. **Ten-node network (Section 3.4, Figure 9)**: `tenNodeGraph`, admissibility, sink-freeness,
   and existence of an excitable network realization via `theorem_main`.
4. **Conjecture 1 (Section 4)**: `almostCompleteRealisationConjecture : Prop`
   asserting the existence of an open parameter region yielding an almost complete realization
   for small `ε > 0`, any `θ > 0`, and sufficiently small threshold `δ > 0`.

## Source correspondence

Corresponds to `ctrnn_biocyb_resubmission.tex`, Sections 3.2–3.4
(Eqs. (19)–(21), Figure 9) and Section 4 (Conjecture 1).
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2012_04129

/-! ### 1. Three-Vertex Cycle (Section 3.2, Eq. (19)) -/

section ThreeNodeCycle

/-- Directed 3-cycle `0 → 1 → 2 → 0` (Section 3.2). -/
def threeCycleGraph : Digraph (Fin 3) where
  Adj i j := j = i + 1

/-- Decidability of adjacency in `threeCycleGraph`. -/
instance instDecidableRelThreeCycleGraphAdj : DecidableRel threeCycleGraph.Adj := fun i j ↦ by
  unfold threeCycleGraph
  infer_instance

@[simp]
lemma threeCycleGraph_adj_iff (i j : Fin 3) : threeCycleGraph.Adj i j ↔ j = i + 1 :=
  Iff.rfl

/-- `threeCycleGraph` is an admissible directed graph (loopless, oriented, no `Δ`-cliques). -/
lemma isAdmissibleGraph_threeCycleGraph : IsAdmissibleGraph threeCycleGraph := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h; fin_cases i <;> revert h <;> decide
  · intro i j h; fin_cases i <;> fin_cases j <;> revert h <;> decide
  · intro i j k h; fin_cases i <;> fin_cases j <;> fin_cases k <;> revert h <;> decide

/-- Every vertex of `threeCycleGraph` has an outgoing edge. -/
lemma isSinkFree_threeCycleGraph : IsSinkFree threeCycleGraph := by
  intro i
  exact ⟨i + 1, rfl⟩

/-- Explicit three-node CTRNN vector field (Eq. (19)) in `y`-coordinates. -/
noncomputable def threeNodeField (ε θ ws wm wp : ℝ) (y : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => -y 0 + ws * phiS ε θ (y 0) + wm * phiS ε θ (y 1) + wp * phiS ε θ (y 2)
  | 1 => -y 1 + ws * phiS ε θ (y 1) + wm * phiS ε θ (y 2) + wp * phiS ε θ (y 0)
  | 2 => -y 2 + ws * phiS ε θ (y 2) + wm * phiS ε θ (y 0) + wp * phiS ε θ (y 1)

/-- `threeNodeField` coincides coordinatewise with the general input-free `ctrnnField` on
`threeCycleGraph` with weight matrix `ctrnnWeight threeCycleGraph ws wm 0 wp`. -/
theorem threeNodeField_eq_ctrnnField (ε θ ws wm wp : ℝ) (y : Fin 3 → ℝ) (i : Fin 3) :
    threeNodeField ε θ ws wm wp y i =
      ctrnnField (phiS ε θ) (ctrnnWeight threeCycleGraph ws wm 0 wp) 0
        ((WithLp.equiv 2 (Fin 3 → ℝ)).symm y) i := by
  have h1 : threeCycleGraph.IsLoopless := isAdmissibleGraph_threeCycleGraph.isLoopless
  have h2 : threeCycleGraph.IsOriented := isAdmissibleGraph_threeCycleGraph.isOriented
  simp only [ctrnnField_apply, PiLp.zero_apply, add_zero, Fin.sum_univ_three]
  fin_cases i
  · change threeNodeField ε θ ws wm wp y 0 =
      -y 0 + (ctrnnWeight threeCycleGraph ws wm 0 wp 0 0 * phiS ε θ (y 0) +
        ctrnnWeight threeCycleGraph ws wm 0 wp 0 1 * phiS ε θ (y 1) +
        ctrnnWeight threeCycleGraph ws wm 0 wp 0 2 * phiS ε θ (y 2))
    rw [ctrnnWeight_diag h1 ws wm 0 wp 0,
      ctrnnWeight_outgoing h1 h2 ws wm 0 wp (show threeCycleGraph.Adj 0 1 by decide),
      ctrnnWeight_incoming h1 h2 ws wm 0 wp (show threeCycleGraph.Adj 2 0 by decide)]
    dsimp [threeNodeField]; ring
  · change threeNodeField ε θ ws wm wp y 1 =
      -y 1 + (ctrnnWeight threeCycleGraph ws wm 0 wp 1 0 * phiS ε θ (y 0) +
        ctrnnWeight threeCycleGraph ws wm 0 wp 1 1 * phiS ε θ (y 1) +
        ctrnnWeight threeCycleGraph ws wm 0 wp 1 2 * phiS ε θ (y 2))
    rw [ctrnnWeight_incoming h1 h2 ws wm 0 wp (show threeCycleGraph.Adj 0 1 by decide),
      ctrnnWeight_diag h1 ws wm 0 wp 1,
      ctrnnWeight_outgoing h1 h2 ws wm 0 wp (show threeCycleGraph.Adj 1 2 by decide)]
    dsimp [threeNodeField]; ring
  · change threeNodeField ε θ ws wm wp y 2 =
      -y 2 + (ctrnnWeight threeCycleGraph ws wm 0 wp 2 0 * phiS ε θ (y 0) +
        ctrnnWeight threeCycleGraph ws wm 0 wp 2 1 * phiS ε θ (y 1) +
        ctrnnWeight threeCycleGraph ws wm 0 wp 2 2 * phiS ε θ (y 2))
    rw [ctrnnWeight_outgoing h1 h2 ws wm 0 wp (show threeCycleGraph.Adj 2 0 by decide),
      ctrnnWeight_incoming h1 h2 ws wm 0 wp (show threeCycleGraph.Adj 1 2 by decide),
      ctrnnWeight_diag h1 ws wm 0 wp 2]
    dsimp [threeNodeField]; ring

/-- Cyclic $\mathbb{Z}_3$-equivariance of `threeNodeField` (Section 3.2): shifting coordinates by
`i ↦ i + 1` conjugates the vector field, permuting the three equilibrium branches. -/
theorem threeNodeField_cyclic_shift (ε θ ws wm wp : ℝ) (y : Fin 3 → ℝ) (i : Fin 3) :
    threeNodeField ε θ ws wm wp (fun j ↦ y (j + 1)) i =
      threeNodeField ε θ ws wm wp y (i + 1) := by
  fin_cases i <;> rfl

end ThreeNodeCycle

/-! ### 2. Four-Node Kirk–Silber Network (Section 3.3, Eqs. (20)–(21))
-/

section KirkSilberNetwork

/-- Four-vertex Kirk–Silber directed graph (Section 3.3):
edges `0 → 1`, `1 → 2`, `1 → 3`, `2 → 0`, `3 → 0` (0-based indexing for vertices `1, 2, 3, 4`). -/
def kirkSilberGraph : Digraph (Fin 4) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ (j = 2 ∨ j = 3)) ∨ ((i = 2 ∨ i = 3) ∧ j = 0)

/-- Decidability of adjacency in `kirkSilberGraph`. -/
instance instDecidableRelKirkSilberGraphAdj : DecidableRel kirkSilberGraph.Adj := fun i j ↦ by
  unfold kirkSilberGraph
  infer_instance

/-- `kirkSilberGraph` is an admissible directed graph. -/
lemma isAdmissibleGraph_kirkSilberGraph : IsAdmissibleGraph kirkSilberGraph := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h; fin_cases i <;> revert h <;> decide
  · intro i j h; fin_cases i <;> fin_cases j <;> revert h <;> decide
  · intro i j k h; fin_cases i <;> fin_cases j <;> fin_cases k <;> revert h <;> decide

/-- `kirkSilberGraph` is sink-free. -/
lemma isSinkFree_kirkSilberGraph : IsSinkFree kirkSilberGraph := by
  intro i
  fin_cases i
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨0, by decide⟩

/-- Four-dimensional Kirk–Silber ODE vector field in `J`-coordinates (Eq. (20)). -/
noncomputable def kirkSilberField (ε θ ws wm wp wp₃ wp₄ wt : ℝ) (J : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => ε⁻¹ * J 0 * (1 - J 0) * (-phiSInv ε θ (J 0) + ws * J 0 + wm * J 1 + wp * J 2 + wp * J 3)
  | 1 => ε⁻¹ * J 1 * (1 - J 1) * (-phiSInv ε θ (J 1) + wp * J 0 + ws * J 1 + wm * J 2 + wm * J 3)
  | 2 => ε⁻¹ * J 2 * (1 - J 2) * (-phiSInv ε θ (J 2) + wm * J 0 + wp₃ * J 1 + ws * J 2 + wt * J 3)
  | 3 => ε⁻¹ * J 3 * (1 - J 3) * (-phiSInv ε θ (J 3) + wm * J 0 + wp₄ * J 1 + wt * J 2 + ws * J 3)

/-- When `w_{p_3} = w_{p_4} = w_p`, `kirkSilberField` equals `ctrnnJField` with weight matrix
`ctrnnWeight kirkSilberGraph ws wm wt wp`. -/
theorem kirkSilberField_eq_ctrnnJField (ε θ ws wm wp wt : ℝ) (J : Fin 4 → ℝ) (i : Fin 4) :
    kirkSilberField ε θ ws wm wp wp wp wt J i =
      ctrnnJField ε θ (ctrnnWeight kirkSilberGraph ws wm wt wp) J i := by
  have h1 : kirkSilberGraph.IsLoopless := isAdmissibleGraph_kirkSilberGraph.isLoopless
  have h2 : kirkSilberGraph.IsOriented := isAdmissibleGraph_kirkSilberGraph.isOriented
  rw [ctrnnJField_def, Fin.sum_univ_four]
  fin_cases i
  · change kirkSilberField ε θ ws wm wp wp wp wt J 0 =
      ε⁻¹ * J 0 * (1 - J 0) * (-phiSInv ε θ (J 0) +
        (ctrnnWeight kirkSilberGraph ws wm wt wp 0 0 * J 0 +
         ctrnnWeight kirkSilberGraph ws wm wt wp 0 1 * J 1 +
         ctrnnWeight kirkSilberGraph ws wm wt wp 0 2 * J 2 +
         ctrnnWeight kirkSilberGraph ws wm wt wp 0 3 * J 3))
    rw [ctrnnWeight_diag h1 ws wm wt wp 0,
      ctrnnWeight_outgoing h1 h2 ws wm wt wp (show kirkSilberGraph.Adj 0 1 by decide),
      ctrnnWeight_incoming h1 h2 ws wm wt wp (show kirkSilberGraph.Adj 2 0 by decide),
      ctrnnWeight_incoming h1 h2 ws wm wt wp (show kirkSilberGraph.Adj 3 0 by decide)]
    dsimp [kirkSilberField]; ring
  · change kirkSilberField ε θ ws wm wp wp wp wt J 1 =
      ε⁻¹ * J 1 * (1 - J 1) * (-phiSInv ε θ (J 1) +
        (ctrnnWeight kirkSilberGraph ws wm wt wp 1 0 * J 0 +
         ctrnnWeight kirkSilberGraph ws wm wt wp 1 1 * J 1 +
         ctrnnWeight kirkSilberGraph ws wm wt wp 1 2 * J 2 +
         ctrnnWeight kirkSilberGraph ws wm wt wp 1 3 * J 3))
    rw [ctrnnWeight_incoming h1 h2 ws wm wt wp (show kirkSilberGraph.Adj 0 1 by decide),
      ctrnnWeight_diag h1 ws wm wt wp 1,
      ctrnnWeight_outgoing h1 h2 ws wm wt wp (show kirkSilberGraph.Adj 1 2 by decide),
      ctrnnWeight_outgoing h1 h2 ws wm wt wp (show kirkSilberGraph.Adj 1 3 by decide)]
    dsimp [kirkSilberField]; ring
  · change kirkSilberField ε θ ws wm wp wp wp wt J 2 =
      ε⁻¹ * J 2 * (1 - J 2) * (-phiSInv ε θ (J 2) +
        (ctrnnWeight kirkSilberGraph ws wm wt wp 2 0 * J 0 +
         ctrnnWeight kirkSilberGraph ws wm wt wp 2 1 * J 1 +
         ctrnnWeight kirkSilberGraph ws wm wt wp 2 2 * J 2 +
         ctrnnWeight kirkSilberGraph ws wm wt wp 2 3 * J 3))
    rw [ctrnnWeight_outgoing h1 h2 ws wm wt wp (show kirkSilberGraph.Adj 2 0 by decide),
      ctrnnWeight_incoming h1 h2 ws wm wt wp (show kirkSilberGraph.Adj 1 2 by decide),
      ctrnnWeight_diag h1 ws wm wt wp 2,
      ctrnnWeight_disjoint ws wm wt wp (by decide) (by decide) (by decide)]
    dsimp [kirkSilberField]; ring
  · change kirkSilberField ε θ ws wm wp wp wp wt J 3 =
      ε⁻¹ * J 3 * (1 - J 3) * (-phiSInv ε θ (J 3) +
        (ctrnnWeight kirkSilberGraph ws wm wt wp 3 0 * J 0 +
         ctrnnWeight kirkSilberGraph ws wm wt wp 3 1 * J 1 +
         ctrnnWeight kirkSilberGraph ws wm wt wp 3 2 * J 2 +
         ctrnnWeight kirkSilberGraph ws wm wt wp 3 3 * J 3))
    rw [ctrnnWeight_outgoing h1 h2 ws wm wt wp (show kirkSilberGraph.Adj 3 0 by decide),
      ctrnnWeight_incoming h1 h2 ws wm wt wp (show kirkSilberGraph.Adj 1 3 by decide),
      ctrnnWeight_disjoint ws wm wt wp (by decide) (by decide) (by decide),
      ctrnnWeight_diag h1 ws wm wt wp 3]
    dsimp [kirkSilberField]; ring

/-- Three-dimensional subsystem of Eq. (20) obtained by setting `J₁ = 0`
(Eq. (21)) in coordinates `(J₂, J₃, J₄) ∈ (0, 1)³` indexed by `0, 1, 2`. -/
noncomputable def kirkSilberSubsystemField (ε θ ws wm wp₃ wp₄ wt : ℝ) (J : Fin 3 → ℝ) :
    Fin 3 → ℝ
  | 0 => ε⁻¹ * J 0 * (1 - J 0) * (-phiSInv ε θ (J 0) + ws * J 0 + wm * J 1 + wm * J 2)
  | 1 => ε⁻¹ * J 1 * (1 - J 1) * (-phiSInv ε θ (J 1) + wp₃ * J 0 + ws * J 1 + wt * J 2)
  | 2 => ε⁻¹ * J 2 * (1 - J 2) * (-phiSInv ε θ (J 2) + wp₄ * J 0 + wt * J 1 + ws * J 2)

/-- Along the continuous extension to the boundary face `J₁ = 0` (`Fin.cons 0 J` for interior
`(J₂, J₃, J₄) ∈ (0, 1)³`), the active components `1, 2, 3` of `kirkSilberField` coincide with
`kirkSilberSubsystemField` (Eq. (21)). Note that `{J₁ = 0}` lies on the boundary of
`[0, 1]⁴` outside the domain `(0, 1)⁴` of `phiSInv` on coordinate `0`, so genuine smooth CTRNN
equilibria live in the interior `(0, 1)⁴` (or `(0, 1)³` for the 3D subsystem). -/
theorem kirkSilberField_cons_zero_succ (ε θ ws wm wp wp₃ wp₄ wt : ℝ)
    (J : Fin 3 → ℝ) (i : Fin 3) :
    kirkSilberField ε θ ws wm wp wp₃ wp₄ wt (Fin.cons 0 J) i.succ =
      kirkSilberSubsystemField ε θ ws wm wp₃ wp₄ wt J i := by
  let v : Fin 4 → ℝ := Fin.cons 0 J
  have h0 : v 0 = 0 := rfl
  have h1 : v 1 = J 0 := rfl
  have h2 : v 2 = J 1 := rfl
  have h3 : v 3 = J 2 := rfl
  fin_cases i
  · change kirkSilberField ε θ ws wm wp wp₃ wp₄ wt v 1 =
      kirkSilberSubsystemField ε θ ws wm wp₃ wp₄ wt J 0
    dsimp only [kirkSilberField, kirkSilberSubsystemField]
    rw [h0, h1, h2, h3]; ring
  · change kirkSilberField ε θ ws wm wp wp₃ wp₄ wt v 2 =
      kirkSilberSubsystemField ε θ ws wm wp₃ wp₄ wt J 1
    dsimp only [kirkSilberField, kirkSilberSubsystemField]
    rw [h0, h1, h2, h3]; ring
  · change kirkSilberField ε θ ws wm wp wp₃ wp₄ wt v 3 =
      kirkSilberSubsystemField ε θ ws wm wp₃ wp₄ wt J 2
    dsimp only [kirkSilberField, kirkSilberSubsystemField]
    rw [h0, h1, h2, h3]; ring

/-- **Transverse suppression of co-active states in the Kirk–Silber 3D subsystem (Section 3.3,
line 643)**: for any real forward weights `w_{p_3}, w_{p_4}` (including positive excitatory weights
`w_{p_3}, w_{p_4} > 0`), when `w_t ≤ 0` is sufficiently negative that
`w_s + max 0 w_{p_3} + w_t / 2 ≤ θ` (capturing the `w_p`-dependent suppression threshold), the 3D
subsystem Eq. (21) admits **no** co-active interior equilibrium `(J₂, J₃, J₄) ∈ (0, 1)³`
with both `J₃ ≥ 1/2` and `J₄ ≥ 1/2` (ruling out the `(0, 1, 1) + O(ε)` state). -/
theorem not_exists_kirkSilber_sub3_coactive_of_wt_lt {ε θ ws wm wp₃ wp₄ wt : ℝ}
    (hε : 0 < ε) (hws : 0 < ws) (hwt_neg : wt ≤ 0) (hwt : ws + max 0 wp₃ + wt / 2 ≤ θ) :
    ¬ ∃ J : Fin 3 → ℝ,
      J 0 ∈ Ioo 0 1 ∧ J 1 ∈ Ioo 0 1 ∧ J 2 ∈ Ioo 0 1 ∧
      1 / 2 ≤ J 1 ∧ 1 / 2 ≤ J 2 ∧
      kirkSilberSubsystemField ε θ ws wm wp₃ wp₄ wt J = 0 := by
  rintro ⟨J, hJ0, hJ1, hJ2, hJ1_half, hJ2_half, heq⟩
  have h1 := congrFun heq 1
  simp only [kirkSilberSubsystemField, Pi.zero_apply] at h1
  have hfac : ε⁻¹ * J 1 * (1 - J 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (inv_ne_zero hε.ne') hJ1.1.ne') (sub_pos.mpr hJ1.2).ne'
  have hnull := (mul_eq_zero.mp h1).resolve_left hfac
  have hphi_ge : θ ≤ phiSInv ε θ (J 1) := by
    rw [phiSInv_def]
    have hlog : Real.log ((1 - J 1) / J 1) ≤ 0 := by
      refine Real.log_nonpos (div_nonneg (sub_nonneg.mpr hJ1.2.le) hJ1.1.le) ?_
      rw [div_le_one hJ1.1]
      linarith
    have hmul : ε * Real.log ((1 - J 1) / J 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε.le hlog
    linarith
  have hws_lt : ws * J 1 < ws := by
    simpa using mul_lt_mul_of_pos_left hJ1.2 hws
  have hwp3_le : wp₃ * J 0 ≤ max 0 wp₃ := by
    rcases le_total wp₃ 0 with hwp3 | hwp3
    · exact (mul_nonpos_of_nonpos_of_nonneg hwp3 hJ0.1.le).trans (le_max_left 0 wp₃)
    · exact (mul_le_of_le_one_right hwp3 hJ0.2.le).trans (le_max_right 0 wp₃)
  have hwt_le : wt * J 2 ≤ wt / 2 := by
    have h := mul_le_mul_of_nonpos_left hJ2_half hwt_neg
    linarith
  linarith [hnull, hphi_ge, hws_lt, hwp3_le, hwt_le, hwt]

end KirkSilberNetwork

/-! ### 3. Ten-Node Admissible Sink-Free Network (Section 3.4) -/

section TenNodeNetwork

/-- Concrete ten-node directed graph from Figure 9 (Section 3.4,
16 edges in 0-based indexing for vertices `1, ..., 10`), containing the 5-cycle
`0 → 3 → 6 → 2 → 7 → 0` (1-based `1 → 4 → 7 → 3 → 8 → 1`) and branching transitions
(`2 → 7, 9`, `4 → 7, 9`, `5 → 0, 4`, `6 → 2, 8`, `8 → 5, 9`, `9 → 0, 1`), with no 1-loops,
2-loops, `Δ`-cliques, or sinks. -/
def tenNodeGraph : Digraph (Fin 10) where
  Adj i j :=
    (i = 0 ∧ j = 3) ∨
    (i = 1 ∧ j = 2) ∨
    (i = 2 ∧ (j = 7 ∨ j = 9)) ∨
    (i = 3 ∧ j = 6) ∨
    (i = 4 ∧ (j = 7 ∨ j = 9)) ∨
    (i = 5 ∧ (j = 0 ∨ j = 4)) ∨
    (i = 6 ∧ (j = 2 ∨ j = 8)) ∨
    (i = 7 ∧ j = 0) ∨
    (i = 8 ∧ (j = 5 ∨ j = 9)) ∨
    (i = 9 ∧ (j = 0 ∨ j = 1))

/-- Decidability of adjacency in `tenNodeGraph`. -/
instance instDecidableRelTenNodeGraphAdj : DecidableRel tenNodeGraph.Adj := fun i j ↦ by
  unfold tenNodeGraph
  infer_instance

/-- `tenNodeGraph` satisfies `IsAdmissibleGraph` (no 1-loops, 2-loops, or `Δ`-cliques). -/
lemma isAdmissibleGraph_tenNodeGraph : IsAdmissibleGraph tenNodeGraph := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h; fin_cases i <;> revert h <;> decide
  · intro i j h; fin_cases i <;> fin_cases j <;> revert h <;> decide
  · intro i j k h; fin_cases i <;> fin_cases j <;> fin_cases k <;> revert h <;> decide

/-- `tenNodeGraph` is sink-free (`IsSinkFree tenNodeGraph`). -/
lemma isSinkFree_tenNodeGraph : IsSinkFree tenNodeGraph := by
  intro i
  fin_cases i
  · exact ⟨3, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨0, by decide⟩

/-- Explicit 5-cycle `0 → 3 → 6 → 2 → 7 → 0` (`1 → 4 → 7 → 3 → 8 → 1`, Section 3.4 line 753)
inside `tenNodeGraph`. -/
lemma tenNodeGraph_five_cycle :
    tenNodeGraph.Adj 0 3 ∧ tenNodeGraph.Adj 3 6 ∧ tenNodeGraph.Adj 6 2 ∧
      tenNodeGraph.Adj 2 7 ∧ tenNodeGraph.Adj 7 0 := by
  decide

/-- Existence of an excitable network realization of `tenNodeGraph` via `theorem_main`. -/
theorem tenNode_exists_realisingNetwork {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) :
    ∃ W_ex : Set (EuclideanSpace ℝ (Fin 6)), IsOpen W_ex ∧ W_ex.Nonempty ∧
      ∀ w ∈ W_ex,
        let p := vecToParams w
        ∃ (hp_eps : 0 < p.eps) (ξ : Fin 10 → EuclideanSpace ℝ (Fin 10)),
          let Φ := ctrnnFlow (lipschitzWith_phiP hp_eps p.theta)
            (ctrnnWeight tenNodeGraph p.ws p.wm p.wt p.wp) 0
          IsRealisingNetwork Φ (excitableNetwork Φ (Set.range ξ) δ) tenNodeGraph δ ξ :=
  theorem_main tenNodeGraph isAdmissibleGraph_tenNodeGraph hδ0 hδ1

end TenNodeNetwork

/-! ### 4. Conjecture 1: Almost-Complete Realisation -/

section AlmostCompleteConjecture

/-- **Conjecture 1**: for any admissible directed graph `G` on `Fin N`, any
`θ > 0`, and sufficiently small `ε > 0`, there exists `δ_c(ε, θ) > 0` such that for every
`0 < δ < δ_c` there is a nonempty open set `W_{ex} ⊆ ℝ⁴` of parameters `(w_s, w_m, w_t, w_p)` for
which the input-free CTRNN flow with piecewise-affine activation `phiP` and weights `ctrnnWeight G`
contains an excitable network `\Sigma_E = excitableNetwork φ (Set.range ξ) δ` of amplitude `δ` that
is an **almost complete realisation** (`IsAlmostCompleteRealisation`) of `G` with respect to
Lebesgue measure `MeasureTheory.volume` on `EuclideanSpace ℝ (Fin N)`. -/
def almostCompleteRealisationConjecture : Prop :=
  ∀ {N : ℕ} (G : Digraph (Fin N)),
    IsAdmissibleGraph G →
    ∀ {θ : ℝ}, 0 < θ →
      ∃ ε₀ > 0, ∀ {ε : ℝ} (hε : 0 < ε), ε < ε₀ →
        ∃ δc > 0, ∀ {δ : ℝ}, 0 < δ → δ < δc →
          ∃ W_ex : Set (Fin 4 → ℝ),
            IsOpen W_ex ∧ W_ex.Nonempty ∧
            ∀ p ∈ W_ex,
              let W := ctrnnWeight G (p 0) (p 1) (p 2) (p 3)
              let φ := ctrnnFlow (lipschitzWith_phiP hε θ) W 0
              ∃ ξ : Fin N → EuclideanSpace ℝ (Fin N),
                IsAlmostCompleteRealisation MeasureTheory.volume φ G δ ξ

/-- Definitional unfolding of `almostCompleteRealisationConjecture`. -/
theorem almostCompleteRealisationConjecture_def :
    almostCompleteRealisationConjecture ↔
      ∀ {N : ℕ} (G : Digraph (Fin N)),
        IsAdmissibleGraph G →
        ∀ {θ : ℝ}, 0 < θ →
          ∃ ε₀ > 0, ∀ {ε : ℝ} (hε : 0 < ε), ε < ε₀ →
            ∃ δc > 0, ∀ {δ : ℝ}, 0 < δ → δ < δc →
              ∃ W_ex : Set (Fin 4 → ℝ),
                IsOpen W_ex ∧ W_ex.Nonempty ∧
                ∀ p ∈ W_ex,
                  let W := ctrnnWeight G (p 0) (p 1) (p 2) (p 3)
                  let φ := ctrnnFlow (lipschitzWith_phiP hε θ) W 0
                  ∃ ξ : Fin N → EuclideanSpace ℝ (Fin N),
                    IsAlmostCompleteRealisation MeasureTheory.volume φ G δ ξ :=
  Iff.rfl

end AlmostCompleteConjecture

end Papers.arxiv_2012_04129
