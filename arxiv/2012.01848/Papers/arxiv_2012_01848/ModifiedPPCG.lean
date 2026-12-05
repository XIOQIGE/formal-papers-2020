/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Schiela, Matthias Stöcklein, Martin
   Weiser, "A Primal-Dual Projection Algorithm for Efficient Constraint Preconditioning",
   arXiv:2012.01848, https://arxiv.org/abs/2012.01848, DOI: https://doi.org/10.1137/20m1380739.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_01848.ProjectedPCG

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Modified Projected Preconditioned Conjugate Gradient Without Forward Operator Evaluation

Infinite-dimensional Banach/Hilbert-space formalization of Section 5.1 (lines 847–953) of
Schiela, Stöcklein, and Weiser, *A primal dual projection algorithm for efficient constraint
preconditioning* (`arXiv:2012.01848`):

1. **Surrogate saddle-point splitting and inverse-free initialization (lines 849–927)**:
   `Papers.arxiv_2012_01848.ocDualPrimalY`, `Papers.arxiv_2012_01848.ocDualPrimalU`,
   `Papers.arxiv_2012_01848.apply_ocSaddleOp_ker_eq_add_dualEvalAdjoint` (splitting
   `\tilde H d` on `\ker \tilde C` into `(M_y d_y, M_u d_u - B^* d_p, 0) + (\tilde A^* d_p, 0, 0)`),
   `Papers.arxiv_2012_01848.ocSaddleOp_init_zero_p_sub` (evaluation of `\tilde H (x₀, 0) - s`
   when `\tilde C x₀ = 0` without applying `\tilde A` or `\tilde A^*`), and
   `Papers.arxiv_2012_01848.dualEvalAdjoint_precond_dir_p_eq_neg_dualY`.
2. **Algorithm 4 (`\label{algorithmModifiedppcg}`, lines 931–953)**:
   `Papers.arxiv_2012_01848.modifiedPpcgStep`,
   `Papers.arxiv_2012_01848.modifiedPpcgStateSeq` tracking `(z_k, r_{k,x}, g_k, d_k, w_k)` with
   the adjoint recursion `w₀ = -r_{0,y}`, `w_{k+1} = -r_{k+1,y} + β_k w_k` and without any
   forward application of `\tilde A` or `\tilde A^*`.
3. **Adjoint invariant and exact equivalence with Algorithm 1 (`algorithmppcg`)**:
   - `Papers.arxiv_2012_01848.modifiedPpcgAdjointVar_eq_dualEvalAdjoint`:
     `w_k = \tilde A^* d_{k,p}` for every `k : ℕ`.
   - `Papers.arxiv_2012_01848.modifiedPpcg_equiv_ppcgStateSeq`: when `\tilde C x₀ = 0`,
     `(z_k, (r_{k,x}, 0), g_k, d_k)` coincides identically with `ppcgStateSeq` on `\tilde H z = s`
     from `z₀ = (x₀, 0)`, inducing the conjugacy, orthogonality, and step-positivity invariants
     (`Papers.arxiv_2012_01848.modifiedPpcg_conjugacy_and_positivity`).
4. **Source Erratum 3 compiling disproof**:
   `Papers.arxiv_2012_01848.erratum3_modifiedPpcg_index_false`.

## Main declarations

- `Papers.arxiv_2012_01848.ocDualPrimalY`, `Papers.arxiv_2012_01848.ocDualPrimalU`
  (`_def`, `_apply`), `Papers.arxiv_2012_01848.ocDualPrimal_coprod_eq`.
- `Papers.arxiv_2012_01848.apply_ocSaddleOp_ker_eq_add_dualEvalAdjoint`,
  `Papers.arxiv_2012_01848.ocSaddleOp_init_zero_p_sub`,
  `Papers.arxiv_2012_01848.dualEvalAdjoint_precond_dir_p_eq_neg_dualY`.
- `Papers.arxiv_2012_01848.modifiedPpcgStep` (`_def`),
  `Papers.arxiv_2012_01848.modifiedPpcgStateSeq` (`_zero`, `_succ`),
  `Papers.arxiv_2012_01848.modifiedPpcgIterate`,
  `Papers.arxiv_2012_01848.modifiedPpcgResidualX`,
  `Papers.arxiv_2012_01848.modifiedPpcgPrecondDir`,
  `Papers.arxiv_2012_01848.modifiedPpcgSearchDir`,
  `Papers.arxiv_2012_01848.modifiedPpcgAdjointVar`,
  `Papers.arxiv_2012_01848.modifiedPpcgStepDir`,
  `Papers.arxiv_2012_01848.modifiedPpcgAlpha`,
  `Papers.arxiv_2012_01848.modifiedPpcgBeta`.
- `Papers.arxiv_2012_01848.modifiedPpcgAdjointVar_eq_dualEvalAdjoint`,
  `Papers.arxiv_2012_01848.modifiedPpcg_equiv_ppcgStateSeq`,
  `Papers.arxiv_2012_01848.modifiedPpcg_conjugacy_and_positivity`,
  `Papers.arxiv_2012_01848.erratum3_modifiedPpcg_index_false`.

## Source correspondence

Read against `paper_arxiv.tex`, Section 5.1 (lines 847–953):
- `\label{eq:OCSurrogate}`, operator splitting, and initial
  residual at `z₀ = (x₀, 0)` (lines 849–906, 927):
  `Papers.arxiv_2012_01848.apply_ocSaddleOp_ker_eq_add_dualEvalAdjoint`,
  `Papers.arxiv_2012_01848.ocSaddleOp_init_zero_p_sub`,
  `Papers.arxiv_2012_01848.dualEvalAdjoint_precond_dir_p_eq_neg_dualY`.
- `\label{algorithmModifiedppcg}` (lines 931–953):
  `Papers.arxiv_2012_01848.modifiedPpcgStep`,
  `Papers.arxiv_2012_01848.modifiedPpcgStateSeq`,
  `Papers.arxiv_2012_01848.modifiedPpcgAdjointVar_eq_dualEvalAdjoint`,
  `Papers.arxiv_2012_01848.modifiedPpcg_equiv_ppcgStateSeq`,
  `Papers.arxiv_2012_01848.modifiedPpcg_conjugacy_and_positivity`.

## Formalization Notes

- **Erratum 3 (`paper_arxiv.tex`, Section 5.1, lines 908–916)**:
  The derivation prose writes `d_{k+1} = g_k + β_k d_k` (off-by-one index `k` instead of `k+1`)
  and substitutes it to obtain `w_{k+1} = -r_{k,y} + β_k w_k`, conflicting with the actual
  update in Algorithm 4 (lines 949–950: `d_{k+1} ← g_{k+1} + β_k d_k` and
  `w_{k+1} ← -r_{k+1,y} + β_k w_k`). On `Y = U = P = ℝ²` with strictly positive `β₀`, the
  off-by-one formulas break both `M`-conjugacy and the invariant `w_1 = \tilde A^* d_{1,p}`
  (`Papers.arxiv_2012_01848.erratum3_modifiedPpcg_index_false`).
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2012_01848

open Optimization
open ContinuousLinearMap (fst snd inl inr)

/-! ### Primal Dual Split and Surrogate Saddle Splitting (Lines 849–927) -/

section DualSplit

variable {Y U P : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- State component `r_{x,y} := r_x ∘ inl : StrongDual ℝ Y` of a primal residual `r_x`. -/
def ocDualPrimalY (r_x : StrongDual ℝ (Y × U)) : StrongDual ℝ Y := r_x.comp (inl ℝ Y U)

/-- Control component `r_{x,u} := r_x ∘ inr : StrongDual ℝ U` of a primal residual `r_x`. -/
def ocDualPrimalU (r_x : StrongDual ℝ (Y × U)) : StrongDual ℝ U := r_x.comp (inr ℝ Y U)

/-- Unfolding lemma for `Papers.arxiv_2012_01848.ocDualPrimalY`. -/
theorem ocDualPrimalY_def (r_x : StrongDual ℝ (Y × U)) :
    ocDualPrimalY r_x = r_x.comp (inl ℝ Y U) := rfl

/-- Unfolding lemma for `Papers.arxiv_2012_01848.ocDualPrimalU`. -/
theorem ocDualPrimalU_def (r_x : StrongDual ℝ (Y × U)) :
    ocDualPrimalU r_x = r_x.comp (inr ℝ Y U) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2012_01848.ocDualPrimalY`. -/
@[simp, grind =] theorem ocDualPrimalY_apply (r_x : StrongDual ℝ (Y × U)) (y : Y) :
    ocDualPrimalY r_x y = r_x (y, 0) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2012_01848.ocDualPrimalU`. -/
@[simp, grind =] theorem ocDualPrimalU_apply (r_x : StrongDual ℝ (Y × U)) (u : U) :
    ocDualPrimalU r_x u = r_x (0, u) := rfl

/-- Reconstruction `(ocDualPrimalY r_x).coprod (ocDualPrimalU r_x) = r_x`. -/
theorem ocDualPrimal_coprod_eq (r_x : StrongDual ℝ (Y × U)) :
    (ocDualPrimalY r_x).coprod (ocDualPrimalU r_x) = r_x := by
  refine ContinuousLinearMap.ext fun ⟨y, u⟩ ↦ ?_
  simp only [ContinuousLinearMap.coprod_apply, ocDualPrimalY_apply, ocDualPrimalU_apply]
  rw [show (y, u) = (y, (0 : U)) + ((0 : Y), u) by ext <;> simp, map_add]

@[simp, grind =] theorem ocDualY_coprod_zero [NormedAddCommGroup P] [NormedSpace ℝ P]
    (r_x : StrongDual ℝ (Y × U)) :
    ocDualY (r_x.coprod (0 : StrongDual ℝ P)) = ocDualPrimalY r_x := by
  refine ContinuousLinearMap.ext fun y ↦ ?_
  simp [ocDualY_apply, ocDualPrimalY_apply]

@[simp, grind =] theorem ocDualU_coprod_zero [NormedAddCommGroup P] [NormedSpace ℝ P]
    (r_x : StrongDual ℝ (Y × U)) :
    ocDualU (r_x.coprod (0 : StrongDual ℝ P)) = ocDualPrimalU r_x := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  simp [ocDualU_apply, ocDualPrimalU_apply]

@[simp, grind =] theorem ocDualP_coprod_zero [NormedAddCommGroup P] [NormedSpace ℝ P]
    (r_x : StrongDual ℝ (Y × U)) :
    ocDualP (r_x.coprod (0 : StrongDual ℝ P)) = 0 := by
  refine ContinuousLinearMap.ext fun p ↦ ?_
  rw [ocDualP_apply, ContinuousLinearMap.coprod_apply, ← Prod.zero_eq_mk, map_zero, zero_apply,
    add_zero]

end DualSplit

section SurrogateSplitting

variable {Y U P : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Surrogate saddle-point splitting identity (lines 878–903)**: for any `d = ((d_y, d_u), d_p)`
satisfying `ocConstraint At B d.1 = 0`, `H̃ d` decomposes into the `Ã`-free part
`((M_y d_y, M_u d_u - B^* d_p), 0)` plus `((Ã^* d_p, 0), 0)`. -/
theorem apply_ocSaddleOp_ker_eq_add_dualEvalAdjoint
    (At : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (ν : ℝ) {d : (Y × U) × P}
    (hd : ocConstraint At B d.1 = 0) :
    ocSaddleOp At B gForm ν d =
      ((ocMy gForm d.1.1).coprod (ocMu ν d.1.2 - dualEvalAdjoint B d.2)).coprod
          (0 : StrongDual ℝ P) +
        ((dualEvalAdjoint At.toContinuousLinearMap d.2).coprod (0 : StrongDual ℝ U)).coprod
          (0 : StrongDual ℝ P) := by
  refine ContinuousLinearMap.ext fun ⟨⟨vy, vu⟩, vp⟩ ↦ ?_
  rw [add_apply, ocSaddleOp_apply, ocMBilin_apply, hd, zero_apply, add_zero]
  simp only [ContinuousLinearMap.coprod_apply, ocMy_apply, sub_apply, ocMu_apply,
    dualEvalAdjoint_apply, ocConstraint_apply, zero_apply, add_zero,
    ContinuousLinearEquiv.coe_coe]
  ring

/-- **Adjoint-free initial residual identity (line 927)**: starting from `z₀ = (x₀, 0)` with
`ocConstraint At B x₀ = 0` and right-hand side `(s_x, 0)`, the initial residual `H̃ (x₀, 0) - s`
evaluates `((M_y x_{0,y}, M_u x_{0,u}) - s_x, 0)` without applying `Ã` or `Ã^*`. -/
theorem ocSaddleOp_init_zero_p_sub
    (At : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (ν : ℝ)
    (s_x : StrongDual ℝ (Y × U)) {x₀ : Y × U} (hx₀ : ocConstraint At B x₀ = 0) :
    ocSaddleOp At B gForm ν (x₀, 0) - s_x.coprod (0 : StrongDual ℝ P) =
      ((ocMy gForm x₀.1).coprod (ocMu ν x₀.2) - s_x).coprod (0 : StrongDual ℝ P) := by
  refine ContinuousLinearMap.ext fun ⟨⟨vy, vu⟩, vp⟩ ↦ ?_
  simp only [sub_apply, ocSaddleOp_apply, ocMBilin_apply,
    ocConstraint_apply, map_zero, zero_apply, add_zero, hx₀,
    ContinuousLinearMap.coprod_apply, ocMy_apply, ocMu_apply]

/-- Adjoint identity `Ã^* g_p = -r_y` from applying `g = -Q̃⁻¹ r` (line 906). -/
theorem dualEvalAdjoint_precond_dir_p_eq_neg_dualY [CompleteSpace U]
    (At : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    {Mtu : U →L[ℝ] U →L[ℝ] ℝ} (hMtu : IsCoercive Mtu)
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    (r : StrongDual ℝ ((Y × U) × P)) :
    dualEvalAdjoint At.toContinuousLinearMap
      (-(ocPrecondQEquiv At B hMtu hPRefl).symm r).2 = -ocDualY r :=
  (ocPrecondQ_neg_symm_solve At B hMtu hPRefl r).1

end SurrogateSplitting

/-! ### Algorithm 4 (`algorithmModifiedppcg`) and Exact Equivalence with Algorithm 1 -/

section ModifiedPPCGAlgorithm

variable {Y U P : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  (At : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
  (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (ν : ℝ) (Mtu : U →L[ℝ] U →L[ℝ] ℝ) (hMtu : IsCoercive Mtu)
  (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))

/-- Single guarded step `(z_k, r_{k,x}, g_k, d_k, w_k) ↦ (z_{k+1}, r_{k+1,x}, g_{k+1}, d_{k+1},
w_{k+1})` of Algorithm 4 (`algorithmModifiedppcg`, lines 931–953), computing `h_{k,x}` via
`w_k` without forward evaluation of `Ã` or `Ã^*`. -/
noncomputable def modifiedPpcgStep
    (st : ((Y × U) × P) × StrongDual ℝ (Y × U) × ((Y × U) × P) × ((Y × U) × P) ×
      StrongDual ℝ Y) :
    ((Y × U) × P) × StrongDual ℝ (Y × U) × ((Y × U) × P) × ((Y × U) × P) × StrongDual ℝ Y :=
  let z := st.1
  let r_x := st.2.1
  let g := st.2.2.1
  let d := st.2.2.2.1
  let w := st.2.2.2.2
  let h_x : StrongDual ℝ (Y × U) :=
    (ocMy gForm d.1.1 + w).coprod (ocMu ν d.1.2 - dualEvalAdjoint B d.2)
  let denomα := ocMBilin gForm ν d.1 d.1
  let α := if denomα = 0 then 0 else -(r_x g.1) / denomα
  let z' := z + α • d
  let r'_x := r_x + α • h_x
  let g' := -(ocPrecondQEquiv At B hMtu hPRefl).symm (r'_x.coprod (0 : StrongDual ℝ P))
  let denomβ := r_x g.1
  let β := if denomβ = 0 then 0 else (r'_x g'.1) / denomβ
  let d' := g' + β • d
  let w' := -(ocDualPrimalY r'_x) + β • w
  (z', r'_x, g', d', w')

/-- Unfolding lemma for `Papers.arxiv_2012_01848.modifiedPpcgStep`. -/
theorem modifiedPpcgStep_def
    (st : ((Y × U) × P) × StrongDual ℝ (Y × U) × ((Y × U) × P) × ((Y × U) × P) ×
      StrongDual ℝ Y) :
    modifiedPpcgStep At B gForm ν Mtu hMtu hPRefl st =
      let z := st.1
      let r_x := st.2.1
      let g := st.2.2.1
      let d := st.2.2.2.1
      let w := st.2.2.2.2
      let h_x : StrongDual ℝ (Y × U) :=
        (ocMy gForm d.1.1 + w).coprod (ocMu ν d.1.2 - dualEvalAdjoint B d.2)
      let α := if ocMBilin gForm ν d.1 d.1 = 0 then 0 else -(r_x g.1) / ocMBilin gForm ν d.1 d.1
      let z' := z + α • d
      let r'_x := r_x + α • h_x
      let g' := -(ocPrecondQEquiv At B hMtu hPRefl).symm (r'_x.coprod (0 : StrongDual ℝ P))
      let β := if r_x g.1 = 0 then 0 else (r'_x g'.1) / (r_x g.1)
      (z', r'_x, g', g' + β • d, -(ocDualPrimalY r'_x) + β • w) := rfl

/-- Guarded state sequence `(z_k, r_{k,x}, g_k, d_k, w_k)` of Algorithm 4 (`algorithmModifiedppcg`)
initialized at `z₀ = (x₀, 0)` and primal right-hand side `s_x`. -/
noncomputable def modifiedPpcgStateSeq (s_x : StrongDual ℝ (Y × U)) (x₀ : Y × U) :
    ℕ → ((Y × U) × P) × StrongDual ℝ (Y × U) × ((Y × U) × P) × ((Y × U) × P) × StrongDual ℝ Y
  | 0 =>
    let r₀_x : StrongDual ℝ (Y × U) := (ocMy gForm x₀.1).coprod (ocMu ν x₀.2) - s_x
    let g₀ := -(ocPrecondQEquiv At B hMtu hPRefl).symm (r₀_x.coprod (0 : StrongDual ℝ P))
    ((x₀, 0), r₀_x, g₀, g₀, -(ocDualPrimalY r₀_x))
  | k + 1 =>
    modifiedPpcgStep At B gForm ν Mtu hMtu hPRefl (modifiedPpcgStateSeq s_x x₀ k)

/-- Initial state of `Papers.arxiv_2012_01848.modifiedPpcgStateSeq`. -/
@[simp, grind =] theorem modifiedPpcgStateSeq_zero (s_x : StrongDual ℝ (Y × U)) (x₀ : Y × U) :
    modifiedPpcgStateSeq At B gForm ν Mtu hMtu hPRefl s_x x₀ 0 =
      let r₀_x : StrongDual ℝ (Y × U) := (ocMy gForm x₀.1).coprod (ocMu ν x₀.2) - s_x
      let g₀ := -(ocPrecondQEquiv At B hMtu hPRefl).symm (r₀_x.coprod (0 : StrongDual ℝ P))
      ((x₀, 0), r₀_x, g₀, g₀, -(ocDualPrimalY r₀_x)) := rfl

/-- Step recurrence for `Papers.arxiv_2012_01848.modifiedPpcgStateSeq`. -/
theorem modifiedPpcgStateSeq_succ (s_x : StrongDual ℝ (Y × U)) (x₀ : Y × U) (k : ℕ) :
    modifiedPpcgStateSeq At B gForm ν Mtu hMtu hPRefl s_x x₀ (k + 1) =
      modifiedPpcgStep At B gForm ν Mtu hMtu hPRefl
        (modifiedPpcgStateSeq At B gForm ν Mtu hMtu hPRefl s_x x₀ k) := rfl

section Projections

variable (s_x : StrongDual ℝ (Y × U)) (x₀ : Y × U)

/-- Primal-dual iterate `z_k` at iteration `k` of Algorithm 4. -/
noncomputable def modifiedPpcgIterate (k : ℕ) : (Y × U) × P :=
  (modifiedPpcgStateSeq At B gForm ν Mtu hMtu hPRefl s_x x₀ k).1

/-- Primal residual block `r_{k,x}` at iteration `k` of Algorithm 4. -/
noncomputable def modifiedPpcgResidualX (k : ℕ) : StrongDual ℝ (Y × U) :=
  (modifiedPpcgStateSeq At B gForm ν Mtu hMtu hPRefl s_x x₀ k).2.1

/-- Preconditioned direction `g_k = -Q̃⁻¹ (r_{k,x}, 0)` at iteration `k` of Algorithm 4. -/
noncomputable def modifiedPpcgPrecondDir (k : ℕ) : (Y × U) × P :=
  (modifiedPpcgStateSeq At B gForm ν Mtu hMtu hPRefl s_x x₀ k).2.2.1

/-- Conjugate search direction `d_k` at iteration `k` of Algorithm 4. -/
noncomputable def modifiedPpcgSearchDir (k : ℕ) : (Y × U) × P :=
  (modifiedPpcgStateSeq At B gForm ν Mtu hMtu hPRefl s_x x₀ k).2.2.2.1

/-- Auxiliary adjoint dual vector `w_k` tracking `Ã^* d_{k,p}` at iteration `k` of Algorithm 4. -/
noncomputable def modifiedPpcgAdjointVar (k : ℕ) : StrongDual ℝ Y :=
  (modifiedPpcgStateSeq At B gForm ν Mtu hMtu hPRefl s_x x₀ k).2.2.2.2

/-- Primal Hessian-applied direction `h_{k,x} = M d_{k,x} + (w_k, -B^* d_{k,p})` of line 940. -/
noncomputable def modifiedPpcgStepDir (k : ℕ) : StrongDual ℝ (Y × U) :=
  let d := modifiedPpcgSearchDir At B gForm ν Mtu hMtu hPRefl s_x x₀ k
  let w := modifiedPpcgAdjointVar At B gForm ν Mtu hMtu hPRefl s_x x₀ k
  (ocMy gForm d.1.1 + w).coprod (ocMu ν d.1.2 - dualEvalAdjoint B d.2)

/-- Guarded step size `α_k` at iteration `k` of Algorithm 4. -/
noncomputable def modifiedPpcgAlpha (k : ℕ) : ℝ :=
  let r_x := modifiedPpcgResidualX At B gForm ν Mtu hMtu hPRefl s_x x₀ k
  let g := modifiedPpcgPrecondDir At B gForm ν Mtu hMtu hPRefl s_x x₀ k
  let d := modifiedPpcgSearchDir At B gForm ν Mtu hMtu hPRefl s_x x₀ k
  if ocMBilin gForm ν d.1 d.1 = 0 then 0 else -(r_x g.1) / ocMBilin gForm ν d.1 d.1

/-- Guarded conjugacy coefficient `β_k` at iteration `k` of Algorithm 4. -/
noncomputable def modifiedPpcgBeta (k : ℕ) : ℝ :=
  let r_x := modifiedPpcgResidualX At B gForm ν Mtu hMtu hPRefl s_x x₀
  let g := modifiedPpcgPrecondDir At B gForm ν Mtu hMtu hPRefl s_x x₀
  if r_x k (g k).1 = 0 then 0 else r_x (k + 1) (g (k + 1)).1 / r_x k (g k).1

theorem modifiedPpcgIterate_def (k : ℕ) :
    modifiedPpcgIterate At B gForm ν Mtu hMtu hPRefl s_x x₀ k =
      (modifiedPpcgStateSeq At B gForm ν Mtu hMtu hPRefl s_x x₀ k).1 := rfl
theorem modifiedPpcgResidualX_def (k : ℕ) :
    modifiedPpcgResidualX At B gForm ν Mtu hMtu hPRefl s_x x₀ k =
      (modifiedPpcgStateSeq At B gForm ν Mtu hMtu hPRefl s_x x₀ k).2.1 := rfl
theorem modifiedPpcgPrecondDir_def (k : ℕ) :
    modifiedPpcgPrecondDir At B gForm ν Mtu hMtu hPRefl s_x x₀ k =
      (modifiedPpcgStateSeq At B gForm ν Mtu hMtu hPRefl s_x x₀ k).2.2.1 := rfl
theorem modifiedPpcgSearchDir_def (k : ℕ) :
    modifiedPpcgSearchDir At B gForm ν Mtu hMtu hPRefl s_x x₀ k =
      (modifiedPpcgStateSeq At B gForm ν Mtu hMtu hPRefl s_x x₀ k).2.2.2.1 := rfl
theorem modifiedPpcgAdjointVar_def (k : ℕ) :
    modifiedPpcgAdjointVar At B gForm ν Mtu hMtu hPRefl s_x x₀ k =
      (modifiedPpcgStateSeq At B gForm ν Mtu hMtu hPRefl s_x x₀ k).2.2.2.2 := rfl
theorem modifiedPpcgStepDir_def (k : ℕ) :
    modifiedPpcgStepDir At B gForm ν Mtu hMtu hPRefl s_x x₀ k =
      let d := modifiedPpcgSearchDir At B gForm ν Mtu hMtu hPRefl s_x x₀ k
      let w := modifiedPpcgAdjointVar At B gForm ν Mtu hMtu hPRefl s_x x₀ k
      (ocMy gForm d.1.1 + w).coprod (ocMu ν d.1.2 - dualEvalAdjoint B d.2) := rfl
theorem modifiedPpcgAlpha_def (k : ℕ) :
    modifiedPpcgAlpha At B gForm ν Mtu hMtu hPRefl s_x x₀ k =
      let r_x := modifiedPpcgResidualX At B gForm ν Mtu hMtu hPRefl s_x x₀ k
      let g := modifiedPpcgPrecondDir At B gForm ν Mtu hMtu hPRefl s_x x₀ k
      let d := modifiedPpcgSearchDir At B gForm ν Mtu hMtu hPRefl s_x x₀ k
      if ocMBilin gForm ν d.1 d.1 = 0 then 0 else -(r_x g.1) / ocMBilin gForm ν d.1 d.1 := rfl
theorem modifiedPpcgBeta_def (k : ℕ) :
    modifiedPpcgBeta At B gForm ν Mtu hMtu hPRefl s_x x₀ k =
      let r_x := modifiedPpcgResidualX At B gForm ν Mtu hMtu hPRefl s_x x₀
      let g := modifiedPpcgPrecondDir At B gForm ν Mtu hMtu hPRefl s_x x₀
      if r_x k (g k).1 = 0 then 0 else r_x (k + 1) (g (k + 1)).1 / r_x k (g k).1 := rfl

@[simp, grind =] theorem modifiedPpcgIterate_zero :
    modifiedPpcgIterate At B gForm ν Mtu hMtu hPRefl s_x x₀ 0 = (x₀, 0) := rfl
@[simp, grind =] theorem modifiedPpcgResidualX_zero :
    modifiedPpcgResidualX At B gForm ν Mtu hMtu hPRefl s_x x₀ 0 =
      (ocMy gForm x₀.1).coprod (ocMu ν x₀.2) - s_x := rfl
@[simp, grind =] theorem modifiedPpcgAdjointVar_zero :
    modifiedPpcgAdjointVar At B gForm ν Mtu hMtu hPRefl s_x x₀ 0 =
      -(ocDualPrimalY (modifiedPpcgResidualX At B gForm ν Mtu hMtu hPRefl s_x x₀ 0)) := rfl
@[simp, grind =] theorem modifiedPpcgPrecondDir_zero :
    modifiedPpcgPrecondDir At B gForm ν Mtu hMtu hPRefl s_x x₀ 0 =
      -(ocPrecondQEquiv At B hMtu hPRefl).symm
        ((modifiedPpcgResidualX At B gForm ν Mtu hMtu hPRefl s_x x₀ 0).coprod
          (0 : StrongDual ℝ P)) := rfl
@[simp, grind =] theorem modifiedPpcgSearchDir_zero :
    modifiedPpcgSearchDir At B gForm ν Mtu hMtu hPRefl s_x x₀ 0 =
      modifiedPpcgPrecondDir At B gForm ν Mtu hMtu hPRefl s_x x₀ 0 := rfl

@[simp, grind =] theorem modifiedPpcgIterate_succ (k : ℕ) :
    modifiedPpcgIterate At B gForm ν Mtu hMtu hPRefl s_x x₀ (k + 1) =
      modifiedPpcgIterate At B gForm ν Mtu hMtu hPRefl s_x x₀ k +
        modifiedPpcgAlpha At B gForm ν Mtu hMtu hPRefl s_x x₀ k •
          modifiedPpcgSearchDir At B gForm ν Mtu hMtu hPRefl s_x x₀ k := rfl

@[simp, grind =] theorem modifiedPpcgResidualX_succ (k : ℕ) :
    modifiedPpcgResidualX At B gForm ν Mtu hMtu hPRefl s_x x₀ (k + 1) =
      modifiedPpcgResidualX At B gForm ν Mtu hMtu hPRefl s_x x₀ k +
        modifiedPpcgAlpha At B gForm ν Mtu hMtu hPRefl s_x x₀ k •
          modifiedPpcgStepDir At B gForm ν Mtu hMtu hPRefl s_x x₀ k := rfl

@[simp, grind =] theorem modifiedPpcgPrecondDir_succ (k : ℕ) :
    modifiedPpcgPrecondDir At B gForm ν Mtu hMtu hPRefl s_x x₀ (k + 1) =
      -(ocPrecondQEquiv At B hMtu hPRefl).symm
        ((modifiedPpcgResidualX At B gForm ν Mtu hMtu hPRefl s_x x₀ (k + 1)).coprod
          (0 : StrongDual ℝ P)) := rfl

@[simp, grind =] theorem modifiedPpcgSearchDir_succ (k : ℕ) :
    modifiedPpcgSearchDir At B gForm ν Mtu hMtu hPRefl s_x x₀ (k + 1) =
      modifiedPpcgPrecondDir At B gForm ν Mtu hMtu hPRefl s_x x₀ (k + 1) +
        modifiedPpcgBeta At B gForm ν Mtu hMtu hPRefl s_x x₀ k •
          modifiedPpcgSearchDir At B gForm ν Mtu hMtu hPRefl s_x x₀ k := rfl

@[simp, grind =] theorem modifiedPpcgAdjointVar_succ (k : ℕ) :
    modifiedPpcgAdjointVar At B gForm ν Mtu hMtu hPRefl s_x x₀ (k + 1) =
      -(ocDualPrimalY (modifiedPpcgResidualX At B gForm ν Mtu hMtu hPRefl s_x x₀ (k + 1))) +
        modifiedPpcgBeta At B gForm ν Mtu hMtu hPRefl s_x x₀ k •
          modifiedPpcgAdjointVar At B gForm ν Mtu hMtu hPRefl s_x x₀ k := rfl

/-- At every step `k`, `g_k = -Q̃⁻¹ (r_{k,x}, 0)`. -/
theorem modifiedPpcgPrecondDir_eq (k : ℕ) :
    modifiedPpcgPrecondDir At B gForm ν Mtu hMtu hPRefl s_x x₀ k =
      -(ocPrecondQEquiv At B hMtu hPRefl).symm
        ((modifiedPpcgResidualX At B gForm ν Mtu hMtu hPRefl s_x x₀ k).coprod
          (0 : StrongDual ℝ P)) := by
  cases k <;> rfl

/-- **Adjoint invariant (line 913)**: at every iteration `k : ℕ`, the auxiliary variable `w_k`
satisfies `w_k = Ã^* d_{k,p}` identically. -/
theorem modifiedPpcgAdjointVar_eq_dualEvalAdjoint (k : ℕ) :
    modifiedPpcgAdjointVar At B gForm ν Mtu hMtu hPRefl s_x x₀ k =
      dualEvalAdjoint At.toContinuousLinearMap
        (modifiedPpcgSearchDir At B gForm ν Mtu hMtu hPRefl s_x x₀ k).2 := by
  have hg : ∀ j, dualEvalAdjoint At.toContinuousLinearMap
      (modifiedPpcgPrecondDir At B gForm ν Mtu hMtu hPRefl s_x x₀ j).2 =
      -(ocDualPrimalY (modifiedPpcgResidualX At B gForm ν Mtu hMtu hPRefl s_x x₀ j)) := fun j ↦ by
    rw [modifiedPpcgPrecondDir_eq]
    simpa only [ocDualY_coprod_zero] using
      dualEvalAdjoint_precond_dir_p_eq_neg_dualY At B hMtu hPRefl
        ((modifiedPpcgResidualX At B gForm ν Mtu hMtu hPRefl s_x x₀ j).coprod
          (0 : StrongDual ℝ P))
  induction k with
  | zero =>
    rw [modifiedPpcgAdjointVar_zero, modifiedPpcgSearchDir_zero, hg 0]
  | succ k ih =>
    rw [modifiedPpcgAdjointVar_succ, modifiedPpcgSearchDir_succ, Prod.snd_add, Prod.smul_snd,
      map_add, map_smul, ih, hg (k + 1)]

end Projections

section EquivalenceWithPPCG

variable {At B gForm ν Mtu hMtu hPRefl}

/-- **Exact equivalence between Algorithm 4 (`algorithmModifiedppcg`) and Algorithm 1
(`algorithmppcg`) on `H̃ z = s`**: when `ocConstraint At B x₀ = 0` and `s = (s_x, 0)`, every
iterate, residual, preconditioned direction, search direction, step size `α_k`, conjugacy factor
`β_k`, and `(h_{k,x}, 0) = H̃ d_k` of `modifiedPpcgStateSeq` matches `ppcgStateSeq` identically. -/
theorem modifiedPpcg_equiv_ppcgStateSeq {s_x : StrongDual ℝ (Y × U)} {x₀ : Y × U}
    (hx₀ : ocConstraint At B x₀ = 0) (k : ℕ) :
    let s : StrongDual ℝ ((Y × U) × P) := s_x.coprod 0
    (modifiedPpcgIterate At B gForm ν Mtu hMtu hPRefl s_x x₀ k =
        ppcgIterate At B gForm ν Mtu hMtu hPRefl s (x₀, 0) k) ∧
      ((modifiedPpcgResidualX At B gForm ν Mtu hMtu hPRefl s_x x₀ k).coprod
          (0 : StrongDual ℝ P) =
        ppcgResidual At B gForm ν Mtu hMtu hPRefl s (x₀, 0) k) ∧
      (modifiedPpcgPrecondDir At B gForm ν Mtu hMtu hPRefl s_x x₀ k =
        ppcgPrecondDir At B gForm ν Mtu hMtu hPRefl s (x₀, 0) k) ∧
      (modifiedPpcgSearchDir At B gForm ν Mtu hMtu hPRefl s_x x₀ k =
        ppcgSearchDir At B gForm ν Mtu hMtu hPRefl s (x₀, 0) k) ∧
      ((modifiedPpcgStepDir At B gForm ν Mtu hMtu hPRefl s_x x₀ k).coprod
          (0 : StrongDual ℝ P) =
        ocSaddleOp At B gForm ν
          (modifiedPpcgSearchDir At B gForm ν Mtu hMtu hPRefl s_x x₀ k)) ∧
      (modifiedPpcgAlpha At B gForm ν Mtu hMtu hPRefl s_x x₀ k =
        ppcgAlpha At B gForm ν Mtu hMtu hPRefl s (x₀, 0) k) ∧
      (modifiedPpcgBeta At B gForm ν Mtu hMtu hPRefl s_x x₀ k =
        ppcgBeta At B gForm ν Mtu hMtu hPRefl s (x₀, 0) k) := by
  dsimp only
  let s : StrongDual ℝ ((Y × U) × P) := s_x.coprod 0
  have hs_p : ocDualP s = 0 := ocDualP_coprod_zero s_x
  have hprefix : ∀ j : ℕ,
      modifiedPpcgIterate At B gForm ν Mtu hMtu hPRefl s_x x₀ j =
        ppcgIterate At B gForm ν Mtu hMtu hPRefl s (x₀, 0) j ∧
      (modifiedPpcgResidualX At B gForm ν Mtu hMtu hPRefl s_x x₀ j).coprod
          (0 : StrongDual ℝ P) =
        ppcgResidual At B gForm ν Mtu hMtu hPRefl s (x₀, 0) j ∧
      modifiedPpcgPrecondDir At B gForm ν Mtu hMtu hPRefl s_x x₀ j =
        ppcgPrecondDir At B gForm ν Mtu hMtu hPRefl s (x₀, 0) j ∧
      modifiedPpcgSearchDir At B gForm ν Mtu hMtu hPRefl s_x x₀ j =
        ppcgSearchDir At B gForm ν Mtu hMtu hPRefl s (x₀, 0) j := by
    intro j
    induction j with
    | zero =>
      have hr0 : (modifiedPpcgResidualX At B gForm ν Mtu hMtu hPRefl s_x x₀ 0).coprod
          (0 : StrongDual ℝ P) = ppcgResidual At B gForm ν Mtu hMtu hPRefl s (x₀, 0) 0 := by
        rw [modifiedPpcgResidualX_zero, ppcgResidual_zero, ocSaddleOp_init_zero_p_sub _ _ _ _ _ hx₀]
      have hg0 : modifiedPpcgPrecondDir At B gForm ν Mtu hMtu hPRefl s_x x₀ 0 =
          ppcgPrecondDir At B gForm ν Mtu hMtu hPRefl s (x₀, 0) 0 := by
        rw [modifiedPpcgPrecondDir_zero, hr0, ppcgPrecondDir_zero, ppcgResidual_zero]
      exact ⟨rfl, hr0, hg0, hg0⟩
    | succ j ih =>
      rcases ih with ⟨hz_eq, hr_eq, hg_eq, hd_eq⟩
      have hd_ker : ocConstraint At B
          (modifiedPpcgSearchDir At B gForm ν Mtu hMtu hPRefl s_x x₀ j).1 = 0 := by
        rw [hd_eq]; exact (ppcg_feasibility_invariants hx₀ hs_p j).2.2.2
      have hStepDir : (modifiedPpcgStepDir At B gForm ν Mtu hMtu hPRefl s_x x₀ j).coprod
          (0 : StrongDual ℝ P) = ocSaddleOp At B gForm ν
            (modifiedPpcgSearchDir At B gForm ν Mtu hMtu hPRefl s_x x₀ j) := by
        rw [apply_ocSaddleOp_ker_eq_add_dualEvalAdjoint At B gForm ν hd_ker,
          modifiedPpcgStepDir_def, modifiedPpcgAdjointVar_eq_dualEvalAdjoint]
        refine ContinuousLinearMap.ext fun ⟨⟨vy, vu⟩, vp⟩ ↦ ?_
        simp only [ContinuousLinearMap.coprod_apply, add_apply, ocMy_apply, sub_apply,
          ocMu_apply, dualEvalAdjoint_apply, ContinuousLinearEquiv.coe_coe, zero_apply]
        ring
      have hα_eq : modifiedPpcgAlpha At B gForm ν Mtu hMtu hPRefl s_x x₀ j =
          ppcgAlpha At B gForm ν Mtu hMtu hPRefl s (x₀, 0) j := by
        rw [modifiedPpcgAlpha_def, ppcgAlpha_def, ← hr_eq, ← hg_eq, ← hd_eq]
        simp only [ContinuousLinearMap.coprod_apply, zero_apply, add_zero]
      have hz1 : modifiedPpcgIterate At B gForm ν Mtu hMtu hPRefl s_x x₀ (j + 1) =
          ppcgIterate At B gForm ν Mtu hMtu hPRefl s (x₀, 0) (j + 1) := by
        rw [modifiedPpcgIterate_succ, ppcgIterate_succ, hz_eq, hα_eq, hd_eq]
      have hr1 : (modifiedPpcgResidualX At B gForm ν Mtu hMtu hPRefl s_x x₀ (j + 1)).coprod
          (0 : StrongDual ℝ P) =
          ppcgResidual At B gForm ν Mtu hMtu hPRefl s (x₀, 0) (j + 1) := by
        rw [modifiedPpcgResidualX_succ, ppcgResidual_succ]
        refine ContinuousLinearMap.ext fun ⟨⟨vy, vu⟩, vp⟩ ↦ ?_
        have hstep := DFunLike.congr_fun hStepDir ((vy, vu), vp)
        have hrj := DFunLike.congr_fun hr_eq ((vy, vu), vp)
        simp only [ContinuousLinearMap.coprod_apply, add_apply, smul_apply, smul_eq_mul,
          zero_apply, add_zero] at hstep hrj ⊢
        rw [hrj, hstep, hα_eq, hd_eq]
      have hg1 : modifiedPpcgPrecondDir At B gForm ν Mtu hMtu hPRefl s_x x₀ (j + 1) =
          ppcgPrecondDir At B gForm ν Mtu hMtu hPRefl s (x₀, 0) (j + 1) := by
        rw [modifiedPpcgPrecondDir_succ, hr1, ppcgPrecondDir_succ]
      have hβ_eq : modifiedPpcgBeta At B gForm ν Mtu hMtu hPRefl s_x x₀ j =
          ppcgBeta At B gForm ν Mtu hMtu hPRefl s (x₀, 0) j := by
        rw [modifiedPpcgBeta_def, ppcgBeta_def]
        dsimp only
        rw [← hr_eq, ← hg_eq, ← hr1, ← hg1]
        simp only [ContinuousLinearMap.coprod_apply, zero_apply, add_zero]
      have hd1 : modifiedPpcgSearchDir At B gForm ν Mtu hMtu hPRefl s_x x₀ (j + 1) =
          ppcgSearchDir At B gForm ν Mtu hMtu hPRefl s (x₀, 0) (j + 1) := by
        rw [modifiedPpcgSearchDir_succ, ppcgSearchDir_succ, hg1, hβ_eq, hd_eq]
      exact ⟨hz1, hr1, hg1, hd1⟩
  rcases hprefix k with ⟨hz_k, hr_k, hg_k, hd_k⟩
  rcases hprefix (k + 1) with ⟨_, hr_k1, hg_k1, _⟩
  have hd_ker : ocConstraint At B
      (modifiedPpcgSearchDir At B gForm ν Mtu hMtu hPRefl s_x x₀ k).1 = 0 := by
    rw [hd_k]; exact (ppcg_feasibility_invariants hx₀ hs_p k).2.2.2
  have hStepDir : (modifiedPpcgStepDir At B gForm ν Mtu hMtu hPRefl s_x x₀ k).coprod
      (0 : StrongDual ℝ P) = ocSaddleOp At B gForm ν
        (modifiedPpcgSearchDir At B gForm ν Mtu hMtu hPRefl s_x x₀ k) := by
    rw [apply_ocSaddleOp_ker_eq_add_dualEvalAdjoint At B gForm ν hd_ker,
      modifiedPpcgStepDir_def, modifiedPpcgAdjointVar_eq_dualEvalAdjoint]
    refine ContinuousLinearMap.ext fun ⟨⟨vy, vu⟩, vp⟩ ↦ ?_
    simp only [ContinuousLinearMap.coprod_apply, add_apply, ocMy_apply, sub_apply,
      ocMu_apply, dualEvalAdjoint_apply, ContinuousLinearEquiv.coe_coe, zero_apply]
    ring
  have hα_eq : modifiedPpcgAlpha At B gForm ν Mtu hMtu hPRefl s_x x₀ k =
      ppcgAlpha At B gForm ν Mtu hMtu hPRefl s (x₀, 0) k := by
    rw [modifiedPpcgAlpha_def, ppcgAlpha_def, ← hr_k, ← hg_k, ← hd_k]
    simp only [ContinuousLinearMap.coprod_apply, zero_apply, add_zero]
  have hβ_eq : modifiedPpcgBeta At B gForm ν Mtu hMtu hPRefl s_x x₀ k =
      ppcgBeta At B gForm ν Mtu hMtu hPRefl s (x₀, 0) k := by
    rw [modifiedPpcgBeta_def, ppcgBeta_def]
    dsimp only
    rw [← hr_k, ← hg_k, ← hr_k1, ← hg_k1]
    simp only [ContinuousLinearMap.coprod_apply, zero_apply, add_zero]
  exact ⟨hz_k, hr_k, hg_k, hd_k, hStepDir, hα_eq, hβ_eq⟩

/-- **Feasibility, conjugacy, `Q̃`-orthogonality, and step-positivity invariants of Algorithm 4**
inherited via `modifiedPpcg_equiv_ppcgStateSeq`. -/
theorem modifiedPpcg_conjugacy_and_positivity
    (hg_symm : ∀ y₁ y₂ : Y, gForm y₁ y₂ = gForm y₂ y₁)
    (hg_psd : ∀ y : Y, 0 ≤ gForm y y) {ν : ℝ} (hν : 0 < ν)
    (hMtu_symm : ∀ u₁ u₂ : U, Mtu u₁ u₂ = Mtu u₂ u₁)
    (s_x : StrongDual ℝ (Y × U)) {x₀ : Y × U} (hx₀ : ocConstraint At B x₀ = 0)
    (k : ℕ) (hgu : ∀ j ≤ k,
      (modifiedPpcgPrecondDir At B gForm ν Mtu hMtu hPRefl s_x x₀ j).1.2 ≠ 0) :
    let d := modifiedPpcgSearchDir At B gForm ν Mtu hMtu hPRefl s_x x₀
    let g := modifiedPpcgPrecondDir At B gForm ν Mtu hMtu hPRefl s_x x₀
    (∀ j ≤ k, ocConstraint At B (modifiedPpcgIterate At B gForm ν Mtu hMtu hPRefl s_x x₀ j).1 = 0 ∧
      ocConstraint At B (g j).1 = 0 ∧ ocConstraint At B (d j).1 = 0) ∧
      (∀ j ≤ k, 0 < modifiedPpcgAlpha At B gForm ν Mtu hMtu hPRefl s_x x₀ j) ∧
      (∀ j < k, 0 < modifiedPpcgBeta At B gForm ν Mtu hMtu hPRefl s_x x₀ j) ∧
      (∀ i j, i < j → j ≤ k → ocPrecondQ At B Mtu (g j) (g i) = 0) ∧
      (∀ i j, i < j → j ≤ k → ocMBilin gForm ν (d j).1 (d i).1 = 0) := by
  have hs_p : ocDualP (s_x.coprod (0 : StrongDual ℝ P)) = 0 := ocDualP_coprod_zero s_x
  have hgu' : ∀ j ≤ k,
      (ppcgPrecondDir At B gForm ν Mtu hMtu hPRefl (s_x.coprod 0) (x₀, 0) j).1.2 ≠ 0 :=
    fun j hj ↦ by
      rw [← (modifiedPpcg_equiv_ppcgStateSeq hx₀ j).2.2.1]; exact hgu j hj
  obtain ⟨hα, _, hβ, hQ, hM⟩ := ppcg_conjugacy_and_positivity hx₀ hs_p hg_symm hg_psd hν
    hMtu_symm k hgu'
  refine ⟨fun j _ ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, fun i j hij hjk ↦ ?_,
    fun i j hij hjk ↦ ?_⟩
  · have hf := ppcg_feasibility_invariants (gForm := gForm) (ν := ν) (Mtu := Mtu) (hMtu := hMtu)
      (hPRefl := hPRefl) (s := s_x.coprod 0) (z₀ := (x₀, 0)) hx₀ hs_p j
    have heq := modifiedPpcg_equiv_ppcgStateSeq (At := At) (B := B) (gForm := gForm) (ν := ν)
      (Mtu := Mtu) (hMtu := hMtu) (hPRefl := hPRefl) (s_x := s_x) hx₀ j
    rw [heq.1, heq.2.2.1, heq.2.2.2.1]; exact ⟨hf.1, hf.2.2.1, hf.2.2.2⟩
  · rw [(modifiedPpcg_equiv_ppcgStateSeq hx₀ j).2.2.2.2.2.1]; exact hα j hj
  · rw [(modifiedPpcg_equiv_ppcgStateSeq hx₀ j).2.2.2.2.2.2]; exact hβ j hj
  · rw [(modifiedPpcg_equiv_ppcgStateSeq hx₀ i).2.2.1,
      (modifiedPpcg_equiv_ppcgStateSeq hx₀ j).2.2.1]
    exact hQ i j hij hjk
  · rw [(modifiedPpcg_equiv_ppcgStateSeq hx₀ i).2.2.2.1,
      (modifiedPpcg_equiv_ppcgStateSeq hx₀ j).2.2.2.1]
    exact hM i j hij hjk

end EquivalenceWithPPCG

end ModifiedPPCGAlgorithm

/-! ### Source Erratum 3 Compiling Disproof (`lines 908–916`) -/

section Erratum3Disproof

/-- **Erratum 3 compiling disproof**: in the derivation of Algorithm 4 (lines 908–916), the prose
writes `d_{k+1} = g_k + β_k d_k` and `w_{k+1} = -r_{k,y} + β_k w_k` (off-by-one indices on `g`
and `r_y`, conflicting with lines 949–950). On `Y = U = P = EuclideanSpace ℝ (Fin 2)` with `0 < β₀`,
the prose formulas produce `w_1^bad ≠ Ã^* d_{1,p}` and `M(d_{1,x}^bad, d_{0,x}) ≠ 0`, whereas
Algorithm 4 preserves `w_1 = Ã^* d_{1,p}` and `M(d_{1,x}, d_{0,x}) = 0`. -/
theorem erratum3_modifiedPpcg_index_false :
    let R2 := EuclideanSpace ℝ (Fin 2)
    let At : R2 ≃L[ℝ] StrongDual ℝ R2 := (InnerProductSpace.toDual ℝ R2).toContinuousLinearEquiv
    let B : R2 →L[ℝ] StrongDual ℝ R2 := innerSL ℝ
    let e₀ : R2 := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
    let e₁ : R2 := WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 1 then 1 else 0)
    let T_op : R2 →L[ℝ] R2 :=
      (innerSL ℝ e₀).smulRight e₀ + (3 : ℝ) • (innerSL ℝ e₁).smulRight e₁
    let gForm : R2 →L[ℝ] R2 →L[ℝ] ℝ := ContinuousLinearMap.bilinearComp (innerSL ℝ) T_op T_op
    let ν : ℝ := 1
    let Mtu : R2 →L[ℝ] R2 →L[ℝ] ℝ := innerSL ℝ
    have hMtu : IsCoercive Mtu := ⟨1, one_pos, fun u ↦ by
      change 1 * ‖u‖ * ‖u‖ ≤ ⟪u, u⟫_ℝ
      rw [one_mul, ← sq, real_inner_self_eq_norm_sq]⟩
    let hPRefl := surjective_inclusionInDoubleDual_of_innerProductSpace R2
    let s_x : StrongDual ℝ (R2 × R2) := ocRhs gForm ν (e₀ + e₁) (e₀ + e₁)
    let r₀ := modifiedPpcgResidualX At B gForm ν Mtu hMtu hPRefl s_x 0 0
    let g₀ := modifiedPpcgPrecondDir At B gForm ν Mtu hMtu hPRefl s_x 0 0
    let d₀ := modifiedPpcgSearchDir At B gForm ν Mtu hMtu hPRefl s_x 0 0
    let w₀ := modifiedPpcgAdjointVar At B gForm ν Mtu hMtu hPRefl s_x 0 0
    let β₀ := modifiedPpcgBeta At B gForm ν Mtu hMtu hPRefl s_x 0 0
    let d₁ := modifiedPpcgSearchDir At B gForm ν Mtu hMtu hPRefl s_x 0 1
    let w₁ := modifiedPpcgAdjointVar At B gForm ν Mtu hMtu hPRefl s_x 0 1
    let w₁_bad : StrongDual ℝ R2 := -(ocDualPrimalY r₀) + β₀ • w₀
    let d₁_bad : (R2 × R2) × R2 := g₀ + β₀ • d₀
    0 < β₀ ∧
      w₁ = dualEvalAdjoint At.toContinuousLinearMap d₁.2 ∧
      ocMBilin gForm ν d₁.1 d₀.1 = 0 ∧
      w₁_bad ≠ dualEvalAdjoint At.toContinuousLinearMap d₁.2 ∧
      ocMBilin gForm ν d₁_bad.1 d₀.1 ≠ 0 := by
  intro R2 At B e₀ e₁ T_op gForm ν Mtu hMtu hPRefl s_x r₀ g₀ d₀ w₀ β₀ d₁ w₁ w₁_bad d₁_bad
  dsimp only [r₀, g₀, d₀, w₀, β₀, d₁, w₁, w₁_bad, d₁_bad]
  have h00 : ⟪e₀, e₀⟫_ℝ = 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₀]
  have h01 : ⟪e₀, e₁⟫_ℝ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₀, e₁]
  have h10 : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, h01]
  have h11 : ⟪e₁, e₁⟫_ℝ = 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₁]
  have hg_apply : ∀ u v : R2, gForm u v = ⟪e₀, u⟫_ℝ * ⟪e₀, v⟫_ℝ + 9 * (⟪e₁, u⟫_ℝ * ⟪e₁, v⟫_ℝ) := by
    intro u v
    have hT : ∀ w : R2, T_op w = ⟪e₀, w⟫_ℝ • e₀ + (3 * ⟪e₁, w⟫_ℝ) • e₁ := fun w ↦ by
      simp only [T_op, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, smul_smul]
    rw [ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, hT u, hT v]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, h00, h01, h10, h11]
    ring
  have hg_symm : ∀ u v : R2, gForm u v = gForm v u := fun u v ↦ by
    rw [hg_apply, hg_apply]; ring
  have hg_psd : ∀ y : R2, 0 ≤ gForm y y := fun y ↦ by
    rw [hg_apply]; nlinarith [mul_self_nonneg ⟪e₀, y⟫_ℝ, mul_self_nonneg ⟪e₁, y⟫_ℝ]
  have hMtu_symm : ∀ u v : R2, Mtu u v = Mtu v u := fun u v ↦ real_inner_comm v u
  have hx₀ : ocConstraint At B (0 : R2 × R2) = 0 := map_zero _
  have hr₀_y : ∀ y : R2,
      ocDualPrimalY (modifiedPpcgResidualX At B gForm ν Mtu hMtu hPRefl s_x 0 0) y =
      -(⟪e₀, y⟫_ℝ + 9 * ⟪e₁, y⟫_ℝ) := fun y ↦ by
    rw [ocDualPrimalY_apply, modifiedPpcgResidualX_zero]
    simp only [sub_apply, ContinuousLinearMap.coprod_apply, Prod.fst_zero, map_zero,
      zero_apply, s_x, ocRhs_apply, hg_apply, inner_add_right, inner_zero_right, mul_zero,
      add_zero, h00, h01, h10, h11]
    ring
  have hr₀_u : ∀ u : R2,
      ocDualPrimalU (modifiedPpcgResidualX At B gForm ν Mtu hMtu hPRefl s_x 0 0) u =
      -(⟪e₀, u⟫_ℝ + ⟪e₁, u⟫_ℝ) := fun u ↦ by
    rw [ocDualPrimalU_apply, modifiedPpcgResidualX_zero]
    simp only [sub_apply, ContinuousLinearMap.coprod_apply, Prod.snd_zero, map_zero,
      zero_apply, s_x, ocRhs_apply, inner_add_left, zero_add]
    dsimp only [ν]
    ring
  have hg₀_eq : modifiedPpcgPrecondDir At B gForm ν Mtu hMtu hPRefl s_x 0 0 =
      (((2 : ℝ) • e₀ + (10 : ℝ) • e₁, (2 : ℝ) • e₀ + (10 : ℝ) • e₁), e₀ + (9 : ℝ) • e₁) := by
    have hq := ocPrecondQ_neg_symm_solve At B hMtu hPRefl
      ((modifiedPpcgResidualX At B gForm ν Mtu hMtu hPRefl s_x 0 0).coprod (0 : StrongDual ℝ R2))
    set g0 := -(ocPrecondQEquiv At B hMtu hPRefl).symm
      ((modifiedPpcgResidualX At B gForm ν Mtu hMtu hPRefl s_x 0 0).coprod (0 : StrongDual ℝ R2))
    have hp : g0.2 = e₀ + (9 : ℝ) • e₁ := ext_inner_right ℝ fun y ↦ by
      have hy := DFunLike.congr_fun hq.1 y
      rw [dualEvalAdjoint_apply, ContinuousLinearEquiv.coe_coe] at hy
      dsimp only [At] at hy
      rw [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        InnerProductSpace.toDual_apply_apply, neg_apply, ocDualY_coprod_zero, hr₀_y, neg_neg]
        at hy
      simp only [inner_add_left, inner_smul_left, conj_trivial]
      linarith [real_inner_comm y g0.2]
    have hu : g0.1.2 = (2 : ℝ) • e₀ + (10 : ℝ) • e₁ := ext_inner_right ℝ fun u ↦ by
      have hu' := DFunLike.congr_fun hq.2.1 u
      rw [sub_apply, dualEvalAdjoint_apply, ocDualU_coprod_zero, neg_apply, hr₀_u, hp] at hu'
      change ⟪g0.1.2, u⟫_ℝ - ⟪u, e₀ + (9 : ℝ) • e₁⟫_ℝ = -(-(⟪e₀, u⟫_ℝ + ⟪e₁, u⟫_ℝ)) at hu'
      rw [inner_add_right, inner_smul_right] at hu'
      simp only [inner_add_left, inner_smul_left, conj_trivial]
      linarith [real_inner_comm u e₀, real_inner_comm u e₁]
    have hy : g0.1.1 = (2 : ℝ) • e₀ + (10 : ℝ) • e₁ := ext_inner_right ℝ fun y ↦ by
      have hy' := DFunLike.congr_fun hq.2.2 y
      simp only [sub_apply, ocDualP_coprod_zero, neg_zero, zero_apply, sub_eq_zero] at hy'
      change ⟪g0.1.1, y⟫_ℝ = ⟪g0.1.2, y⟫_ℝ at hy'
      rw [hy', hu]
    exact Prod.ext (Prod.ext hy hu) hp
  have hr₀g₀ : (modifiedPpcgResidualX At B gForm ν Mtu hMtu hPRefl s_x 0 0)
      (modifiedPpcgPrecondDir At B gForm ν Mtu hMtu hPRefl s_x 0 0).1 = -104 := by
    rw [hg₀_eq,
      ← ocDualPrimal_coprod_eq (modifiedPpcgResidualX At B gForm ν Mtu hMtu hPRefl s_x 0 0)]
    simp only [ContinuousLinearMap.coprod_apply, hr₀_y, hr₀_u, inner_add_right, inner_smul_right,
      h00, h01, h10, h11]
    norm_num
  have hMd₀ : ocMBilin gForm ν
      (modifiedPpcgSearchDir At B gForm ν Mtu hMtu hPRefl s_x 0 0).1
      (modifiedPpcgSearchDir At B gForm ν Mtu hMtu hPRefl s_x 0 0).1 = 1008 := by
    rw [modifiedPpcgSearchDir_zero, hg₀_eq, ocMBilin_apply, hg_apply]
    dsimp only [ν]
    rw [one_mul]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
      h00, h01, h10, h11]
    norm_num
  have hα₀ : modifiedPpcgAlpha At B gForm ν Mtu hMtu hPRefl s_x 0 0 = 13 / 126 := by
    rw [modifiedPpcgAlpha_def]
    dsimp only
    rw [hMd₀, hr₀g₀]
    norm_num
  have h_w₀ : ∀ y : R2,
      modifiedPpcgAdjointVar At B gForm ν Mtu hMtu hPRefl s_x 0 0 y =
        ⟪e₀, y⟫_ℝ + 9 * ⟪e₁, y⟫_ℝ := fun y ↦ by
    rw [modifiedPpcgAdjointVar_zero, neg_apply, hr₀_y]; ring
  have hr₁_y : ∀ y : R2,
      ocDualPrimalY (modifiedPpcgResidualX At B gForm ν Mtu hMtu hPRefl s_x 0 1) y =
      (-1 + 13 / 42 : ℝ) * ⟪e₀, y⟫_ℝ + (-9 + 13 / 126 * 99 : ℝ) * ⟪e₁, y⟫_ℝ := fun y ↦ by
    rw [modifiedPpcgResidualX_succ, ocDualPrimalY_apply, add_apply, smul_apply, smul_eq_mul,
      ← ocDualPrimalY_apply, hr₀_y, hα₀, ← ocDualPrimalY_apply, modifiedPpcgStepDir_def,
      ocDualPrimalY_apply, ContinuousLinearMap.coprod_apply, add_apply, ocMy_apply, h_w₀,
      modifiedPpcgSearchDir_zero, hg₀_eq, hg_apply]
    simp only [map_zero, mul_zero, add_zero, inner_add_right, inner_smul_right, h00, h01, h10, h11]
    ring
  have hr₁_u : ∀ u : R2,
      ocDualPrimalU (modifiedPpcgResidualX At B gForm ν Mtu hMtu hPRefl s_x 0 1) u =
      (-1 + 13 / 126 : ℝ) * ⟪e₀, u⟫_ℝ + (-1 + 13 / 126 : ℝ) * ⟪e₁, u⟫_ℝ := fun u ↦ by
    rw [modifiedPpcgResidualX_succ, ocDualPrimalU_apply, add_apply, smul_apply, smul_eq_mul,
      ← ocDualPrimalU_apply, hr₀_u, hα₀, ← ocDualPrimalU_apply, modifiedPpcgStepDir_def,
      ocDualPrimalU_apply, ContinuousLinearMap.coprod_apply, sub_apply, ocMu_apply,
      dualEvalAdjoint_apply, modifiedPpcgSearchDir_zero, hg₀_eq]
    dsimp only [ν]
    rw [one_mul, map_zero, zero_add]
    dsimp only [B]
    rw [innerSL_apply_apply]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
      real_inner_comm u e₀, real_inner_comm u e₁]
    ring
  have hg₁_u_ne : (modifiedPpcgPrecondDir At B gForm ν Mtu hMtu hPRefl s_x 0 1).1.2 ≠ 0 := by
    intro h0
    have hq1 := ocPrecondQ_neg_symm_solve At B hMtu hPRefl
      ((modifiedPpcgResidualX At B gForm ν Mtu hMtu hPRefl s_x 0 1).coprod (0 : StrongDual ℝ R2))
    dsimp only at hq1
    rw [← modifiedPpcgPrecondDir_succ, h0, map_zero, zero_sub] at hq1
    have hp0 := DFunLike.congr_fun hq1.1 e₀
    have hp0' : ⟪e₀, (modifiedPpcgPrecondDir At B gForm ν Mtu hMtu hPRefl s_x 0 1).2⟫_ℝ =
        -((-1 + 13 / 42 : ℝ) * 1 + (-9 + 13 / 126 * 99 : ℝ) * 0) := by
      rw [dualEvalAdjoint_apply, ContinuousLinearEquiv.coe_coe, ocDualY_coprod_zero, neg_apply,
        hr₁_y, h00, h10] at hp0
      dsimp only [At] at hp0
      simpa only [LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        InnerProductSpace.toDual_apply_apply] using hp0
    have hu0 := DFunLike.congr_fun hq1.2.1 e₀
    rw [neg_apply, dualEvalAdjoint_apply, ocDualU_coprod_zero, neg_apply, hr₁_u, h00, h10] at hu0
    change -⟪e₀, (modifiedPpcgPrecondDir At B gForm ν Mtu hMtu hPRefl s_x 0 1).2⟫_ℝ = _ at hu0
    rw [hp0'] at hu0
    norm_num at hu0
  have hgu : ∀ j ≤ 1, (modifiedPpcgPrecondDir At B gForm ν Mtu hMtu hPRefl s_x 0 j).1.2 ≠ 0 := by
    intro j hj
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · rw [hg₀_eq]
      intro h0
      have h00' := congr_arg (fun v : R2 ↦ ⟪e₀, v⟫_ℝ) h0
      simp only [inner_zero_right, inner_add_right, inner_smul_right, h00, h01] at h00'
      norm_num at h00'
    · exact hg₁_u_ne
  obtain ⟨_, _, hβ, _, hM⟩ :=
    modifiedPpcg_conjugacy_and_positivity hg_symm hg_psd (show (0 : ℝ) < ν from one_pos)
      hMtu_symm s_x hx₀ 1 hgu
  have hβ_pos : 0 < modifiedPpcgBeta At B gForm ν Mtu hMtu hPRefl s_x 0 0 := hβ 0 Nat.zero_lt_one
  refine ⟨hβ_pos, modifiedPpcgAdjointVar_eq_dualEvalAdjoint At B gForm ν Mtu hMtu hPRefl s_x 0 1,
    hM 0 1 Nat.zero_lt_one le_rfl, ?_, ?_⟩
  · intro heq
    rw [← modifiedPpcgAdjointVar_eq_dualEvalAdjoint At B gForm ν Mtu hMtu hPRefl s_x 0 1] at heq
    have h1 := DFunLike.congr_fun heq e₀
    rw [modifiedPpcgAdjointVar_succ] at h1
    simp only [add_apply, neg_apply, smul_apply, smul_eq_mul, hr₀_y, hr₁_y, h00, h10] at h1
    norm_num at h1
  · set g0 := modifiedPpcgPrecondDir At B gForm ν Mtu hMtu hPRefl s_x 0 0
    set d0 := modifiedPpcgSearchDir At B gForm ν Mtu hMtu hPRefl s_x 0 0
    set b0 := modifiedPpcgBeta At B gForm ν Mtu hMtu hPRefl s_x 0 0
    have hg0d0 : g0.1 = d0.1 := by dsimp only [g0, d0]; rw [modifiedPpcgSearchDir_zero]
    change ocMBilin gForm ν (g0.1 + b0 • d0.1) d0.1 ≠ 0
    rw [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hg0d0, hMd₀]
    nlinarith

end Erratum3Disproof

end Papers.arxiv_2012_01848
