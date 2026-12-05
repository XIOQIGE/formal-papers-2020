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

public import Papers.arxiv_2012_01848.SaddlePointOptimalControl

/-!
# Projected Preconditioned Conjugate Gradient (PPCG) Algorithm and Condition Bound

Infinite-dimensional Banach/Hilbert-space formalization of Section 2.1–2.2 (lines 345–435) of
Schiela, Stöcklein, and Weiser, *A primal dual projection algorithm for efficient constraint
preconditioning* (`arXiv:2012.01848`):
- Algorithm 1 (`Papers.arxiv_2012_01848.ppcgStep`, `Papers.arxiv_2012_01848.ppcgStateSeq`,
  `Papers.arxiv_2012_01848.ppcgIterate`,
  `Papers.arxiv_2012_01848.ppcgResidual`, `Papers.arxiv_2012_01848.ppcgPrecondDir`,
  `Papers.arxiv_2012_01848.ppcgSearchDir`,
  `Papers.arxiv_2012_01848.ppcgAlpha`, `Papers.arxiv_2012_01848.ppcgBeta`) and its feasibility,
  residual-pairing,
  `Q`-orthogonality, `M`-conjugacy, and positive step-size invariants.
- Indefiniteness of both `H` and `Q` on `Z = (Y × U) × P`
  (`Papers.arxiv_2012_01848.ocSaddleOp_indefinite`,
  `Papers.arxiv_2012_01848.ocPrecondQ_indefinite`).
- Spectral condition number bound on `ker C` (`Papers.arxiv_2012_01848.subspaceCondNumber`,
  `Papers.arxiv_2012_01848.ocMBilin_ker_precond_bounds`,
  `Papers.arxiv_2012_01848.subspaceCondNumber_ocMBilin_ker_le`).
- Joint infinite-dimensional `lp 2` witness
  (`Papers.arxiv_2012_01848.exists_saddlePoint_optimalControl_lp_two_witness`) confirming
  non-vacuity of
  Sections 1–2 hypotheses simultaneously.

## Main declarations

- `Papers.arxiv_2012_01848.ppcgStep`, `Papers.arxiv_2012_01848.ppcgStep_def`,
  `Papers.arxiv_2012_01848.ppcgStateSeq`,
  `Papers.arxiv_2012_01848.ppcgStateSeq_zero`, `Papers.arxiv_2012_01848.ppcgStateSeq_succ`.
- `Papers.arxiv_2012_01848.ppcgIterate` (`_def`, `_zero`, `_succ`),
  `Papers.arxiv_2012_01848.ppcgResidual`
  (`_def`, `_zero`, `_succ`, `_eq_sub`), `Papers.arxiv_2012_01848.ppcgPrecondDir` (`_def`,
  `_zero`, `_succ`,
  `_eq`), `Papers.arxiv_2012_01848.ppcgSearchDir` (`_def`, `_zero`, `_succ`),
  `Papers.arxiv_2012_01848.ppcgAlpha`
  (`_def`), `Papers.arxiv_2012_01848.ppcgBeta` (`_def`).
- `Papers.arxiv_2012_01848.ppcg_feasibility_invariants`,
  `Papers.arxiv_2012_01848.apply_ocSaddleOp_ppcgSearchDir`,
  `Papers.arxiv_2012_01848.apply_ppcgResidual_ppcgPrecondDir`,
  `Papers.arxiv_2012_01848.ppcgResidual_apply_ppcgPrecondDir_neg`,
  `Papers.arxiv_2012_01848.ppcg_conjugacy_and_positivity`.
- `Papers.arxiv_2012_01848.ocSaddleOp_indefinite`,
  `Papers.arxiv_2012_01848.ocPrecondQ_indefinite`.
- `Papers.arxiv_2012_01848.subspaceCondNumber` (`_def`, `_le`),
  `Papers.arxiv_2012_01848.ocMBilin_ker_precond_bounds`,
  `Papers.arxiv_2012_01848.subspaceCondNumber_ocMBilin_ker_le`.
- `Papers.arxiv_2012_01848.exists_saddlePoint_optimalControl_lp_two_witness`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2012_01848

open Optimization

/-! ### PPCG Algorithm 1, Feasibility Invariants, and Conjugacy -/

section PPCGAlgorithm

variable {Y U P : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
  (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (ν : ℝ) (Mtu : U →L[ℝ] U →L[ℝ] ℝ) (hMtu : IsCoercive Mtu)
  (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))

/-- Single guarded step `(z_k, r_k, g_k, d_k) ↦ (z_{k+1}, r_{k+1}, g_{k+1}, d_{k+1})` of PPCG
Algorithm 1 (`algorithmppcg`), returning `0` for `α` or `β` if the denominator vanishes. -/
noncomputable def ppcgStep
    (st : ((Y × U) × P) × StrongDual ℝ ((Y × U) × P) × ((Y × U) × P) × ((Y × U) × P)) :
    ((Y × U) × P) × StrongDual ℝ ((Y × U) × P) × ((Y × U) × P) × ((Y × U) × P) :=
  let α := if ocMBilin gForm ν st.2.2.2.1 st.2.2.2.1 = 0 then 0
    else -(st.2.1 st.2.2.1) / ocMBilin gForm ν st.2.2.2.1 st.2.2.2.1
  let r' := st.2.1 + α • ocSaddleOp A B gForm ν st.2.2.2
  let g' := -(ocPrecondQEquiv A B hMtu hPRefl).symm r'
  (st.1 + α • st.2.2.2, r', g',
    g' + (if st.2.1 st.2.2.1 = 0 then 0 else (r' g') / (st.2.1 st.2.2.1)) • st.2.2.2)

/-- Unfolding lemma for `Papers.arxiv_2012_01848.ppcgStep`. -/
theorem ppcgStep_def
    (st : ((Y × U) × P) × StrongDual ℝ ((Y × U) × P) × ((Y × U) × P) × ((Y × U) × P)) :
    ppcgStep A B gForm ν Mtu hMtu hPRefl st =
      let α := if ocMBilin gForm ν st.2.2.2.1 st.2.2.2.1 = 0 then 0
        else -(st.2.1 st.2.2.1) / ocMBilin gForm ν st.2.2.2.1 st.2.2.2.1
      let r' := st.2.1 + α • ocSaddleOp A B gForm ν st.2.2.2
      let g' := -(ocPrecondQEquiv A B hMtu hPRefl).symm r'
      (st.1 + α • st.2.2.2, r', g',
        g' + (if st.2.1 st.2.2.1 = 0 then 0 else (r' g') / (st.2.1 st.2.2.1)) • st.2.2.2) := rfl

/-- Guarded state sequence `(z_k, r_k, g_k, d_k)` of PPCG Algorithm 1 (`algorithmppcg`) for
right-hand side `s` and initial iterate `z₀`. -/
noncomputable def ppcgStateSeq (s : StrongDual ℝ ((Y × U) × P)) (z₀ : (Y × U) × P) :
    ℕ → ((Y × U) × P) × StrongDual ℝ ((Y × U) × P) × ((Y × U) × P) × ((Y × U) × P)
  | 0 => let r₀ := ocSaddleOp A B gForm ν z₀ - s
    let g₀ := -(ocPrecondQEquiv A B hMtu hPRefl).symm r₀; (z₀, r₀, g₀, g₀)
  | k + 1 => ppcgStep A B gForm ν Mtu hMtu hPRefl (ppcgStateSeq s z₀ k)

/-- Initial state `(z₀, H z₀ - s, -Q⁻¹ r₀, -Q⁻¹ r₀)` of `Papers.arxiv_2012_01848.ppcgStateSeq`. -/
@[simp, grind =] theorem ppcgStateSeq_zero (s : StrongDual ℝ ((Y × U) × P)) (z₀ : (Y × U) × P) :
    ppcgStateSeq A B gForm ν Mtu hMtu hPRefl s z₀ 0 =
      (z₀, ocSaddleOp A B gForm ν z₀ - s,
        -(ocPrecondQEquiv A B hMtu hPRefl).symm (ocSaddleOp A B gForm ν z₀ - s),
        -(ocPrecondQEquiv A B hMtu hPRefl).symm (ocSaddleOp A B gForm ν z₀ - s)) := rfl

/-- Step recurrence for `Papers.arxiv_2012_01848.ppcgStateSeq`. -/
theorem ppcgStateSeq_succ (s : StrongDual ℝ ((Y × U) × P)) (z₀ : (Y × U) × P) (k : ℕ) :
    ppcgStateSeq A B gForm ν Mtu hMtu hPRefl s z₀ (k + 1) =
      ppcgStep A B gForm ν Mtu hMtu hPRefl (ppcgStateSeq A B gForm ν Mtu hMtu hPRefl s z₀ k) := rfl

section PPCGProjections

variable (s : StrongDual ℝ ((Y × U) × P)) (z₀ : (Y × U) × P)

/-- Primal-dual iterate `z_k` produced at iteration `k` of PPCG Algorithm 1. -/
noncomputable def ppcgIterate (k : ℕ) : (Y × U) × P :=
  (ppcgStateSeq A B gForm ν Mtu hMtu hPRefl s z₀ k).1

/-- Residual `r_k = H z_k - s` produced at iteration `k` of PPCG Algorithm 1. -/
noncomputable def ppcgResidual (k : ℕ) : StrongDual ℝ ((Y × U) × P) :=
  (ppcgStateSeq A B gForm ν Mtu hMtu hPRefl s z₀ k).2.1

/-- Preconditioned direction `g_k = -Q⁻¹ r_k` produced at iteration `k` of PPCG Algorithm 1. -/
noncomputable def ppcgPrecondDir (k : ℕ) : (Y × U) × P :=
  (ppcgStateSeq A B gForm ν Mtu hMtu hPRefl s z₀ k).2.2.1

/-- Conjugate search direction `d_k` produced at iteration `k` of PPCG Algorithm 1. -/
noncomputable def ppcgSearchDir (k : ℕ) : (Y × U) × P :=
  (ppcgStateSeq A B gForm ν Mtu hMtu hPRefl s z₀ k).2.2.2

/-- Guarded step size `α_k = -(r_k g_k) / M(d_{k,x}, d_{k,x})` at iteration `k` of Algorithm 1. -/
noncomputable def ppcgAlpha (k : ℕ) : ℝ :=
  let d := ppcgSearchDir A B gForm ν Mtu hMtu hPRefl s z₀ k
  if ocMBilin gForm ν d.1 d.1 = 0 then 0 else -(ppcgResidual A B gForm ν Mtu hMtu hPRefl s z₀ k
    (ppcgPrecondDir A B gForm ν Mtu hMtu hPRefl s z₀ k)) / ocMBilin gForm ν d.1 d.1

/-- Guarded conjugacy coefficient `β_k = (r_{k+1} g_{k+1}) / (r_k g_k)` of Algorithm 1. -/
noncomputable def ppcgBeta (k : ℕ) : ℝ :=
  let r := ppcgResidual A B gForm ν Mtu hMtu hPRefl s z₀
  let g := ppcgPrecondDir A B gForm ν Mtu hMtu hPRefl s z₀
  if r k (g k) = 0 then 0 else r (k + 1) (g (k + 1)) / r k (g k)

/-- Unfolding lemma for `Papers.arxiv_2012_01848.ppcgIterate`. -/
theorem ppcgIterate_def (k : ℕ) :
    ppcgIterate A B gForm ν Mtu hMtu hPRefl s z₀ k =
      (ppcgStateSeq A B gForm ν Mtu hMtu hPRefl s z₀ k).1 := rfl

/-- Unfolding lemma for `Papers.arxiv_2012_01848.ppcgResidual`. -/
theorem ppcgResidual_def (k : ℕ) :
    ppcgResidual A B gForm ν Mtu hMtu hPRefl s z₀ k =
      (ppcgStateSeq A B gForm ν Mtu hMtu hPRefl s z₀ k).2.1 := rfl

/-- Unfolding lemma for `Papers.arxiv_2012_01848.ppcgPrecondDir`. -/
theorem ppcgPrecondDir_def (k : ℕ) :
    ppcgPrecondDir A B gForm ν Mtu hMtu hPRefl s z₀ k =
      (ppcgStateSeq A B gForm ν Mtu hMtu hPRefl s z₀ k).2.2.1 := rfl

/-- Unfolding lemma for `Papers.arxiv_2012_01848.ppcgSearchDir`. -/
theorem ppcgSearchDir_def (k : ℕ) :
    ppcgSearchDir A B gForm ν Mtu hMtu hPRefl s z₀ k =
      (ppcgStateSeq A B gForm ν Mtu hMtu hPRefl s z₀ k).2.2.2 := rfl

/-- Unfolding lemma for `Papers.arxiv_2012_01848.ppcgAlpha`. -/
theorem ppcgAlpha_def (k : ℕ) :
    ppcgAlpha A B gForm ν Mtu hMtu hPRefl s z₀ k =
      let d := ppcgSearchDir A B gForm ν Mtu hMtu hPRefl s z₀ k
      if ocMBilin gForm ν d.1 d.1 = 0 then 0 else -(ppcgResidual A B gForm ν Mtu hMtu hPRefl s z₀ k
        (ppcgPrecondDir A B gForm ν Mtu hMtu hPRefl s z₀ k)) / ocMBilin gForm ν d.1 d.1 := rfl

/-- Unfolding lemma for `Papers.arxiv_2012_01848.ppcgBeta`. -/
theorem ppcgBeta_def (k : ℕ) :
    ppcgBeta A B gForm ν Mtu hMtu hPRefl s z₀ k =
      let r := ppcgResidual A B gForm ν Mtu hMtu hPRefl s z₀
      let g := ppcgPrecondDir A B gForm ν Mtu hMtu hPRefl s z₀
      if r k (g k) = 0 then 0 else r (k + 1) (g (k + 1)) / r k (g k) := rfl

/-- Initial iterate `z_0`. -/
@[simp, grind =] theorem ppcgIterate_zero :
    ppcgIterate A B gForm ν Mtu hMtu hPRefl s z₀ 0 = z₀ := rfl

/-- Initial residual `r_0 = H z_0 - s`. -/
@[simp, grind =] theorem ppcgResidual_zero :
    ppcgResidual A B gForm ν Mtu hMtu hPRefl s z₀ 0 = ocSaddleOp A B gForm ν z₀ - s := rfl

/-- Initial preconditioned direction `g_0 = -Q⁻¹ (H z_0 - s)`. -/
@[simp, grind =] theorem ppcgPrecondDir_zero :
    ppcgPrecondDir A B gForm ν Mtu hMtu hPRefl s z₀ 0 =
      -(ocPrecondQEquiv A B hMtu hPRefl).symm (ocSaddleOp A B gForm ν z₀ - s) := rfl

/-- Initial search direction `d_0 = g_0`. -/
@[simp, grind =] theorem ppcgSearchDir_zero :
    ppcgSearchDir A B gForm ν Mtu hMtu hPRefl s z₀ 0 =
      -(ocPrecondQEquiv A B hMtu hPRefl).symm (ocSaddleOp A B gForm ν z₀ - s) := rfl

/-- Iterate update `z_{k+1} = z_k + α_k d_k`. -/
@[simp, grind =] theorem ppcgIterate_succ (k : ℕ) :
    ppcgIterate A B gForm ν Mtu hMtu hPRefl s z₀ (k + 1) =
      ppcgIterate A B gForm ν Mtu hMtu hPRefl s z₀ k +
        ppcgAlpha A B gForm ν Mtu hMtu hPRefl s z₀ k •
          ppcgSearchDir A B gForm ν Mtu hMtu hPRefl s z₀ k := rfl

/-- Residual update `r_{k+1} = r_k + α_k H d_k`. -/
@[simp, grind =] theorem ppcgResidual_succ (k : ℕ) :
    ppcgResidual A B gForm ν Mtu hMtu hPRefl s z₀ (k + 1) =
      ppcgResidual A B gForm ν Mtu hMtu hPRefl s z₀ k +
        ppcgAlpha A B gForm ν Mtu hMtu hPRefl s z₀ k •
          ocSaddleOp A B gForm ν (ppcgSearchDir A B gForm ν Mtu hMtu hPRefl s z₀ k) := rfl

/-- Preconditioned direction update `g_{k+1} = -Q⁻¹ r_{k+1}`. -/
@[simp, grind =] theorem ppcgPrecondDir_succ (k : ℕ) :
    ppcgPrecondDir A B gForm ν Mtu hMtu hPRefl s z₀ (k + 1) =
      -(ocPrecondQEquiv A B hMtu hPRefl).symm
        (ppcgResidual A B gForm ν Mtu hMtu hPRefl s z₀ (k + 1)) := rfl

/-- Search direction update `d_{k+1} = g_{k+1} + β_k d_k`. -/
@[simp, grind =] theorem ppcgSearchDir_succ (k : ℕ) :
    ppcgSearchDir A B gForm ν Mtu hMtu hPRefl s z₀ (k + 1) =
      ppcgPrecondDir A B gForm ν Mtu hMtu hPRefl s z₀ (k + 1) +
        ppcgBeta A B gForm ν Mtu hMtu hPRefl s z₀ k •
          ppcgSearchDir A B gForm ν Mtu hMtu hPRefl s z₀ k := rfl

/-- At every iteration `k`, `g_k = -Q⁻¹ r_k`. -/
theorem ppcgPrecondDir_eq (k : ℕ) :
    ppcgPrecondDir A B gForm ν Mtu hMtu hPRefl s z₀ k =
      -(ocPrecondQEquiv A B hMtu hPRefl).symm
        (ppcgResidual A B gForm ν Mtu hMtu hPRefl s z₀ k) := by cases k <;> rfl

/-- At every iteration `k`, the recursively updated residual equals `H z_k - s`. -/
theorem ppcgResidual_eq_sub (k : ℕ) :
    ppcgResidual A B gForm ν Mtu hMtu hPRefl s z₀ k =
      ocSaddleOp A B gForm ν (ppcgIterate A B gForm ν Mtu hMtu hPRefl s z₀ k) - s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ppcgResidual_succ, ppcgIterate_succ, ih, map_add, map_smul]; abel

end PPCGProjections

section PPCGInvariants

variable {A B gForm ν Mtu hMtu hPRefl} {s : StrongDual ℝ ((Y × U) × P)} {z₀ : (Y × U) × P}
  (hz₀ : ocConstraint A B z₀.1 = 0) (hs : ocDualP s = 0)
include hz₀ hs

/-- Feasibility and dual-projection invariance across all PPCG iterates, residuals, and
directions when `C z₀.1 = 0` and `ocDualP s = 0`. -/
theorem ppcg_feasibility_invariants (k : ℕ) :
    ocConstraint A B (ppcgIterate A B gForm ν Mtu hMtu hPRefl s z₀ k).1 = 0 ∧
      ocDualP (ppcgResidual A B gForm ν Mtu hMtu hPRefl s z₀ k) = 0 ∧
      ocConstraint A B (ppcgPrecondDir A B gForm ν Mtu hMtu hPRefl s z₀ k).1 = 0 ∧
      ocConstraint A B (ppcgSearchDir A B gForm ν Mtu hMtu hPRefl s z₀ k).1 = 0 := by
  have hPsub : ∀ z : (Y × U) × P, ocDualP (ocSaddleOp A B gForm ν z - s) = ocConstraint A B z.1 :=
    fun z ↦ ContinuousLinearMap.ext fun p ↦ by
      rw [ocDualP_apply, sub_apply, ocSaddleOp_apply, ← ocDualP_apply s p, hs, zero_apply,
        sub_zero, ocMBilin_apply]; simp [ocConstraint_apply]
  induction k with
  | zero =>
    have hr0 : ocDualP (ppcgResidual A B gForm ν Mtu hMtu hPRefl s z₀ 0) = 0 := by
      rw [ppcgResidual_zero, hPsub, hz₀]
    have hg0 : ocConstraint A B (ppcgPrecondDir A B gForm ν Mtu hMtu hPRefl s z₀ 0).1 = 0 := by
      rw [ppcgPrecondDir_eq]
      exact (apply_ocPrecondQ_neg_symm_of_dualP_eq_zero A B hMtu hPRefl hr0).1
    exact ⟨hz₀, hr0, hg0, hg0⟩
  | succ k ih =>
    rcases ih with ⟨hz_k, _, _, hd_k⟩
    have hadd : ∀ a b : (Y × U) × P, ∀ c : ℝ, ocConstraint A B a.1 = 0 →
        ocConstraint A B b.1 = 0 → ocConstraint A B (a + c • b).1 = 0 := fun a b c ha hb ↦ by
      change ocConstraint A B (a.1 + c • b.1) = 0
      rw [map_add, map_smul, ha, hb, smul_zero, add_zero]
    have hz1 : ocConstraint A B (ppcgIterate A B gForm ν Mtu hMtu hPRefl s z₀ (k + 1)).1 = 0 :=
      hadd _ _ _ hz_k hd_k
    have hr1 : ocDualP (ppcgResidual A B gForm ν Mtu hMtu hPRefl s z₀ (k + 1)) = 0 := by
      rw [ppcgResidual_eq_sub, hPsub, hz1]
    have hg1 :
        ocConstraint A B (ppcgPrecondDir A B gForm ν Mtu hMtu hPRefl s z₀ (k + 1)).1 = 0 := by
      rw [ppcgPrecondDir_eq]
      exact (apply_ocPrecondQ_neg_symm_of_dualP_eq_zero A B hMtu hPRefl hr1).1
    exact ⟨hz1, hr1, hg1, hadd _ _ _ hg1 hd_k⟩

/-- Along any feasible PPCG search direction `d_k`, `(H d_k) d_k = M(d_{k,x}, d_{k,x})`. -/
theorem apply_ocSaddleOp_ppcgSearchDir (k : ℕ) :
    ocSaddleOp A B gForm ν (ppcgSearchDir A B gForm ν Mtu hMtu hPRefl s z₀ k)
        (ppcgSearchDir A B gForm ν Mtu hMtu hPRefl s z₀ k) =
      ocMBilin gForm ν (ppcgSearchDir A B gForm ν Mtu hMtu hPRefl s z₀ k).1
        (ppcgSearchDir A B gForm ν Mtu hMtu hPRefl s z₀ k).1 := by
  rw [ocSaddleOp_apply, (ppcg_feasibility_invariants hz₀ hs k).2.2.2, zero_apply, add_zero,
    add_zero]

/-- Repaired residual-direction pairing identity (repairing line 375):
`r_k g_k = -(M̃_u g_{k,u} g_{k,u})`. -/
theorem apply_ppcgResidual_ppcgPrecondDir (k : ℕ) :
    ppcgResidual A B gForm ν Mtu hMtu hPRefl s z₀ k
        (ppcgPrecondDir A B gForm ν Mtu hMtu hPRefl s z₀ k) =
      -(Mtu (ppcgPrecondDir A B gForm ν Mtu hMtu hPRefl s z₀ k).1.2
        (ppcgPrecondDir A B gForm ν Mtu hMtu hPRefl s z₀ k).1.2) := by
  rw [ppcgPrecondDir_eq]; exact (apply_ocPrecondQ_neg_symm_of_dualP_eq_zero A B hMtu hPRefl
    (ppcg_feasibility_invariants hz₀ hs k).2.1).2.2.1

/-- Strict negativity `r_k g_k < 0` whenever `g_{k,u} ≠ 0` under feasibility. -/
theorem ppcgResidual_apply_ppcgPrecondDir_neg {k : ℕ}
    (hgu : (ppcgPrecondDir A B gForm ν Mtu hMtu hPRefl s z₀ k).1.2 ≠ 0) :
    ppcgResidual A B gForm ν Mtu hMtu hPRefl s z₀ k
      (ppcgPrecondDir A B gForm ν Mtu hMtu hPRefl s z₀ k) < 0 := by
  rw [ppcgPrecondDir_eq] at hgu ⊢; exact (apply_ocPrecondQ_neg_symm_of_dualP_eq_zero A B hMtu
    hPRefl (ppcg_feasibility_invariants hz₀ hs k).2.1).2.2.2.2 hgu

private lemma ppcg_M_dir_pos (hg_psd : ∀ y : Y, 0 ≤ gForm y y) (hν : 0 < ν) {j : ℕ}
    (hrd : ppcgResidual A B gForm ν Mtu hMtu hPRefl s z₀ j
        (ppcgSearchDir A B gForm ν Mtu hMtu hPRefl s z₀ j) =
      ppcgResidual A B gForm ν Mtu hMtu hPRefl s z₀ j
        (ppcgPrecondDir A B gForm ν Mtu hMtu hPRefl s z₀ j))
    (hne : (ppcgPrecondDir A B gForm ν Mtu hMtu hPRefl s z₀ j).1.2 ≠ 0) :
    0 < ocMBilin gForm ν (ppcgSearchDir A B gForm ν Mtu hMtu hPRefl s z₀ j).1
      (ppcgSearchDir A B gForm ν Mtu hMtu hPRefl s z₀ j).1 := by
  set d := ppcgSearchDir A B gForm ν Mtu hMtu hPRefl s z₀ j
  have hdu : d.1.2 ≠ 0 := fun h0 ↦ by
    have hy := (mem_ker_ocConstraint_iff A B d.1).mp (ppcg_feasibility_invariants hz₀ hs j).2.2.2
    have hdx0 : d.1 = 0 := Prod.ext (by rw [hy, h0, map_zero]; rfl) h0
    have hrd0 : ppcgResidual A B gForm ν Mtu hMtu hPRefl s z₀ j d = 0 := by
      rw [ocDual_eval_eq, hdx0, Prod.fst_zero, Prod.snd_zero, map_zero, map_zero, zero_add,
        zero_add, (ppcg_feasibility_invariants hz₀ hs j).2.1, zero_apply]
    linarith [ppcgResidual_apply_ppcgPrecondDir_neg hz₀ hs hne]
  rw [ocMBilin_apply]; linarith [hg_psd d.1.1, mul_pos hν (real_inner_self_pos.mpr hdu)]

section PPCGConjugacy

omit hz₀ hs in
private def ppcgInvProp (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    (gForm : Y →L[ℝ] Y →L[ℝ] ℝ) (ν : ℝ) (Mtu : U →L[ℝ] U →L[ℝ] ℝ) (hMtu : IsCoercive Mtu)
    (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P))
    (s : StrongDual ℝ ((Y × U) × P)) (z₀ : (Y × U) × P) (m : ℕ) : Prop :=
  let r := ppcgResidual A B gForm ν Mtu hMtu hPRefl s z₀
  let g := ppcgPrecondDir A B gForm ν Mtu hMtu hPRefl s z₀
  let d := ppcgSearchDir A B gForm ν Mtu hMtu hPRefl s z₀
  (∀ i j, i < j → j ≤ m → r j (g i) = 0) ∧ (∀ i j, i < j → j ≤ m → r j (d i) = 0) ∧
    (∀ i j, i < j → j ≤ m → ocMBilin gForm ν (d j).1 (d i).1 = 0) ∧
    (∀ j ≤ m, r j (d j) = r j (g j))

variable (hg_symm : ∀ y₁ y₂ : Y, gForm y₁ y₂ = gForm y₂ y₁)
  (hg_psd : ∀ y : Y, 0 ≤ gForm y y) (hν : 0 < ν)
  (hMtu_symm : ∀ u₁ u₂ : U, Mtu u₁ u₂ = Mtu u₂ u₁)
include hg_symm hg_psd hν hMtu_symm

private lemma ppcg_step_consequences {m : ℕ}
    (hinv : ppcgInvProp A B gForm ν Mtu hMtu hPRefl s z₀ m)
    (hgu : ∀ j ≤ m, (ppcgPrecondDir A B gForm ν Mtu hMtu hPRefl s z₀ j).1.2 ≠ 0) :
    let r := ppcgResidual A B gForm ν Mtu hMtu hPRefl s z₀
    let g := ppcgPrecondDir A B gForm ν Mtu hMtu hPRefl s z₀
    let d := ppcgSearchDir A B gForm ν Mtu hMtu hPRefl s z₀
    (∀ j ≤ m, 0 < ppcgAlpha A B gForm ν Mtu hMtu hPRefl s z₀ j) ∧
      (∀ i ≤ m, r (m + 1) (d i) = 0) ∧ (∀ i ≤ m, r (m + 1) (g i) = 0) ∧
      (r (m + 1) (d (m + 1)) = r (m + 1) (g (m + 1))) ∧
      (∀ i ≤ m, ocMBilin gForm ν (d (m + 1)).1 (d i).1 = 0) := by
  dsimp only; let r := ppcgResidual A B gForm ν Mtu hMtu hPRefl s z₀
  let g := ppcgPrecondDir A B gForm ν Mtu hMtu hPRefl s z₀
  let d := ppcgSearchDir A B gForm ν Mtu hMtu hPRefl s z₀
  let α := ppcgAlpha A B gForm ν Mtu hMtu hPRefl s z₀
  let β := ppcgBeta A B gForm ν Mtu hMtu hPRefl s z₀
  have hr_succ : ∀ k, r (k + 1) = r k + α k • ocSaddleOp A B gForm ν (d k) := fun _ ↦ rfl
  have hd_succ : ∀ k, d (k + 1) = g (k + 1) + β k • d k := fun _ ↦ rfl
  have hα : ∀ j ≤ m, 0 < α j ∧ α j * ocMBilin gForm ν (d j).1 (d j).1 = -(r j (g j)) :=
    fun j hj ↦ by
      have hd := ppcg_M_dir_pos hz₀ hs hg_psd hν (hinv.2.2.2 j hj) (hgu j hj)
      dsimp only [α, ppcgAlpha]; split_ifs with h0
      · exact absurd h0 hd.ne'
      · exact ⟨div_pos (neg_pos.mpr (ppcgResidual_apply_ppcgPrecondDir_neg hz₀ hs (hgu j hj))) hd,
          div_mul_cancel₀ _ hd.ne'⟩
  have hH : ∀ u v : (Y × U) × P, ocConstraint A B u.1 = 0 → ocConstraint A B v.1 = 0 →
      ocSaddleOp A B gForm ν u v = ocMBilin gForm ν u.1 v.1 := fun _ _ hu hv ↦ by
    rw [ocSaddleOp_apply, hu, hv, zero_apply, zero_apply, add_zero, add_zero]
  have hrm1_d : ∀ i ≤ m, r (m + 1) (d i) = 0 := fun i hi ↦ by
    rw [hr_succ, add_apply, smul_apply, smul_eq_mul, hH (d m) (d i)
      (ppcg_feasibility_invariants hz₀ hs m).2.2.2 (ppcg_feasibility_invariants hz₀ hs i).2.2.2]
    rcases eq_or_lt_of_le hi with rfl | hlt
    · rw [hinv.2.2.2 i le_rfl, (hα i le_rfl).2, add_neg_cancel]
    · rw [hinv.2.1 i m hlt le_rfl, hinv.2.2.1 i m hlt le_rfl, mul_zero, add_zero]
  have hrm1_g : ∀ i ≤ m, r (m + 1) (g i) = 0 := fun i hi ↦ by
    cases i with
    | zero => exact hrm1_d 0 (Nat.zero_le m)
    | succ i' =>
      rw [show g (i' + 1) = d (i' + 1) - β i' • d i' from by rw [hd_succ]; abel, map_sub,
        map_smul, smul_eq_mul, hrm1_d (i' + 1) hi, hrm1_d i' (Nat.le_of_succ_le hi), mul_zero,
        sub_zero]
  have hQ : ∀ j k, r j (g k) = r k (g j) := fun j k ↦ by
    have hq : ∀ l, ocPrecondQ A B Mtu (g l) = -r l := fun l ↦ by
      rw [show g l = -(ocPrecondQEquiv A B hMtu hPRefl).symm (r l) from ppcgPrecondDir_eq ..,
        ← ocPrecondQEquiv_apply A B hMtu hPRefl, map_neg, ContinuousLinearEquiv.apply_symm_apply]
    have hsym := ocPrecondQ_symm A B hMtu_symm (g j) (g k)
    rw [hq j, hq k, neg_apply, neg_apply] at hsym; linarith
  refine ⟨fun j hj ↦ (hα j hj).1, hrm1_d, hrm1_g, by
    change r (m + 1) (d (m + 1)) = r (m + 1) (g (m + 1))
    rw [hd_succ, map_add, map_smul, smul_eq_mul, hrm1_d m le_rfl, mul_zero, add_zero],
    fun i hi ↦ ?_⟩
  have hH_gm1 : α i * ocMBilin gForm ν (d i).1 (g (m + 1)).1 =
      r (i + 1) (g (m + 1)) - r i (g (m + 1)) := by
    rw [← hH (d i) (g (m + 1)) (ppcg_feasibility_invariants hz₀ hs i).2.2.2
      (ppcg_feasibility_invariants hz₀ hs (m + 1)).2.2.1, ← smul_eq_mul, ← smul_apply,
      show α i • ocSaddleOp A B gForm ν (d i) = r (i + 1) - r i from by rw [hr_succ]; abel,
      sub_apply]
  rw [ocMBilin_symm hg_symm ν]; change ocMBilin gForm ν (d i).1 ((g (m + 1)).1 + β m • (d m).1) = 0
  rw [map_add, map_smul, smul_eq_mul]
  rcases eq_or_lt_of_le hi with rfl | hlt
  · have hrg := ppcgResidual_apply_ppcgPrecondDir_neg hz₀ hs (hgu i le_rfl)
    have hβ : β i * r i (g i) = r (i + 1) (g (i + 1)) := by
      dsimp only [β, ppcgBeta]; split_ifs with h0
      · exact absurd h0 hrg.ne
      · exact div_mul_cancel₀ _ hrg.ne
    apply mul_left_cancel₀ (hα i le_rfl).1.ne'
    rw [mul_zero, mul_add, hH_gm1, hQ i, hrm1_g i le_rfl, sub_zero, ← mul_assoc,
      mul_comm (α i) _, mul_assoc, (hα i le_rfl).2, mul_neg, hβ, add_neg_cancel]
  · have hgm1 : ocMBilin gForm ν (d i).1 (g (m + 1)).1 = 0 := by
      apply mul_left_cancel₀ (hα i hi).1.ne'
      rw [mul_zero, hH_gm1, hQ (i + 1), hQ i, hrm1_g (i + 1) hlt, hrm1_g i hi, sub_zero]
    rw [hgm1, ocMBilin_symm hg_symm ν (d i).1 (d m).1, hinv.2.2.1 i m hlt le_rfl, mul_zero,
      add_zero]

private lemma ppcg_inv_holds (m : ℕ)
    (hgu : ∀ j < m, (ppcgPrecondDir A B gForm ν Mtu hMtu hPRefl s z₀ j).1.2 ≠ 0) :
    ppcgInvProp A B gForm ν Mtu hMtu hPRefl s z₀ m := by
  induction m with
  | zero => exact ⟨fun _ _ _ h ↦ by omega, fun _ _ _ h ↦ by omega,
      fun _ _ _ h ↦ by omega, fun j h ↦ by obtain rfl := Nat.le_zero.mp h; rfl⟩
  | succ m ih =>
    have ihm := ih fun j hj ↦ hgu j (Nat.lt_succ_of_lt hj)
    have hs' := ppcg_step_consequences hz₀ hs hg_symm hg_psd hν hMtu_symm ihm
      fun j hj ↦ hgu j (Nat.lt_succ_of_le hj)
    refine ⟨fun i j hij hjm ↦ ?_, fun i j hij hjm ↦ ?_, fun i j hij hjm ↦ ?_, fun j hjm ↦ ?_⟩ <;>
      rcases eq_or_lt_of_le hjm with rfl | h
    · exact hs'.2.2.1 i (Nat.lt_succ_iff.mp hij)
    · exact ihm.1 i j hij (Nat.lt_succ_iff.mp h)
    · exact hs'.2.1 i (Nat.lt_succ_iff.mp hij)
    · exact ihm.2.1 i j hij (Nat.lt_succ_iff.mp h)
    · exact hs'.2.2.2.2 i (Nat.lt_succ_iff.mp hij)
    · exact ihm.2.2.1 i j hij (Nat.lt_succ_iff.mp h)
    · exact hs'.2.2.2.1
    · exact ihm.2.2.2 j (Nat.lt_succ_iff.mp h)

/-- Positivity of step sizes (`α_j > 0`, `β_j > 0`), positivity of `(H d_j) d_j`, `Q`-orthogonality
of preconditioned directions, and `M`-conjugacy of search directions in PPCG Algorithm 1. -/
theorem ppcg_conjugacy_and_positivity (k : ℕ)
    (hgu : ∀ j ≤ k, (ppcgPrecondDir A B gForm ν Mtu hMtu hPRefl s z₀ j).1.2 ≠ 0) :
    let d := ppcgSearchDir A B gForm ν Mtu hMtu hPRefl s z₀
    let g := ppcgPrecondDir A B gForm ν Mtu hMtu hPRefl s z₀
    (∀ j ≤ k, 0 < ppcgAlpha A B gForm ν Mtu hMtu hPRefl s z₀ j) ∧
      (∀ j ≤ k, 0 < ocSaddleOp A B gForm ν (d j) (d j)) ∧
      (∀ j < k, 0 < ppcgBeta A B gForm ν Mtu hMtu hPRefl s z₀ j) ∧
      (∀ i j, i < j → j ≤ k → ocPrecondQ A B Mtu (g j) (g i) = 0) ∧
      (∀ i j, i < j → j ≤ k → ocMBilin gForm ν (d j).1 (d i).1 = 0) := by
  have hinv := ppcg_inv_holds hz₀ hs hg_symm hg_psd hν hMtu_symm k fun j hj ↦ hgu j hj.le
  have hst := ppcg_step_consequences hz₀ hs hg_symm hg_psd hν hMtu_symm hinv hgu
  refine ⟨hst.1, fun j hj ↦ ?_, fun j hj ↦ ?_, fun i j hij hjk ↦ ?_, hinv.2.2.1⟩
  · rw [apply_ocSaddleOp_ppcgSearchDir hz₀ hs j]
    exact ppcg_M_dir_pos hz₀ hs hg_psd hν (hinv.2.2.2 j hj) (hgu j hj)
  · have hrg := ppcgResidual_apply_ppcgPrecondDir_neg hz₀ hs (hgu j hj.le)
    dsimp only [ppcgBeta]; split_ifs with h0
    · exact absurd h0 hrg.ne
    · exact div_pos_of_neg_of_neg (ppcgResidual_apply_ppcgPrecondDir_neg hz₀ hs (hgu (j + 1) hj))
        hrg
  · rw [ppcgPrecondDir_eq, ← ocPrecondQEquiv_apply A B hMtu hPRefl, map_neg,
      ContinuousLinearEquiv.apply_symm_apply, neg_apply, hinv.1 i j hij hjk, neg_zero]

end PPCGConjugacy

end PPCGInvariants

end PPCGAlgorithm

/-! ### Indefiniteness of $H$ and $Q$ on $Z$ and Condition Number Bound on $\ker C$ -/

section Indefiniteness

variable {Y U P : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [Nontrivial P]

/-- Indefiniteness of the saddle-point operator `H = ocSaddleOp A B gForm ν` on `Z = (Y × U) × P`
whenever `P` is nontrivial. -/
theorem ocSaddleOp_indefinite (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    {gForm : Y →L[ℝ] Y →L[ℝ] ℝ} (hg_psd : ∀ y : Y, 0 ≤ gForm y y) (ν : ℝ) :
    ∃ z₁ z₂ : (Y × U) × P,
      0 < ocSaddleOp A B gForm ν z₁ z₁ ∧ ocSaddleOp A B gForm ν z₂ z₂ < 0 := by
  obtain ⟨p, hp⟩ := exists_ne (0 : P); obtain ⟨f, _, hfp⟩ := exists_dual_vector' (𝕜 := ℝ) p
  let y := A.symm f
  have hAyp : A y p = ‖p‖ := by rw [show y = A.symm f from rfl, A.apply_symm_apply]; simpa using hfp
  let t : ℝ := (gForm y y + 1) / (2 * ‖p‖); refine ⟨((y, 0), p), ((y, 0), -t • p), ?_, ?_⟩
  · simp only [ocSaddleOp_apply, ocMBilin_apply, inner_zero_right, mul_zero, add_zero,
      ocConstraint_apply, map_zero, sub_zero, hAyp]; linarith [hg_psd y, norm_pos_iff.mpr hp]
  · have hpos : 0 < 2 * ‖p‖ := mul_pos two_pos (norm_pos_iff.mpr hp)
    simp only [ocSaddleOp_apply, ocMBilin_apply, inner_zero_right, mul_zero, add_zero,
      ocConstraint_apply, map_zero, sub_zero, map_smul, smul_eq_mul, hAyp, neg_smul, map_neg]
    change gForm y y + -(t * ‖p‖) + -(t * ‖p‖) < 0
    rw [show t = (gForm y y + 1) / (2 * ‖p‖) from rfl, show gForm y y +
      -((gForm y y + 1) / (2 * ‖p‖) * ‖p‖) + -((gForm y y + 1) / (2 * ‖p‖) * ‖p‖) = -1 by
      field_simp [hpos.ne']; ring]; norm_num

/-- Indefiniteness of the constraint preconditioner `Q = ocPrecondQ A B Mtu` on `Z = (Y × U) × P`
whenever `P` is nontrivial. -/
theorem ocPrecondQ_indefinite (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    (Mtu : U →L[ℝ] U →L[ℝ] ℝ) :
    ∃ z₁ z₂ : (Y × U) × P, 0 < ocPrecondQ A B Mtu z₁ z₁ ∧ ocPrecondQ A B Mtu z₂ z₂ < 0 := by
  obtain ⟨p, hp⟩ := exists_ne (0 : P); obtain ⟨f, _, hfp⟩ := exists_dual_vector' (𝕜 := ℝ) p
  let y := A.symm f
  have hAyp : A y p = ‖p‖ := by rw [show y = A.symm f from rfl, A.apply_symm_apply]; simpa using hfp
  refine ⟨((y, 0), p), ((y, 0), -p), ?_, ?_⟩ <;>
    simp only [ocPrecondQ_apply, map_zero, ocConstraint_apply, sub_zero, zero_add,
      map_neg, hAyp] <;> linarith [norm_pos_iff.mpr hp]

end Indefiniteness

section ConditionBound

/-- Spectral condition number `κ` of a bilinear form `B` relative to `Bt` on a subspace `V`,
defined as the infimum of `Γ / γ` over all positive two-sided spectral equivalence bounds
`γ * Bt v v ≤ B v v ≤ Γ * Bt v v` on `V`. -/
noncomputable def subspaceCondNumber {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (B Bt : E →L[ℝ] E →L[ℝ] ℝ) (V : Submodule ℝ E) : ℝ :=
  sInf {κ : ℝ | ∃ γ Γ : ℝ, 0 < γ ∧ γ ≤ Γ ∧ κ = Γ / γ ∧
    ∀ v ∈ V, γ * Bt v v ≤ B v v ∧ B v v ≤ Γ * Bt v v}

/-- Unfolding lemma for `Papers.arxiv_2012_01848.subspaceCondNumber`. -/
theorem subspaceCondNumber_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (B Bt : E →L[ℝ] E →L[ℝ] ℝ) (V : Submodule ℝ E) :
    subspaceCondNumber B Bt V = sInf {κ : ℝ | ∃ γ Γ : ℝ, 0 < γ ∧ γ ≤ Γ ∧ κ = Γ / γ ∧
      ∀ v ∈ V, γ * Bt v v ≤ B v v ∧ B v v ≤ Γ * Bt v v} := rfl

/-- Any valid two-sided spectral equivalence `γ * Bt ≤ B ≤ Γ * Bt` on `V` upper-bounds
`Papers.arxiv_2012_01848.subspaceCondNumber B Bt V` by `Γ / γ`. -/
theorem subspaceCondNumber_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {B Bt : E →L[ℝ] E →L[ℝ] ℝ} {V : Submodule ℝ E} {γ Γ : ℝ} (hγ : 0 < γ) (hΓ : γ ≤ Γ)
    (hbound : ∀ v ∈ V, γ * Bt v v ≤ B v v ∧ B v v ≤ Γ * Bt v v) :
    subspaceCondNumber B Bt V ≤ Γ / γ :=
  csInf_le ⟨1, by rintro _ ⟨_, _, h1, h2, rfl, _⟩; exact (one_le_div h1).mpr h2⟩
    ⟨γ, Γ, hγ, hΓ, rfl, hbound⟩

variable {Y U P : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Condition bound Proposition (lines 380–405)**: two-sided spectral equivalence between
`M = ocMBilin gForm ν` and `M̃ = ocPrecondMBilin Mtu` on `ker C`. -/
theorem ocMBilin_ker_precond_bounds (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P)
    {gForm : Y →L[ℝ] Y →L[ℝ] ℝ} (hg_psd : ∀ y : Y, 0 ≤ gForm y y)
    {ν : ℝ} (hν : 0 < ν) (Mtu : U →L[ℝ] U →L[ℝ] ℝ) {γU ΓU : ℝ}
    (hbound : ∀ u : U, γU * Mtu u u ≤ ν * ⟪u, u⟫_ℝ ∧ ν * ⟪u, u⟫_ℝ ≤ ΓU * Mtu u u)
    {x : Y × U} (hx : x ∈ LinearMap.ker (ocConstraint A B).toLinearMap) :
    γU * ocPrecondMBilin Mtu x x ≤ ocMBilin gForm ν x x ∧ ocMBilin gForm ν x x ≤
      (ν⁻¹ * gSeminormOpNorm gForm (controlToState A B) ^ 2 + 1) * ΓU *
        ocPrecondMBilin Mtu x x := by
  set S := controlToState A B; have hx_eq : x.1 = S x.2 := (mem_ker_ocConstraint_iff A B x).mp hx
  have hS_sq := gForm_apply_le_gSeminormOpNorm_sq hg_psd S x.2
  have hnn : 0 ≤ ν⁻¹ * gSeminormOpNorm gForm S ^ 2 + 1 := by positivity
  refine ⟨by rw [ocPrecondMBilin_apply, ocMBilin_apply]; linarith [(hbound x.2).1, hg_psd x.1], ?_⟩
  rw [ocMBilin_apply, hx_eq, ocPrecondMBilin_apply]
  calc gForm (S x.2) (S x.2) + ν * ⟪x.2, x.2⟫_ℝ
      ≤ gSeminormOpNorm gForm S ^ 2 * ⟪x.2, x.2⟫_ℝ + ν * ⟪x.2, x.2⟫_ℝ := by linarith
    _ = (ν⁻¹ * gSeminormOpNorm gForm S ^ 2 + 1) * (ν * ⟪x.2, x.2⟫_ℝ) := by field_simp [hν.ne']
    _ ≤ (ν⁻¹ * gSeminormOpNorm gForm S ^ 2 + 1) * (ΓU * Mtu x.2 x.2) :=
        mul_le_mul_of_nonneg_left (hbound x.2).2 hnn
    _ = (ν⁻¹ * gSeminormOpNorm gForm S ^ 2 + 1) * ΓU * Mtu x.2 x.2 := by ring

/-- Spectral condition number bound `κ ≤ (ν⁻¹ ‖S‖_{U → G}² + 1) (Γ_U / γ_U)` on `ker C`
(Proposition, lines 380–405). -/
theorem subspaceCondNumber_ocMBilin_ker_le (A : Y ≃L[ℝ] StrongDual ℝ P)
    (B : U →L[ℝ] StrongDual ℝ P) {gForm : Y →L[ℝ] Y →L[ℝ] ℝ} (hg_psd : ∀ y : Y, 0 ≤ gForm y y)
    {ν : ℝ} (hν : 0 < ν) (Mtu : U →L[ℝ] U →L[ℝ] ℝ) {γU ΓU : ℝ} (hγU : 0 < γU) (hΓU : γU ≤ ΓU)
    (hbound : ∀ u : U, γU * Mtu u u ≤ ν * ⟪u, u⟫_ℝ ∧ ν * ⟪u, u⟫_ℝ ≤ ΓU * Mtu u u) :
    subspaceCondNumber (ocMBilin gForm ν) (ocPrecondMBilin Mtu)
        (LinearMap.ker (ocConstraint A B).toLinearMap) ≤
      (ν⁻¹ * gSeminormOpNorm gForm (controlToState A B) ^ 2 + 1) * (ΓU / γU) := by
  have hnn : 0 ≤ ν⁻¹ * gSeminormOpNorm gForm (controlToState A B) ^ 2 := by positivity
  have hsub := subspaceCondNumber_le hγU (show γU ≤ (ν⁻¹ * gSeminormOpNorm gForm
      (controlToState A B) ^ 2 + 1) * ΓU by nlinarith [hγU.le, hΓU])
    fun _ hx ↦ ocMBilin_ker_precond_bounds A B hg_psd hν Mtu hbound hx
  rwa [mul_div_assoc']

end ConditionBound

/-! ### Genuine Infinite-Dimensional `lp 2` Witness (Sections 1–2) -/

section InfiniteDimWitness

private abbrev LpTwo := lp (fun _ : ℕ ↦ ℝ) 2
private noncomputable def lpBasis (n : ℕ) : LpTwo := lp.single 2 n (1 : ℝ)

private lemma inner_lpBasis_left (n : ℕ) (x : LpTwo) : ⟪lpBasis n, x⟫_ℝ = x n := by
  rw [lp.inner_eq_tsum]; refine HasSum.tsum_eq ?_
  rw [show (fun k : ℕ ↦ ⟪(lpBasis n k : ℝ), x k⟫_ℝ) = fun k ↦ if k = n then x n else 0 from
    funext fun k ↦ by by_cases hk : k = n <;> simp [lpBasis, hk]]
  exact hasSum_ite_eq n (x n)
private lemma inner_lpBasis_self (n m : ℕ) :
    ⟪lpBasis n, lpBasis m⟫_ℝ = if n = m then 1 else 0 := by
  rw [inner_lpBasis_left]; by_cases h : n = m <;> simp [lpBasis, h]
private lemma norm_lpBasis (n : ℕ) : ‖lpBasis n‖ = 1 := by
  have hsq : ‖lpBasis n‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, inner_lpBasis_self]; simp
  nlinarith [norm_nonneg (lpBasis n)]
private lemma not_finiteDimensional_lpTwo : ¬ FiniteDimensional ℝ LpTwo := fun _ ↦ by
  have ho : Orthonormal ℝ lpBasis := by rw [orthonormal_iff_ite]; exact inner_lpBasis_self
  exact not_lt_of_ge (by simpa using ho.linearIndependent.cardinal_le_rank)
    (Module.rank_lt_aleph0 ℝ LpTwo)

/-- Joint infinite-dimensional `lp 2` witness simultaneously satisfying all hypotheses and main
conclusions of Sections 1–2 (`arXiv:2012.01848`), proving non-vacuity. -/
theorem exists_saddlePoint_optimalControl_lp_two_witness :
    let Y := lp (fun _ : ℕ ↦ ℝ) 2; let U := lp (fun _ : ℕ ↦ ℝ) 2; let P := lp (fun _ : ℕ ↦ ℝ) 2
    ∃ (A : Y ≃L[ℝ] StrongDual ℝ P) (B : U →L[ℝ] StrongDual ℝ P) (gForm : Y →L[ℝ] Y →L[ℝ] ℝ)
      (ν : ℝ) (Mtu : U →L[ℝ] U →L[ℝ] ℝ) (hMtu : IsCoercive Mtu)
      (hPRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ P)) (y_d : Y) (u_d : U),
      let C := ocConstraint A B; let M := ocMBilin gForm ν; let S := controlToState A B
      let H := ocSaddleOp A B gForm ν; let Q := ocPrecondQ A B Mtu
      let s : StrongDual ℝ ((Y × U) × P) := (ocRhs gForm ν y_d u_d).coprod 0
      0 < ν ∧ ¬ FiniteDimensional ℝ Y ∧ ¬ FiniteDimensional ℝ U ∧
      (∀ u v : Y, gForm u v = gForm v u) ∧ (∀ y : Y, 0 ≤ gForm y y) ∧
      gForm ≠ 0 ∧ S ≠ 0 ∧ gSeminormOpNorm gForm S = 1 ∧
      IsCoercive (M.bilinearComp (LinearMap.ker C.toLinearMap).subtypeL
        (LinearMap.ker C.toLinearMap).subtypeL) ∧
      (∃ z₁ z₂ : (Y × U) × P, 0 < H z₁ z₁ ∧ H z₂ z₂ < 0) ∧
      (∃ z₁ z₂ : (Y × U) × P, 0 < Q z₁ z₁ ∧ Q z₂ z₂ < 0) ∧
      (∀ u : U, 1 * Mtu u u ≤ ν * ⟪u, u⟫_ℝ ∧ ν * ⟪u, u⟫_ℝ ≤ 2 * Mtu u u) ∧
      subspaceCondNumber M (ocPrecondMBilin Mtu) (LinearMap.ker C.toLinearMap) ≤
        (ν⁻¹ * gSeminormOpNorm gForm S ^ 2 + 1) * (2 / 1) ∧
      (∃! zStar : (Y × U) × P, H zStar = s ∧ C zStar.1 = 0) ∧
      ppcgResidual A B gForm ν Mtu hMtu hPRefl s 0 0
        (ppcgPrecondDir A B gForm ν Mtu hMtu hPRefl s 0 0) < 0 ∧
      0 < H (ppcgSearchDir A B gForm ν Mtu hMtu hPRefl s 0 0)
        (ppcgSearchDir A B gForm ν Mtu hMtu hPRefl s 0 0) ∧
      0 < ppcgAlpha A B gForm ν Mtu hMtu hPRefl s 0 0 := by
  dsimp only; let e₀ := lpBasis 0; let e₁ := lpBasis 1
  have h00 : ⟪e₀, e₀⟫_ℝ = 1 := inner_lpBasis_self 0 0
  have h01 : ⟪e₀, e₁⟫_ℝ = 0 := inner_lpBasis_self 0 1
  have h11 : ⟪e₁, e₁⟫_ℝ = 1 := inner_lpBasis_self 1 1
  have hNontriv : Nontrivial LpTwo := ⟨⟨e₀, 0, fun h0 ↦ by
    have hv := congr_arg (fun x : LpTwo ↦ x 0) h0; simp [e₀, lpBasis] at hv⟩⟩
  let A : LpTwo ≃L[ℝ] StrongDual ℝ LpTwo :=
    (InnerProductSpace.toDual ℝ LpTwo).toContinuousLinearEquiv
  let B : LpTwo →L[ℝ] StrongDual ℝ LpTwo := innerSL ℝ
  let gForm : LpTwo →L[ℝ] LpTwo →L[ℝ] ℝ := (innerSL ℝ e₀).smulRight (innerSL ℝ e₀)
  have hg_apply : ∀ u v : LpTwo, gForm u v = ⟪e₀, u⟫_ℝ * ⟪e₀, v⟫_ℝ := fun _ _ ↦ by simp [gForm]
  let ν : ℝ := 2; let lpIn : LpTwo →L[ℝ] LpTwo →L[ℝ] ℝ := innerSL ℝ
  let Mtu : LpTwo →L[ℝ] LpTwo →L[ℝ] ℝ := lpIn + (innerSL ℝ e₀).smulRight (innerSL ℝ e₀)
  have hMtu_apply : ∀ u v : LpTwo, Mtu u v = ⟪u, v⟫_ℝ + ⟪e₀, u⟫_ℝ * ⟪e₀, v⟫_ℝ := fun _ _ ↦ rfl
  have hMtu : IsCoercive Mtu := ⟨1, one_pos, fun u ↦ by
    rw [hMtu_apply, one_mul, ← sq, ← real_inner_self_eq_norm_sq]
    nlinarith [mul_self_nonneg ⟪e₀, u⟫_ℝ]⟩
  have hPRefl := surjective_inclusionInDoubleDual_of_innerProductSpace LpTwo
  let S := controlToState A B
  have hS_apply : ∀ u : LpTwo, S u = u := fun u ↦ A.symm_apply_eq.mpr (by ext _; rfl)
  have hS_norm : gSeminormOpNorm gForm S = 1 := le_antisymm
    ((gSeminormOpNorm_le_iff gForm S zero_le_one).mpr fun u ↦ by
      rw [hS_apply, one_mul, gSeminorm_def, hg_apply, ← sq, Real.sqrt_sq_eq_abs]
      exact (abs_real_inner_le_norm e₀ u).trans_eq (by rw [norm_lpBasis 0, one_mul]))
    (by have h1 := gSeminorm_apply_le_gSeminormOpNorm gForm S e₀
        rwa [hS_apply, gSeminorm_def, hg_apply, h00, mul_one, Real.sqrt_one,
          norm_lpBasis 0, mul_one] at h1)
  have hbound : ∀ u : LpTwo, 1 * Mtu u u ≤ ν * ⟪u, u⟫_ℝ ∧ ν * ⟪u, u⟫_ℝ ≤ 2 * Mtu u u := fun u ↦ by
    rw [hMtu_apply]
    have hcs : ⟪e₀, u⟫_ℝ * ⟪e₀, u⟫_ℝ ≤ ⟪u, u⟫_ℝ := by
      have h1 := (abs_real_inner_le_norm e₀ u).trans_eq (by rw [norm_lpBasis 0, one_mul])
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs, ← real_inner_self_eq_norm_sq] at h2; linarith
    have hnn : 0 ≤ ⟪e₀, u⟫_ℝ * ⟪e₀, u⟫_ℝ := mul_self_nonneg _; constructor <;> linarith
  let y_d : LpTwo := e₀ + e₁; let u_d : LpTwo := e₁
  let s : StrongDual ℝ ((LpTwo × LpTwo) × LpTwo) := (ocRhs gForm ν y_d u_d).coprod 0
  have hs_p : ocDualP s = 0 := by ext _; simp [s]
  have hC0 : ocConstraint A B (0 : (LpTwo × LpTwo) × LpTwo).1 = 0 := by simp
  have hgu0 : (ppcgPrecondDir A B gForm ν Mtu hMtu hPRefl s 0 0).1.2 ≠ 0 := fun h0 ↦ by
    have hs' := ocPrecondQ_neg_symm_solve A B hMtu hPRefl
      (ppcgResidual A B gForm ν Mtu hMtu hPRefl s 0 0)
    rw [← ppcgPrecondDir_eq] at hs'; have hu := DFunLike.congr_fun hs'.2.1 e₁
    rw [h0, map_zero, zero_sub, neg_apply] at hu
    have hp0 : A e₁ (ppcgPrecondDir A B gForm ν Mtu hMtu hPRefl s 0 0).2 =
        -ocDualY (ppcgResidual A B gForm ν Mtu hMtu hPRefl s 0 0) e₁ := by
      simpa [dualEvalAdjoint_apply] using DFunLike.congr_fun hs'.1 e₁
    have hBe1 : dualEvalAdjoint B (ppcgPrecondDir A B gForm ν Mtu hMtu hPRefl s 0 0).2 e₁ = 0 := by
      rw [dualEvalAdjoint_apply, show B e₁ = A e₁ from by ext _; rfl, hp0, ppcgResidual_zero]
      simp only [map_zero, zero_sub, ocDualY_apply, neg_apply, neg_neg, s,
        ContinuousLinearMap.coprod_apply, ocRhs_apply, add_zero]
      rw [hg_apply, inner_add_right, h00, h01, add_zero, mul_zero, inner_zero_right, mul_zero]
      norm_num
    have hru1 : (-ocDualU (ppcgResidual A B gForm ν Mtu hMtu hPRefl s 0 0)) e₁ = 2 := by
      rw [ppcgResidual_zero]
      simp only [map_zero, zero_sub, ocDualU_apply, neg_apply, neg_neg, s, u_d,
        ContinuousLinearMap.coprod_apply, ocRhs_apply, add_zero, zero_add, h11]; norm_num
    rw [hBe1, neg_zero] at hu; rw [hru1] at hu; norm_num at hu
  have hg_symm : ∀ u v : LpTwo, gForm u v = gForm v u := fun u v ↦ by
    rw [hg_apply, hg_apply, mul_comm]
  have hg_psd : ∀ y : LpTwo, 0 ≤ gForm y y := fun y ↦ by rw [hg_apply]; exact mul_self_nonneg _
  have hMtu_symm : ∀ u v : LpTwo, Mtu u v = Mtu v u := fun u v ↦ by
    rw [hMtu_apply, hMtu_apply, real_inner_comm v u, mul_comm]
  have hν : (0 : ℝ) < ν := by norm_num
  have hcg := ppcg_conjugacy_and_positivity hC0 hs_p hg_symm hg_psd hν hMtu_symm 0
    (fun j hj ↦ (Nat.le_zero.mp hj) ▸ hgu0)
  refine ⟨A, B, gForm, ν, Mtu, hMtu, hPRefl, y_d, u_d,
    hν, not_finiteDimensional_lpTwo, not_finiteDimensional_lpTwo, hg_symm, hg_psd,
    fun h0 ↦ by have hv := DFunLike.congr_fun (DFunLike.congr_fun h0 e₀) e₀
                rw [hg_apply, h00] at hv; norm_num at hv,
    fun h0 ↦ by have hv := congr_arg (fun x : LpTwo ↦ x 0) (DFunLike.congr_fun h0 e₀)
                rw [hS_apply] at hv; simp [e₀, lpBasis] at hv,
    hS_norm, isCoercive_ocMBilin_ker A B hg_psd hν,
    @ocSaddleOp_indefinite _ _ _ _ _ _ _ _ _ hNontriv A B gForm hg_psd ν,
    @ocPrecondQ_indefinite _ _ _ _ _ _ _ _ _ hNontriv A B Mtu, hbound,
    subspaceCondNumber_ocMBilin_ker_le A B hg_psd hν Mtu one_pos (by norm_num) hbound,
    ?_, ppcgResidual_apply_ppcgPrecondDir_neg hC0 hs_p hgu0, hcg.2.1 0 le_rfl, hcg.1 0 le_rfl⟩
  obtain ⟨zStar, hzStar, _⟩ := existsUnique_ocOpt A B hg_symm hg_psd hν hPRefl y_d u_d
  exact ⟨zStar, ⟨hzStar.1, hzStar.2.2⟩, fun z ⟨hz1, _⟩ ↦
    (ocSaddleEquiv A B hg_psd hν hPRefl).injective
      (by rw [ocSaddleEquiv_apply, ocSaddleEquiv_apply]; exact hz1.trans hzStar.1.symm)⟩

end InfiniteDimWitness

end Papers.arxiv_2012_01848
