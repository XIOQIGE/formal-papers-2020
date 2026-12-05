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

public import PaperLib.Optimization.FirstOrder.QuotientGradient
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# A General Primal-Dual Projection Algorithm

Complete Infinite-Dimensional Hilbert-Space Formalization of Section 3 ("A General Primal-Dual
Projection Algorithm") of Schiela, Stöcklein, and Weiser, *A primal dual projection algorithm for
efficient constraint preconditioning* (`arXiv:2012.01848`).

Given a quadratic objective `q(x) = q₀ + ℓ₀ x + (1 / 2) b(x, x)` (`Optimization.bilinQuadratic`)
on an arbitrary real Hilbert space `X` and an affine subspace `x₀ + V`, Section 3 replaces `V` and
`b` by a closed surrogate subspace `Vt` and a `Vt`-elliptic bilinear form `bt`, projects surrogate
search directions back onto `V = range P` via a continuous (not necessarily orthogonal) idempotent
projection `P : X →L[ℝ] X` (`W = ker P`), and eliminates stagnation along `W` via the dual
multiplier update `λ(x) = P^* q'(x) - q'(x)`.

## Main declarations

- **KKT optimality, Fréchet derivatives, exact Taylor expansion, and surrogate objective**:
  `Papers.arxiv_2012_01848.fderiv_bilinQuadratic`,
  `Papers.arxiv_2012_01848.hasFDerivAt_fderiv_bilinQuadratic`,
  `Papers.arxiv_2012_01848.fderiv_fderiv_bilinQuadratic`,
  `Papers.arxiv_2012_01848.bilinQuadratic_taylor_fderiv`,
  `Papers.arxiv_2012_01848.hasDerivAt_bilinQuadratic_line`,
  `Papers.arxiv_2012_01848.kkt_affine_bilinQuadratic_iff`, `Papers.arxiv_2012_01848.pdpOpt`,
  `Papers.arxiv_2012_01848.pdpOpt_def`,
  `Papers.arxiv_2012_01848.pdpOpt_sub_mem`, `Papers.arxiv_2012_01848.apply_grad_pdpOpt_eq_zero`,
  `Papers.arxiv_2012_01848.grad_pdpOpt_mem_annihilator`,
  `Papers.arxiv_2012_01848.isMinOn_pdpOpt`,
  `Papers.arxiv_2012_01848.eq_pdpOpt_iff`, `Papers.arxiv_2012_01848.existsUnique_pdpOpt`,
  `Papers.arxiv_2012_01848.pdpSurrogateObj`, `Papers.arxiv_2012_01848.pdpSurrogateObj_def`,
  `Papers.arxiv_2012_01848.pdpSurrogateObj_apply`,
  `Papers.arxiv_2012_01848.pdpSurrogateObj_zero_lam`.
- **Primal/dual projections, multiplier invariance, and surrogate/primal search directions**:
  `Papers.arxiv_2012_01848.proj_subspace_and_annihilator_identities`,
  `Papers.arxiv_2012_01848.pdpMultiplier`, `Papers.arxiv_2012_01848.pdpMultiplier_def`,
  `Papers.arxiv_2012_01848.pdpMultiplier_eq_neg_id_sub_precomp`,
  `Papers.arxiv_2012_01848.pdpMultiplier_apply`,
  `Papers.arxiv_2012_01848.pdpMultiplier_mem_annihilator_range`,
  `Papers.arxiv_2012_01848.grad_add_pdpMultiplier_eq_precomp`,
  `Papers.arxiv_2012_01848.grad_add_pdpMultiplier_mem_annihilator_ker`,
  `Papers.arxiv_2012_01848.isMinOn_bilinQuadratic_add_pdpMultiplier_iff`,
  `Papers.arxiv_2012_01848.pdpSurrogateDir`, `Papers.arxiv_2012_01848.pdpSurrogateDir_def`,
  `Papers.arxiv_2012_01848.pdpSurrogateDir_mem_Vt`,
  `Papers.arxiv_2012_01848.apply_bt_pdpSurrogateDir`,
  `Papers.arxiv_2012_01848.isMinOn_pdpSurrogateDir`,
  `Papers.arxiv_2012_01848.eq_pdpSurrogateDir_iff`,
  `Papers.arxiv_2012_01848.existsUnique_isMinOn_pdpSurrogateObj`,
  `Papers.arxiv_2012_01848.pdpPrimalDir`, `Papers.arxiv_2012_01848.pdpPrimalDir_def`,
  `Papers.arxiv_2012_01848.pdpPrimalDir_mem_range`,
  `Papers.arxiv_2012_01848.pdpPrimalDir_mem_ker_sup_Vt_inf_range`,
  `Papers.arxiv_2012_01848.grad_pdpPrimalDir_eq_neg_surrogate`,
  `Papers.arxiv_2012_01848.grad_pdpPrimalDir_nonpos`,
  `Papers.arxiv_2012_01848.pdpPrimalDir_eq_zero_iff_pdpSurrogateDir_eq_zero`,
  `Papers.arxiv_2012_01848.grad_pdpPrimalDir_eq_zero_iff`,
  `Papers.arxiv_2012_01848.pdpSurrogateDir_eq_zero_iff_mem_annihilator`,
  `Papers.arxiv_2012_01848.pdpPrimalDir_eq_zero_iff_mem_annihilator`,
  `Papers.arxiv_2012_01848.pdpPrimalDir_eq_zero_iff_isMinOn`,
  `Papers.arxiv_2012_01848.exists_unmultiplied_stagnation_witness`.
- **Guarded exact line search, PDP iteration, subspace invariance, orthogonality & Pythagoras**:
  `Papers.arxiv_2012_01848.pdpLineStep`, `Papers.arxiv_2012_01848.pdpLineStep_def`,
  `Papers.arxiv_2012_01848.pdpLineStep_eq_zero_of_pdpPrimalDir_eq_zero`,
  `Papers.arxiv_2012_01848.pdpLineStep_nonneg`, `Papers.arxiv_2012_01848.pdpLineStep_eq_div`,
  `Papers.arxiv_2012_01848.pdpLineStep_pos`, `Papers.arxiv_2012_01848.isMinOn_pdpLineStep_Ici`,
  `Papers.arxiv_2012_01848.pdpStep`, `Papers.arxiv_2012_01848.pdpStep_def`,
  `Papers.arxiv_2012_01848.pdpSeq`, `Papers.arxiv_2012_01848.pdpSeq_zero`,
  `Papers.arxiv_2012_01848.pdpSeq_succ`,
  `Papers.arxiv_2012_01848.pdpStep_sub_mem_range`,
  `Papers.arxiv_2012_01848.pdpSeq_sub_mem_range`,
  `Papers.arxiv_2012_01848.pdpSeq_sub_mem_ker_sup_Vt_inf_range`,
  `Papers.arxiv_2012_01848.range_proj_le_ker_sup_iff_eq_top`,
  `Papers.arxiv_2012_01848.ker_sup_inf_range_eq_range_iff`,
  `Papers.arxiv_2012_01848.range_proj_le_ker_sup_of_le`,
  `Papers.arxiv_2012_01848.apply_grad_pdpStep_pdpPrimalDir_eq_zero`,
  `Papers.arxiv_2012_01848.bilin_pdpStep_sub_opt_pdpPrimalDir_eq_zero`,
  `Papers.arxiv_2012_01848.bilin_pdpStep_sub_opt_stepDiff_eq_zero`,
  `Papers.arxiv_2012_01848.bilin_pdpStep_sub_pdpOpt_pdpPrimalDir_eq_zero`,
  `Papers.arxiv_2012_01848.bilin_pythagoras_pdpStep`,
  `Papers.arxiv_2012_01848.bilin_pythagoras_pdpSeq`,
  `Papers.arxiv_2012_01848.bilin_pythagoras_pdpSeq_sum`,
  `Papers.arxiv_2012_01848.bilin_pdpStep_sub_opt_le`,
  `Papers.arxiv_2012_01848.bilin_pdpStep_sub_opt_lt`.

## Source correspondence

Read against `paper_arxiv.tex`, Section 3 (lines 436–573):
- `\label{eq:problem}` & KKT optimality (lines 439–458):
  `Papers.arxiv_2012_01848.kkt_affine_bilinQuadratic_iff`, `Papers.arxiv_2012_01848.pdpOpt`,
  `Papers.arxiv_2012_01848.isMinOn_pdpOpt`, `Papers.arxiv_2012_01848.eq_pdpOpt_iff`,
  `Papers.arxiv_2012_01848.existsUnique_pdpOpt`.
- Exact second-order Taylor expansion & constant Hessian (lines 460–463):
  `Papers.arxiv_2012_01848.fderiv_bilinQuadratic`,
  `Papers.arxiv_2012_01848.hasFDerivAt_fderiv_bilinQuadratic`,
  `Papers.arxiv_2012_01848.fderiv_fderiv_bilinQuadratic`,
  `Papers.arxiv_2012_01848.bilinQuadratic_taylor_fderiv`.
- `\label{eq:problem2}`, `\label{eq:q-tilde-definition}` (lines 467–478):
  `Papers.arxiv_2012_01848.pdpSurrogateObj`, `Papers.arxiv_2012_01848.pdpSurrogateObj_zero_lam`.
- Primal projection & closed-range annihilator identities (lines 479–496):
  `Papers.arxiv_2012_01848.proj_subspace_and_annihilator_identities`,
  `Papers.arxiv_2012_01848.exists_unmultiplied_stagnation_witness`.
- `\label{eq:lambda-def}` & dual projection (lines 498–516):
  `Papers.arxiv_2012_01848.pdpMultiplier`,
  `Papers.arxiv_2012_01848.pdpMultiplier_eq_neg_id_sub_precomp`,
  `Papers.arxiv_2012_01848.pdpMultiplier_mem_annihilator_range`,
  `Papers.arxiv_2012_01848.grad_add_pdpMultiplier_eq_precomp`,
  `Papers.arxiv_2012_01848.grad_add_pdpMultiplier_mem_annihilator_ker`,
  `Papers.arxiv_2012_01848.isMinOn_bilinQuadratic_add_pdpMultiplier_iff`.
- `\label{alg:PDP}` (lines 517–533):
  `Papers.arxiv_2012_01848.pdpSurrogateDir`, `Papers.arxiv_2012_01848.isMinOn_pdpSurrogateDir`,
  `Papers.arxiv_2012_01848.eq_pdpSurrogateDir_iff`, `Papers.arxiv_2012_01848.pdpPrimalDir`,
  `Papers.arxiv_2012_01848.grad_pdpPrimalDir_eq_neg_surrogate`,
  `Papers.arxiv_2012_01848.pdpPrimalDir_eq_zero_iff_mem_annihilator`,
  `Papers.arxiv_2012_01848.pdpStep`, `Papers.arxiv_2012_01848.pdpSeq`.
  Note on indexing: `pdpSeq` is `0`-indexed starting at `pdpSeq ... x₀ 0 = x₀` with step transition
  `pdpSeq ... x₀ (k + 1) = pdpStep ... (pdpSeq ... x₀ k)`, matching `alg:AbstractGM` and
  `Optimization.bilinSteepestSeq` (whereas `alg:PDP` writes loop counter `k = 1, 2, ...` after
  input `x₀`).
- Iterate subspace invariance & `\label{as:subspace}`, `\label{eq:wd}` (lines 534–546):
  `Papers.arxiv_2012_01848.pdpSeq_sub_mem_range`,
  `Papers.arxiv_2012_01848.pdpSeq_sub_mem_ker_sup_Vt_inf_range`,
  `Papers.arxiv_2012_01848.range_proj_le_ker_sup_iff_eq_top`,
  `Papers.arxiv_2012_01848.ker_sup_inf_range_eq_range_iff`,
  `Papers.arxiv_2012_01848.range_proj_le_ker_sup_of_le`.
- `\label{eq:line-search}`, `\label{eq:Pythagoras}` (lines 547–572):
  `Papers.arxiv_2012_01848.hasDerivAt_bilinQuadratic_line`,
  `Papers.arxiv_2012_01848.pdpLineStep`,
  `Papers.arxiv_2012_01848.pdpLineStep_eq_div`,
  `Papers.arxiv_2012_01848.isMinOn_pdpLineStep_Ici`,
  `Papers.arxiv_2012_01848.apply_grad_pdpStep_pdpPrimalDir_eq_zero`,
  `Papers.arxiv_2012_01848.bilin_pdpStep_sub_opt_pdpPrimalDir_eq_zero`,
  `Papers.arxiv_2012_01848.bilin_pdpStep_sub_opt_stepDiff_eq_zero`,
  `Papers.arxiv_2012_01848.bilin_pythagoras_pdpStep`,
  `Papers.arxiv_2012_01848.bilin_pythagoras_pdpSeq`,
  `Papers.arxiv_2012_01848.bilin_pythagoras_pdpSeq_sum`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Papers.arxiv_2012_01848

open Optimization

/-! ### KKT Optimality, Exact Taylor Expansion, and Surrogate Objective -/

section KKTTaylorAndSurrogate

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Exact Fréchet derivative identity `fderiv ℝ (bilinQuadratic q₀ ℓ₀ b) x = ℓ₀ + b x` for a
symmetric continuous bilinear form `b`. -/
theorem fderiv_bilinQuadratic (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X) {b : X →L[ℝ] X →L[ℝ] ℝ}
    (hb : ∀ u v : X, b u v = b v u) (x : X) :
    fderiv ℝ (bilinQuadratic q₀ ℓ₀ b) x = ℓ₀ + b x :=
  (hasFDerivAt_bilinQuadratic q₀ ℓ₀ hb x).fderiv

/-- The first derivative `x ↦ fderiv ℝ (bilinQuadratic q₀ ℓ₀ b) x` has constant Fréchet derivative
`b` at every point `x : X`. -/
theorem hasFDerivAt_fderiv_bilinQuadratic (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X)
    {b : X →L[ℝ] X →L[ℝ] ℝ} (hb : ∀ u v : X, b u v = b v u) (x : X) :
    HasFDerivAt (fderiv ℝ (bilinQuadratic q₀ ℓ₀ b)) b x := by
  rw [hasFDerivAt_iff_isLittleO]
  have hzero : (fun y ↦ fderiv ℝ (bilinQuadratic q₀ ℓ₀ b) y -
      fderiv ℝ (bilinQuadratic q₀ ℓ₀ b) x - b (y - x)) = 0 := by
    ext y v
    rw [fderiv_bilinQuadratic q₀ ℓ₀ hb y, fderiv_bilinQuadratic q₀ ℓ₀ hb x]
    simp only [Pi.zero_apply, sub_apply, add_apply, zero_apply, map_sub]
    ring
  rw [hzero]
  exact Asymptotics.isLittleO_zero _ _

/-- The second Fréchet derivative of `bilinQuadratic q₀ ℓ₀ b` is identically `b` at every `x`. -/
theorem fderiv_fderiv_bilinQuadratic (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X)
    {b : X →L[ℝ] X →L[ℝ] ℝ} (hb : ∀ u v : X, b u v = b v u) (x : X) :
    fderiv ℝ (fderiv ℝ (bilinQuadratic q₀ ℓ₀ b)) x = b :=
  (hasFDerivAt_fderiv_bilinQuadratic q₀ ℓ₀ hb x).fderiv

/-- Exact second-order Taylor expansion of `bilinQuadratic q₀ ℓ₀ b` expressed in terms of its
Fréchet derivative `fderiv ℝ (bilinQuadratic q₀ ℓ₀ b) x₀` and constant Hessian `b`. -/
theorem bilinQuadratic_taylor_fderiv (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X)
    {b : X →L[ℝ] X →L[ℝ] ℝ} (hb : ∀ u v : X, b u v = b v u) (x₀ dx : X) :
    bilinQuadratic q₀ ℓ₀ b (x₀ + dx) =
      bilinQuadratic q₀ ℓ₀ b x₀ + fderiv ℝ (bilinQuadratic q₀ ℓ₀ b) x₀ dx +
        (1 / 2 : ℝ) * b dx dx := by
  rw [fderiv_bilinQuadratic q₀ ℓ₀ hb x₀, add_apply, bilinQuadratic_add q₀ ℓ₀ hb x₀ dx]

/-- Exact scalar derivative of the quadratic ray `ω ↦ bilinQuadratic q₀ ℓ₀ b (x + ω • d)` for
symmetric `b`: `(d / dω) q(x + ω • d) = (ℓ₀ + b x) d + ω * b d d`. -/
theorem hasDerivAt_bilinQuadratic_line (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X)
    {b : X →L[ℝ] X →L[ℝ] ℝ} (hb : ∀ u v : X, b u v = b v u) (x d : X) (ω : ℝ) :
    HasDerivAt (fun t : ℝ ↦ bilinQuadratic q₀ ℓ₀ b (x + t • d))
      ((ℓ₀ + b x) d + ω * b d d) ω := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hden : 0 < |b d d| + 1 := by positivity
  filter_upwards [Metric.ball_mem_nhds ω (div_pos (mul_pos two_pos hc) hden)] with t ht
  rw [Metric.mem_ball, Real.dist_eq] at ht
  have hdiff : bilinQuadratic q₀ ℓ₀ b (x + t • d) - bilinQuadratic q₀ ℓ₀ b (x + ω • d) -
      (t - ω) • ((ℓ₀ + b x) d + ω * b d d) =
      (1 / 2 : ℝ) * b d d * (t - ω) * (t - ω) := by
    rw [bilinQuadratic_add q₀ ℓ₀ hb x (t • d), bilinQuadratic_add q₀ ℓ₀ hb x (ω • d), add_apply]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  have hmul : 1 / 2 * |b d d| * |t - ω| ≤ c := by
    have h1 : |b d d| * |t - ω| ≤ (|b d d| + 1) * |t - ω| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h2 : (|b d d| + 1) * |t - ω| ≤ 2 * c :=
      (mul_le_mul_of_nonneg_left ht.le hden.le).trans_eq (mul_div_cancel₀ _ hden.ne')
    linarith
  calc 1 / 2 * |b d d| * |t - ω| * |t - ω|
      = (1 / 2 * |b d d| * |t - ω|) * |t - ω| := by ring
    _ ≤ c * |t - ω| := mul_le_mul_of_nonneg_right hmul (abs_nonneg _)

/-- **KKT optimality characterization** on an affine subspace `x₀ + V`: when `b` is symmetric and
positive semidefinite on `V`, a point `xStar` is feasible and minimizes `bilinQuadratic q₀ ℓ₀ b` on
`{x | x - x₀ ∈ V}` if and only if `xStar - x₀ ∈ V` and there exists a Lagrange multiplier `lam` in
the annihilator `V.orthogonalBilin (topDualPairing ℝ X).flip` with `ℓ₀ + b xStar + lam = 0`. -/
theorem kkt_affine_bilinQuadratic_iff (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X)
    {b : X →L[ℝ] X →L[ℝ] ℝ} (hb : ∀ u v : X, b u v = b v u)
    {V : Submodule ℝ X} (hpsd : ∀ v ∈ V, 0 ≤ b v v) (x₀ xStar : X) :
    (xStar - x₀ ∈ V ∧ IsMinOn (bilinQuadratic q₀ ℓ₀ b) {x | x - x₀ ∈ V} xStar) ↔
      xStar - x₀ ∈ V ∧
        ∃ lam ∈ V.orthogonalBilin (topDualPairing ℝ X).flip, ℓ₀ + b xStar + lam = 0 := by
  constructor
  · rintro ⟨hx, hmin⟩
    have horth : ℓ₀ + b xStar ∈ V.orthogonalBilin (topDualPairing ℝ X).flip :=
      (isMinOn_bilinQuadratic_affine_iff_mem_orthogonal q₀ ℓ₀ hb hpsd hx).mp hmin
    exact ⟨hx, -(ℓ₀ + b xStar), Submodule.neg_mem _ horth, add_neg_cancel _⟩
  · rintro ⟨hx, lam, hlam, heq⟩
    have horth : ℓ₀ + b xStar ∈ V.orthogonalBilin (topDualPairing ℝ X).flip := by
      rw [eq_neg_of_add_eq_zero_left heq]
      exact Submodule.neg_mem _ hlam
    exact ⟨hx, (isMinOn_bilinQuadratic_affine_iff_mem_orthogonal q₀ ℓ₀ hb hpsd hx).mpr horth⟩

/-- The multiplier-augmented quadratic surrogate objective
`pdpSurrogateObj ℓ₀ b bt x lam v = (ℓ₀ + b x + lam) v + (1 / 2) * bt v v` at linearization point
`x` with multiplier `lam` and surrogate bilinear form `bt`. -/
noncomputable def pdpSurrogateObj (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
    (x : X) (lam : StrongDual ℝ X) (v : X) : ℝ :=
  bilinQuadratic 0 (ℓ₀ + b x + lam) bt v

/-- Definitional unfolding of `pdpSurrogateObj` in terms of `bilinQuadratic`. -/
theorem pdpSurrogateObj_def (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
    (x : X) (lam : StrongDual ℝ X) (v : X) :
    pdpSurrogateObj ℓ₀ b bt x lam v = bilinQuadratic 0 (ℓ₀ + b x + lam) bt v := rfl

@[simp, grind =]
theorem pdpSurrogateObj_apply (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
    (x : X) (lam : StrongDual ℝ X) (v : X) :
    pdpSurrogateObj ℓ₀ b bt x lam v =
      ℓ₀ v + b x v + lam v + (1 / 2 : ℝ) * bt v v := by
  simp only [pdpSurrogateObj_def, bilinQuadratic_def, zero_add, add_apply]

/-- With `lam = 0`, `pdpSurrogateObj` reduces to the un-multiplied incremental surrogate
`q̃_x(v) = q'(x) v + (1 / 2) bt v v`. -/
theorem pdpSurrogateObj_zero_lam (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ) (x v : X) :
    pdpSurrogateObj ℓ₀ b bt x 0 v = ℓ₀ v + b x v + (1 / 2 : ℝ) * bt v v := by
  simp

private lemma isCoercive_range_apply_pos {P : X →L[ℝ] X} {b : X →L[ℝ] X →L[ℝ] ℝ}
    (hbV : IsCoercive (b.bilinearComp
      (LinearMap.range P.toLinearMap).subtypeL (LinearMap.range P.toLinearMap).subtypeL))
    {v : X} (hv : v ∈ LinearMap.range P.toLinearMap) (hne : v ≠ 0) :
    0 < b v v := by
  have hC := hbV.choose_spec.1
  have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hne
  have hle := hbV.choose_spec.2 ⟨v, hv⟩
  change hbV.choose * ‖v‖ * ‖v‖ ≤ b v v at hle
  exact lt_of_lt_of_le (by positivity) hle

end KKTTaylorAndSurrogate

section PDPOptSolution

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- The unique constrained optimal solution of `min_{x ∈ x₀ + V} bilinQuadratic q₀ ℓ₀ b x` for a
closed subspace `V ≤ X` on which `b` is coercive, constructed explicitly via Lax–Milgram. -/
noncomputable def pdpOpt (V : Submodule ℝ X) (ℓ₀ : StrongDual ℝ X)
    (b : X →L[ℝ] X →L[ℝ] ℝ) (hV : IsClosed (V : Set X))
    (hbV : IsCoercive (b.bilinearComp V.subtypeL V.subtypeL)) (x₀ : X) : X :=
  have : CompleteSpace V := hV.completeSpace_coe
  x₀ + V.subtypeL (hbV.solutionOfFunctional (-((ℓ₀ + b x₀).comp V.subtypeL)))

/-- Definitional unfolding of `pdpOpt`. -/
theorem pdpOpt_def (V : Submodule ℝ X) (ℓ₀ : StrongDual ℝ X)
    (b : X →L[ℝ] X →L[ℝ] ℝ) (hV : IsClosed (V : Set X))
    (hbV : IsCoercive (b.bilinearComp V.subtypeL V.subtypeL)) (x₀ : X) :
    pdpOpt V ℓ₀ b hV hbV x₀ =
      have : CompleteSpace V := hV.completeSpace_coe
      x₀ + V.subtypeL (hbV.solutionOfFunctional (-((ℓ₀ + b x₀).comp V.subtypeL))) := rfl

/-- Feasibility of `pdpOpt`: `pdpOpt V ℓ₀ b hV hbV x₀ - x₀ ∈ V`. -/
theorem pdpOpt_sub_mem (V : Submodule ℝ X) (ℓ₀ : StrongDual ℝ X)
    (b : X →L[ℝ] X →L[ℝ] ℝ) (hV : IsClosed (V : Set X))
    (hbV : IsCoercive (b.bilinearComp V.subtypeL V.subtypeL)) (x₀ : X) :
    pdpOpt V ℓ₀ b hV hbV x₀ - x₀ ∈ V := by
  have : CompleteSpace V := hV.completeSpace_coe
  rw [pdpOpt_def, add_sub_cancel_left]
  exact SetLike.coe_mem _

/-- Stationarity of `pdpOpt` along every admissible direction `v ∈ V`. -/
theorem apply_grad_pdpOpt_eq_zero (V : Submodule ℝ X) (ℓ₀ : StrongDual ℝ X)
    (b : X →L[ℝ] X →L[ℝ] ℝ) (hV : IsClosed (V : Set X))
    (hbV : IsCoercive (b.bilinearComp V.subtypeL V.subtypeL)) (x₀ : X)
    {v : X} (hv : v ∈ V) :
    (ℓ₀ + b (pdpOpt V ℓ₀ b hV hbV x₀)) v = 0 := by
  have : CompleteSpace V := hV.completeSpace_coe
  rw [pdpOpt_def]
  have hsol := hbV.apply_solutionOfFunctional_eq (-((ℓ₀ + b x₀).comp V.subtypeL)) ⟨v, hv⟩
  simp only [ContinuousLinearMap.bilinearComp_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
    neg_apply, ContinuousLinearMap.comp_apply, add_apply] at hsol
  rw [add_apply, map_add, add_apply]
  simp only [Submodule.coe_subtypeL, Submodule.coe_subtype]
  linarith

/-- The gradient `ℓ₀ + b (pdpOpt V ℓ₀ b hV hbV x₀)` lies in the annihilator of `V`. -/
theorem grad_pdpOpt_mem_annihilator (V : Submodule ℝ X) (ℓ₀ : StrongDual ℝ X)
    (b : X →L[ℝ] X →L[ℝ] ℝ) (hV : IsClosed (V : Set X))
    (hbV : IsCoercive (b.bilinearComp V.subtypeL V.subtypeL)) (x₀ : X) :
    ℓ₀ + b (pdpOpt V ℓ₀ b hV hbV x₀) ∈ V.orthogonalBilin (topDualPairing ℝ X).flip := by
  rw [Submodule.mem_orthogonalBilin]
  intro v hv
  simpa [LinearMap.flip_apply, topDualPairing_apply] using
    apply_grad_pdpOpt_eq_zero V ℓ₀ b hV hbV x₀ hv

/-- When `b` is symmetric and coercive on closed `V`, `pdpOpt` minimizes `bilinQuadratic q₀ ℓ₀ b`
over the affine subspace `{x | x - x₀ ∈ V}`. -/
theorem isMinOn_pdpOpt (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X)
    {b : X →L[ℝ] X →L[ℝ] ℝ} (hb : ∀ u v : X, b u v = b v u)
    {V : Submodule ℝ X} (hV : IsClosed (V : Set X))
    (hbV : IsCoercive (b.bilinearComp V.subtypeL V.subtypeL)) (x₀ : X) :
    IsMinOn (bilinQuadratic q₀ ℓ₀ b) {x | x - x₀ ∈ V} (pdpOpt V ℓ₀ b hV hbV x₀) := by
  have hpsd : ∀ v ∈ V, 0 ≤ b v v := fun v hv ↦ by
    simpa [ContinuousLinearMap.bilinearComp_apply] using hbV.apply_self_nonneg ⟨v, hv⟩
  exact (isMinOn_bilinQuadratic_affine_iff_mem_orthogonal q₀ ℓ₀ hb hpsd
    (pdpOpt_sub_mem V ℓ₀ b hV hbV x₀)).mpr (grad_pdpOpt_mem_annihilator V ℓ₀ b hV hbV x₀)

/-- Characterization of `pdpOpt` as the unique feasible minimizer on `{x | x - x₀ ∈ V}`. -/
theorem eq_pdpOpt_iff (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X)
    {b : X →L[ℝ] X →L[ℝ] ℝ} (hb : ∀ u v : X, b u v = b v u)
    {V : Submodule ℝ X} (hV : IsClosed (V : Set X))
    (hbV : IsCoercive (b.bilinearComp V.subtypeL V.subtypeL)) (x₀ xStar : X) :
    (xStar - x₀ ∈ V ∧ IsMinOn (bilinQuadratic q₀ ℓ₀ b) {x | x - x₀ ∈ V} xStar) ↔
      xStar = pdpOpt V ℓ₀ b hV hbV x₀ := by
  constructor
  · intro hxStar
    obtain ⟨y, _, hy_uniq⟩ := existsUnique_isMinOn_bilinQuadratic_affine q₀ ℓ₀ hb hV hbV x₀
    exact (hy_uniq xStar hxStar).trans
      (hy_uniq (pdpOpt V ℓ₀ b hV hbV x₀)
        ⟨pdpOpt_sub_mem V ℓ₀ b hV hbV x₀, isMinOn_pdpOpt q₀ ℓ₀ hb hV hbV x₀⟩).symm
  · rintro rfl
    exact ⟨pdpOpt_sub_mem V ℓ₀ b hV hbV x₀, isMinOn_pdpOpt q₀ ℓ₀ hb hV hbV x₀⟩

/-- **Existence and uniqueness of the KKT primal solution** on `x₀ + V` when `V` is closed and
symmetric `b` is coercive on `V`. -/
theorem existsUnique_pdpOpt (ℓ₀ : StrongDual ℝ X)
    {b : X →L[ℝ] X →L[ℝ] ℝ} (hb : ∀ u v : X, b u v = b v u)
    {V : Submodule ℝ X} (hV : IsClosed (V : Set X))
    (hbV : IsCoercive (b.bilinearComp V.subtypeL V.subtypeL)) (x₀ : X) :
    ∃! xStar : X, xStar - x₀ ∈ V ∧
      ∃ lam ∈ V.orthogonalBilin (topDualPairing ℝ X).flip, ℓ₀ + b xStar + lam = 0 := by
  have hpsd : ∀ v ∈ V, 0 ≤ b v v := fun v hv ↦ by
    simpa [ContinuousLinearMap.bilinearComp_apply] using hbV.apply_self_nonneg ⟨v, hv⟩
  simpa only [← kkt_affine_bilinQuadratic_iff 0 ℓ₀ hb hpsd x₀] using
    existsUnique_isMinOn_bilinQuadratic_affine 0 ℓ₀ hb hV hbV x₀

end PDPOptSolution

/-! ### Primal & Dual Projections and the General PDP Algorithm -/

section PrimalAndDualProjections

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Topological direct-sum and closed-range annihilator identities for a continuous idempotent
projection `P : X →L[ℝ] X` (`P.comp P = P`) with feasible subspace `V = range P` and kernel
`W = ker P`: both `V` and `W` are closed, `X = V ⊕ W`, `W^∘ = range P^*`, and `V^∘ = ker P^*`. -/
theorem proj_subspace_and_annihilator_identities {P : X →L[ℝ] X} (hP : P.comp P = P) :
    IsClosed ((LinearMap.range P.toLinearMap : Submodule ℝ X) : Set X) ∧
      IsClosed ((LinearMap.ker P.toLinearMap : Submodule ℝ X) : Set X) ∧
      LinearMap.range P.toLinearMap ⊓ LinearMap.ker P.toLinearMap = ⊥ ∧
      LinearMap.range P.toLinearMap ⊔ LinearMap.ker P.toLinearMap = ⊤ ∧
      (LinearMap.ker P.toLinearMap).orthogonalBilin (topDualPairing ℝ X).flip =
        LinearMap.range (P.precomp ℝ : StrongDual ℝ X →L[ℝ] StrongDual ℝ X).toLinearMap ∧
      (LinearMap.range P.toLinearMap).orthogonalBilin (topDualPairing ℝ X).flip =
        LinearMap.ker (P.precomp ℝ : StrongDual ℝ X →L[ℝ] StrongDual ℝ X).toLinearMap := by
  refine ⟨isClosed_range_of_proj hP, ContinuousLinearMap.isClosed_ker P, ?_, ?_,
    (range_precomp_proj_eq_orthogonal_ker hP).symm, (ker_precomp_proj_eq_orthogonal_range P).symm⟩
  · rw [eq_bot_iff]
    rintro x ⟨⟨u, rfl⟩, hxker⟩
    change P (P u) = 0 at hxker
    have hPu : P (P u) = P u := DFunLike.congr_fun hP u
    change P u ∈ (⊥ : Submodule ℝ X)
    exact (Submodule.mem_bot ℝ).mpr (hPu.symm.trans hxker)
  · rw [eq_top_iff]
    intro x _
    have hxker : x - P x ∈ LinearMap.ker P.toLinearMap := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub,
        ← ContinuousLinearMap.comp_apply, hP, sub_self]
    rw [← add_sub_cancel (P x) x]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩) (Submodule.mem_sup_right hxker)

/-- The PDP Lagrange multiplier update `λ(x) = P^* (ℓ₀ + b x) - (ℓ₀ + b x)`. -/
noncomputable def pdpMultiplier (P : X →L[ℝ] X) (ℓ₀ : StrongDual ℝ X)
    (b : X →L[ℝ] X →L[ℝ] ℝ) (x : X) : StrongDual ℝ X :=
  dualProj P (ℓ₀ + b x)

/-- Definitional unfolding of `pdpMultiplier` via `Optimization.dualProj`. -/
theorem pdpMultiplier_def (P : X →L[ℝ] X) (ℓ₀ : StrongDual ℝ X)
    (b : X →L[ℝ] X →L[ℝ] ℝ) (x : X) :
    pdpMultiplier P ℓ₀ b x = dualProj P (ℓ₀ + b x) := rfl

/-- Equivalent adjoint complement formula `λ(x) = -(I_X - P)^* (ℓ₀ + b x)`. -/
theorem pdpMultiplier_eq_neg_id_sub_precomp (P : X →L[ℝ] X) (ℓ₀ : StrongDual ℝ X)
    (b : X →L[ℝ] X →L[ℝ] ℝ) (x : X) :
    pdpMultiplier P ℓ₀ b x =
      -((ContinuousLinearMap.id ℝ X - P).precomp ℝ (ℓ₀ + b x)) := by
  ext v
  simp only [pdpMultiplier_def, dualProj_apply, neg_apply, ContinuousLinearMap.precomp_apply,
    ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply, map_sub]
  ring

@[simp, grind =]
theorem pdpMultiplier_apply (P : X →L[ℝ] X) (ℓ₀ : StrongDual ℝ X)
    (b : X →L[ℝ] X →L[ℝ] ℝ) (x v : X) :
    pdpMultiplier P ℓ₀ b x v = (ℓ₀ (P v) + b x (P v)) - (ℓ₀ v + b x v) := by
  rw [pdpMultiplier_def, dualProj_apply, add_apply, add_apply]

/-- For an idempotent projection `P`, the dual multiplier `pdpMultiplier P ℓ₀ b x` lies in `V^∘`,
the annihilator of `V = range P`. -/
theorem pdpMultiplier_mem_annihilator_range {P : X →L[ℝ] X} (hP : P.comp P = P)
    (ℓ₀ : StrongDual ℝ X) (b : X →L[ℝ] X →L[ℝ] ℝ) (x : X) :
    pdpMultiplier P ℓ₀ b x ∈
      (LinearMap.range P.toLinearMap).orthogonalBilin (topDualPairing ℝ X).flip := by
  rw [pdpMultiplier_def]
  exact dualProj_mem_annihilator_range hP (ℓ₀ + b x)

/-- Adding `pdpMultiplier P ℓ₀ b x` to the gradient `ℓ₀ + b x` yields the projected gradient
`P^* (ℓ₀ + b x)`. -/
theorem grad_add_pdpMultiplier_eq_precomp (P : X →L[ℝ] X) (ℓ₀ : StrongDual ℝ X)
    (b : X →L[ℝ] X →L[ℝ] ℝ) (x : X) :
    ℓ₀ + b x + pdpMultiplier P ℓ₀ b x = P.precomp ℝ (ℓ₀ + b x) := by
  rw [pdpMultiplier_def]
  exact add_dualProj_eq_precomp P (ℓ₀ + b x)

/-- The multiplier-corrected gradient `ℓ₀ + b x + pdpMultiplier P ℓ₀ b x` lies in `W^∘`, the
annihilator of `W = ker P`. -/
theorem grad_add_pdpMultiplier_mem_annihilator_ker (P : X →L[ℝ] X) (ℓ₀ : StrongDual ℝ X)
    (b : X →L[ℝ] X →L[ℝ] ℝ) (x : X) :
    ℓ₀ + b x + pdpMultiplier P ℓ₀ b x ∈
      (LinearMap.ker P.toLinearMap).orthogonalBilin (topDualPairing ℝ X).flip := by
  rw [pdpMultiplier_def]
  exact add_dualProj_mem_annihilator_ker P (ℓ₀ + b x)

/-- Adding the dual multiplier `pdpMultiplier P ℓ₀ b x` leaves constrained minimizers of
`bilinQuadratic q₀ ℓ₀ b` on the feasible affine subspace `x₀ + range P` unchanged. -/
theorem isMinOn_bilinQuadratic_add_pdpMultiplier_iff {P : X →L[ℝ] X} (hP : P.comp P = P)
    (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X) (b : X →L[ℝ] X →L[ℝ] ℝ) (x : X)
    {x₀ xStar : X} (hx : xStar - x₀ ∈ LinearMap.range P.toLinearMap) :
    IsMinOn (bilinQuadratic q₀ (ℓ₀ + pdpMultiplier P ℓ₀ b x) b)
      {z | z - x₀ ∈ LinearMap.range P.toLinearMap} xStar ↔
      IsMinOn (bilinQuadratic q₀ ℓ₀ b)
        {z | z - x₀ ∈ LinearMap.range P.toLinearMap} xStar :=
  isMinOn_bilinQuadratic_add_annihilator_iff q₀ ℓ₀ b
    (pdpMultiplier_mem_annihilator_range hP ℓ₀ b x) hx

end PrimalAndDualProjections

section PDPDirectionsAndAlgorithm

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- The surrogate search direction `δy(x) ∈ Vt` solving the multiplier-augmented surrogate problem
`min_{v ∈ Vt} (q̃_x(v) + λ(x) v)` via Lax–Milgram on the closed subspace `Vt`. -/
noncomputable def pdpSurrogateDir (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x : X) : X :=
  have : CompleteSpace Vt := hVt.completeSpace_coe
  Vt.subtypeL (hbt.solutionOfFunctional (-((P.precomp ℝ (ℓ₀ + b x)).comp Vt.subtypeL)))

/-- Definitional unfolding of `pdpSurrogateDir`. -/
theorem pdpSurrogateDir_def (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x : X) :
    pdpSurrogateDir P Vt ℓ₀ b bt hVt hbt x =
      have : CompleteSpace Vt := hVt.completeSpace_coe
      Vt.subtypeL (hbt.solutionOfFunctional (-((P.precomp ℝ (ℓ₀ + b x)).comp Vt.subtypeL))) :=
  rfl

/-- Every surrogate search direction `pdpSurrogateDir` belongs to `Vt`. -/
theorem pdpSurrogateDir_mem_Vt (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x : X) :
    pdpSurrogateDir P Vt ℓ₀ b bt hVt hbt x ∈ Vt := by
  have : CompleteSpace Vt := hVt.completeSpace_coe
  rw [pdpSurrogateDir_def]
  exact SetLike.coe_mem _

/-- Exact variational equation satisfied by `pdpSurrogateDir` on `Vt`:
`bt (δy(x)) v = -((ℓ₀ + b x) (P v))` for all `v ∈ Vt`. -/
theorem apply_bt_pdpSurrogateDir (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x : X)
    {v : X} (hv : v ∈ Vt) :
    bt (pdpSurrogateDir P Vt ℓ₀ b bt hVt hbt x) v = -((ℓ₀ + b x) (P v)) := by
  have : CompleteSpace Vt := hVt.completeSpace_coe
  rw [pdpSurrogateDir_def]
  have hsol := hbt.apply_solutionOfFunctional_eq
    (-((P.precomp ℝ (ℓ₀ + b x)).comp Vt.subtypeL)) ⟨v, hv⟩
  simpa only [ContinuousLinearMap.bilinearComp_apply, Submodule.coe_subtypeL,
    Submodule.coe_subtype, neg_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.precomp_apply] using hsol

/-- When `bt` is symmetric, `pdpSurrogateDir` minimizes the multiplier-augmented surrogate objective
`pdpSurrogateObj ℓ₀ b bt x (pdpMultiplier P ℓ₀ b x)` over `Vt`. -/
theorem isMinOn_pdpSurrogateDir (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (ℓ₀ : StrongDual ℝ X) (b : X →L[ℝ] X →L[ℝ] ℝ)
    {bt : X →L[ℝ] X →L[ℝ] ℝ} (hbt_symm : ∀ u v : X, bt u v = bt v u)
    (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x : X) :
    IsMinOn (pdpSurrogateObj ℓ₀ b bt x (pdpMultiplier P ℓ₀ b x)) (Vt : Set X)
      (pdpSurrogateDir P Vt ℓ₀ b bt hVt hbt x) := by
  have hpsd : ∀ v ∈ Vt, 0 ≤ bt v v := fun v hv ↦ by
    simpa [ContinuousLinearMap.bilinearComp_apply] using hbt.apply_self_nonneg ⟨v, hv⟩
  have hset : (Vt : Set X) = {v : X | v - 0 ∈ Vt} := by ext v; simp
  have hfn : pdpSurrogateObj ℓ₀ b bt x (pdpMultiplier P ℓ₀ b x) =
      bilinQuadratic 0 (ℓ₀ + b x + pdpMultiplier P ℓ₀ b x) bt :=
    funext (pdpSurrogateObj_def ℓ₀ b bt x (pdpMultiplier P ℓ₀ b x))
  rw [hset, hfn]
  have hmem : pdpSurrogateDir P Vt ℓ₀ b bt hVt hbt x - 0 ∈ Vt := by
    simpa using pdpSurrogateDir_mem_Vt P Vt ℓ₀ b bt hVt hbt x
  refine (isMinOn_bilinQuadratic_affine_iff 0 (ℓ₀ + b x + pdpMultiplier P ℓ₀ b x)
    hbt_symm hpsd hmem).mpr fun v hv ↦ ?_
  rw [grad_add_pdpMultiplier_eq_precomp, ContinuousLinearMap.precomp_apply,
    ContinuousLinearMap.comp_apply, apply_bt_pdpSurrogateDir P Vt ℓ₀ b bt hVt hbt x hv,
    add_neg_cancel]

/-- Uniqueness characterization: a vector `v` belongs to `Vt` and minimizes
`pdpSurrogateObj ℓ₀ b bt x (pdpMultiplier P ℓ₀ b x)` over `Vt` if and only if
`v = pdpSurrogateDir P Vt ℓ₀ b bt hVt hbt x`. -/
theorem eq_pdpSurrogateDir_iff (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (ℓ₀ : StrongDual ℝ X) (b : X →L[ℝ] X →L[ℝ] ℝ)
    {bt : X →L[ℝ] X →L[ℝ] ℝ} (hbt_symm : ∀ u v : X, bt u v = bt v u)
    (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x v : X) :
    (v ∈ Vt ∧ IsMinOn (pdpSurrogateObj ℓ₀ b bt x (pdpMultiplier P ℓ₀ b x)) (Vt : Set X) v) ↔
      v = pdpSurrogateDir P Vt ℓ₀ b bt hVt hbt x := by
  constructor
  · rintro ⟨hv, hmin⟩
    have : CompleteSpace Vt := hVt.completeSpace_coe
    have hpsd : ∀ w ∈ Vt, 0 ≤ bt w w := fun w hw ↦ by
      simpa [ContinuousLinearMap.bilinearComp_apply] using hbt.apply_self_nonneg ⟨w, hw⟩
    have hset : (Vt : Set X) = {w : X | w - 0 ∈ Vt} := by ext w; simp
    have hfn : pdpSurrogateObj ℓ₀ b bt x (pdpMultiplier P ℓ₀ b x) =
        bilinQuadratic 0 (ℓ₀ + b x + pdpMultiplier P ℓ₀ b x) bt :=
      funext (pdpSurrogateObj_def ℓ₀ b bt x (pdpMultiplier P ℓ₀ b x))
    rw [hset, hfn] at hmin
    have hv0 : v - 0 ∈ Vt := by simpa using hv
    have hstat := (isMinOn_bilinQuadratic_affine_iff 0 (ℓ₀ + b x + pdpMultiplier P ℓ₀ b x)
      hbt_symm hpsd hv0).mp hmin
    have hsol : (⟨v, hv⟩ : Vt) =
        hbt.solutionOfFunctional (-((P.precomp ℝ (ℓ₀ + b x)).comp Vt.subtypeL)) := by
      refine hbt.eq_solutionOfFunctional fun w ↦ ?_
      have hw := hstat w w.2
      rw [grad_add_pdpMultiplier_eq_precomp, ContinuousLinearMap.precomp_apply,
        ContinuousLinearMap.comp_apply] at hw
      simp only [ContinuousLinearMap.bilinearComp_apply, Submodule.coe_subtypeL,
        Submodule.coe_subtype, neg_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.precomp_apply]
      linarith
    rw [pdpSurrogateDir_def]
    exact congrArg Subtype.val hsol
  · rintro rfl
    exact ⟨pdpSurrogateDir_mem_Vt P Vt ℓ₀ b bt hVt hbt x,
      isMinOn_pdpSurrogateDir P Vt ℓ₀ b hbt_symm hVt hbt x⟩

/-- Existence and uniqueness of the minimizer of the multiplier-augmented surrogate problem
over `Vt`. -/
theorem existsUnique_isMinOn_pdpSurrogateObj (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (ℓ₀ : StrongDual ℝ X) (b : X →L[ℝ] X →L[ℝ] ℝ)
    {bt : X →L[ℝ] X →L[ℝ] ℝ} (hbt_symm : ∀ u v : X, bt u v = bt v u)
    (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x : X) :
    ∃! v : X, v ∈ Vt ∧
      IsMinOn (pdpSurrogateObj ℓ₀ b bt x (pdpMultiplier P ℓ₀ b x)) (Vt : Set X) v := by
  simp only [eq_pdpSurrogateDir_iff P Vt ℓ₀ b hbt_symm hVt hbt x]
  exact ⟨_, rfl, fun _ h ↦ h⟩

/-- The primal projected search direction `δx(x) = P (δy(x))`. -/
noncomputable def pdpPrimalDir (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x : X) : X :=
  P (pdpSurrogateDir P Vt ℓ₀ b bt hVt hbt x)

/-- Definitional unfolding of `pdpPrimalDir`. -/
theorem pdpPrimalDir_def (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x : X) :
    pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x = P (pdpSurrogateDir P Vt ℓ₀ b bt hVt hbt x) := rfl

/-- Every primal search direction `pdpPrimalDir` lies in `V = range P`. -/
theorem pdpPrimalDir_mem_range (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x : X) :
    pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x ∈ LinearMap.range P.toLinearMap :=
  ⟨pdpSurrogateDir P Vt ℓ₀ b bt hVt hbt x, rfl⟩

/-- For an idempotent projection `P`, `pdpPrimalDir` lies in `(ker P ⊔ Vt) ⊓ range P` since
`P δy = -(δy - P δy) + δy ∈ W + Vt`. -/
theorem pdpPrimalDir_mem_ker_sup_Vt_inf_range {P : X →L[ℝ] X} (hP : P.comp P = P)
    (Vt : Submodule ℝ X) (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x : X) :
    pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x ∈
      (LinearMap.ker P.toLinearMap ⊔ Vt) ⊓ LinearMap.range P.toLinearMap := by
  set dy := pdpSurrogateDir P Vt ℓ₀ b bt hVt hbt x
  refine ⟨?_, pdpPrimalDir_mem_range P Vt ℓ₀ b bt hVt hbt x⟩
  have hker : P dy - dy ∈ LinearMap.ker P.toLinearMap := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub,
      ← ContinuousLinearMap.comp_apply, hP, sub_self]
  have hsum : P dy = (P dy - dy) + dy := by abel
  rw [pdpPrimalDir_def, hsum]
  exact Submodule.add_mem _ (Submodule.mem_sup_left hker)
    (Submodule.mem_sup_right (pdpSurrogateDir_mem_Vt P Vt ℓ₀ b bt hVt hbt x))

/-- **Fundamental primal-dual descent identity**: `(ℓ₀ + b x) (δx(x)) = - bt (δy(x)) (δy(x))`,
holding unconditionally without assuming idempotency of `P` or the subspace inclusion
`range P ≤ ker P ⊔ Vt`. -/
theorem grad_pdpPrimalDir_eq_neg_surrogate (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x : X) :
    (ℓ₀ + b x) (pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x) =
      -bt (pdpSurrogateDir P Vt ℓ₀ b bt hVt hbt x) (pdpSurrogateDir P Vt ℓ₀ b bt hVt hbt x) := by
  have h := apply_bt_pdpSurrogateDir P Vt ℓ₀ b bt hVt hbt x
    (pdpSurrogateDir_mem_Vt P Vt ℓ₀ b bt hVt hbt x)
  rw [pdpPrimalDir_def]
  linarith

/-- Nonpositivity of the directional derivative along `pdpPrimalDir`: `(ℓ₀ + b x) (δx(x)) ≤ 0`. -/
theorem grad_pdpPrimalDir_nonpos (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x : X) :
    (ℓ₀ + b x) (pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x) ≤ 0 := by
  rw [grad_pdpPrimalDir_eq_neg_surrogate]
  have hnn : 0 ≤ bt (pdpSurrogateDir P Vt ℓ₀ b bt hVt hbt x)
      (pdpSurrogateDir P Vt ℓ₀ b bt hVt hbt x) := by
    simpa [ContinuousLinearMap.bilinearComp_apply] using
      hbt.apply_self_nonneg ⟨_, pdpSurrogateDir_mem_Vt P Vt ℓ₀ b bt hVt hbt x⟩
  linarith

/-- Because the dual multiplier removes components along `ker P`, `pdpPrimalDir` vanishes if and
only if `pdpSurrogateDir` vanishes. -/
theorem pdpPrimalDir_eq_zero_iff_pdpSurrogateDir_eq_zero (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x : X) :
    pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x = 0 ↔ pdpSurrogateDir P Vt ℓ₀ b bt hVt hbt x = 0 := by
  constructor
  · intro hdx
    set dy := pdpSurrogateDir P Vt ℓ₀ b bt hVt hbt x
    have hbt0 : bt dy dy = 0 := by
      have h1 := grad_pdpPrimalDir_eq_neg_surrogate P Vt ℓ₀ b bt hVt hbt x
      rw [hdx, map_zero] at h1
      linarith
    have hle := (hbt.choose_spec.2 ⟨dy, pdpSurrogateDir_mem_Vt P Vt ℓ₀ b bt hVt hbt x⟩).trans_eq
      (by simpa [ContinuousLinearMap.bilinearComp_apply] using hbt0)
    have hC := hbt.choose_spec.1
    have hsq : ‖dy‖ ^ 2 ≤ 0 := by
      change hbt.choose * ‖dy‖ * ‖dy‖ ≤ 0 at hle
      nlinarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  · intro hdy
    rw [pdpPrimalDir_def, hdy, map_zero]

/-- The directional derivative `(ℓ₀ + b x) (δx(x))` vanishes if and only if `δx(x) = 0`. -/
theorem grad_pdpPrimalDir_eq_zero_iff (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x : X) :
    (ℓ₀ + b x) (pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x) = 0 ↔
      pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x = 0 := by
  constructor
  · intro h0
    rw [pdpPrimalDir_eq_zero_iff_pdpSurrogateDir_eq_zero]
    set dy := pdpSurrogateDir P Vt ℓ₀ b bt hVt hbt x
    have hbt0 : bt dy dy = 0 := by
      have h1 := grad_pdpPrimalDir_eq_neg_surrogate P Vt ℓ₀ b bt hVt hbt x
      linarith
    have hle := (hbt.choose_spec.2 ⟨dy, pdpSurrogateDir_mem_Vt P Vt ℓ₀ b bt hVt hbt x⟩).trans_eq
      (by simpa [ContinuousLinearMap.bilinearComp_apply] using hbt0)
    have hC := hbt.choose_spec.1
    have hsq : ‖dy‖ ^ 2 ≤ 0 := by
      change hbt.choose * ‖dy‖ * ‖dy‖ ≤ 0 at hle
      nlinarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  · intro hdx
    rw [hdx, map_zero]

/-- **Non-stagnation of the surrogate search direction**: under `P.comp P = P` and the subspace
inclusion `range P ≤ ker P ⊔ Vt`, `pdpSurrogateDir` vanishes if and only if `ℓ₀ + b x` annihilates
`range P`. -/
theorem pdpSurrogateDir_eq_zero_iff_mem_annihilator {P : X →L[ℝ] X} (hP : P.comp P = P)
    {Vt : Submodule ℝ X} (hVt : IsClosed (Vt : Set X))
    (hsub : LinearMap.range P.toLinearMap ≤ LinearMap.ker P.toLinearMap ⊔ Vt)
    (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x : X) :
    pdpSurrogateDir P Vt ℓ₀ b bt hVt hbt x = 0 ↔
      ℓ₀ + b x ∈ (LinearMap.range P.toLinearMap).orthogonalBilin (topDualPairing ℝ X).flip := by
  constructor
  · intro hdy
    rw [Submodule.mem_orthogonalBilin]
    rintro z ⟨u, rfl⟩
    obtain ⟨w, hw, v, hv, hwv⟩ := Submodule.mem_sup.mp (hsub ⟨u, rfl⟩)
    change w + v = P u at hwv
    have hPw : P w = 0 := by rwa [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hw
    have hPu : P (P u) = P u := DFunLike.congr_fun hP u
    have hPv : P u = P v := by
      calc P u = P (P u) := hPu.symm
        _ = P (w + v) := by rw [← hwv]
        _ = P w + P v := map_add P w v
        _ = P v := by rw [hPw, zero_add]
    have hbtv := apply_bt_pdpSurrogateDir P Vt ℓ₀ b bt hVt hbt x hv
    rw [hdy, map_zero, zero_apply] at hbtv
    have h0 : (ℓ₀ + b x) (P u) = 0 := by rw [hPv]; linarith
    simpa [LinearMap.flip_apply, topDualPairing_apply] using h0
  · intro horth
    have : CompleteSpace Vt := hVt.completeSpace_coe
    have hrhs : -((P.precomp ℝ (ℓ₀ + b x)).comp Vt.subtypeL) = 0 := by
      ext ⟨v, hv⟩
      have hPv : ℓ₀ (P v) + b x (P v) = 0 := by
        simpa [LinearMap.flip_apply, topDualPairing_apply, add_apply] using horth (P v) ⟨v, rfl⟩
      simp only [neg_apply, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
        Submodule.coe_subtype, ContinuousLinearMap.precomp_apply, add_apply, zero_apply]
      linarith
    rw [pdpSurrogateDir_def, hrhs]
    dsimp only
    rw [map_zero, map_zero]

/-- **Non-stagnation of the primal search direction**: under `P.comp P = P` and
`range P ≤ ker P ⊔ Vt`, `pdpPrimalDir` vanishes if and only if `ℓ₀ + b x` annihilates `range P`. -/
theorem pdpPrimalDir_eq_zero_iff_mem_annihilator {P : X →L[ℝ] X} (hP : P.comp P = P)
    {Vt : Submodule ℝ X} (hVt : IsClosed (Vt : Set X))
    (hsub : LinearMap.range P.toLinearMap ≤ LinearMap.ker P.toLinearMap ⊔ Vt)
    (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x : X) :
    pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x = 0 ↔
      ℓ₀ + b x ∈ (LinearMap.range P.toLinearMap).orthogonalBilin (topDualPairing ℝ X).flip :=
  (pdpPrimalDir_eq_zero_iff_pdpSurrogateDir_eq_zero P Vt ℓ₀ b bt hVt hbt x).trans
    (pdpSurrogateDir_eq_zero_iff_mem_annihilator hP hVt hsub ℓ₀ b bt hbt x)

/-- At any feasible iterate `x` (`x - x₀ ∈ range P`), `pdpPrimalDir` vanishes if and only if `x`
is already a constrained minimizer of `bilinQuadratic q₀ ℓ₀ b` on `x₀ + range P`. -/
theorem pdpPrimalDir_eq_zero_iff_isMinOn {P : X →L[ℝ] X} (hP : P.comp P = P)
    {Vt : Submodule ℝ X} (hVt : IsClosed (Vt : Set X))
    (hsub : LinearMap.range P.toLinearMap ≤ LinearMap.ker P.toLinearMap ⊔ Vt)
    (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X) {b : X →L[ℝ] X →L[ℝ] ℝ}
    (hb : ∀ u v : X, b u v = b v u)
    (hpsd : ∀ v ∈ LinearMap.range P.toLinearMap, 0 ≤ b v v)
    (bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL))
    {x₀ x : X} (hx : x - x₀ ∈ LinearMap.range P.toLinearMap) :
    pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x = 0 ↔
      IsMinOn (bilinQuadratic q₀ ℓ₀ b) {z | z - x₀ ∈ LinearMap.range P.toLinearMap} x :=
  (pdpPrimalDir_eq_zero_iff_mem_annihilator hP hVt hsub ℓ₀ b bt hbt x).trans
    (isMinOn_bilinQuadratic_affine_iff_mem_orthogonal q₀ ℓ₀ hb hpsd hx).symm

/-- **Un-multiplied primal projection stagnation witness**: without the dual multiplier update
`λ(x)` (setting `lam = 0`), minimizing `pdpSurrogateObj ℓ₀ b bt x 0` over `Vt` and projecting back
via `P` can produce `P δy_unmult = 0` at a feasible point `x` that is strictly suboptimal on
`range P`, whereas `pdpPrimalDir ≠ 0` at the same point. -/
theorem exists_unmultiplied_stagnation_witness :
    let H := EuclideanSpace ℝ (Fin 2)
    ∃ (P : H →L[ℝ] H) (Vt : Submodule ℝ H) (ℓ₀ : StrongDual ℝ H) (b bt : H →L[ℝ] H →L[ℝ] ℝ)
      (hVt : IsClosed (Vt : Set H))
      (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x dyUnmult : H),
      P.comp P = P ∧
      LinearMap.range P.toLinearMap ≤ LinearMap.ker P.toLinearMap ⊔ Vt ∧
      x ∈ LinearMap.range P.toLinearMap ∧
      ¬ IsMinOn (bilinQuadratic 0 ℓ₀ b) {z | z - 0 ∈ LinearMap.range P.toLinearMap} x ∧
      dyUnmult ∈ Vt ∧
      IsMinOn (pdpSurrogateObj ℓ₀ b bt x 0) (Vt : Set H) dyUnmult ∧
      P dyUnmult = 0 ∧
      pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x ≠ 0 := by
  dsimp only
  let H := EuclideanSpace ℝ (Fin 2)
  let e₀ : H := WithLp.toLp 2 fun i ↦ if i = 0 then 1 else 0
  let e₁ : H := WithLp.toLp 2 fun i ↦ if i = 1 then 1 else 0
  have h00 : ⟪e₀, e₀⟫_ℝ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₀]
  have h01 : ⟪e₀, e₁⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₀, e₁]
  have h10 : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, h01]
  have h11 : ⟪e₁, e₁⟫_ℝ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₁]
  let P : H →L[ℝ] H := (innerSL ℝ e₀).smulRight e₀
  let Vt : Submodule ℝ H := LinearMap.ker (innerSL ℝ (e₀ - e₁)).toLinearMap
  have hVt : IsClosed (Vt : Set H) := ContinuousLinearMap.isClosed_ker (innerSL ℝ (e₀ - e₁))
  let b : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ
  have hbt : IsCoercive (b.bilinearComp Vt.subtypeL Vt.subtypeL) := ⟨1, one_pos, fun u ↦ by
    dsimp only [b]
    rw [one_mul, ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, ← sq,
      ← real_inner_self_eq_norm_sq]
    rfl⟩
  let ℓ₀ : StrongDual ℝ H := innerSL ℝ (e₀ - e₁)
  have hP : P.comp P = P := ContinuousLinearMap.ext fun u ↦ by
    simp only [ContinuousLinearMap.comp_apply, P, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, inner_smul_right, h00, mul_one]
  have hsub : LinearMap.range P.toLinearMap ≤ LinearMap.ker P.toLinearMap ⊔ Vt := by
    rintro z ⟨u, rfl⟩
    have he₁_ker : e₁ ∈ LinearMap.ker P.toLinearMap := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]; simp [P, h01]
    have hsum_Vt : e₀ + e₁ ∈ Vt := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
        inner_sub_left, inner_add_right, inner_add_right, h00, h01, h10, h11]; ring
    have hdecomp : P u = (-⟪e₀, u⟫_ℝ) • e₁ + ⟪e₀, u⟫_ℝ • (e₀ + e₁) := by
      simp only [P, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]; module
    change P u ∈ LinearMap.ker P.toLinearMap ⊔ Vt
    rw [hdecomp]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _ he₁_ker))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ hsum_Vt))
  have hb_symm : ∀ u v : H, b u v = b v u := fun u v ↦ real_inner_comm v u
  have hb_psd : ∀ v ∈ LinearMap.range P.toLinearMap, 0 ≤ b v v := fun v _ ↦ by
    dsimp only [b]; rw [innerSL_apply_apply]; exact real_inner_self_nonneg
  have hnot_min :
      ¬ IsMinOn (bilinQuadratic 0 ℓ₀ b) {z | z - 0 ∈ LinearMap.range P.toLinearMap} 0 := by
    rw [isMinOn_bilinQuadratic_affine_iff 0 ℓ₀ hb_symm hb_psd (by simp)]
    intro hstat
    have he₀_mem : e₀ ∈ LinearMap.range P.toLinearMap := by
      refine ⟨e₀, ?_⟩
      simp only [ContinuousLinearMap.coe_coe, P, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, h00, one_smul]
    have h0 := hstat e₀ he₀_mem
    have hval : ℓ₀ e₀ + b 0 e₀ = 1 := by
      dsimp only [ℓ₀, b]
      rw [map_zero, zero_apply, add_zero, innerSL_apply_apply,
        inner_sub_left, h00, h10, sub_zero]
    linarith
  refine ⟨P, Vt, ℓ₀, b, b, hVt, hbt, 0, 0, hP, hsub, ⟨0, map_zero P⟩, hnot_min, Vt.zero_mem, ?_,
    map_zero P, ?_⟩
  · intro v hv
    have hv0 : ℓ₀ v = 0 := hv
    change pdpSurrogateObj ℓ₀ b b 0 0 0 ≤ pdpSurrogateObj ℓ₀ b b 0 0 v
    simp only [pdpSurrogateObj_apply, map_zero, zero_apply, add_zero, mul_zero, hv0, zero_add]
    dsimp only [b]
    rw [innerSL_apply_apply]
    exact mul_nonneg (by positivity) real_inner_self_nonneg
  · intro hzero
    exact hnot_min ((pdpPrimalDir_eq_zero_iff_isMinOn hP hVt hsub 0 ℓ₀ hb_symm hb_psd b hbt
      (by simp)).mp hzero)

/-! ### Optimal Line Search, Subspace Invariance, Gradient Orthogonality, and Pythagoras -/

/-- Guarded exact line-search step size `ω(x)` for the primal-dual projection iteration: returns `0`
when `(ℓ₀ + b x) δx = 0` or `b δx δx = 0`, and `-((ℓ₀ + b x) δx) / b δx δx` otherwise. -/
noncomputable def pdpLineStep (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x : X) : ℝ := by
  classical
  exact
    let dx := pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x
    if (ℓ₀ + b x) dx = 0 ∨ b dx dx = 0 then 0
    else -((ℓ₀ + b x) dx) / b dx dx

/-- Definitional unfolding of `pdpLineStep`. -/
theorem pdpLineStep_def (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x : X) :
    pdpLineStep P Vt ℓ₀ b bt hVt hbt x = by
      classical
      exact
        let dx := pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x
        if (ℓ₀ + b x) dx = 0 ∨ b dx dx = 0 then 0
        else -((ℓ₀ + b x) dx) / b dx dx := rfl

/-- When `pdpPrimalDir` vanishes, `pdpLineStep` is `0`. -/
theorem pdpLineStep_eq_zero_of_pdpPrimalDir_eq_zero (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) {x : X}
    (hdx : pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x = 0) :
    pdpLineStep P Vt ℓ₀ b bt hVt hbt x = 0 := by
  rw [pdpLineStep_def]
  simp [hdx]

/-- Nonnegativity of `pdpLineStep` whenever `b` is positive semidefinite on `range P`. -/
theorem pdpLineStep_nonneg (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (ℓ₀ : StrongDual ℝ X) {b : X →L[ℝ] X →L[ℝ] ℝ}
    (hpsd : ∀ v ∈ LinearMap.range P.toLinearMap, 0 ≤ b v v)
    (bt : X →L[ℝ] X →L[ℝ] ℝ) (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x : X) :
    0 ≤ pdpLineStep P Vt ℓ₀ b bt hVt hbt x := by
  rw [pdpLineStep_def]
  dsimp only
  split_ifs with hzero
  · exact le_rfl
  · have hgrad := grad_pdpPrimalDir_nonpos P Vt ℓ₀ b bt hVt hbt x
    have hb_nn := hpsd _ (pdpPrimalDir_mem_range P Vt ℓ₀ b bt hVt hbt x)
    exact div_nonneg (neg_nonneg.mpr hgrad) hb_nn

/-- When `b` is coercive on `range P` and `pdpPrimalDir` is nonzero, `pdpLineStep` equals the
unguarded exact quotient `-((ℓ₀ + b x) δx) / b δx δx` with strictly positive denominator. -/
theorem pdpLineStep_eq_div (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (ℓ₀ : StrongDual ℝ X) {b : X →L[ℝ] X →L[ℝ] ℝ}
    (hbV : IsCoercive (b.bilinearComp
      (LinearMap.range P.toLinearMap).subtypeL (LinearMap.range P.toLinearMap).subtypeL))
    (bt : X →L[ℝ] X →L[ℝ] ℝ) (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) {x : X}
    (hdx : pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x ≠ 0) :
    pdpLineStep P Vt ℓ₀ b bt hVt hbt x =
      -((ℓ₀ + b x) (pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x)) /
        b (pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x) (pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x) := by
  set dx := pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x
  have hg_ne : (ℓ₀ + b x) dx ≠ 0 :=
    mt (grad_pdpPrimalDir_eq_zero_iff P Vt ℓ₀ b bt hVt hbt x).mp hdx
  have hb_pos : 0 < b dx dx :=
    isCoercive_range_apply_pos hbV (pdpPrimalDir_mem_range P Vt ℓ₀ b bt hVt hbt x) hdx
  rw [pdpLineStep_def]
  dsimp only
  split_ifs with hzero
  · rcases hzero with h1 | h2
    · exact absurd h1 hg_ne
    · exact absurd h2 hb_pos.ne'
  · rfl

/-- Strict positivity of `pdpLineStep` whenever `b` is coercive on `range P` and `δx(x) ≠ 0`. -/
theorem pdpLineStep_pos (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (ℓ₀ : StrongDual ℝ X) {b : X →L[ℝ] X →L[ℝ] ℝ}
    (hbV : IsCoercive (b.bilinearComp
      (LinearMap.range P.toLinearMap).subtypeL (LinearMap.range P.toLinearMap).subtypeL))
    (bt : X →L[ℝ] X →L[ℝ] ℝ) (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) {x : X}
    (hdx : pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x ≠ 0) :
    0 < pdpLineStep P Vt ℓ₀ b bt hVt hbt x := by
  rw [pdpLineStep_eq_div P Vt ℓ₀ hbV bt hVt hbt hdx]
  set dx := pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x
  have hg_ne : (ℓ₀ + b x) dx ≠ 0 :=
    mt (grad_pdpPrimalDir_eq_zero_iff P Vt ℓ₀ b bt hVt hbt x).mp hdx
  have hg_neg : (ℓ₀ + b x) dx < 0 :=
    lt_of_le_of_ne (grad_pdpPrimalDir_nonpos P Vt ℓ₀ b bt hVt hbt x) hg_ne
  have hb_pos : 0 < b dx dx :=
    isCoercive_range_apply_pos hbV (pdpPrimalDir_mem_range P Vt ℓ₀ b bt hVt hbt x) hdx
  exact div_pos (neg_pos.mpr hg_neg) hb_pos

/-- **Exact line-search optimality**: when `b` is symmetric and coercive on `range P`,
`pdpLineStep` minimizes `ω ↦ bilinQuadratic q₀ ℓ₀ b (x + ω • δx(x))` over `ω ∈ Set.Ici 0`. -/
theorem isMinOn_pdpLineStep_Ici (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X) {b : X →L[ℝ] X →L[ℝ] ℝ}
    (hb : ∀ u v : X, b u v = b v u)
    (hbV : IsCoercive (b.bilinearComp
      (LinearMap.range P.toLinearMap).subtypeL (LinearMap.range P.toLinearMap).subtypeL))
    (bt : X →L[ℝ] X →L[ℝ] ℝ) (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x : X) :
    IsMinOn (fun ω : ℝ ↦
        bilinQuadratic q₀ ℓ₀ b (x + ω • pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x))
      (Set.Ici 0) (pdpLineStep P Vt ℓ₀ b bt hVt hbt x) := by
  intro ω _
  set dx := pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x
  set ωStar := pdpLineStep P Vt ℓ₀ b bt hVt hbt x
  change bilinQuadratic q₀ ℓ₀ b (x + ωStar • dx) ≤ bilinQuadratic q₀ ℓ₀ b (x + ω • dx)
  by_cases hdx : dx = 0
  · have hω0 : ωStar = 0 := pdpLineStep_eq_zero_of_pdpPrimalDir_eq_zero P Vt ℓ₀ b bt hVt hbt hdx
    simp [hdx, hω0]
  · have hω_eq : ωStar = -((ℓ₀ + b x) dx) / b dx dx :=
      pdpLineStep_eq_div P Vt ℓ₀ hbV bt hVt hbt hdx
    have hb_pos : 0 < b dx dx :=
      isCoercive_range_apply_pos hbV (pdpPrimalDir_mem_range P Vt ℓ₀ b bt hVt hbt x) hdx
    rw [bilinQuadratic_add q₀ ℓ₀ hb x (ωStar • dx), bilinQuadratic_add q₀ ℓ₀ hb x (ω • dx)]
    simp only [map_smul, smul_apply, smul_eq_mul]
    have hdiff :
        (ω * ℓ₀ dx + ω * b x dx + 1 / 2 * (ω * (ω * b dx dx))) -
          (ωStar * ℓ₀ dx + ωStar * b x dx + 1 / 2 * (ωStar * (ωStar * b dx dx))) =
          (1 / 2 : ℝ) * b dx dx * (ω - ωStar) ^ 2 := by
      rw [hω_eq, add_apply]
      field_simp [hb_pos.ne']
      ring
    have hnn : 0 ≤ (1 / 2 : ℝ) * b dx dx * (ω - ωStar) ^ 2 := by positivity
    linarith

/-- One primal-dual projection iteration step `x_+ = x + ω(x) • δx(x)`. -/
noncomputable def pdpStep (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x : X) : X :=
  x + pdpLineStep P Vt ℓ₀ b bt hVt hbt x • pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x

/-- Definitional unfolding of `pdpStep`. -/
theorem pdpStep_def (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x : X) :
    pdpStep P Vt ℓ₀ b bt hVt hbt x =
      x + pdpLineStep P Vt ℓ₀ b bt hVt hbt x • pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x := rfl

/-- Iterated primal-dual projection sequence starting at `x₀` (`0`-indexed). -/
noncomputable def pdpSeq (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x₀ : X) : ℕ → X
  | 0 => x₀
  | k + 1 => pdpStep P Vt ℓ₀ b bt hVt hbt (pdpSeq P Vt ℓ₀ b bt hVt hbt x₀ k)

@[simp, grind =]
theorem pdpSeq_zero (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x₀ : X) :
    pdpSeq P Vt ℓ₀ b bt hVt hbt x₀ 0 = x₀ := rfl

@[simp, grind =]
theorem pdpSeq_succ (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x₀ : X) (k : ℕ) :
    pdpSeq P Vt ℓ₀ b bt hVt hbt x₀ (k + 1) =
      pdpStep P Vt ℓ₀ b bt hVt hbt (pdpSeq P Vt ℓ₀ b bt hVt hbt x₀ k) := rfl

/-- Single-step feasible increment invariance: `pdpStep ... x - x ∈ range P`. -/
theorem pdpStep_sub_mem_range (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x : X) :
    pdpStep P Vt ℓ₀ b bt hVt hbt x - x ∈ LinearMap.range P.toLinearMap := by
  rw [pdpStep_def, add_sub_cancel_left]
  exact Submodule.smul_mem _ _ (pdpPrimalDir_mem_range P Vt ℓ₀ b bt hVt hbt x)

/-- **Affine feasibility invariance**: every iterate `pdpSeq ... x₀ k` remains in `x₀ + range P`. -/
theorem pdpSeq_sub_mem_range (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x₀ : X) (k : ℕ) :
    pdpSeq P Vt ℓ₀ b bt hVt hbt x₀ k - x₀ ∈ LinearMap.range P.toLinearMap := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hdecomp : pdpSeq P Vt ℓ₀ b bt hVt hbt x₀ (k + 1) - x₀ =
          (pdpStep P Vt ℓ₀ b bt hVt hbt (pdpSeq P Vt ℓ₀ b bt hVt hbt x₀ k) -
            pdpSeq P Vt ℓ₀ b bt hVt hbt x₀ k) +
          (pdpSeq P Vt ℓ₀ b bt hVt hbt x₀ k - x₀) := by
        rw [pdpSeq_succ]; abel
      rw [hdecomp]
      exact Submodule.add_mem _
        (pdpStep_sub_mem_range P Vt ℓ₀ b bt hVt hbt (pdpSeq P Vt ℓ₀ b bt hVt hbt x₀ k)) ih

/-- **Refined reachable-subspace invariance**: for an idempotent projection `P`, every iterate
satisfies `pdpSeq ... x₀ k - x₀ ∈ (ker P ⊔ Vt) ⊓ range P`, i.e., `x_k ∈ x₀ + (Vt + W) ∩ V`. -/
theorem pdpSeq_sub_mem_ker_sup_Vt_inf_range {P : X →L[ℝ] X} (hP : P.comp P = P)
    (Vt : Submodule ℝ X) (ℓ₀ : StrongDual ℝ X) (b bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x₀ : X) (k : ℕ) :
    pdpSeq P Vt ℓ₀ b bt hVt hbt x₀ k - x₀ ∈
      (LinearMap.ker P.toLinearMap ⊔ Vt) ⊓ LinearMap.range P.toLinearMap := by
  induction k with
  | zero => simp
  | succ k ih =>
      set xk := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀ k
      have hstep : pdpStep P Vt ℓ₀ b bt hVt hbt xk - xk ∈
          (LinearMap.ker P.toLinearMap ⊔ Vt) ⊓ LinearMap.range P.toLinearMap := by
        rw [pdpStep_def, add_sub_cancel_left]
        exact Submodule.smul_mem _ _
          (pdpPrimalDir_mem_ker_sup_Vt_inf_range hP Vt ℓ₀ b bt hVt hbt xk)
      have hdecomp : pdpSeq P Vt ℓ₀ b bt hVt hbt x₀ (k + 1) - x₀ =
          (pdpStep P Vt ℓ₀ b bt hVt hbt xk - xk) + (xk - x₀) := by
        rw [pdpSeq_succ]; abel
      rw [hdecomp]
      exact Submodule.add_mem _ hstep ih

end PDPDirectionsAndAlgorithm

section SubspaceAssumption

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Equivalence between the PDP subspace inclusion `range P ≤ ker P ⊔ Vt` and full-space spanning
`ker P ⊔ Vt = ⊤` for an idempotent projection `P`. -/
theorem range_proj_le_ker_sup_iff_eq_top {P : X →L[ℝ] X} (hP : P.comp P = P)
    (Vt : Submodule ℝ X) :
    LinearMap.range P.toLinearMap ≤ LinearMap.ker P.toLinearMap ⊔ Vt ↔
      LinearMap.ker P.toLinearMap ⊔ Vt = ⊤ :=
  ⟨sup_eq_top_of_range_proj_le hP, fun htop ↦ le_top.trans_eq htop.symm⟩

/-- Reachability characterization: the invariant subspace `(ker P ⊔ Vt) ⊓ range P` equals the full
feasible subspace `range P` if and only if `range P ≤ ker P ⊔ Vt`. -/
theorem ker_sup_inf_range_eq_range_iff (P : X →L[ℝ] X) (Vt : Submodule ℝ X) :
    (LinearMap.ker P.toLinearMap ⊔ Vt) ⊓ LinearMap.range P.toLinearMap =
      LinearMap.range P.toLinearMap ↔
      LinearMap.range P.toLinearMap ≤ LinearMap.ker P.toLinearMap ⊔ Vt :=
  inf_eq_right

/-- Sufficient condition for the subspace inclusion when constraints are relaxed
(`range P ≤ Vt`). -/
theorem range_proj_le_ker_sup_of_le (P : X →L[ℝ] X) {Vt : Submodule ℝ X}
    (hV : LinearMap.range P.toLinearMap ≤ Vt) :
    LinearMap.range P.toLinearMap ≤ LinearMap.ker P.toLinearMap ⊔ Vt :=
  hV.trans le_sup_right

end SubspaceAssumption

section OrthogonalityAndPythagoras

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- **Post-step gradient orthogonality**: when `b` is coercive on `range P`, the updated gradient
`ℓ₀ + b (pdpStep ... x)` is orthogonal to the primal search direction `pdpPrimalDir ... x`. -/
theorem apply_grad_pdpStep_pdpPrimalDir_eq_zero (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (ℓ₀ : StrongDual ℝ X) {b : X →L[ℝ] X →L[ℝ] ℝ}
    (hbV : IsCoercive (b.bilinearComp
      (LinearMap.range P.toLinearMap).subtypeL (LinearMap.range P.toLinearMap).subtypeL))
    (bt : X →L[ℝ] X →L[ℝ] ℝ) (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x : X) :
    (ℓ₀ + b (pdpStep P Vt ℓ₀ b bt hVt hbt x)) (pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x) = 0 := by
  set dx := pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x
  by_cases hdx : dx = 0
  · simp [hdx]
  · have hω := pdpLineStep_eq_div P Vt ℓ₀ hbV bt hVt hbt hdx
    have hb_pos : 0 < b dx dx :=
      isCoercive_range_apply_pos hbV (pdpPrimalDir_mem_range P Vt ℓ₀ b bt hVt hbt x) hdx
    rw [pdpStep_def, hω]
    change (ℓ₀ + b (x + (-((ℓ₀ + b x) dx) / b dx dx) • dx)) dx = 0
    rw [add_apply, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, add_apply]
    field_simp [hb_pos.ne']
    ring

/-- **Energy error-direction orthogonality**: for any constrained minimizer `xStar` of
`bilinQuadratic q₀ ℓ₀ b` on `x₀ + range P`, `b (pdpStep ... x - xStar) (pdpPrimalDir ... x) = 0`. -/
theorem bilin_pdpStep_sub_opt_pdpPrimalDir_eq_zero (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X) {b : X →L[ℝ] X →L[ℝ] ℝ}
    (hb : ∀ u v : X, b u v = b v u)
    (hbV : IsCoercive (b.bilinearComp
      (LinearMap.range P.toLinearMap).subtypeL (LinearMap.range P.toLinearMap).subtypeL))
    (bt : X →L[ℝ] X →L[ℝ] ℝ) (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL))
    {x₀ xStar : X} (hxStar_mem : xStar - x₀ ∈ LinearMap.range P.toLinearMap)
    (hxStar_min : IsMinOn (bilinQuadratic q₀ ℓ₀ b)
      {z | z - x₀ ∈ LinearMap.range P.toLinearMap} xStar) (x : X) :
    b (pdpStep P Vt ℓ₀ b bt hVt hbt x - xStar) (pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x) = 0 := by
  have hpsd : ∀ v ∈ LinearMap.range P.toLinearMap, 0 ≤ b v v := fun v hv ↦ by
    simpa [ContinuousLinearMap.bilinearComp_apply] using hbV.apply_self_nonneg ⟨v, hv⟩
  have hstat := (isMinOn_bilinQuadratic_affine_iff q₀ ℓ₀ hb hpsd hxStar_mem).mp hxStar_min
    (pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x) (pdpPrimalDir_mem_range P Vt ℓ₀ b bt hVt hbt x)
  have hstep := apply_grad_pdpStep_pdpPrimalDir_eq_zero P Vt ℓ₀ hbV bt hVt hbt x
  rw [add_apply] at hstep
  rw [map_sub, sub_apply]
  linarith

/-- Energy orthogonality between the post-step error `x_+ - xStar` and the step increment
`x_+ - x`. -/
theorem bilin_pdpStep_sub_opt_stepDiff_eq_zero (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X) {b : X →L[ℝ] X →L[ℝ] ℝ}
    (hb : ∀ u v : X, b u v = b v u)
    (hbV : IsCoercive (b.bilinearComp
      (LinearMap.range P.toLinearMap).subtypeL (LinearMap.range P.toLinearMap).subtypeL))
    (bt : X →L[ℝ] X →L[ℝ] ℝ) (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL))
    {x₀ xStar : X} (hxStar_mem : xStar - x₀ ∈ LinearMap.range P.toLinearMap)
    (hxStar_min : IsMinOn (bilinQuadratic q₀ ℓ₀ b)
      {z | z - x₀ ∈ LinearMap.range P.toLinearMap} xStar) (x : X) :
    b (pdpStep P Vt ℓ₀ b bt hVt hbt x - xStar) (pdpStep P Vt ℓ₀ b bt hVt hbt x - x) = 0 := by
  have horth := bilin_pdpStep_sub_opt_pdpPrimalDir_eq_zero P Vt q₀ ℓ₀ hb hbV bt hVt hbt
    hxStar_mem hxStar_min x
  have hdiff : pdpStep P Vt ℓ₀ b bt hVt hbt x - x =
      pdpLineStep P Vt ℓ₀ b bt hVt hbt x • pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x := by
    rw [pdpStep_def, add_sub_cancel_left]
  rw [hdiff, map_smul, smul_eq_mul, horth, mul_zero]

/-- Specialization of energy error-direction orthogonality to the canonical Lax–Milgram optimal
solution `pdpOpt`. -/
theorem bilin_pdpStep_sub_pdpOpt_pdpPrimalDir_eq_zero {P : X →L[ℝ] X} (hP : P.comp P = P)
    (Vt : Submodule ℝ X) (ℓ₀ : StrongDual ℝ X) {b : X →L[ℝ] X →L[ℝ] ℝ}
    (hb : ∀ u v : X, b u v = b v u)
    (hbV : IsCoercive (b.bilinearComp
      (LinearMap.range P.toLinearMap).subtypeL (LinearMap.range P.toLinearMap).subtypeL))
    (bt : X →L[ℝ] X →L[ℝ] ℝ) (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL)) (x₀ x : X) :
    b (pdpStep P Vt ℓ₀ b bt hVt hbt x -
        pdpOpt (LinearMap.range P.toLinearMap) ℓ₀ b (isClosed_range_of_proj hP) hbV x₀)
      (pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x) = 0 :=
  bilin_pdpStep_sub_opt_pdpPrimalDir_eq_zero P Vt 0 ℓ₀ hb hbV bt hVt hbt
    (pdpOpt_sub_mem _ ℓ₀ b (isClosed_range_of_proj hP) hbV x₀)
    (isMinOn_pdpOpt 0 ℓ₀ hb (isClosed_range_of_proj hP) hbV x₀) x

/-- **Single-step Energy Pythagoras identity**:
`b (xStar - x) (xStar - x) = b (xStar - x_+) (xStar - x_+) + b (x_+ - x) (x_+ - x)`. -/
theorem bilin_pythagoras_pdpStep (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X) {b : X →L[ℝ] X →L[ℝ] ℝ}
    (hb : ∀ u v : X, b u v = b v u)
    (hbV : IsCoercive (b.bilinearComp
      (LinearMap.range P.toLinearMap).subtypeL (LinearMap.range P.toLinearMap).subtypeL))
    (bt : X →L[ℝ] X →L[ℝ] ℝ) (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL))
    {x₀ xStar : X} (hxStar_mem : xStar - x₀ ∈ LinearMap.range P.toLinearMap)
    (hxStar_min : IsMinOn (bilinQuadratic q₀ ℓ₀ b)
      {z | z - x₀ ∈ LinearMap.range P.toLinearMap} xStar) (x : X) :
    b (xStar - x) (xStar - x) =
      b (xStar - pdpStep P Vt ℓ₀ b bt hVt hbt x) (xStar - pdpStep P Vt ℓ₀ b bt hVt hbt x) +
        b (pdpStep P Vt ℓ₀ b bt hVt hbt x - x) (pdpStep P Vt ℓ₀ b bt hVt hbt x - x) := by
  set xNext := pdpStep P Vt ℓ₀ b bt hVt hbt x
  have horth : b (xNext - xStar) (xNext - x) = 0 :=
    bilin_pdpStep_sub_opt_stepDiff_eq_zero P Vt q₀ ℓ₀ hb hbV bt hVt hbt hxStar_mem hxStar_min x
  have horth' : b (xStar - xNext) (xNext - x) = 0 := by
    rw [show xStar - xNext = -(xNext - xStar) by abel, map_neg, neg_apply, horth, neg_zero]
  have hsplit : xStar - x = (xStar - xNext) + (xNext - x) := by abel
  calc b (xStar - x) (xStar - x)
      = b ((xStar - xNext) + (xNext - x)) ((xStar - xNext) + (xNext - x)) := by rw [hsplit]
    _ = b (xStar - xNext) (xStar - xNext) + 2 * b (xStar - xNext) (xNext - x) +
          b (xNext - x) (xNext - x) := by
        simp only [map_add, add_apply, hb (xNext - x) (xStar - xNext)]
        ring
    _ = b (xStar - xNext) (xStar - xNext) + b (xNext - x) (xNext - x) := by
        rw [horth']; ring

/-- **Iterated Energy Pythagoras identity** along `pdpSeq`: the squared `b`-energy error at step
`k` equals the post-step squared error at `k + 1` plus the squared `b`-norm of `x_{k+1} - x_k`. -/
theorem bilin_pythagoras_pdpSeq (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X) {b : X →L[ℝ] X →L[ℝ] ℝ}
    (hb : ∀ u v : X, b u v = b v u)
    (hbV : IsCoercive (b.bilinearComp
      (LinearMap.range P.toLinearMap).subtypeL (LinearMap.range P.toLinearMap).subtypeL))
    (bt : X →L[ℝ] X →L[ℝ] ℝ) (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL))
    {x₀ xStar : X} (hxStar_mem : xStar - x₀ ∈ LinearMap.range P.toLinearMap)
    (hxStar_min : IsMinOn (bilinQuadratic q₀ ℓ₀ b)
      {z | z - x₀ ∈ LinearMap.range P.toLinearMap} xStar) (k : ℕ) :
    let xSeq := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀
    b (xStar - xSeq k) (xStar - xSeq k) =
      b (xStar - xSeq (k + 1)) (xStar - xSeq (k + 1)) +
        b (xSeq (k + 1) - xSeq k) (xSeq (k + 1) - xSeq k) :=
  bilin_pythagoras_pdpStep P Vt q₀ ℓ₀ hb hbV bt hVt hbt hxStar_mem hxStar_min
    (pdpSeq P Vt ℓ₀ b bt hVt hbt x₀ k)

/-- **Telescoped Energy Pythagoras identity** over `k` iterations of `pdpSeq`. -/
theorem bilin_pythagoras_pdpSeq_sum (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X) {b : X →L[ℝ] X →L[ℝ] ℝ}
    (hb : ∀ u v : X, b u v = b v u)
    (hbV : IsCoercive (b.bilinearComp
      (LinearMap.range P.toLinearMap).subtypeL (LinearMap.range P.toLinearMap).subtypeL))
    (bt : X →L[ℝ] X →L[ℝ] ℝ) (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL))
    {x₀ xStar : X} (hxStar_mem : xStar - x₀ ∈ LinearMap.range P.toLinearMap)
    (hxStar_min : IsMinOn (bilinQuadratic q₀ ℓ₀ b)
      {z | z - x₀ ∈ LinearMap.range P.toLinearMap} xStar) (k : ℕ) :
    let xSeq := pdpSeq P Vt ℓ₀ b bt hVt hbt x₀
    b (xStar - x₀) (xStar - x₀) =
      b (xStar - xSeq k) (xStar - xSeq k) +
        ∑ i ∈ Finset.range k, b (xSeq (i + 1) - xSeq i) (xSeq (i + 1) - xSeq i) := by
  dsimp only
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih,
        bilin_pythagoras_pdpSeq P Vt q₀ ℓ₀ hb hbV bt hVt hbt hxStar_mem hxStar_min k]
      ring

/-- Monotone energy-error nonincrease across a PDP step. -/
theorem bilin_pdpStep_sub_opt_le (P : X →L[ℝ] X) (Vt : Submodule ℝ X)
    (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X) {b : X →L[ℝ] X →L[ℝ] ℝ}
    (hb : ∀ u v : X, b u v = b v u)
    (hbV : IsCoercive (b.bilinearComp
      (LinearMap.range P.toLinearMap).subtypeL (LinearMap.range P.toLinearMap).subtypeL))
    (bt : X →L[ℝ] X →L[ℝ] ℝ) (hVt : IsClosed (Vt : Set X))
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL))
    {x₀ xStar : X} (hxStar_mem : xStar - x₀ ∈ LinearMap.range P.toLinearMap)
    (hxStar_min : IsMinOn (bilinQuadratic q₀ ℓ₀ b)
      {z | z - x₀ ∈ LinearMap.range P.toLinearMap} xStar) (x : X) :
    b (pdpStep P Vt ℓ₀ b bt hVt hbt x - xStar) (pdpStep P Vt ℓ₀ b bt hVt hbt x - xStar) ≤
      b (x - xStar) (x - xStar) := by
  have hpyth := bilin_pythagoras_pdpStep P Vt q₀ ℓ₀ hb hbV bt hVt hbt hxStar_mem hxStar_min x
  have hstep_nn : 0 ≤ b (pdpStep P Vt ℓ₀ b bt hVt hbt x - x)
      (pdpStep P Vt ℓ₀ b bt hVt hbt x - x) := by
    simpa [ContinuousLinearMap.bilinearComp_apply] using
      hbV.apply_self_nonneg ⟨_, pdpStep_sub_mem_range P Vt ℓ₀ b bt hVt hbt x⟩
  have hsymm : ∀ u v : X, b (u - v) (u - v) = b (v - u) (v - u) := fun u v ↦ by
    rw [show u - v = -(v - u) by abel, map_neg, map_neg, neg_apply, neg_neg]
  rw [hsymm (pdpStep P Vt ℓ₀ b bt hVt hbt x) xStar, hsymm x xStar]
  linarith

/-- Strict energy-error decrease whenever `x` is feasible (`x - x₀ ∈ range P`) and distinct from
the unique optimal solution `xStar`, under `P.comp P = P` and `range P ≤ ker P ⊔ Vt`. -/
theorem bilin_pdpStep_sub_opt_lt {P : X →L[ℝ] X} (hP : P.comp P = P)
    {Vt : Submodule ℝ X} (hVt : IsClosed (Vt : Set X))
    (hsub : LinearMap.range P.toLinearMap ≤ LinearMap.ker P.toLinearMap ⊔ Vt)
    (q₀ : ℝ) (ℓ₀ : StrongDual ℝ X) {b : X →L[ℝ] X →L[ℝ] ℝ}
    (hb : ∀ u v : X, b u v = b v u)
    (hbV : IsCoercive (b.bilinearComp
      (LinearMap.range P.toLinearMap).subtypeL (LinearMap.range P.toLinearMap).subtypeL))
    (bt : X →L[ℝ] X →L[ℝ] ℝ)
    (hbt : IsCoercive (bt.bilinearComp Vt.subtypeL Vt.subtypeL))
    {x₀ xStar x : X} (hxStar_mem : xStar - x₀ ∈ LinearMap.range P.toLinearMap)
    (hxStar_min : IsMinOn (bilinQuadratic q₀ ℓ₀ b)
      {z | z - x₀ ∈ LinearMap.range P.toLinearMap} xStar)
    (hx_mem : x - x₀ ∈ LinearMap.range P.toLinearMap) (hne : x ≠ xStar) :
    b (pdpStep P Vt ℓ₀ b bt hVt hbt x - xStar) (pdpStep P Vt ℓ₀ b bt hVt hbt x - xStar) <
      b (x - xStar) (x - xStar) := by
  have hpsd : ∀ v ∈ LinearMap.range P.toLinearMap, 0 ≤ b v v := fun v hv ↦ by
    simpa [ContinuousLinearMap.bilinearComp_apply] using hbV.apply_self_nonneg ⟨v, hv⟩
  have hnot_min : ¬ IsMinOn (bilinQuadratic q₀ ℓ₀ b)
      {z | z - x₀ ∈ LinearMap.range P.toLinearMap} x := fun hmin_x ↦ by
    have h1 := (eq_pdpOpt_iff q₀ ℓ₀ hb (isClosed_range_of_proj hP) hbV x₀ x).mp ⟨hx_mem, hmin_x⟩
    have h2 := (eq_pdpOpt_iff q₀ ℓ₀ hb (isClosed_range_of_proj hP) hbV x₀ xStar).mp
      ⟨hxStar_mem, hxStar_min⟩
    exact hne (h1.trans h2.symm)
  have hdx_ne : pdpPrimalDir P Vt ℓ₀ b bt hVt hbt x ≠ 0 :=
    mt (pdpPrimalDir_eq_zero_iff_isMinOn hP hVt hsub q₀ ℓ₀ hb hpsd bt hbt hx_mem).mp hnot_min
  have hω_pos : 0 < pdpLineStep P Vt ℓ₀ b bt hVt hbt x :=
    pdpLineStep_pos P Vt ℓ₀ hbV bt hVt hbt hdx_ne
  have hdiff_ne : pdpStep P Vt ℓ₀ b bt hVt hbt x - x ≠ 0 := by
    rw [pdpStep_def, add_sub_cancel_left]
    exact smul_ne_zero hω_pos.ne' hdx_ne
  have hstep_pos : 0 < b (pdpStep P Vt ℓ₀ b bt hVt hbt x - x)
      (pdpStep P Vt ℓ₀ b bt hVt hbt x - x) :=
    isCoercive_range_apply_pos hbV (pdpStep_sub_mem_range P Vt ℓ₀ b bt hVt hbt x) hdiff_ne
  have hpyth := bilin_pythagoras_pdpStep P Vt q₀ ℓ₀ hb hbV bt hVt hbt hxStar_mem hxStar_min x
  have hsymm : ∀ u v : X, b (u - v) (u - v) = b (v - u) (v - u) := fun u v ↦ by
    rw [show u - v = -(v - u) by abel, map_neg, map_neg, neg_apply, neg_neg]
  rw [hsymm (pdpStep P Vt ℓ₀ b bt hVt hbt x) xStar, hsymm x xStar]
  linarith

end OrthogonalityAndPythagoras

end Papers.arxiv_2012_01848
