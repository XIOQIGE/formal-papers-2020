module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Zhao, Hongwei Liu, Zexian Liu, "New
   subspace minimization conjugate gradient methods based on regularization model for
   unconstrained optimization", arXiv:2004.01455 (v1), https://arxiv.org/abs/2004.01455v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.DiscreteKLRate
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2004_01455.Direction
public import Papers.arxiv_2004_01455.LineSearch

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Analysis.Convex.Strong

/-!
# Global and R-Linear Convergence of the Regularized Subspace CG Algorithm

Formalization in Lean 4 under standard Lean axioms of the Algorithm 1 trajectory predicate, global
convergence, optimal solution set geometry, global error bound properties, R-linear objective
convergence, and non-vacuity and counterexample witnesses from Zhao, Liu, and Liu
(`arXiv:2004.01455v1`, Sections 3.1, 4, and 5).

## Main declarations

- **Algorithm 1 trajectory and basic invariants**:
  `Papers.arxiv_2004_01455.IsSMCGPRTraj`,
  `Papers.arxiv_2004_01455.isSMCGPRTraj_def`,
  `Papers.arxiv_2004_01455.isSMCGPRTraj_iff`,
  `Papers.arxiv_2004_01455.isSMCGPRTraj_descent`,
  `Papers.arxiv_2004_01455.isSMCGPRTraj_strict_descent`,
  `Papers.arxiv_2004_01455.isSMCGPRTraj_sublevel`,
  `Papers.arxiv_2004_01455.isSMCGPRTraj_dir_norm_le`,
  `Papers.arxiv_2004_01455.isSMCGPRTraj_step_lower_bound`,
  `Papers.arxiv_2004_01455.exists_next_smcgPR_step`.
- **Global convergence**:
  `Papers.arxiv_2004_01455.theorem5_3`.
- **Solution set, global error bound, and remarks**:
  `Papers.arxiv_2004_01455.argMinSet`,
  `Papers.arxiv_2004_01455.argMinSet_def`,
  `Papers.arxiv_2004_01455.mem_argMinSet_iff`,
  `Papers.arxiv_2004_01455.isClosed_argMinSet`,
  `Papers.arxiv_2004_01455.convex_argMinSet`,
  `Papers.arxiv_2004_01455.HasGlobalErrorBound`,
  `Papers.arxiv_2004_01455.hasGlobalErrorBound_def`,
  `Papers.arxiv_2004_01455.hasGlobalErrorBound_iff`,
  `Papers.arxiv_2004_01455.exists_mem_argMinSet_dist_eq_infDist`,
  `Papers.arxiv_2004_01455.norm_sub_metricProj_eq_infDist`,
  `Papers.arxiv_2004_01455.hasGlobalErrorBound_iff_metricProj`,
  `Papers.arxiv_2004_01455.hasGlobalErrorBound_metricProj_mem`,
  `Papers.arxiv_2004_01455.remark4_kappa_le_L`,
  `Papers.arxiv_2004_01455.remark4_kappa_le_L_of_grad_ne_zero`,
  `Papers.arxiv_2004_01455.remark5_stronglyConvex_hasGlobalErrorBound`,
  `Papers.arxiv_2004_01455.remark6_argMinSet_const_val`.
- **R-linear convergence and non-vacuity witnesses**:
  `Papers.arxiv_2004_01455.theorem5_4`,
  `Papers.arxiv_2004_01455.smcgDir_case1_subspace_witness`,
  `Papers.arxiv_2004_01455.smcgPR_joint_witness_and_eq5_6_disproof`.

## Source correspondence

- `template.tex` (`arXiv:2004.01455v1`):
  - Section 3.1, Case 1: `smcgDir_case1_subspace_witness`.
  - Section 4, Algorithm 1 & Lemma 4.2: `IsSMCGPRTraj` and `isSMCGPRTraj_dir_norm_le`.
  - Section 5: Lemma 5.2 (`isSMCGPRTraj_step_lower_bound`), Theorem 5.3 eq. (5.2)
    (`theorem5_3`), Definition 1 eq. (5.5) (`argMinSet`, `HasGlobalErrorBound`), Remarks 4–6
    (`remark4_kappa_le_L`, `remark5_stronglyConvex_hasGlobalErrorBound`,
    `remark6_argMinSet_const_val`), and Theorem 5.4 (`theorem5_4`).
  - Section 6: parameter tuple instantiated in `smcgDir_case1_subspace_witness`
    and `smcgPR_joint_witness_and_eq5_6_disproof`.

## Formalization Notes

- **Section 5, eq. (5.6) in the proof of Theorem 5.4 (`arXiv:2004.01455v1`)**:
  the proof writes $0 < (C_{k+1} - f(x^*)) / (C_k - f(x^*)) < 1$ for all $k \ge 0$. At $k = 0$,
  because $C_1 = \min\{C_0, f_1 + 1.0\}$ (eq. (1.7)), one can have $C_1 = C_0$ whenever
  $C_0 \le f_1 + 1$, giving $(C_1 - f(x^*)) / (C_0 - f(x^*)) = 1$ (witnessed concretely by
  `smcgPR_joint_witness_and_eq5_6_disproof`). For every $k \ge 1$, the strict inequality
  $C_{k+1} < C_k$ holds by `lemma5_1_strict_antitone`, and combining the $k \ge 1$ geometric decay
  of $C_k - f(x^*)$ with the $k = 1$ step $f_1 < C_0 = f_0$ still yields the conclusion of
  Theorem 5.4 (`theorem5_4`).
-/

@[expose] public section

namespace Papers.arxiv_2004_01455

open Filter Set
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology

/-! ### Private Helpers -/

section PrivateHelpers

private lemma gradient_eq_zero_of_mem_argMinSet {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} (hx : IsMinOn f Set.univ xStar) : ∇ f xStar = 0 := by
  rw [← inner_self_eq_zero (𝕜 := ℝ), inner_gradient_left,
    (hx.isLocalMin Filter.univ_mem).fderiv_eq_zero]
  simp

private lemma strongConvexOn_inner_gradient_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {m : ℝ} (hf_diff : Differentiable ℝ f) (hf_sc : StrongConvexOn Set.univ m f)
    (x y : EuclideanSpace ℝ (Fin n)) :
    f x + ⟪∇ f x, y - x⟫_ℝ + m / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  have h := hf_sc.add_add_le_of_hasFDerivWithinAt (Set.mem_univ x) (Set.mem_univ y)
    (hf_diff x).hasFDerivAt.hasFDerivWithinAt
  rwa [← inner_gradient_left] at h

private lemma convexOn_inner_gradient_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_diff : Differentiable ℝ f) (hf_conv : ConvexOn ℝ Set.univ f)
    (x y : EuclideanSpace ℝ (Fin n)) :
    f x + ⟪∇ f x, y - x⟫_ℝ ≤ f y := by
  have h := strongConvexOn_inner_gradient_le hf_diff (strongConvexOn_zero.mpr hf_conv) x y
  simpa using h

private lemma exists_lt_one_bound_finset {ρ : ℕ → ℝ} :
    ∀ s : Finset ℕ, (∀ k ∈ s, ρ k < 1) → ∃ b < (1 : ℝ), ∀ k ∈ s, ρ k ≤ b := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; exact ⟨0, zero_lt_one, fun _ hk ↦ absurd hk (Finset.notMem_empty _)⟩
  | @insert a s ha ih =>
    intro hlt
    obtain ⟨b, hb1, hb⟩ := ih fun k hk ↦ hlt k (Finset.mem_insert_of_mem hk)
    refine ⟨max (ρ a) b, max_lt (hlt a (Finset.mem_insert_self a s)) hb1, fun k hk ↦ ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact le_max_left _ _
    · exact (hb k hk').trans (le_max_right _ _)

private lemma hasGradientAt_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (x : E) :
    HasGradientAt (fun z : E ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x x := by
  have h1 : HasFDerivAt (fun z : E ↦ ‖z‖ ^ 2) ((2 : ℕ) • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 := h1.const_mul (1 / 2 : ℝ)
  have hsmul : (1 / 2 : ℝ) • ((2 : ℕ) • innerSL ℝ x) = InnerProductSpace.toDual ℝ E x := by
    ext v
    simp only [FunLike.coe_smul, two_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
      innerSL_apply_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    ring
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hsmul ▸ h2

end PrivateHelpers

/-! ### Section 1: Algorithm Trajectory Predicate and Basic Properties -/

section Trajectory

variable {n : ℕ}

/-- Trajectory predicate encoding the full iteration update of the regularized subspace
minimization conjugate gradient method (`variant`, hyperparameters `cfg`, and nonmonotone Wolfe
parameters `(δ, σ)`). -/
def IsSMCGPRTraj (variant : SMCGVariant) (cfg : SMCGDirParams) (δ σ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x d : ℕ → EuclideanSpace ℝ (Fin n))
    (α tSeq : ℕ → ℝ) (counters : ℕ → SMCGAlgCounters) : Prop :=
  d 0 = -∇ f (x 0) ∧
    counters 0 = { iterRestart := 0, numgrad := 0, iterQuad := 0, isnotgra := 0 } ∧
    (∀ k, x (k + 1) = x k + α k • d k) ∧
    (∀ k, SatisfiesZHWolfe f (zhC (zhWindow n) (fun j ↦ f (x j)) k) δ σ (α k) (x k) (d k)) ∧
    (∀ k, tSeq (k + 1) = yuanRatio (f (x k)) (f (x (k + 1))) (∇ f (x (k + 1)))
      (x (k + 1) - x k) (∇ f (x (k + 1)) - ∇ f (x k))) ∧
        (∀ k, counters (k + 1) = smcgStepCounters (f (x k)) (f (x (k + 1))) (∇ f (x k))
          (∇ f (x (k + 1))) (x (k + 1) - x k) (∇ f (x (k + 1)) - ∇ f (x k)) cfg (counters k)) ∧
    (∀ k, d (k + 1) = smcgDir variant cfg (counters k) (tSeq (k + 1)) (tSeq k)
      (f (x k)) (f (x (k + 1))) (∇ f (x k)) (∇ f (x (k + 1)))
      (x (k + 1) - x k) (∇ f (x (k + 1)) - ∇ f (x k)) (d k))

/-- Definitional equality unfolding `IsSMCGPRTraj`. -/
lemma isSMCGPRTraj_def (variant : SMCGVariant) (cfg : SMCGDirParams) (δ σ : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x d : ℕ → EuclideanSpace ℝ (Fin n))
    (α tSeq : ℕ → ℝ) (counters : ℕ → SMCGAlgCounters) :
    IsSMCGPRTraj variant cfg δ σ f x d α tSeq counters =
      (d 0 = -∇ f (x 0) ∧
        counters 0 = { iterRestart := 0, numgrad := 0, iterQuad := 0, isnotgra := 0 } ∧
        (∀ k, x (k + 1) = x k + α k • d k) ∧
        (∀ k, SatisfiesZHWolfe f (zhC (zhWindow n) (fun j ↦ f (x j)) k) δ σ (α k) (x k) (d k)) ∧
        (∀ k, tSeq (k + 1) = yuanRatio (f (x k)) (f (x (k + 1))) (∇ f (x (k + 1)))
          (x (k + 1) - x k) (∇ f (x (k + 1)) - ∇ f (x k))) ∧
        (∀ k, counters (k + 1) = smcgStepCounters (f (x k)) (f (x (k + 1))) (∇ f (x k))
          (∇ f (x (k + 1))) (x (k + 1) - x k) (∇ f (x (k + 1)) - ∇ f (x k)) cfg (counters k)) ∧
        (∀ k, d (k + 1) = smcgDir variant cfg (counters k) (tSeq (k + 1)) (tSeq k)
          (f (x k)) (f (x (k + 1))) (∇ f (x k)) (∇ f (x (k + 1)))
          (x (k + 1) - x k) (∇ f (x (k + 1)) - ∇ f (x k)) (d k))) := rfl

/-- Equivalence characterization of `IsSMCGPRTraj`. -/
@[simp, grind =]
lemma isSMCGPRTraj_iff {variant : SMCGVariant} {cfg : SMCGDirParams} {δ σ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x d : ℕ → EuclideanSpace ℝ (Fin n)}
    {α tSeq : ℕ → ℝ} {counters : ℕ → SMCGAlgCounters} :
    IsSMCGPRTraj variant cfg δ σ f x d α tSeq counters ↔
      (d 0 = -∇ f (x 0) ∧
        counters 0 = { iterRestart := 0, numgrad := 0, iterQuad := 0, isnotgra := 0 } ∧
        (∀ k, x (k + 1) = x k + α k • d k) ∧
        (∀ k, SatisfiesZHWolfe f (zhC (zhWindow n) (fun j ↦ f (x j)) k) δ σ (α k) (x k) (d k)) ∧
        (∀ k, tSeq (k + 1) = yuanRatio (f (x k)) (f (x (k + 1))) (∇ f (x (k + 1)))
          (x (k + 1) - x k) (∇ f (x (k + 1)) - ∇ f (x k))) ∧
        (∀ k, counters (k + 1) = smcgStepCounters (f (x k)) (f (x (k + 1))) (∇ f (x k))
          (∇ f (x (k + 1))) (x (k + 1) - x k) (∇ f (x (k + 1)) - ∇ f (x k)) cfg (counters k)) ∧
        (∀ k, d (k + 1) = smcgDir variant cfg (counters k) (tSeq (k + 1)) (tSeq k)
          (f (x k)) (f (x (k + 1))) (∇ f (x k)) (∇ f (x (k + 1)))
          (x (k + 1) - x k) (∇ f (x (k + 1)) - ∇ f (x k)) (d k))) := Iff.rfl

/-- Every iterate along a valid trajectory satisfies the sufficient-descent inequality
`⟪∇ f (x k), d k⟫_ℝ ≤ -(smcgC₁ cfg.ξ₂ cfg.ξ₃) * ‖∇ f (x k)‖ ^ 2`. -/
theorem isSMCGPRTraj_descent {variant : SMCGVariant} {cfg : SMCGDirParams} (hcfg : cfg.IsValidWeak)
    {δ σ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x d : ℕ → EuclideanSpace ℝ (Fin n)}
    {α tSeq : ℕ → ℝ} {counters : ℕ → SMCGAlgCounters}
    (htraj : IsSMCGPRTraj variant cfg δ σ f x d α tSeq counters) :
    ∀ k, ⟪∇ f (x k), d k⟫_ℝ ≤ -(smcgC₁ cfg.ξ₂ cfg.ξ₃) * ‖∇ f (x k)‖ ^ 2 := by
  rcases (isSMCGPRTraj_iff).mp htraj with ⟨hd0, _, hstep, hwolfe, _, _, hdsucc⟩
  intro k
  rcases k with _ | k
  · rw [hd0, inner_neg_right, real_inner_self_eq_norm_sq]
    have hc1 : smcgC₁ cfg.ξ₂ cfg.ξ₃ ≤ 1 / 2 := by rw [smcgC₁_def]; exact min_le_left _ _
    have hnn : 0 ≤ ‖∇ f (x 0)‖ ^ 2 := sq_nonneg _
    nlinarith
  · rw [hdsucc k]
    exact lemma4_1 variant hcfg (counters k) (tSeq (k + 1)) (tSeq k) (f (x k)) (f (x (k + 1)))
      (∇ f (x k)) (∇ f (x (k + 1))) (x (k + 1) - x k) (∇ f (x (k + 1)) - ∇ f (x k)) (d k)
      (hwolfe k).pos.ne' (by rw [hstep k, add_sub_cancel_left])

/-- Under strict parameter validity (`ξ₃ < 1`) and nonvanishing gradients, every search direction
along the trajectory satisfies strict descent `⟪∇ f (x k), d k⟫_ℝ < 0`. -/
theorem isSMCGPRTraj_strict_descent {variant : SMCGVariant} {cfg : SMCGDirParams}
    (hcfg : cfg.IsValid) {δ σ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : ℕ → EuclideanSpace ℝ (Fin n)} {α tSeq : ℕ → ℝ} {counters : ℕ → SMCGAlgCounters}
    (htraj : IsSMCGPRTraj variant cfg δ σ f x d α tSeq counters)
    (hg : ∀ k, ∇ f (x k) ≠ 0) :
    ∀ k, ⟪∇ f (x k), d k⟫_ℝ < 0 := by
  have hdesc := isSMCGPRTraj_descent hcfg.toIsValidWeak htraj
  have hc1 := smcgC₁_pos hcfg.toIsValidWeak.ξ₂_pos hcfg.ξ₃_lt_one
  intro k
  exact lt_of_le_of_lt (hdesc k) (by nlinarith [sq_pos_of_pos (norm_pos_iff.mpr (hg k))])

/-- Objective dominance `f (x k) ≤ C_k`, monotonicity of the nonmonotone reference sequence `C`,
and sublevel-set invariance `x k ∈ sublevelSet f (x 0)` along any trajectory with `0 ≤ δ`. -/
theorem isSMCGPRTraj_sublevel {variant : SMCGVariant} {cfg : SMCGDirParams}
    (hcfg : cfg.IsValidWeak) {δ σ : ℝ} (hδ : 0 ≤ δ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x d : ℕ → EuclideanSpace ℝ (Fin n)}
    {α tSeq : ℕ → ℝ} {counters : ℕ → SMCGAlgCounters}
    (htraj : IsSMCGPRTraj variant cfg δ σ f x d α tSeq counters) :
    (∀ k, f (x k) ≤ zhC (zhWindow n) (fun j ↦ f (x j)) k) ∧
      Antitone (fun k ↦ zhC (zhWindow n) (fun j ↦ f (x j)) k) ∧
      (∀ k, x k ∈ Optimization.sublevelSet f (x 0)) := by
  rcases (isSMCGPRTraj_iff).mp htraj with ⟨_, _, hstep, hwolfe, _, _, _⟩
  have hdesc := isSMCGPRTraj_descent hcfg htraj
  have hc1_nn : 0 ≤ smcgC₁ cfg.ξ₂ cfg.ξ₃ := by
    have hξ₂ : 0 < cfg.ξ₂ := hcfg.ξ₂_pos
    have hξ₃ : 0 ≤ 1 - cfg.ξ₃ :=
      sub_nonneg.mpr ((SMCGDirParams.isValidWeak_def cfg).mp hcfg).2.2.2.2.1
    rw [smcgC₁_def]
    exact le_min (by norm_num) (le_min hξ₃ (le_min (by positivity)
      (le_min (by positivity) (by positivity))))
  refine lemma5_1_of_descent hδ (fun k ↦ (hwolfe k).pos) hstep (fun k ↦ ?_)
    (fun k ↦ (hwolfe k).satisfiesZHArmijo)
  exact (hdesc k).trans (by nlinarith [sq_nonneg ‖∇ f (x k)‖])

/-- Trajectory-level direction norm bound: under Lipschitz continuity of `∇ f` on a set `Θ`
containing the initial sublevel set `sublevelSet f (x 0)`, every search direction along any valid
trajectory (`0 ≤ δ`) satisfies `‖d k‖ ≤ smcgC₂ cfg.ξ₁ L * ‖∇ f (x k)‖`. -/
theorem isSMCGPRTraj_dir_norm_le {variant : SMCGVariant} {cfg : SMCGDirParams}
    (hcfg : cfg.IsValidWeak) {δ σ L : ℝ} (hδ : 0 ≤ δ)
    {Θ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x d : ℕ → EuclideanSpace ℝ (Fin n)}
    {α tSeq : ℕ → ℝ} {counters : ℕ → SMCGAlgCounters}
    (hsub : Optimization.sublevelSet f (x 0) ⊆ Θ)
    (hlip : ∀ u ∈ Θ, ∀ v ∈ Θ, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (htraj : IsSMCGPRTraj variant cfg δ σ f x d α tSeq counters) :
    ∀ k, ‖d k‖ ≤ smcgC₂ cfg.ξ₁ L * ‖∇ f (x k)‖ := by
  obtain ⟨_, _, hx_sub⟩ := isSMCGPRTraj_sublevel hcfg hδ htraj
  rcases (isSMCGPRTraj_iff).mp htraj with ⟨hd0, _, hstep, hwolfe, _, _, hdsucc⟩
  intro k
  rcases k with _ | k
  · rw [hd0, norm_neg]
    exact le_mul_of_one_le_left (norm_nonneg _) (by rw [smcgC₂_def]; exact le_max_left _ _)
  · rw [hdsucc k]
    exact lemma4_2 variant hcfg (counters k) (tSeq (k + 1)) (tSeq k) (f (x k)) (f (x (k + 1)))
      (∇ f (x k)) (∇ f (x (k + 1))) (x (k + 1) - x k) (∇ f (x (k + 1)) - ∇ f (x k)) (d k)
      (hwolfe k).pos.ne' (by rw [hstep k, add_sub_cancel_left])
      (hlip (x (k + 1)) (hsub (hx_sub (k + 1))) (x k) (hsub (hx_sub k)))

/-- Trajectory-level stepsize lower bound: under `0 ≤ δ`, `σ < 1`, `0 < L`, Lipschitz continuity of
`∇ f` on `Θ ⊇ sublevelSet f (x 0)`, and nonvanishing gradients, every stepsize along a valid
trajectory satisfies `((1 - σ) / L) * (|⟪∇ f (x k), d k⟫_ℝ| / ‖d k‖ ^ 2) ≤ α k`. -/
theorem isSMCGPRTraj_step_lower_bound {variant : SMCGVariant} {cfg : SMCGDirParams}
    (hcfg : cfg.IsValid) {δ σ L : ℝ} (hδ : 0 ≤ δ) (hσ : σ < 1) (hL : 0 < L)
    {Θ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x d : ℕ → EuclideanSpace ℝ (Fin n)}
    {α tSeq : ℕ → ℝ} {counters : ℕ → SMCGAlgCounters}
    (hsub : Optimization.sublevelSet f (x 0) ⊆ Θ)
    (hlip : ∀ u ∈ Θ, ∀ v ∈ Θ, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (htraj : IsSMCGPRTraj variant cfg δ σ f x d α tSeq counters)
    (hg : ∀ k, ∇ f (x k) ≠ 0) :
    ∀ k, ((1 - σ) / L) * (|⟪∇ f (x k), d k⟫_ℝ| / ‖d k‖ ^ 2) ≤ α k := by
  obtain ⟨_, _, hx_sub⟩ := isSMCGPRTraj_sublevel hcfg.toIsValidWeak hδ htraj
  have hstrict := isSMCGPRTraj_strict_descent hcfg htraj hg
  rcases (isSMCGPRTraj_iff).mp htraj with ⟨_, _, hstep, hwolfe, _, _, _⟩
  intro k
  exact lemma5_2 hσ hL (hwolfe k).pos (hstep k) (hstrict k)
    (by simpa [← hstep k] using (hwolfe k).curvature_le)
    (hlip (x (k + 1)) (hsub (hx_sub (k + 1))) (x k) (hsub (hx_sub k)))

/-- Existence of a positive stepsize `α_k > 0` satisfying the modified nonmonotone Wolfe
conditions at step `k` whenever `f (x k) ≤ C_k`, `⟪∇ f (x k), d k⟫_ℝ < 0`, `f` is globally
differentiable, and `f` is bounded below along the ray `t ↦ x k + t • d k`. -/
theorem exists_next_smcgPR_step {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : ℕ → EuclideanSpace ℝ (Fin n)} {δ σ : ℝ} (k : ℕ)
    (hδ : 0 < δ) (hδσ : δ < σ) (hσ : σ < 1) (hf : Differentiable ℝ f)
    (hbdd : BddBelow (Set.range (fun t : ℝ ↦ f (x k + t • d k))))
    (hfx : f (x k) ≤ zhC (zhWindow n) (fun j ↦ f (x j)) k)
    (hdesc : ⟪∇ f (x k), d k⟫_ℝ < 0) :
    ∃ αk > 0, SatisfiesZHWolfe f (zhC (zhWindow n) (fun j ↦ f (x j)) k) δ σ αk (x k) (d k) :=
  exists_satisfiesZHWolfe_of_bddBelow hδ hδσ hσ hf hbdd hfx hdesc

end Trajectory

/-! ### Private Convergence Decrease Bridges -/

section DecreaseBridges

variable {n : ℕ}

private lemma smcg_dir_norm_le {variant : SMCGVariant} {cfg : SMCGDirParams}
    (hcfg : cfg.IsValidWeak) {δ σ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : ℕ → EuclideanSpace ℝ (Fin n)} {α tSeq : ℕ → ℝ} {counters : ℕ → SMCGAlgCounters}
    (htraj : IsSMCGPRTraj variant cfg δ σ f x d α tSeq counters)
    (hlip_step : ∀ k, ‖∇ f (x (k + 1)) - ∇ f (x k)‖ ≤ L * ‖x (k + 1) - x k‖) :
    ∀ k, ‖d k‖ ≤ smcgC₂ cfg.ξ₁ L * ‖∇ f (x k)‖ := by
  rcases (isSMCGPRTraj_iff).mp htraj with ⟨hd0, _, hstep, hwolfe, _, _, hdsucc⟩
  intro k
  rcases k with _ | k
  · rw [hd0, norm_neg]
    exact le_mul_of_one_le_left (norm_nonneg _) (by rw [smcgC₂_def]; exact le_max_left _ _)
  · rw [hdsucc k]
    exact lemma4_2 variant hcfg (counters k) (tSeq (k + 1)) (tSeq k) (f (x k)) (f (x (k + 1)))
      (∇ f (x k)) (∇ f (x (k + 1))) (x (k + 1) - x k) (∇ f (x (k + 1)) - ∇ f (x k)) (d k)
      (hwolfe k).pos.ne' (by rw [hstep k, add_sub_cancel_left]) (hlip_step k)

private lemma smcg_cosine_sq_ge {variant : SMCGVariant} {cfg : SMCGDirParams}
    (hcfg : cfg.IsValid) {δ σ L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : ℕ → EuclideanSpace ℝ (Fin n)} {α tSeq : ℕ → ℝ} {counters : ℕ → SMCGAlgCounters}
    (htraj : IsSMCGPRTraj variant cfg δ σ f x d α tSeq counters)
    (hg : ∀ k, ∇ f (x k) ≠ 0)
    (hlip_step : ∀ k, ‖∇ f (x (k + 1)) - ∇ f (x k)‖ ≤ L * ‖x (k + 1) - x k‖) :
    ∀ k, (smcgC₁ cfg.ξ₂ cfg.ξ₃ / smcgC₂ cfg.ξ₁ L) ^ 2 * ‖∇ f (x k)‖ ^ 2 ≤
      ⟪∇ f (x k), d k⟫_ℝ ^ 2 / ‖d k‖ ^ 2 := by
  have hdesc := isSMCGPRTraj_descent hcfg.toIsValidWeak htraj
  have hstrict := isSMCGPRTraj_strict_descent hcfg htraj hg
  have hnorm := smcg_dir_norm_le hcfg.toIsValidWeak htraj hlip_step
  have hc1_pos := smcgC₁_pos hcfg.toIsValidWeak.ξ₂_pos hcfg.ξ₃_lt_one
  have hc2_pos := smcgC₂_pos cfg.ξ₁ L
  intro k
  have hd_ne : d k ≠ 0 := fun hd0 ↦ by have h := hstrict k; simp [hd0] at h
  have hd_sq_pos : 0 < ‖d k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
  have hg_sq_pos : 0 < ‖∇ f (x k)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hg k))
  have hnum_le : smcgC₁ cfg.ξ₂ cfg.ξ₃ * ‖∇ f (x k)‖ ^ 2 ≤ -⟪∇ f (x k), d k⟫_ℝ := by
    linarith [hdesc k]
  have hnum_sq : smcgC₁ cfg.ξ₂ cfg.ξ₃ ^ 2 * ‖∇ f (x k)‖ ^ 4 ≤ ⟪∇ f (x k), d k⟫_ℝ ^ 2 := by
    have hpow := pow_le_pow_left₀ (by positivity) hnum_le 2
    have h4 : (‖∇ f (x k)‖ ^ 2) ^ 2 = ‖∇ f (x k)‖ ^ 4 := by ring
    simpa [mul_pow, neg_sq, h4] using hpow
  have hden_le : ‖d k‖ ^ 2 ≤ smcgC₂ cfg.ξ₁ L ^ 2 * ‖∇ f (x k)‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) (hnorm k) 2
    simpa [mul_pow] using hpow
  rw [le_div_iff₀ hd_sq_pos]
  calc (smcgC₁ cfg.ξ₂ cfg.ξ₃ / smcgC₂ cfg.ξ₁ L) ^ 2 * ‖∇ f (x k)‖ ^ 2 * ‖d k‖ ^ 2
      ≤ (smcgC₁ cfg.ξ₂ cfg.ξ₃ / smcgC₂ cfg.ξ₁ L) ^ 2 * ‖∇ f (x k)‖ ^ 2 *
          (smcgC₂ cfg.ξ₁ L ^ 2 * ‖∇ f (x k)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hden_le (by positivity)
    _ = smcgC₁ cfg.ξ₂ cfg.ξ₃ ^ 2 * ‖∇ f (x k)‖ ^ 4 := by field_simp [hc2_pos.ne']
    _ ≤ ⟪∇ f (x k), d k⟫_ℝ ^ 2 := hnum_sq

private lemma smcg_armijo_decrease_step {variant : SMCGVariant} {cfg : SMCGDirParams}
    (hcfg : cfg.IsValid) {δ σ L : ℝ} (hδ : 0 < δ) (hσ : σ < 1) (hL : 0 < L)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x d : ℕ → EuclideanSpace ℝ (Fin n)}
    {α tSeq : ℕ → ℝ} {counters : ℕ → SMCGAlgCounters}
    (htraj : IsSMCGPRTraj variant cfg δ σ f x d α tSeq counters)
    (hg : ∀ k, ∇ f (x k) ≠ 0)
    (hlip_step : ∀ k, ‖∇ f (x (k + 1)) - ∇ f (x k)‖ ≤ L * ‖x (k + 1) - x k‖) :
    ∀ k, f (x (k + 1)) ≤ zhC (zhWindow n) (fun j ↦ f (x j)) k -
      (δ * (1 - σ) * smcgC₁ cfg.ξ₂ cfg.ξ₃ ^ 2 / (L * smcgC₂ cfg.ξ₁ L ^ 2)) *
        ‖∇ f (x k)‖ ^ 2 := by
  rcases (isSMCGPRTraj_iff).mp htraj with ⟨_, _, hstep, hwolfe, _, _, _⟩
  have hstrict := isSMCGPRTraj_strict_descent hcfg htraj hg
  have hcos := smcg_cosine_sq_ge hcfg htraj hg hlip_step
  have hcoef_nn : 0 ≤ δ * (1 - σ) / L := div_nonneg (mul_nonneg hδ.le (sub_pos.mpr hσ).le) hL.le
  intro k
  have harm := zh_armijo_decrease_step hδ.le hσ hL (hstep k) (hstrict k) (hwolfe k) (hlip_step k)
  have hmul := mul_le_mul_of_nonneg_left (hcos k) hcoef_nn
  have hid : (δ * (1 - σ) / L) *
        ((smcgC₁ cfg.ξ₂ cfg.ξ₃ / smcgC₂ cfg.ξ₁ L) ^ 2 * ‖∇ f (x k)‖ ^ 2) =
      (δ * (1 - σ) * smcgC₁ cfg.ξ₂ cfg.ξ₃ ^ 2 / (L * smcgC₂ cfg.ξ₁ L ^ 2)) *
        ‖∇ f (x k)‖ ^ 2 := by
    field_simp [hL.ne', (smcgC₂_pos cfg.ξ₁ L).ne']
  linarith [harm, hmul, hid]

private lemma smcg_ref_decrease_step_uniform {variant : SMCGVariant} {cfg : SMCGDirParams}
    (hcfg : cfg.IsValid) {δ σ L : ℝ} (hδ : 0 < δ) (hσ : σ < 1) (hL : 0 < L)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x d : ℕ → EuclideanSpace ℝ (Fin n)}
    {α tSeq : ℕ → ℝ} {counters : ℕ → SMCGAlgCounters}
    (htraj : IsSMCGPRTraj variant cfg δ σ f x d α tSeq counters)
    (hg : ∀ k, ∇ f (x k) ≠ 0)
    (hlip_step : ∀ k, ‖∇ f (x (k + 1)) - ∇ f (x k)‖ ≤ L * ‖x (k + 1) - x k‖) :
    ∀ k, 1 ≤ k →
      zhC (zhWindow n) (fun j ↦ f (x j)) (k + 1) ≤
        zhC (zhWindow n) (fun j ↦ f (x j)) k -
          (δ * (1 - σ) * smcgC₁ cfg.ξ₂ cfg.ξ₃ ^ 2 /
            (L * smcgC₂ cfg.ξ₁ L ^ 2 *
              (1 + ((zhWindow n : ℝ) + 1) / (1 - (0.999 : ℝ))))) *
            ‖∇ f (x k)‖ ^ 2 := by
  rcases (isSMCGPRTraj_iff).mp htraj with ⟨_, _, hstep, hwolfe, _, _, _⟩
  have hstrict := isSMCGPRTraj_strict_descent hcfg htraj hg
  have hcos := smcg_cosine_sq_ge hcfg htraj hg hlip_step
  set M : ℝ := 1 + ((zhWindow n : ℝ) + 1) / (1 - (0.999 : ℝ))
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hcoef_nn : 0 ≤ δ * (1 - σ) / (L * M) :=
    div_nonneg (mul_nonneg hδ.le (sub_pos.mpr hσ).le) (mul_pos hL hM_pos).le
  intro k hk
  have href := zh_ref_decrease_step_uniform (zhWindow_pos n) hk hδ.le hσ hL
    (hstep k) (hstrict k) (hwolfe k) (hlip_step k)
  have hmul := mul_le_mul_of_nonneg_left (hcos k) hcoef_nn
  have hid : (δ * (1 - σ) / (L * M)) *
        ((smcgC₁ cfg.ξ₂ cfg.ξ₃ / smcgC₂ cfg.ξ₁ L) ^ 2 * ‖∇ f (x k)‖ ^ 2) =
      (δ * (1 - σ) * smcgC₁ cfg.ξ₂ cfg.ξ₃ ^ 2 / (L * smcgC₂ cfg.ξ₁ L ^ 2 * M)) *
        ‖∇ f (x k)‖ ^ 2 := by
    field_simp [hL.ne', hM_pos.ne', (smcgC₂_pos cfg.ξ₁ L).ne']
  dsimp only [M] at hmul hid ⊢
  linarith [href, hmul, hid]

end DecreaseBridges

/-! ### Section 2: Global Convergence -/

section GlobalConvergence

variable {n : ℕ}

/-- **Global convergence**: under lower boundedness and Lipschitz continuity of the gradient on a
set `Θ` containing the initial sublevel set, any valid trajectory with `0 < δ`, `σ < 1`, and
nonvanishing gradients satisfies `‖∇ f (x k)‖ → 0` as `k → ∞`. -/
theorem theorem5_3 (variant : SMCGVariant) {cfg : SMCGDirParams} (hcfg : cfg.IsValid)
    {δ σ L : ℝ} (hδ : 0 < δ) (hσ : σ < 1)
    {Θ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x d : ℕ → EuclideanSpace ℝ (Fin n)}
    {α tSeq : ℕ → ℝ} {counters : ℕ → SMCGAlgCounters}
    (hsub : Optimization.sublevelSet f (x 0) ⊆ Θ)
    (hbdd : BddBelow (f '' Θ))
    (hL : 0 < L)
    (hlip : ∀ u ∈ Θ, ∀ v ∈ Θ, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (htraj : IsSMCGPRTraj variant cfg δ σ f x d α tSeq counters)
    (hg : ∀ k, ∇ f (x k) ≠ 0) :
    Tendsto (fun k ↦ ‖∇ f (x k)‖) atTop (𝓝 0) := by
  obtain ⟨hf_le_C, _, hx_sub⟩ := isSMCGPRTraj_sublevel hcfg.toIsValidWeak hδ.le htraj
  have hlip_step : ∀ k, ‖∇ f (x (k + 1)) - ∇ f (x k)‖ ≤ L * ‖x (k + 1) - x k‖ := fun k ↦
    hlip (x (k + 1)) (hsub (hx_sub (k + 1))) (x k) (hsub (hx_sub k))
  have href := smcg_ref_decrease_step_uniform hcfg hδ hσ hL htraj hg hlip_step
  set l : ℕ := zhWindow n
  set C : ℕ → ℝ := zhC l (fun j ↦ f (x j))
  set M : ℝ := 1 + ((l : ℝ) + 1) / (1 - (0.999 : ℝ))
  set β_M : ℝ := δ * (1 - σ) * smcgC₁ cfg.ξ₂ cfg.ξ₃ ^ 2 / (L * smcgC₂ cfg.ξ₁ L ^ 2 * M)
  have hc1_pos := smcgC₁_pos hcfg.toIsValidWeak.ξ₂_pos hcfg.ξ₃_lt_one
  have hc2_pos := smcgC₂_pos cfg.ξ₁ L
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hβ_pos : 0 < β_M := by dsimp [β_M]; positivity
  obtain ⟨m, hm⟩ := hbdd
  have hsum_le : ∀ N : ℕ, ∑ k ∈ Finset.range N, β_M * ‖∇ f (x (k + 1))‖ ^ 2 ≤ C 1 - m := by
    intro N
    have hterm : ∀ k ∈ Finset.range N, β_M * ‖∇ f (x (k + 1))‖ ^ 2 ≤ C (k + 1) - C (k + 2) := by
      intro k _
      have h1 := href (k + 1) (Nat.succ_pos k)
      dsimp only [C, β_M, l, M] at h1 ⊢
      linarith
    have htele : ∑ k ∈ Finset.range N, (C (k + 1) - C (k + 2)) = C 1 - C (N + 1) :=
      Finset.sum_range_sub' (fun k ↦ C (k + 1)) N
    have hm_le : m ≤ C (N + 1) :=
      le_trans (hm ⟨x (N + 1), hsub (hx_sub (N + 1)), rfl⟩) (hf_le_C (N + 1))
    linarith [Finset.sum_le_sum hterm, htele]
  have hsumm : Summable (fun k ↦ β_M * ‖∇ f (x (k + 1))‖ ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ by positivity) hsum_le
  have hlim_mul : Tendsto (fun k ↦ β_M * ‖∇ f (x (k + 1))‖ ^ 2) atTop (𝓝 0) :=
    hsumm.tendsto_atTop_zero
  have hlim_sq_succ : Tendsto (fun k ↦ ‖∇ f (x (k + 1))‖ ^ 2) atTop (𝓝 0) := by
    have h1 := hlim_mul.const_mul β_M⁻¹
    simpa [← mul_assoc, inv_mul_cancel₀ hβ_pos.ne'] using h1
  have hlim_sq : Tendsto (fun k ↦ ‖∇ f (x k)‖ ^ 2) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).1 hlim_sq_succ
  have hlim_sqrt : Tendsto (fun k ↦ Real.sqrt (‖∇ f (x k)‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hlim_sq
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hlim_sqrt

end GlobalConvergence

/-! ### Section 3: Solution Set, Global Error Bound, and Remarks -/

section ErrorBound

variable {n : ℕ}

/-- The set of global minimizers `argMinSet f = {xStar | IsMinOn f Set.univ xStar}`. -/
def argMinSet (f : EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {xStar | IsMinOn f Set.univ xStar}

/-- Definitional equality unfolding `argMinSet`. -/
lemma argMinSet_def (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    argMinSet f = {xStar | IsMinOn f Set.univ xStar} := rfl

/-- Membership characterization for `argMinSet`. -/
@[simp, grind =]
lemma mem_argMinSet_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)} :
    xStar ∈ argMinSet f ↔ IsMinOn f Set.univ xStar := Iff.rfl

/-- For any continuous objective `f`, `argMinSet f` is closed. -/
theorem isClosed_argMinSet {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Continuous f) :
    IsClosed (argMinSet f) := by
  have heq : argMinSet f = ⋂ y : EuclideanSpace ℝ (Fin n), {x | f x ≤ f y} := by
    ext x
    simp only [mem_argMinSet_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h y ↦ h (Set.mem_univ y), fun h y _ ↦ h y⟩
  rw [heq]
  exact isClosed_iInter fun y ↦ isClosed_le hf continuous_const

/-- For any globally convex objective `f`, `argMinSet f` is convex. -/
theorem convex_argMinSet {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Convex ℝ (argMinSet f) := by
  intro x hx y hy a b ha hb hab z hz
  have hconv := hf.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hxz : f x ≤ f z := hx hz
  have hyz : f y ≤ f z := hy hz
  simp only [smul_eq_mul] at hconv
  calc f (a • x + b • y) ≤ a * f x + b * f y := hconv
    _ ≤ a * f z + b * f z := add_le_add (mul_le_mul_of_nonneg_left hxz ha)
        (mul_le_mul_of_nonneg_left hyz hb)
    _ = (a + b) * f z := by ring
    _ = f z := by rw [hab, one_mul]

/-- Global error bound with parameter `κ`: `0 < κ`, `(argMinSet f).Nonempty`, and
`κ * Metric.infDist x (argMinSet f) ≤ ‖∇ f x‖` for all `x`. -/
def HasGlobalErrorBound (f : EuclideanSpace ℝ (Fin n) → ℝ) (κ : ℝ) : Prop :=
  0 < κ ∧ (argMinSet f).Nonempty ∧
    ∀ x, κ * Metric.infDist x (argMinSet f) ≤ ‖∇ f x‖

/-- Definitional equality unfolding `HasGlobalErrorBound`. -/
lemma hasGlobalErrorBound_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (κ : ℝ) :
    HasGlobalErrorBound f κ = (0 < κ ∧ (argMinSet f).Nonempty ∧
      ∀ x, κ * Metric.infDist x (argMinSet f) ≤ ‖∇ f x‖) := rfl

/-- Equivalence characterization for `HasGlobalErrorBound`. -/
@[simp, grind =]
lemma hasGlobalErrorBound_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} {κ : ℝ} :
    HasGlobalErrorBound f κ ↔ 0 < κ ∧ (argMinSet f).Nonempty ∧
      ∀ x, κ * Metric.infDist x (argMinSet f) ≤ ‖∇ f x‖ := Iff.rfl

/-- For any continuous objective `f` on `EuclideanSpace ℝ (Fin n)` with nonempty `argMinSet f`,
every point `x` admits a nearest global minimizer `xbar ∈ argMinSet f` attaining
`Metric.infDist x (argMinSet f) = ‖x - xbar‖`. -/
theorem exists_mem_argMinSet_dist_eq_infDist {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_cont : Continuous f) (hne : (argMinSet f).Nonempty) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ xbar ∈ argMinSet f, Metric.infDist x (argMinSet f) = ‖x - xbar‖ := by
  obtain ⟨xbar, hxbar, hdist⟩ := (isClosed_argMinSet hf_cont).exists_infDist_eq_dist hne x
  exact ⟨xbar, hxbar, hdist.trans (dist_eq_norm x xbar)⟩

/-- On a nonempty closed convex set `Ω ⊆ EuclideanSpace ℝ (Fin n)`, the distance to
`Optimization.metricProj Ω x` equals `Metric.infDist x Ω`. -/
theorem norm_sub_metricProj_eq_infDist {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hne : Ω.Nonempty) (hclosed : IsClosed Ω) (hconv : Convex ℝ Ω)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖x - Optimization.metricProj Ω x‖ = Metric.infDist x Ω := by
  set p := Optimization.metricProj Ω x
  have hp_mem : p ∈ Ω := Optimization.metricProj_mem hne hclosed hconv x
  have hinf_le : Metric.infDist x Ω ≤ ‖x - p‖ :=
    (Metric.infDist_le_dist_of_mem hp_mem).trans_eq (dist_eq_norm x p)
  obtain ⟨y, hy_mem, hy_dist⟩ := hclosed.exists_infDist_eq_dist hne x
  have hob : ⟪x - p, y - p⟫_ℝ ≤ 0 :=
    Optimization.inner_sub_metricProj_le_zero hne hclosed hconv x hy_mem
  have hdecomp : x - y = (x - p) - (y - p) := by abel
  have hsq : ‖x - p‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [hdecomp, @norm_sub_sq_real _ _ _ (x - p) (y - p)]
    nlinarith [sq_nonneg ‖y - p‖]
  have hp_le : ‖x - p‖ ≤ Metric.infDist x Ω := by
    rw [hy_dist, dist_eq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  exact le_antisymm hp_le hinf_le

/-- When `f` is continuous and `argMinSet f` is convex, `HasGlobalErrorBound f κ` is equivalent to
the Hilbert projection bound `κ * ‖x - Optimization.metricProj (argMinSet f) x‖ ≤ ‖∇ f x‖`. -/
theorem hasGlobalErrorBound_iff_metricProj {f : EuclideanSpace ℝ (Fin n) → ℝ} {κ : ℝ}
    (hf_cont : Continuous f) (hconv : Convex ℝ (argMinSet f)) :
    HasGlobalErrorBound f κ ↔ 0 < κ ∧ (argMinSet f).Nonempty ∧
      ∀ x, κ * ‖x - Optimization.metricProj (argMinSet f) x‖ ≤ ‖∇ f x‖ := by
  rw [hasGlobalErrorBound_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hne ↦ forall_congr' fun x ↦ ?_
  rw [norm_sub_metricProj_eq_infDist hne (isClosed_argMinSet hf_cont) hconv x]

/-- For a continuous convex objective satisfying a global error bound, `metricProj (argMinSet f) x`
belongs to `argMinSet f` for every `x`. -/
theorem hasGlobalErrorBound_metricProj_mem {f : EuclideanSpace ℝ (Fin n) → ℝ} {κ : ℝ}
    (hf_cont : Continuous f) (hf_conv : ConvexOn ℝ Set.univ f) (hgeb : HasGlobalErrorBound f κ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.metricProj (argMinSet f) x ∈ argMinSet f :=
  Optimization.metricProj_mem hgeb.2.1 (isClosed_argMinSet hf_cont) (convex_argMinSet hf_conv) x

/-- Upper bound `κ ≤ L` comparing the global error-bound constant against a gradient Lipschitz
constant on a set `Θ` containing `sublevelSet f x0` whenever there exists a non-optimal point in
`Θ`. -/
theorem remark4_kappa_le_L {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin n))} {x0 : EuclideanSpace ℝ (Fin n)} {κ L : ℝ}
    (hf_diff : Differentiable ℝ f)
    (hsub : Optimization.sublevelSet f x0 ⊆ Θ)
    (hgeb : HasGlobalErrorBound f κ)
    (hlip : ∀ u ∈ Θ, ∀ v ∈ Θ, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hnonconst : ∃ x ∈ Θ, x ∉ argMinSet f) :
    κ ≤ L := by
  obtain ⟨x, hxΘ, hx_not⟩ := hnonconst
  obtain ⟨xbar, hxbar_min, hxbar_dist⟩ :=
    exists_mem_argMinSet_dist_eq_infDist hf_diff.continuous hgeb.2.1 x
  have hxbar_sub : xbar ∈ Optimization.sublevelSet f x0 := by
    rw [Optimization.mem_sublevelSet_iff]
    exact hxbar_min (Set.mem_univ x0)
  have hxbarΘ : xbar ∈ Θ := hsub hxbar_sub
  have hgrad_xbar : ∇ f xbar = 0 := gradient_eq_zero_of_mem_argMinSet hxbar_min
  have hne : x ≠ xbar := fun h ↦ hx_not (h ▸ hxbar_min)
  have hnorm_pos : 0 < ‖x - xbar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hgeb_x : κ * ‖x - xbar‖ ≤ ‖∇ f x‖ := by
    rw [← hxbar_dist]
    exact hgeb.2.2 x
  have hlip_x : ‖∇ f x‖ ≤ L * ‖x - xbar‖ := by
    simpa [hgrad_xbar] using hlip x hxΘ xbar hxbarΘ
  exact le_of_mul_le_mul_right (hgeb_x.trans hlip_x) hnorm_pos

/-- Corollary deriving `κ ≤ L` from `∇ f x0 ≠ 0`. -/
theorem remark4_kappa_le_L_of_grad_ne_zero {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Θ : Set (EuclideanSpace ℝ (Fin n))} {x0 : EuclideanSpace ℝ (Fin n)} {κ L : ℝ}
    (hf_diff : Differentiable ℝ f)
    (hsub : Optimization.sublevelSet f x0 ⊆ Θ)
    (hgeb : HasGlobalErrorBound f κ)
    (hlip : ∀ u ∈ Θ, ∀ v ∈ Θ, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hg0 : ∇ f x0 ≠ 0) :
    κ ≤ L :=
  remark4_kappa_le_L hf_diff hsub hgeb hlip
    ⟨x0, hsub (Optimization.self_mem_sublevelSet f x0),
      fun hmin ↦ hg0 (gradient_eq_zero_of_mem_argMinSet hmin)⟩

/-- Any globally `μ`-strongly convex differentiable objective (`μ > 0`) has nonempty minimizer
set and satisfies the global error bound with constant `μ`. -/
theorem remark5_stronglyConvex_hasGlobalErrorBound {f : EuclideanSpace ℝ (Fin n) → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hf_diff : Differentiable ℝ f) (hf_sc : StrongConvexOn Set.univ μ f) :
    HasGlobalErrorBound f μ := by
  have hcoercive : ∀ y : EuclideanSpace ℝ (Fin n),
      f 0 - ‖∇ f 0‖ * ‖y‖ + μ / 2 * ‖y‖ ^ 2 ≤ f y := fun y ↦ by
    have hsc := strongConvexOn_inner_gradient_le hf_diff hf_sc 0 y
    have hcs : -‖∇ f 0‖ * ‖y‖ ≤ ⟪∇ f 0, y - 0⟫_ℝ := by
      have h1 := (abs_le.mp (abs_real_inner_le_norm (∇ f 0) (y - 0))).1
      simpa using h1
    simp only [sub_zero] at hsc hcs
    linarith
  let R : ℝ := 2 * ‖∇ f 0‖ / μ + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hsub_bdd : Optimization.sublevelSet f 0 ⊆ Metric.closedBall 0 R := by
    intro y hy
    rw [Optimization.mem_sublevelSet_iff] at hy
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    push Not at hlt
    have hy_pos : 0 < ‖y‖ := hR_pos.trans hlt
    have hquad_pos : ‖∇ f 0‖ < μ / 2 * ‖y‖ := by
      have h1 : μ / 2 * R < μ / 2 * ‖y‖ := mul_lt_mul_of_pos_left hlt (by positivity)
      have h2 : μ / 2 * R = ‖∇ f 0‖ + μ / 2 := by dsimp [R]; field_simp [hμ.ne']
      linarith
    have hstrict : f 0 < f y := by
      have hdiff_pos : 0 < (μ / 2 * ‖y‖ - ‖∇ f 0‖) * ‖y‖ :=
        mul_pos (sub_pos.mpr hquad_pos) hy_pos
      linarith [hcoercive y]
    linarith
  have hcomp : IsCompact (Optimization.sublevelSet f 0) :=
    Optimization.isCompact_sublevelSet_of_isBounded_of_continuous hf_diff.continuous
      (Metric.isBounded_closedBall.subset hsub_bdd)
  have hne_sub : (Optimization.sublevelSet f 0).Nonempty :=
    ⟨0, Optimization.self_mem_sublevelSet f 0⟩
  obtain ⟨xStar, hxStar_sub, hxStar_min⟩ :=
    hcomp.exists_isMinOn hne_sub hf_diff.continuous.continuousOn
  have hmin_univ : xStar ∈ argMinSet f := by
    rw [mem_argMinSet_iff]
    intro y _
    by_cases hy : y ∈ Optimization.sublevelSet f 0
    · exact hxStar_min hy
    · rw [Optimization.mem_sublevelSet_iff, not_le] at hy
      exact (hxStar_min (Optimization.self_mem_sublevelSet f 0)).trans hy.le
  have hne : (argMinSet f).Nonempty := ⟨xStar, hmin_univ⟩
  refine ⟨hμ, hne, fun x ↦ ?_⟩
  obtain ⟨xbar, hxbar_min, hxbar_dist⟩ :=
    exists_mem_argMinSet_dist_eq_infDist hf_diff.continuous hne x
  rw [hxbar_dist]
  have hgrad_xbar : ∇ f xbar = 0 := gradient_eq_zero_of_mem_argMinSet hxbar_min
  have h1 := strongConvexOn_inner_gradient_le hf_diff hf_sc x xbar
  have h2 := strongConvexOn_inner_gradient_le hf_diff hf_sc xbar x
  rw [hgrad_xbar, inner_zero_left, add_zero] at h2
  rw [norm_sub_rev xbar x] at h1
  have hsum : μ * ‖x - xbar‖ ^ 2 ≤ ⟪∇ f x, x - xbar⟫_ℝ := by
    rw [← neg_sub x xbar, inner_neg_right] at h1
    linarith
  have hcs : ⟪∇ f x, x - xbar⟫_ℝ ≤ ‖∇ f x‖ * ‖x - xbar‖ := real_inner_le_norm _ _
  rcases eq_or_lt_of_le (norm_nonneg (x - xbar)) with hzero | hpos
  · rw [← hzero, mul_zero]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by nlinarith [hsum, hcs]) hpos

/-- Any two global minimizers in `argMinSet f` attain the same objective value. -/
theorem remark6_argMinSet_const_val {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar yStar : EuclideanSpace ℝ (Fin n)} (hx : xStar ∈ argMinSet f) (hy : yStar ∈ argMinSet f) :
    f xStar = f yStar :=
  le_antisymm (hx (Set.mem_univ yStar)) (hy (Set.mem_univ xStar))

end ErrorBound

/-! ### Section 4: R-Linear Convergence -/

section RLinearConvergence

variable {n : ℕ}

/-- **R-linear convergence**: for a convex differentiable objective satisfying a global error bound
and Lipschitz gradient on a set `Θ` containing `sublevelSet f (x 0)`, any valid trajectory with
`0 < δ`, `σ < 1`, bounded stepsizes `α k ≤ αbar`, and nonvanishing gradients satisfies both the
geometric bound `f (x k) - f xStar ≤ θ ^ k * (f (x 0) - f xStar)` for some `θ ∈ (0, 1)` and
`Optimization.ConvergesRLinearlyTo (fun k ↦ f (x k)) (f xStar)`. -/
theorem theorem5_4 (variant : SMCGVariant) {cfg : SMCGDirParams} (hcfg : cfg.IsValid)
    {δ σ L αbar κ : ℝ} (hδ : 0 < δ) (hσ : σ < 1)
    {Θ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x d : ℕ → EuclideanSpace ℝ (Fin n)}
    {α tSeq : ℕ → ℝ} {counters : ℕ → SMCGAlgCounters}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hsub : Optimization.sublevelSet f (x 0) ⊆ Θ)
    (hf_diff : Differentiable ℝ f)
    (hf_conv : ConvexOn ℝ Set.univ f)
    (hL : 0 < L)
    (hlip : ∀ u ∈ Θ, ∀ v ∈ Θ, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hxStar : xStar ∈ argMinSet f)
    (hαbar : 0 < αbar)
    (hα_le : ∀ k, α k ≤ αbar)
    (hgeb : HasGlobalErrorBound f κ)
    (htraj : IsSMCGPRTraj variant cfg δ σ f x d α tSeq counters)
    (hg : ∀ k, ∇ f (x k) ≠ 0) :
    (∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, f (x k) - f xStar ≤ θ ^ k * (f (x 0) - f xStar)) ∧
      Optimization.ConvergesRLinearlyTo (fun k ↦ f (x k)) (f xStar) := by
  have htraj_raw := (isSMCGPRTraj_iff).mp htraj
  obtain ⟨_, _, hstep, hwolfe, _, _, _⟩ := htraj_raw
  obtain ⟨hf_le_C, _, hx_sub⟩ := isSMCGPRTraj_sublevel hcfg.toIsValidWeak hδ.le htraj
  have hstrict := isSMCGPRTraj_strict_descent hcfg htraj hg
  obtain ⟨hf_succ_lt_C, hf_succ_lt_C_succ, hC_strict, hC1_le_C0, _⟩ :=
    lemma5_1_strict_antitone hδ (fun k ↦ (hwolfe k).pos) hstep hstrict
      (fun k ↦ (hwolfe k).satisfiesZHArmijo)
  have hlip_step : ∀ k, ‖∇ f (x (k + 1)) - ∇ f (x k)‖ ≤ L * ‖x (k + 1) - x k‖ := fun k ↦
    hlip (x (k + 1)) (hsub (hx_sub (k + 1))) (x k) (hsub (hx_sub k))
  have hdir_norm := smcg_dir_norm_le hcfg.toIsValidWeak htraj hlip_step
  have harm_dec := smcg_armijo_decrease_step hcfg hδ hσ hL htraj hg hlip_step
  set l : ℕ := zhWindow n
  set fSeq : ℕ → ℝ := fun j ↦ f (x j)
  set C : ℕ → ℝ := zhC l fSeq
  set Q : ℕ → ℝ := zhQ l fSeq
  set c₁ : ℝ := smcgC₁ cfg.ξ₂ cfg.ξ₃
  set c₂ : ℝ := smcgC₂ cfg.ξ₁ L
  set β : ℝ := δ * (1 - σ) * c₁ ^ 2 / (L * c₂ ^ 2)
  have hc1_pos : 0 < c₁ := smcgC₁_pos hcfg.toIsValidWeak.ξ₂_pos hcfg.ξ₃_lt_one
  have hc2_pos : 0 < c₂ := smcgC₂_pos cfg.ξ₁ L
  have hβ_pos : 0 < β := by dsimp [β]; positivity
  set M : ℝ := 1 + ((l : ℝ) + 1) / (1 - (0.999 : ℝ))
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hfx_gt : ∀ k, f xStar < f (x k) := fun k ↦ by
    have hle : f xStar ≤ f (x k) := hxStar (Set.mem_univ (x k))
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hk_min : x k ∈ argMinSet f := by
      rw [mem_argMinSet_iff]
      intro y _
      exact heq ▸ hxStar (Set.mem_univ y)
    exact hg k (gradient_eq_zero_of_mem_argMinSet hk_min)
  have hC_gt : ∀ k, f xStar < C k := fun k ↦ (hfx_gt k).trans_le (hf_le_C k)
  have hκ : 0 < κ := hgeb.1
  have hgeb_proj := (hasGlobalErrorBound_iff_metricProj hf_diff.continuous
    (convex_argMinSet hf_conv)).mp hgeb
  have hK_bound : ∃ K > (0 : ℝ), ∀ k, f (x (k + 1)) - f xStar ≤ K * ‖∇ f (x k)‖ ^ 2 := by
    refine ⟨(1 + L * αbar * c₂) ^ 2 / κ, by positivity, fun k ↦ ?_⟩
    set xbar := Optimization.metricProj (argMinSet f) (x (k + 1))
    have hxbar_min : xbar ∈ argMinSet f :=
      hasGlobalErrorBound_metricProj_mem hf_diff.continuous hf_conv hgeb (x (k + 1))
    have hval_eq : f xbar = f xStar := remark6_argMinSet_const_val hxbar_min hxStar
    have hconv_step := convexOn_inner_gradient_le hf_diff hf_conv (x (k + 1)) xbar
    have hsub_le : f (x (k + 1)) - f xStar ≤ ⟪∇ f (x (k + 1)), x (k + 1) - xbar⟫_ℝ := by
      rw [← hval_eq]
      rw [← neg_sub (x (k + 1)) xbar, inner_neg_right] at hconv_step
      linarith
    have hcs : ⟪∇ f (x (k + 1)), x (k + 1) - xbar⟫_ℝ ≤
        ‖∇ f (x (k + 1))‖ * ‖x (k + 1) - xbar‖ := real_inner_le_norm _ _
    have hgeb_k : ‖x (k + 1) - xbar‖ ≤ ‖∇ f (x (k + 1))‖ / κ :=
      (le_div_iff₀' hgeb_proj.1).mpr (hgeb_proj.2.2 (x (k + 1)))
    have hquad_k1 : f (x (k + 1)) - f xStar ≤ ‖∇ f (x (k + 1))‖ ^ 2 / κ := by
      have h1 : ‖∇ f (x (k + 1))‖ * ‖x (k + 1) - xbar‖ ≤
          ‖∇ f (x (k + 1))‖ * (‖∇ f (x (k + 1))‖ / κ) :=
        mul_le_mul_of_nonneg_left hgeb_k (norm_nonneg _)
      have h2 : ‖∇ f (x (k + 1))‖ * (‖∇ f (x (k + 1))‖ / κ) = ‖∇ f (x (k + 1))‖ ^ 2 / κ := by
        ring
      linarith
    have hgrad_step : ‖∇ f (x (k + 1))‖ ≤ (1 + L * αbar * c₂) * ‖∇ f (x k)‖ := by
      have htri : ‖∇ f (x (k + 1))‖ ≤ ‖∇ f (x (k + 1)) - ∇ f (x k)‖ + ‖∇ f (x k)‖ := by
        simpa [sub_add_cancel] using norm_add_le (∇ f (x (k + 1)) - ∇ f (x k)) (∇ f (x k))
      have hstep_norm : ‖x (k + 1) - x k‖ ≤ αbar * (c₂ * ‖∇ f (x k)‖) := by
        rw [hstep k, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hwolfe k).pos.le]
        exact mul_le_mul (hα_le k) (hdir_norm k) (norm_nonneg _) hαbar.le
      calc ‖∇ f (x (k + 1))‖
          ≤ L * ‖x (k + 1) - x k‖ + ‖∇ f (x k)‖ := by linarith [hlip_step k]
        _ ≤ L * (αbar * (c₂ * ‖∇ f (x k)‖)) + ‖∇ f (x k)‖ := by
            gcongr
        _ = (1 + L * αbar * c₂) * ‖∇ f (x k)‖ := by ring
    have hgrad_sq : ‖∇ f (x (k + 1))‖ ^ 2 ≤ (1 + L * αbar * c₂) ^ 2 * ‖∇ f (x k)‖ ^ 2 := by
      have hpow := pow_le_pow_left₀ (norm_nonneg _) hgrad_step 2
      simpa [mul_pow] using hpow
    calc f (x (k + 1)) - f xStar
        ≤ ‖∇ f (x (k + 1))‖ ^ 2 / κ := hquad_k1
      _ ≤ ((1 + L * αbar * c₂) ^ 2 * ‖∇ f (x k)‖ ^ 2) / κ :=
          div_le_div_of_nonneg_right hgrad_sq hgeb.1.le
      _ = ((1 + L * αbar * c₂) ^ 2 / κ) * ‖∇ f (x k)‖ ^ 2 := by ring
  obtain ⟨K, hK_pos, hK⟩ := hK_bound
  let ρ : ℕ → ℝ := fun k ↦ (C (k + 1) - f xStar) / (C k - f xStar)
  have hρ_Ioo : ∀ k, 1 ≤ k → ρ k ∈ Set.Ioo (0 : ℝ) 1 := fun k hk ↦ by
    have hnum_pos : 0 < C (k + 1) - f xStar := sub_pos.mpr (hC_gt (k + 1))
    have hden_pos : 0 < C k - f xStar := sub_pos.mpr (hC_gt k)
    exact ⟨div_pos hnum_pos hden_pos, (div_lt_one hden_pos).mpr
      (sub_lt_sub_right (hC_strict k hk) (f xStar))⟩
  have hθ₂_ex : ∃ θ₂ ∈ Set.Ioo (0 : ℝ) 1, ∀ k, 1 ≤ k → ρ k ≤ θ₂ := by
    by_contra hno
    have hex : ∀ N : ℕ, ∃ k ≥ max 1 N, 1 - 1 / ((N : ℝ) + 2) < ρ k := by
      intro N
      by_contra hnone
      push Not at hnone
      obtain ⟨b, hb1, hb⟩ := exists_lt_one_bound_finset (Finset.Ico 1 (max 1 N))
        (fun k hk ↦ (hρ_Ioo k (Finset.mem_Ico.mp hk).1).2)
      let θ₂ : ℝ := max (1 / 2) (max b (1 - 1 / ((N : ℝ) + 2)))
      have hθ₂_mem : θ₂ ∈ Set.Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
          max_lt (by norm_num) (max_lt hb1 ?_)⟩
        have hpos : (0 : ℝ) < 1 / ((N : ℝ) + 2) := by positivity
        linarith
      refine hno ⟨θ₂, hθ₂_mem, fun k hk1 ↦ ?_⟩
      by_cases hlt : k < max 1 N
      · exact (hb k (Finset.mem_Ico.mpr ⟨hk1, hlt⟩)).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      · exact (hnone k (le_of_not_gt hlt)).trans
          ((le_max_right _ _).trans (le_max_right _ _))
    let φ : ℕ → ℕ := Nat.rec (Classical.choose (hex 1))
      (fun j prev ↦ Classical.choose (hex (max (prev + 1) (j + 2))))
    have hφ1 : ∀ j, 1 ≤ φ j := by
      intro j
      cases j with
      | zero => exact (le_max_left 1 1).trans (Classical.choose_spec (hex 1)).1
      | succ j =>
        exact (le_max_left 1 _).trans
          (Classical.choose_spec (hex (max (φ j + 1) (j + 2)))).1
    have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦ by
      have hspec := (Classical.choose_spec (hex (max (φ j + 1) (j + 2)))).1
      exact (le_max_left (φ j + 1) (j + 2)).trans ((le_max_right 1 _).trans hspec)
    have hφ_lb : ∀ j : ℕ, 1 - 1 / ((j : ℝ) + 3) < ρ (φ j) := fun j ↦ by
      cases j with
      | zero =>
        have h0 := (Classical.choose_spec (hex 1)).2
        dsimp only [φ]
        norm_num at h0 ⊢
        exact h0
      | succ j =>
        have hspec := (Classical.choose_spec (hex (max (φ j + 1) (j + 2)))).2
        have hj : (j + 2 : ℝ) ≤ (max (φ j + 1) (j + 2) : ℕ) := by
          exact_mod_cast le_max_right (φ j + 1) (j + 2)
        have hdiv : 1 / (((max (φ j + 1) (j + 2) : ℕ) : ℝ) + 2) ≤
            1 / (((j + 1 : ℕ) : ℝ) + 3) := by
          apply one_div_le_one_div_of_le (by positivity)
          push_cast at hj ⊢
          linarith
        linarith
    have hlim_lb : Tendsto (fun j : ℕ ↦ 1 - 1 / ((j : ℝ) + 3)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun j : ℕ ↦ 1 / ((j : ℝ) + 3)) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (3 : ℝ))))
      simpa using tendsto_const_nhds.sub hinv
    have hρ_lim : Tendsto (fun j ↦ ρ (φ j)) atTop (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_lb tendsto_const_nhds
        (fun j ↦ (hφ_lb j).le) (fun j ↦ (hρ_Ioo (φ j) (hφ1 j)).2.le)
    let qSeq : ℕ → ℝ := fun j ↦ 1 / Q (φ j + 1)
    have hq_mem : ∀ j, qSeq j ∈ Set.Icc (1 / M) 1 := fun j ↦ by
      have hQ1 : 1 ≤ Q (φ j + 1) := zhQ_ge_one l fSeq (φ j + 1)
      have hQM : Q (φ j + 1) ≤ M := zhQ_upper_bound (zhWindow_pos n) fSeq (φ j + 1)
      exact ⟨one_div_le_one_div_of_le (by positivity) hQM,
        (div_le_one (lt_of_lt_of_le zero_lt_one hQ1)).mpr hQ1⟩
    obtain ⟨r₁, hr₁_mem, ψ, hψ_strict, hq_lim⟩ :=
      isCompact_Icc.tendsto_subseq (fun j ↦ hq_mem j)
    have hr₁_pos : 0 < r₁ := lt_of_lt_of_le (one_div_pos.mpr hM_pos) hr₁_mem.1
    let kSub : ℕ → ℕ := fun i ↦ φ (ψ i)
    have hkSub1 : ∀ i, 1 ≤ kSub i := fun i ↦ hφ1 (ψ i)
    have hρ_sub_lim : Tendsto (fun i ↦ ρ (kSub i)) atTop (𝓝 1) :=
      hρ_lim.comp hψ_strict.tendsto_atTop
    have hratio_eq : ∀ i, (f (x (kSub i + 1)) - f xStar) / (C (kSub i) - f xStar) =
        1 + (ρ (kSub i) - 1) / (1 / Q (kSub i + 1)) := fun i ↦ by
      set k := kSub i
      have hk1 : 1 ≤ k := hkSub1 i
      have hQ_pos : 0 < Q (k + 1) := lt_of_lt_of_le zero_lt_one (zhQ_ge_one l fSeq (k + 1))
      have hden_pos : 0 < C k - f xStar := sub_pos.mpr (hC_gt k)
      have hC_rel : C (k + 1) - C k = (f (x (k + 1)) - C k) / Q (k + 1) := by
        have hC_eq := zhC_succ_of_pos l fSeq hk1
        have hQ_eq := zhQ_succ_of_pos l fSeq hk1
        have hηQ : zhEta l k (zhC l fSeq k) (fSeq (k + 1)) * zhQ l fSeq k =
            zhQ l fSeq (k + 1) - 1 := by linarith
        dsimp only [C, Q, fSeq] at hC_eq hηQ hQ_pos ⊢
        rw [hC_eq, hηQ, div_sub' hQ_pos.ne']
        congr 1
        ring
      have hq_ne : 1 / Q (k + 1) ≠ 0 := (one_div_pos.mpr hQ_pos).ne'
      dsimp only [ρ]
      field_simp [hden_pos.ne', hq_ne]
      linarith [show Q (k + 1) * (C (k + 1) - C k) = f (x (k + 1)) - C k by
        rw [hC_rel]; field_simp [hQ_pos.ne']]
    have hratio_lim_one : Tendsto
        (fun i ↦ (f (x (kSub i + 1)) - f xStar) / (C (kSub i) - f xStar)) atTop (𝓝 1) := by
      have hlim_rhs : Tendsto (fun i ↦ 1 + (ρ (kSub i) - 1) / (1 / Q (kSub i + 1)))
          atTop (𝓝 (1 + (1 - 1) / r₁)) :=
        tendsto_const_nhds.add ((hρ_sub_lim.sub tendsto_const_nhds).div hq_lim hr₁_pos.ne')
      simp only [sub_self, zero_div, add_zero] at hlim_rhs
      exact hlim_rhs.congr fun i ↦ (hratio_eq i).symm
    have hgrad_ratio_lim_zero : Tendsto
        (fun i ↦ β * ‖∇ f (x (kSub i))‖ ^ 2 / (C (kSub i) - f xStar)) atTop (𝓝 0) := by
      have hle : ∀ i, β * ‖∇ f (x (kSub i))‖ ^ 2 / (C (kSub i) - f xStar) ≤
          1 - (f (x (kSub i + 1)) - f xStar) / (C (kSub i) - f xStar) := fun i ↦ by
        have hden_pos : 0 < C (kSub i) - f xStar := sub_pos.mpr (hC_gt (kSub i))
        have harm_i : f (x (kSub i + 1)) - f xStar ≤
            (C (kSub i) - f xStar) - β * ‖∇ f (x (kSub i))‖ ^ 2 := by
          dsimp only [C, fSeq, β, c₁, c₂] at harm_dec ⊢
          linarith [harm_dec (kSub i)]
        rw [le_sub_iff_add_le, ← add_div, div_le_one hden_pos]
        linarith
      have hlim_one_sub : Tendsto
          (fun i ↦ 1 - (f (x (kSub i + 1)) - f xStar) / (C (kSub i) - f xStar))
          atTop (𝓝 (1 - 1)) := tendsto_const_nhds.sub hratio_lim_one
      rw [sub_self] at hlim_one_sub
      exact squeeze_zero (fun i ↦ div_nonneg (by positivity) (sub_pos.mpr (hC_gt (kSub i))).le)
        hle hlim_one_sub
    have hratio_lim_zero : Tendsto
        (fun i ↦ (f (x (kSub i + 1)) - f xStar) / (C (kSub i) - f xStar)) atTop (𝓝 0) := by
      have hle : ∀ i, (f (x (kSub i + 1)) - f xStar) / (C (kSub i) - f xStar) ≤
          (K / β) * (β * ‖∇ f (x (kSub i))‖ ^ 2 / (C (kSub i) - f xStar)) := fun i ↦ by
        have hden_pos : 0 < C (kSub i) - f xStar := sub_pos.mpr (hC_gt (kSub i))
        have h1 : f (x (kSub i + 1)) - f xStar ≤ K * ‖∇ f (x (kSub i))‖ ^ 2 := hK (kSub i)
        have hid : (K / β) * (β * ‖∇ f (x (kSub i))‖ ^ 2 / (C (kSub i) - f xStar)) =
            (K * ‖∇ f (x (kSub i))‖ ^ 2) / (C (kSub i) - f xStar) := by
          field_simp [hβ_pos.ne']
        rw [hid]
        exact div_le_div_of_nonneg_right h1 hden_pos.le
      have hlim_K : Tendsto
          (fun i ↦ (K / β) * (β * ‖∇ f (x (kSub i))‖ ^ 2 / (C (kSub i) - f xStar)))
          atTop (𝓝 0) := by
        simpa using hgrad_ratio_lim_zero.const_mul (K / β)
      exact squeeze_zero (fun i ↦ div_nonneg (sub_pos.mpr (hfx_gt (kSub i + 1))).le
        (sub_pos.mpr (hC_gt (kSub i))).le) hle hlim_K
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hratio_lim_zero hratio_lim_one
    norm_num at h01
  obtain ⟨θ₂, hθ₂, hρ_le⟩ := hθ₂_ex
  have hC_decay : ∀ m : ℕ, C (m + 1) - f xStar ≤ θ₂ ^ m * (C 1 - f xStar) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      have hden_pos : 0 < C (m + 1) - f xStar := sub_pos.mpr (hC_gt (m + 1))
      have hstep_m : C (m + 2) - f xStar ≤ θ₂ * (C (m + 1) - f xStar) :=
        (div_le_iff₀ hden_pos).mp (hρ_le (m + 1) hm1)
      calc C (m + 2) - f xStar ≤ θ₂ * (C (m + 1) - f xStar) := hstep_m
        _ ≤ θ₂ * (θ₂ ^ m * (C 1 - f xStar)) := mul_le_mul_of_nonneg_left ih hθ₂.1.le
        _ = θ₂ ^ (m + 1) * (C 1 - f xStar) := by rw [pow_succ']; ring
  let r₀ : ℝ := (f (x 1) - f xStar) / (f (x 0) - f xStar)
  have hr₀_mem : r₀ ∈ Set.Ioo (0 : ℝ) 1 := by
    have h0_pos : 0 < f (x 0) - f xStar := sub_pos.mpr (hfx_gt 0)
    have h1_pos : 0 < f (x 1) - f xStar := sub_pos.mpr (hfx_gt 1)
    have hf1_lt_f0 : f (x 1) < f (x 0) := by
      have h := hf_succ_lt_C 0
      simpa [C, fSeq, zhC_zero] using h
    exact ⟨div_pos h1_pos h0_pos, (div_lt_one h0_pos).mpr (sub_lt_sub_right hf1_lt_f0 _)⟩
  let θ : ℝ := max r₀ (Real.sqrt θ₂)
  have hsqrt_mem : Real.sqrt θ₂ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.sqrt_pos.mpr hθ₂.1, by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hθ₂.1.le hθ₂.2⟩
  have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le hr₀_mem.1 (le_max_left _ _), max_lt hr₀_mem.2 hsqrt_mem.2⟩
  have hgeom : ∀ k : ℕ, f (x k) - f xStar ≤ θ ^ k * (f (x 0) - f xStar) := by
    intro k
    have h0_pos : 0 < f (x 0) - f xStar := sub_pos.mpr (hfx_gt 0)
    rcases k with _ | k
    · simp
    · rcases k with _ | m
      · have hle : r₀ ≤ θ := le_max_left _ _
        have hmul := mul_le_mul_of_nonneg_right hle h0_pos.le
        have hid : r₀ * (f (x 0) - f xStar) = f (x 1) - f xStar := by
          dsimp [r₀]; field_simp [h0_pos.ne']
        simpa [pow_one, hid] using hmul
      · have hC1_le_f0 : C 1 - f xStar ≤ f (x 0) - f xStar := by
          have h0 : C 0 = f (x 0) := zhC_zero l fSeq
          linarith [hC1_le_C0]
        have hpow_le : θ₂ ^ (m + 1) ≤ (Real.sqrt θ₂) ^ (m + 2) := by
          have hsq : Real.sqrt θ₂ ^ 2 = θ₂ := Real.sq_sqrt hθ₂.1.le
          have h1 : θ₂ ^ (m + 1) = (Real.sqrt θ₂) ^ (m + 2) * (Real.sqrt θ₂) ^ m := by
            conv_lhs => rw [← hsq]
            rw [← pow_mul, show 2 * (m + 1) = (m + 2) + m by omega, pow_add]
          have hm_le : (Real.sqrt θ₂) ^ m ≤ 1 := pow_le_one₀ hsqrt_mem.1.le hsqrt_mem.2.le
          rw [h1]
          exact mul_le_of_le_one_right (pow_nonneg hsqrt_mem.1.le _) hm_le
        have hθ_pow : θ₂ ^ (m + 1) ≤ θ ^ (m + 2) :=
          hpow_le.trans (pow_le_pow_left₀ hsqrt_mem.1.le (le_max_right _ _) (m + 2))
        have hstep1 : f (x (m + 2)) - f xStar ≤ C (m + 2) - f xStar :=
          sub_le_sub_right (hf_le_C (m + 2)) _
        have hstep2 : C (m + 2) - f xStar ≤ θ₂ ^ (m + 1) * (C 1 - f xStar) := hC_decay (m + 1)
        have hstep3 : θ₂ ^ (m + 1) * (C 1 - f xStar) ≤ θ ^ (m + 2) * (f (x 0) - f xStar) :=
          mul_le_mul hθ_pow hC1_le_f0 (sub_pos.mpr (hC_gt 1)).le
            (pow_nonneg hθ_mem.1.le _)
        exact hstep1.trans (hstep2.trans hstep3)
  refine ⟨⟨θ, hθ_mem, hgeom⟩, ?_⟩
  refine Optimization.convergesRLinearlyTo_of_eventually_le hθ_mem.1 hθ_mem.2
    (C := f (x 0) - f xStar) (Eventually.of_forall fun k ↦ ?_)
  rw [Real.dist_eq, abs_of_nonneg (sub_pos.mpr (hfx_gt k)).le]
  linarith [hgeom k]

end RLinearConvergence

/-! ### Section 5: Non-Collinear Case 1 and Joint Trajectory Witnesses -/

section Witness

open scoped Matrix MatrixOrder in
/-- Concrete non-collinear Case 1 witness on `EuclideanSpace ℝ (Fin 2)` under the numerical
parameter tuple `cfg`: verifies non-collinearity `¬ CondCollinearGradStep`, well-conditioned secant
bounds, non-quadratic model activation, Case 1 dispatch for both `.pr1` and `.pr2`, and untruncated
global minimality on `subspaceB` for both `selfScaledDir` and `euclidScaledDir`. -/
theorem smcgDir_case1_subspace_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let e₀ : E := EuclideanSpace.single 0 1; let e₁ : E := EuclideanSpace.single 1 1
    let gCurr : E := e₀ + e₁; let sPrev : E := e₀; let yPrev : E := (4 : ℝ) • e₀
    let gPrev : E := (-3 : ℝ) • e₀ + e₁; let dPrev : E := e₀
    let fPrev : ℝ := 3 / 2; let fCurr : ℝ := 0; let tPrev : ℝ := 1
    let cfg : SMCGDirParams :=
      { p := 3, ξ₁ := 1e-7, ξ₂ := 1.25e4, ξ₃ := 1e-5, ξ₄ := 1e-9, ξ₅ := 1e-11,
        quadC₁ := 1e-4, quadC₂ := 0.08, γ := 1e-5, maxRestart := 100, minQuad := 10 }
    let c : SMCGAlgCounters := { iterRestart := 0, numgrad := 0, iterQuad := 0, isnotgra := 0 }
    let tCurr := yuanRatio fPrev fCurr gCurr sPrev yPrev
    let σ₁ := sigmaOne cfg.p fPrev fCurr gCurr sPrev yPrev
    let σ₂ := sigmaTwo cfg.p fPrev fCurr gCurr sPrev yPrev
    let T := selfScaledScaleFactor cfg.p fPrev fCurr gCurr sPrev yPrev
    let coeffs := quadSubspaceCoeffs gCurr sPrev yPrev
    let u₁ : Fin 2 → ℝ := T • ![coeffs.1, coeffs.2]
    let lam := euclidScaledLambda cfg.p fPrev fCurr gCurr sPrev yPrev
    let Δbar := euclidScaledDeltaWith lam gCurr sPrev yPrev
    let μ := (⟪gCurr, yPrev⟫_ℝ * ⟪gCurr, sPrev⟫_ℝ - ⟪sPrev, yPrev⟫_ℝ * ‖gCurr‖ ^ 2 +
      lam * ⟪gCurr, sPrev⟫_ℝ ^ 2 - lam * ‖sPrev‖ ^ 2 * ‖gCurr‖ ^ 2) / Δbar
    let ν := (⟪gCurr, yPrev⟫_ℝ * ‖gCurr‖ ^ 2 - rhoBBCG3 gCurr sPrev yPrev * ⟪gCurr, sPrev⟫_ℝ) /
      Δbar
    let u₂ : Fin 2 → ℝ := ![μ, ν]
    ¬ CondCollinearGradStep gCurr sPrev ∧
      CondSecantWellCond sPrev yPrev cfg.ξ₁ cfg.ξ₂ ∧
      ¬ (CondQuadClose tCurr tPrev cfg.quadC₁ cfg.quadC₂ ∨
        CondQuadTheta fPrev fCurr gCurr sPrev yPrev cfg.γ ∨
        CondIllCond fPrev fCurr gPrev gCurr sPrev yPrev) ∧
      smcgDir .pr1 cfg c tCurr tPrev fPrev fCurr gPrev gCurr sPrev yPrev dPrev =
        selfScaledDir cfg.p fPrev fCurr gCurr sPrev yPrev ∧
      smcgDir .pr2 cfg c tCurr tPrev fPrev fCurr gPrev gCurr sPrev yPrev dPrev =
        euclidScaledDir cfg.p fPrev fCurr gCurr sPrev yPrev ∧
      selfScaledDir cfg.p fPrev fCurr gCurr sPrev yPrev =
        WithLp.toLp 2 (subspaceVec gCurr.ofLp sPrev.ofLp u₁) ∧
      IsMinOn (Optimization.scaledPRegObj (subspaceB gCurr sPrev yPrev)
        (subspaceB gCurr sPrev yPrev) ![‖gCurr‖ ^ 2, ⟪gCurr, sPrev⟫_ℝ] σ₁ cfg.p) Set.univ u₁ ∧
      euclidScaledDir cfg.p fPrev fCurr gCurr sPrev yPrev =
        WithLp.toLp 2 (subspaceVec gCurr.ofLp sPrev.ofLp u₂) ∧
      IsMinOn (Optimization.scaledPRegObj (subspaceB gCurr sPrev yPrev)
        (subspaceGramMat gCurr.ofLp sPrev.ofLp) ![‖gCurr‖ ^ 2, ⟪gCurr, sPrev⟫_ℝ] σ₂ cfg.p)
        Set.univ u₂ := by
  intro E e₀ e₁ gCurr sPrev yPrev gPrev dPrev fPrev fCurr tPrev cfg c tCurr σ₁ σ₂ T coeffs u₁
    lam Δbar μ ν u₂
  have he₀₀ : ⟪e₀, e₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_eq]; simp [e₀]
  have he₁₁ : ⟪e₁, e₁⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_eq]; simp [e₁]
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by
    dsimp [e₀, e₁]; rw [EuclideanSpace.inner_single_left]; simp
  have he₁₀ : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, he₀₁]
  have hs_sq : ‖sPrev‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq]; exact he₀₀
  have hs_norm : ‖sPrev‖ = 1 := by nlinarith [norm_nonneg sPrev, hs_sq]
  have hg_sq : ‖gCurr‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq, show gCurr = e₀ + e₁ from rfl, inner_add_left,
      inner_add_right, inner_add_right, he₀₀, he₁₁, he₀₁, he₁₀]; norm_num
  have hy_sq : ‖yPrev‖ ^ 2 = 16 := by
    rw [← real_inner_self_eq_norm_sq, show yPrev = (4 : ℝ) • e₀ from rfl, real_inner_smul_left,
      real_inner_smul_right, he₀₀]; norm_num
  have hgs : ⟪gCurr, sPrev⟫_ℝ = 1 := by
    rw [show gCurr = e₀ + e₁ from rfl, show sPrev = e₀ from rfl, inner_add_left, he₀₀, he₁₀]
    norm_num
  have hgy : ⟪gCurr, yPrev⟫_ℝ = 4 := by
    rw [show gCurr = e₀ + e₁ from rfl, show yPrev = (4 : ℝ) • e₀ from rfl, inner_add_left,
      real_inner_smul_right, real_inner_smul_right, he₀₀, he₁₀]; norm_num
  have hsy : ⟪sPrev, yPrev⟫_ℝ = 4 := by
    rw [show sPrev = e₀ from rfl, show yPrev = (4 : ℝ) • e₀ from rfl, real_inner_smul_right, he₀₀]
    norm_num
  have hgprev_s : ⟪gPrev, sPrev⟫_ℝ = -3 := by
    rw [show gPrev = (-3 : ℝ) • e₀ + e₁ from rfl, show sPrev = e₀ from rfl, inner_add_left,
      real_inner_smul_left, he₀₀, he₁₀]; norm_num
  have hg_ne : gCurr ≠ 0 := fun h ↦ by rw [h, norm_zero] at hg_sq; norm_num at hg_sq
  have hs_ne : sPrev ≠ 0 := fun h ↦ by rw [h, norm_zero] at hs_sq; norm_num at hs_sq
  have hsy_pos : 0 < ⟪sPrev, yPrev⟫_ℝ := by rw [hsy]; norm_num
  have hnot_col : ¬ CondCollinearGradStep gCurr sPrev := by
    rw [condCollinearGradStep_def, hg_sq, hs_sq, hgs]; norm_num
  have hsec : CondSecantWellCond sPrev yPrev cfg.ξ₁ cfg.ξ₂ := by
    rw [condSecantWellCond_def, hsy, hs_sq, hy_sq]
    refine ⟨by norm_num, ?_, ?_⟩ <;> dsimp [cfg] <;> norm_num
  have htCurr : tCurr = 1 / 4 := by
    dsimp [tCurr]; rw [yuanRatio_def, hgs, hsy]; dsimp [fPrev, fCurr]; norm_num
  have hnot_close : ¬ CondQuadClose tCurr tPrev cfg.quadC₁ cfg.quadC₂ := by
    rw [condQuadClose_def, htCurr]; dsimp [tPrev, cfg]; norm_num
  have hnot_theta : ¬ CondQuadTheta fPrev fCurr gCurr sPrev yPrev cfg.γ := by
    rw [condQuadTheta_def, quadPredRatio_def, hsy, hgs]; dsimp [fPrev, fCurr, cfg]; norm_num
  have hnot_ill : ¬ CondIllCond fPrev fCurr gPrev gCurr sPrev yPrev := by
    rw [condIllCond_def, hsy, hs_sq, hy_sq, hgprev_s, hgs]; dsimp [fPrev, fCurr]; norm_num
  have hnot_quad : ¬ (CondQuadClose tCurr tPrev cfg.quadC₁ cfg.quadC₂ ∨
      CondQuadTheta fPrev fCurr gCurr sPrev yPrev cfg.γ ∨
      CondIllCond fPrev fCurr gPrev gCurr sPrev yPrev) := by tauto
  have hnot_rest : ¬ smcgShouldRestart cfg
      (smcgStep2Counters fPrev fCurr gPrev gCurr sPrev cfg c) := by
    rw [smcgShouldRestart_def, smcgStep2Counters_def]; dsimp [c, cfg]; push Not
    refine ⟨by norm_num, fun hq ↦ ?_⟩; split_ifs at hq; norm_num at hq
  have hdir1 := smcgDir_case1_pr1 cfg c tCurr tPrev fPrev fCurr gPrev gCurr sPrev yPrev dPrev
    hnot_rest hsec hnot_quad
  have hdir2 := smcgDir_case1_pr2 cfg c tCurr tPrev fPrev fCurr gPrev gCurr sPrev yPrev dPrev
    hnot_rest hsec hnot_quad
  have hp : 2 < cfg.p := by dsimp [cfg]; norm_num
  have hpow4 : (4 : ℝ) ^ ((3 : ℝ) / 2) = 8 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have hσ₁_eq : σ₁ = 3 / 16 := by
    dsimp [σ₁]; rw [sigmaOne_def, hgs, hsy]; dsimp [cfg, fPrev, fCurr]; rw [hpow4]; norm_num
  have hσ₂_eq : σ₂ = 3 / 2 := by
    dsimp [σ₂]; rw [sigmaTwo_def, hgs, hsy, hs_norm]; dsimp [cfg, fPrev, fCurr]
    rw [Real.one_rpow]; norm_num
  have hB_eq : subspaceB gCurr sPrev yPrev = twoByTwoSym 12 4 4 := by
    rw [subspaceB_def, rhoBBCG3_def, hy_sq, hsy, hg_sq, hgy]; congr 1; norm_num
  have hE_eq : subspaceGramMat gCurr.ofLp sPrev.ofLp = twoByTwoSym 2 1 1 := by
    have hdot_gg : dotProduct gCurr.ofLp gCurr.ofLp = 2 := by
      have h := EuclideanSpace.inner_eq_star_dotProduct gCurr gCurr
      rw [star_trivial] at h; rw [← h, real_inner_self_eq_norm_sq, hg_sq]
    have hdot_gs : dotProduct gCurr.ofLp sPrev.ofLp = 1 := by
      have h := EuclideanSpace.inner_eq_star_dotProduct sPrev gCurr
      rw [star_trivial] at h; rw [← h, real_inner_comm, hgs]
    have hdot_ss : dotProduct sPrev.ofLp sPrev.ofLp = 1 := by
      have h := EuclideanSpace.inner_eq_star_dotProduct sPrev sPrev
      rw [star_trivial] at h; rw [← h, real_inner_self_eq_norm_sq, hs_sq]
    rw [subspaceGramMat_def, hdot_gg, hdot_gs, hdot_ss]
  have hqBar_le : subproblemQBar gCurr sPrev yPrev ≤ 1 := by
    rw [subproblemQBar_def, hB_eq, hg_sq, hgs,
      inv_twoByTwoSym_mulVec (by norm_num : (12 : ℝ) * 4 - 4 ^ 2 ≠ 0)]
    have hdot : dotProduct ![(2 : ℝ), 1]
        ((1 / (12 * 4 - 4 ^ 2) : ℝ) •
          ![4 * ![(2 : ℝ), 1] 0 - 4 * ![(2 : ℝ), 1] 1,
            12 * ![(2 : ℝ), 1] 1 - 4 * ![(2 : ℝ), 1] 0]) = 3 / 8 := by
      simp [dotProduct, Fin.sum_univ_two]; norm_num
    rw [hdot, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hz₁_le : radialRoot σ₁ cfg.p (subproblemQBar gCurr sPrev yPrev) ≤ 1 := by
    set qBar := subproblemQBar gCurr sPrev yPrev; set z₁ := radialRoot σ₁ cfg.p qBar
    have hσ₁_nn : 0 ≤ σ₁ := by rw [hσ₁_eq]; norm_num
    have hz₁_nn : 0 ≤ z₁ := radialRoot_nonneg hσ₁_nn hp (subproblemQBar_nonneg _ _ _)
    have hspec := radialRoot_spec hσ₁_nn hp (subproblemQBar_nonneg gCurr sPrev yPrev)
    rw [Optimization.pRegRadialFun_def] at hspec
    linarith [mul_nonneg hσ₁_nn (Real.rpow_nonneg hz₁_nn (cfg.p - 1))]
  have huntrunc₁ : σ₁ * radialRoot σ₁ cfg.p (subproblemQBar gCurr sPrev yPrev) ^ (cfg.p - 2) ≤
      1 := by
    rw [show cfg.p - 2 = 1 by dsimp [cfg]; norm_num, Real.rpow_one]
    nlinarith [hz₁_le, hσ₁_eq]
  have hmin₁ := selfScaledDir_isMinOn_subspaceB (p := cfg.p) (fPrev := fPrev) (fCurr := fCurr)
    hp hg_ne hsy_pos (by dsimp only [σ₁] at hσ₁_eq; rw [hσ₁_eq]; norm_num) huntrunc₁
  have hz₂_le : euclidScaledSecularRoot cfg.p fPrev fCurr gCurr sPrev yPrev ≤ 1 := by
    set B := subspaceB gCurr sPrev yPrev; set Gram := subspaceGramMat gCurr.ofLp sPrev.ofLp
    set z₂ := euclidScaledSecularRoot cfg.p fPrev fCurr gCurr sPrev yPrev
    have hB : B.PosDef := subspaceB_posDef hg_ne hsy_pos
    have hE : Gram.PosDef := subspaceGramMat_posDef_of_not_condCollinear hg_ne hs_ne hnot_col
    have hM_herm : ((CFC.sqrt Gram)⁻¹ * B * (CFC.sqrt Gram)⁻¹).IsHermitian :=
      Optimization.isHermitian_inv_cfcSqrt_conjugate hB.isHermitian
    have hspec := euclidScaledSecularRoot_spec (p := cfg.p) (fPrev := fPrev) (fCurr := fCurr)
      hB hE (by dsimp only [σ₂] at hσ₂_eq; rw [hσ₂_eq]; norm_num) hp hM_herm
    set μv := hM_herm.eigenvalues
    set U : Matrix (Fin 2) (Fin 2) ℝ := hM_herm.eigenvectorUnitary.1
    set c₂ : Fin 2 → ℝ := ![‖gCurr‖ ^ 2, ⟪gCurr, sPrev⟫_ℝ]
    set βv : Fin 2 → ℝ := Uᵀ.mulVec ((CFC.sqrt Gram)⁻¹.mulVec c₂)
    have hU_orth : Uᵀ * U = 1 := by
      have hstar : star U = Uᵀ := by
        simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      simpa [U, hstar] using Unitary.coe_star_mul_self hM_herm.eigenvectorUnitary
    have hM_diag : (CFC.sqrt Gram)⁻¹ * B * (CFC.sqrt Gram)⁻¹ = U * Matrix.diagonal μv * Uᵀ := by
      have hst := hM_herm.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hst
      change (CFC.sqrt Gram)⁻¹ * B * (CFC.sqrt Gram)⁻¹ = U * Matrix.diagonal μv * star U at hst
      have hstar : star U = Uᵀ := by
        simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      rwa [hstar] at hst
    have hS_pos : (CFC.sqrt Gram).PosDef :=
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Gram)).posDef_iff_isUnit.mpr
        (hE.isStrictlyPositive.isUnit_cfcSqrt Gram)
    have hS_sym : (CFC.sqrt Gram)ᵀ = CFC.sqrt Gram := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS_pos.isHermitian.eq
    have hSinv_sym : ((CFC.sqrt Gram)⁻¹)ᵀ = (CFC.sqrt Gram)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hS_sym]
    have hmulS : CFC.sqrt Gram * (CFC.sqrt Gram)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS_pos.isUnit)
    have hB_sub_pd : (B - (2 : ℝ) • Gram).PosDef := by
      have hmat : B - (2 : ℝ) • Gram = twoByTwoSym 8 2 2 := by
        rw [hB_eq, hE_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
      rw [hmat]; exact posDef_twoByTwoSym (by norm_num) (by norm_num)
    have hleft : ∀ (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ),
        dotProduct (M.mulVec u) v = dotProduct u (Mᵀ.mulVec v) := fun M u v ↦ by
      rw [dotProduct_comm, ← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec, dotProduct_comm]
    have hμ_gt_two : ∀ i : Fin 2, 2 < μv i := fun i ↦ by
      let ei : Fin 2 → ℝ := Pi.single i 1
      have hei_ne : ei ≠ 0 := fun h ↦ by have hi := congrFun h i; simp [ei] at hi
      let w : Fin 2 → ℝ := (CFC.sqrt Gram)⁻¹.mulVec (U.mulVec ei)
      have hUei_ne : U.mulVec ei ≠ 0 := fun h ↦ hei_ne <| by
        have hm := congrArg Uᵀ.mulVec h
        rwa [Matrix.mulVec_mulVec, hU_orth, Matrix.one_mulVec, Matrix.mulVec_zero] at hm
      have hw_ne : w ≠ 0 := fun h ↦ hUei_ne <| by
        have hm := congrArg (CFC.sqrt Gram).mulVec h
        rwa [Matrix.mulVec_mulVec, hmulS, Matrix.one_mulVec, Matrix.mulVec_zero] at hm
      have hpos : 0 < dotProduct w ((B - (2 : ℝ) • Gram).mulVec w) := by
        simpa using hB_sub_pd.dotProduct_mulVec_pos hw_ne
      have hSw : (CFC.sqrt Gram).mulVec w = U.mulVec ei := by
        dsimp [w]; rw [Matrix.mulVec_mulVec, hmulS, Matrix.one_mulVec]
      have hsqG : CFC.sqrt Gram * CFC.sqrt Gram = Gram :=
        CFC.sqrt_mul_sqrt_self Gram hE.posSemidef.nonneg
      have hwGw : dotProduct w (Gram.mulVec w) = 1 := by
        calc dotProduct w (Gram.mulVec w)
            = dotProduct w ((CFC.sqrt Gram * CFC.sqrt Gram).mulVec w) := by rw [hsqG]
          _ = dotProduct w ((CFC.sqrt Gram).mulVec (U.mulVec ei)) := by
              rw [← Matrix.mulVec_mulVec, hSw]
          _ = dotProduct (U.mulVec ei) (U.mulVec ei) := by
              rw [dotProduct_comm, hleft, hS_sym, hSw]
          _ = dotProduct ei ei := by
              rw [hleft U, Matrix.mulVec_mulVec, hU_orth, Matrix.one_mulVec]
          _ = 1 := by fin_cases i <;> simp [ei, dotProduct, Fin.sum_univ_two]
      have hwBw : dotProduct w (B.mulVec w) = μv i := by
        have h1 : dotProduct (U.mulVec ei)
            (((CFC.sqrt Gram)⁻¹ * B * (CFC.sqrt Gram)⁻¹).mulVec (U.mulVec ei)) =
            dotProduct w (B.mulVec w) := by
          dsimp [w]
          rw [Matrix.mul_assoc ((CFC.sqrt Gram)⁻¹) B, ← Matrix.mulVec_mulVec,
            dotProduct_comm (U.mulVec ei), hleft (CFC.sqrt Gram)⁻¹, hSinv_sym,
            dotProduct_comm, ← Matrix.mulVec_mulVec]
        have hmatU : Uᵀ * (U * Matrix.diagonal μv * Uᵀ) * U = Matrix.diagonal μv := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᵀ U, hU_orth, Matrix.one_mul, Matrix.mul_one]
        have h2 : dotProduct (U.mulVec ei)
            (((CFC.sqrt Gram)⁻¹ * B * (CFC.sqrt Gram)⁻¹).mulVec (U.mulVec ei)) = μv i := by
          rw [hM_diag, hleft U, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hmatU]
          fin_cases i <;> simp [ei, dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two]
        linarith
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        hwBw, hwGw] at hpos; linarith
    have hβ_sq : ∑ i : Fin 2, (βv i) ^ 2 = 2 := by
      have horth : dotProduct βv βv =
          dotProduct ((CFC.sqrt Gram)⁻¹.mulVec c₂) ((CFC.sqrt Gram)⁻¹.mulVec c₂) := by
        dsimp [βv]
        rw [hleft Uᵀ, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
          mul_eq_one_comm.mp hU_orth, Matrix.one_mulVec]
      have hsqG : CFC.sqrt Gram * CFC.sqrt Gram = Gram :=
        CFC.sqrt_mul_sqrt_self Gram hE.posSemidef.nonneg
      have hSinv_sq : (CFC.sqrt Gram)⁻¹ * (CFC.sqrt Gram)⁻¹ = Gram⁻¹ :=
        (Matrix.inv_eq_right_inv <| by
          set S := CFC.sqrt Gram
          calc Gram * (S⁻¹ * S⁻¹)
              = (S * S) * (S⁻¹ * S⁻¹) := by rw [← hsqG]
            _ = S * (S * S⁻¹) * S⁻¹ := by simp [Matrix.mul_assoc]
            _ = 1 := by rw [hmulS, Matrix.mul_one, hmulS]).symm
      have hcG : dotProduct ((CFC.sqrt Gram)⁻¹.mulVec c₂) ((CFC.sqrt Gram)⁻¹.mulVec c₂) =
          dotProduct c₂ (Gram⁻¹.mulVec c₂) := by
        rw [hleft (CFC.sqrt Gram)⁻¹, hSinv_sym, Matrix.mulVec_mulVec, hSinv_sq]
      have hval : dotProduct c₂ (Gram⁻¹.mulVec c₂) = 2 := by
        dsimp [c₂]; rw [hE_eq, hg_sq, hgs,
          inv_twoByTwoSym_mulVec (by norm_num : (2 : ℝ) * 1 - 1 ^ 2 ≠ 0)]
        simp [dotProduct, Fin.sum_univ_two]; norm_num
      rw [show (∑ i : Fin 2, (βv i) ^ 2) = dotProduct βv βv by simp [dotProduct, sq],
        horth, hcG, hval]
    have hφ1_neg : Optimization.pRegSecularFun μv βv σ₂ cfg.p 1 < 0 := by
      rw [Optimization.pRegSecularFun_def, show cfg.p - 2 = 1 by dsimp [cfg]; norm_num,
        Real.one_rpow, mul_one]
      have hterm_le : ∀ i : Fin 2, (βv i) ^ 2 / (μv i + σ₂) ^ 2 ≤ (βv i) ^ 2 / 4 := fun i ↦ by
        have hμi : 2 < μv i := hμ_gt_two i
        have hσ₂_pos : 0 < σ₂ := by rw [hσ₂_eq]; norm_num
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by nlinarith)
      have hsum_le : ∑ i : Fin 2, (βv i) ^ 2 / (μv i + σ₂) ^ 2 ≤ 1 / 2 := by
        calc ∑ i : Fin 2, (βv i) ^ 2 / (μv i + σ₂) ^ 2
            ≤ ∑ i : Fin 2, (βv i) ^ 2 / 4 := Finset.sum_le_sum fun i _ ↦ hterm_le i
          _ = (∑ i : Fin 2, (βv i) ^ 2) / 4 := by rw [Finset.sum_div]
          _ = 1 / 2 := by rw [hβ_sq]; norm_num
      linarith
    by_contra hgt; push Not at hgt
    have hσ₂_nn : 0 ≤ σ₂ := by rw [hσ₂_eq]; norm_num
    have hanti := Optimization.strictAntiOn_pRegSecularFun
      (fun i ↦ lt_trans (by norm_num) (hμ_gt_two i)) βv hσ₂_nn hp
    have hlt := hanti (by norm_num : (1 : ℝ) ∈ Set.Ici 0) (le_trans zero_le_one hgt.le) hgt
    have hspec' : Optimization.pRegSecularFun μv βv σ₂ cfg.p z₂ = 0 := hspec
    linarith [hlt, hφ1_neg, hspec']
  have huntrunc₂ : σ₂ * euclidScaledSecularRoot cfg.p fPrev fCurr gCurr sPrev yPrev ^ (cfg.p - 2) ≤
      ‖yPrev‖ ^ 2 / ⟪sPrev, yPrev⟫_ℝ := by
    rw [show cfg.p - 2 = 1 by dsimp [cfg]; norm_num, Real.rpow_one, hy_sq, hsy]
    nlinarith [hz₂_le, hσ₂_eq]
  have hmin₂ := euclidScaledDir_isMinOn_subspaceB (p := cfg.p) (fPrev := fPrev) (fCurr := fCurr)
    hp hg_ne hs_ne hsy_pos hnot_col (by dsimp only [σ₂] at hσ₂_eq; rw [hσ₂_eq]; norm_num) huntrunc₂
  exact ⟨hnot_col, hsec, hnot_quad, hdir1, hdir2, hmin₁.1, hmin₁.2.1, hmin₂.1, hmin₂.2.1⟩

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` instantiating the numerical-experiment
parameter tuple on `f z = (1 / 2) * ‖z‖ ^ 2`: proves parameter validity, `1`-strong convexity,
global error bound `1`, full `IsSMCGPRTraj` trajectories for both `.pr1` and `.pr2`, failure of the
`k = 0` strict ratio inequality `(C 1 - f 0) / (C 0 - f 0) < 1`, and both convergence
conclusions. -/
theorem smcgPR_joint_witness_and_eq5_6_disproof :
    let E := EuclideanSpace ℝ (Fin 2)
    let f : E → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let e₀ : E := EuclideanSpace.single 0 1
    let x : ℕ → E := fun k ↦ ((1 / 2 : ℝ) ^ k) • e₀
    let d : ℕ → E := fun k ↦ -∇ f (x k)
    let α : ℕ → ℝ := fun _ ↦ 1 / 2; let tSeq : ℕ → ℝ := fun _ ↦ 0
    let cfg : SMCGDirParams :=
      { p := 3, ξ₁ := 1e-7, ξ₂ := 1.25e4, ξ₃ := 1e-5, ξ₄ := 1e-9, ξ₅ := 1e-11,
        quadC₁ := 1e-4, quadC₂ := 0.08, γ := 1e-5, maxRestart := 100, minQuad := 10 }
    let counters : ℕ → SMCGAlgCounters :=
      Nat.rec { iterRestart := 0, numgrad := 0, iterQuad := 0, isnotgra := 0 }
        (fun k c ↦ smcgStepCounters (f (x k)) (f (x (k + 1))) (∇ f (x k)) (∇ f (x (k + 1)))
          (x (k + 1) - x k) (∇ f (x (k + 1)) - ∇ f (x k)) cfg c)
    cfg.IsValid ∧
      StrongConvexOn Set.univ 1 f ∧
      HasGlobalErrorBound f 1 ∧
      (0 : E) ∈ argMinSet f ∧
      (∀ k, ∇ f (x k) ≠ 0) ∧
      IsSMCGPRTraj .pr1 cfg (1 / 4) (3 / 4) f x d α tSeq counters ∧
      IsSMCGPRTraj .pr2 cfg (1 / 4) (3 / 4) f x d α tSeq counters ∧
      (zhC (zhWindow 2) (fun j ↦ f (x j)) 1 - f 0) /
          (zhC (zhWindow 2) (fun j ↦ f (x j)) 0 - f 0) = 1 ∧
      Tendsto (fun k ↦ ‖∇ f (x k)‖) atTop (𝓝 0) ∧
      (∃ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, f (x k) - f 0 ≤ θ ^ k * (f (x 0) - f 0)) ∧
      Optimization.ConvergesRLinearlyTo (fun k ↦ f (x k)) (f 0) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 2)
  let f : E → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let e₀ : E := EuclideanSpace.single 0 1
  let x : ℕ → E := fun k ↦ ((1 / 2 : ℝ) ^ k) • e₀
  let d : ℕ → E := fun k ↦ -∇ f (x k)
  let α : ℕ → ℝ := fun _ ↦ 1 / 2; let tSeq : ℕ → ℝ := fun _ ↦ 0
  let cfg : SMCGDirParams :=
    { p := 3, ξ₁ := 1e-7, ξ₂ := 1.25e4, ξ₃ := 1e-5, ξ₄ := 1e-9, ξ₅ := 1e-11,
      quadC₁ := 1e-4, quadC₂ := 0.08, γ := 1e-5, maxRestart := 100, minQuad := 10 }
  let counters : ℕ → SMCGAlgCounters :=
    Nat.rec { iterRestart := 0, numgrad := 0, iterQuad := 0, isnotgra := 0 }
      (fun k c ↦ smcgStepCounters (f (x k)) (f (x (k + 1))) (∇ f (x k)) (∇ f (x (k + 1)))
        (x (k + 1) - x k) (∇ f (x (k + 1)) - ∇ f (x k)) cfg c)
  have hcfg : cfg.IsValid := by rw [SMCGDirParams.isValid_def]; dsimp [cfg]; norm_num
  have hgrad : ∀ z : E, ∇ f z = z := fun z ↦ (hasGradientAt_half_norm_sq z).gradient
  have hf_diff : Differentiable ℝ f := fun z ↦ (hasGradientAt_half_norm_sq z).differentiableAt
  have hsc : StrongConvexOn Set.univ 1 f := by
    rw [strongConvexOn_iff_convex, show (fun z : E ↦ f z - 1 / 2 * ‖z‖ ^ 2) = fun _ ↦ (0 : ℝ) by
      ext z; dsimp [f]; ring]
    exact convexOn_const 0 convex_univ
  have hgeb : HasGlobalErrorBound f 1 :=
    remark5_stronglyConvex_hasGlobalErrorBound one_pos hf_diff hsc
  have h0_min : (0 : E) ∈ argMinSet f := by
    rw [mem_argMinSet_iff]; intro y _; dsimp [f]; rw [norm_zero]; linarith [sq_nonneg ‖y‖]
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀]
  have hx_norm : ∀ k, ‖x k‖ = (1 / 2 : ℝ) ^ k := fun k ↦ by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he₀_norm, mul_one]
  have hg_ne : ∀ k, ∇ f (x k) ≠ 0 := fun k hk ↦ by
    rw [hgrad] at hk; have h0 := hx_norm k; rw [hk, norm_zero] at h0
    exact (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ k).ne h0
  have hstep : ∀ k, x (k + 1) = x k + α k • d k := fun k ↦ by
    dsimp only [x, d, α]; rw [hgrad, smul_neg, ← sub_eq_add_neg, smul_smul, ← sub_smul]
    congr 1; ring
  have hs_eq : ∀ k, x (k + 1) - x k = -x (k + 1) := fun k ↦ by
    dsimp only [x]; rw [pow_succ', ← sub_smul, ← neg_smul]; congr 1; ring
  have hy_eq : ∀ k, ∇ f (x (k + 1)) - ∇ f (x k) = -x (k + 1) := fun k ↦ by
    rw [hgrad, hgrad, hs_eq k]
  have ht_zero : ∀ k, yuanRatio (f (x k)) (f (x (k + 1))) (∇ f (x (k + 1)))
      (x (k + 1) - x k) (∇ f (x (k + 1)) - ∇ f (x k)) = 0 := fun k ↦ by
    have hnorm_ne : ‖x (k + 1)‖ ≠ 0 := by rw [hx_norm (k + 1)]; positivity
    have hf_k : f (x k) = 2 * ‖x (k + 1)‖ ^ 2 := by
      dsimp [f]; rw [hx_norm k, hx_norm (k + 1)]; ring
    have hf_k1 : f (x (k + 1)) = (1 / 2 : ℝ) * ‖x (k + 1)‖ ^ 2 := rfl
    have hgs : ⟪∇ f (x (k + 1)), x (k + 1) - x k⟫_ℝ = -‖x (k + 1)‖ ^ 2 := by
      rw [hgrad, hs_eq k, inner_neg_right, real_inner_self_eq_norm_sq]
    have hsy : ⟪x (k + 1) - x k, ∇ f (x (k + 1)) - ∇ f (x k)⟫_ℝ = ‖x (k + 1)‖ ^ 2 := by
      rw [hs_eq k, hy_eq k, inner_neg_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
    rw [yuanRatio_def, hf_k, hf_k1, hgs, hsy,
      show 2 * (2 * ‖x (k + 1)‖ ^ 2 - 1 / 2 * ‖x (k + 1)‖ ^ 2 + -‖x (k + 1)‖ ^ 2) /
        ‖x (k + 1)‖ ^ 2 - 1 = 0 by field_simp [hnorm_ne]; ring, abs_zero]
  have hsec : ∀ k, CondSecantWellCond (x (k + 1) - x k) (∇ f (x (k + 1)) - ∇ f (x k))
      cfg.ξ₁ cfg.ξ₂ := fun k ↦ by
    have hsy : ⟪x (k + 1) - x k, ∇ f (x (k + 1)) - ∇ f (x k)⟫_ℝ = ‖x (k + 1)‖ ^ 2 := by
      rw [hs_eq k, hy_eq k, inner_neg_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
    have hs_n : ‖x (k + 1) - x k‖ ^ 2 = ‖x (k + 1)‖ ^ 2 := by rw [hs_eq k, norm_neg]
    have hy_n : ‖∇ f (x (k + 1)) - ∇ f (x k)‖ ^ 2 = ‖x (k + 1)‖ ^ 2 := by rw [hy_eq k, norm_neg]
    have hnorm_pos : 0 < ‖x (k + 1)‖ ^ 2 := by rw [hx_norm (k + 1)]; positivity
    rw [condSecantWellCond_def, hsy, hs_n, hy_n, div_self hnorm_pos.ne']
    refine ⟨hnorm_pos, ?_, ?_⟩ <;> dsimp [cfg] <;> norm_num
  have hquad_dir : ∀ k, quadSubspaceDir (∇ f (x (k + 1))) (x (k + 1) - x k)
      (∇ f (x (k + 1)) - ∇ f (x k)) = d (k + 1) := fun k ↦ by
    set g := x (k + 1)
    have hnorm_ne : ‖g‖ ≠ 0 := by dsimp [g]; rw [hx_norm (k + 1)]; positivity
    have hnorm_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg g) hnorm_ne.symm)
    have hsy : ⟪-g, -g⟫_ℝ = ‖g‖ ^ 2 := by
      rw [inner_neg_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
    have hgy : ⟪g, -g⟫_ℝ = -‖g‖ ^ 2 := by rw [inner_neg_right, real_inner_self_eq_norm_sq]
    have hρ : rhoBBCG3 g (-g) (-g) = (3 / 2 : ℝ) * ‖g‖ ^ 2 := by
      rw [rhoBBCG3_def, norm_neg, hsy, div_self hnorm_pos.ne', mul_one]
    have hΔ : subspaceDelta g (-g) (-g) = (1 / 2 : ℝ) * ‖g‖ ^ 4 := by
      rw [subspaceDelta_def, hρ, hsy, hgy]; ring
    rw [hs_eq k, hy_eq k, hgrad, quadSubspaceDir_def, quadSubspaceCoeffs_def]
    have hμ : (⟪g, -g⟫_ℝ * ⟪g, -g⟫_ℝ - ⟪-g, -g⟫_ℝ * ‖g‖ ^ 2) / subspaceDelta g (-g) (-g) = 0 := by
      rw [hgy, hsy]; simp [zero_div]
    have hν : (⟪g, -g⟫_ℝ * ‖g‖ ^ 2 - rhoBBCG3 g (-g) (-g) * ⟪g, -g⟫_ℝ) /
        subspaceDelta g (-g) (-g) = 1 := by rw [hgy, hρ, hΔ]; field_simp [hnorm_ne]; ring
    rw [hμ, hν, zero_smul, zero_add, one_smul]; dsimp [d, g]; rw [hgrad]
  have htraj_both : ∀ v : SMCGVariant, IsSMCGPRTraj v cfg (1 / 4) (3 / 4) f x d α tSeq counters :=
    fun v ↦ by
    rw [isSMCGPRTraj_iff]
    refine ⟨rfl, rfl, hstep, zhLineSearch_half_sq_witness.1, fun k ↦ (ht_zero k).symm,
      fun _ ↦ rfl, fun k ↦ ?_⟩
    by_cases hrest : smcgShouldRestart cfg (smcgStep2Counters (f (x k)) (f (x (k + 1)))
        (∇ f (x k)) (∇ f (x (k + 1))) (x (k + 1) - x k) cfg (counters k))
    · rw [smcgDir_of_restart _ _ _ _ _ _ _ _ _ _ _ _ hrest]
    · have hclose : CondQuadClose (tSeq (k + 1)) (tSeq k) cfg.quadC₁ cfg.quadC₂ := by
        rw [condQuadClose_def]; left; dsimp [tSeq, cfg]; norm_num
      rw [smcgDir_case2 v cfg (counters k) (tSeq (k + 1)) (tSeq k) (f (x k)) (f (x (k + 1)))
        (∇ f (x k)) (∇ f (x (k + 1))) (x (k + 1) - x k) (∇ f (x (k + 1)) - ∇ f (x k)) (d k)
        hrest (hsec k) (Or.inl hclose), hquad_dir k]
  have h56_eq1 : (zhC (zhWindow 2) (fun j ↦ f (x j)) 1 - f 0) /
      (zhC (zhWindow 2) (fun j ↦ f (x j)) 0 - f 0) = 1 := by
    have hC1 := zhLineSearch_half_sq_witness.2.2.1
    have hC0 : zhC (zhWindow 2) (fun j ↦ f (x j)) 0 - f 0 = 1 / 2 := by
      rw [zhC_zero]; dsimp [f]; rw [hx_norm 0, norm_zero]; norm_num
    rw [hC1, div_self (by rw [hC0]; norm_num)]
  have hlip : ∀ u ∈ (Set.univ : Set E), ∀ v ∈ (Set.univ : Set E),
      ‖∇ f u - ∇ f v‖ ≤ (1 : ℝ) * ‖u - v‖ := fun u _ v _ ↦ by rw [hgrad u, hgrad v, one_mul]
  have h53 := theorem5_3 .pr1 hcfg (by norm_num) (by norm_num) (Set.subset_univ _)
    ⟨0, fun _ ⟨z, _, hz⟩ ↦ by rw [← hz]; positivity⟩ one_pos hlip (htraj_both .pr1) hg_ne
  have hconv_f : ConvexOn ℝ Set.univ f := strongConvexOn_zero.mp (hsc.mono zero_le_one)
  have h54 := theorem5_4 .pr1 hcfg (by norm_num) (by norm_num) (Set.subset_univ _)
    hf_diff hconv_f one_pos hlip h0_min one_pos (fun _ ↦ by norm_num) hgeb (htraj_both .pr1) hg_ne
  exact ⟨hcfg, hsc, hgeb, h0_min, hg_ne, htraj_both .pr1, htraj_both .pr2, h56_eq1, h53,
    h54.1, h54.2⟩

end Witness

end Papers.arxiv_2004_01455
