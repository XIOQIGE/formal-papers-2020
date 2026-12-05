module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Silva Botelho, "On Lagrange
   multiplier theorems for non-smooth optimization for a large class of variational models in
   Banach spaces", arXiv:2007.02772v3, https://arxiv.org/abs/2007.02772. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.AdjointRegularity
public import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reindex

/-!
# Nonsmooth Lagrange Multiplier Theorem for Equality Constraints in Banach Spaces

This module formalizes under standard Lean axioms the equality-constrained nonsmooth Lagrange
multiplier theory in Banach spaces from Fabio Silva Botelho, *On Lagrange multiplier theorems for
non-smooth optimization for a large class of variational models in Banach spaces*
(`arXiv:2007.02772v3`):

1. **Strict differentiability and quadratic-remainder Lyusternik tangent curves**: under Fréchet
   differentiability of $G : U \to Z$ and a local Lipschitz bound on $G'$ around $u_0$, $G$
   satisfies quantitative linear approximation on open balls around $u_0$, a quadratic remainder
   estimate $\|G(u_0 + w) - G(u_0) - G'(u_0) w\| \le K \|w\|^2$, strict Fréchet differentiability
   at $u_0$, and—when $G(u_0) = 0$ and $G'(u_0)$ is surjective—uniform-in-direction and
   single-direction quadratic tangent curves $u_0 + t \varphi + t^2 \psi_0(t)$ on $G^{-1}(0)$ for
   kernel directions $\varphi \in \ker G'(u_0)$.
2. **Equality-constrained nonsmooth Lagrange multiplier theorem**: if $u_0$ is a local minimizer of
   a locally Lipschitz functional $F : U \to \mathbb{R}$ on $\{u \in U \mid G(u) = 0\}$, then the
   Clarke generalized directional derivative is nonnegative on $\ker G'(u_0)$, Hahn–Banach
   sublinear extension yields $u^* \in \partial_C F(u_0)$ vanishing on $\ker G'(u_0)$, and closed
   range of $G'(u_0)$ produces a Lagrange multiplier $z_0^* \in Z^*$ satisfying
   $u^* + G'(u_0)^*(z_0^*) = 0$.
3. **Surjectivity sharpness and infinite-dimensional Banach witness**: sharpness of the
   surjectivity hypothesis on $G'(u_0)$ via $F(u) = u$ and $G(u) = u^2$ at $0 \in \mathbb{R}$,
   together with a genuine infinite-dimensional nonlinear and nonsmooth witness on
   $\ell^2(\mathbb{N}, \mathbb{R})$.

## Main declarations

- `Papers.arxiv_2007_02772.approximatesLinearOn_ball_of_lipschitz_fderiv_at`,
  `Papers.arxiv_2007_02772.norm_sub_fderiv_le_mul_sq_of_lipschitz_fderiv_at`,
  `Papers.arxiv_2007_02772.hasStrictFDerivAt_of_lipschitz_fderiv_at`.
- `Papers.arxiv_2007_02772.exists_uniform_lyusternik_quad_curve`,
  `Papers.arxiv_2007_02772.exists_lyusternik_quad_curve`.
- `Papers.arxiv_2007_02772.clarkeDirDeriv_nonneg_of_mem_ker`,
  `Papers.arxiv_2007_02772.toReal_clarkeDirDeriv_nonneg_of_mem_ker`,
  `Papers.arxiv_2007_02772.exists_lagrangeMultiplier_eq_constraints`,
  `Papers.arxiv_2007_02772.zero_mem_clarkeSubdiff_add_adjoint_of_eq_constraints`.
- `Papers.arxiv_2007_02772.not_exists_lagrangeMultiplier_of_not_surjective`.
- `Papers.arxiv_2007_02772.L2Seq`, `Papers.arxiv_2007_02772.l2LeftShift`,
  `Papers.arxiv_2007_02772.l2QuadShiftMap`, `Papers.arxiv_2007_02772.l2NonsmoothObj`,
  `Papers.arxiv_2007_02772.exists_lagrangeMultiplier_l2QuadShiftMap_witness`.

## Source correspondence

Anchored to `main.tex`, Section 2 (lines 184–266):

- Theorem 2.1 (`main.tex:192–199`): `exists_lagrangeMultiplier_eq_constraints` and
  `zero_mem_clarkeSubdiff_add_adjoint_of_eq_constraints`.
- `main.tex:203–209` (quadratic-remainder Lyusternik tangent curve cited from Botelho,
  *Functional Analysis and Applied Optimization in Banach Spaces*, Theorem 11.3.2, and
  uniform-in-direction form used in Section 3 at `main.tex:301–305`):
  `approximatesLinearOn_ball_of_lipschitz_fderiv_at`,
  `norm_sub_fderiv_le_mul_sq_of_lipschitz_fderiv_at`, `hasStrictFDerivAt_of_lipschitz_fderiv_at`,
  `exists_uniform_lyusternik_quad_curve`, and `exists_lyusternik_quad_curve`.
- `main.tex:201–235` (nonnegativity of $H_{u_0}$ on $\ker G'(u_0)$):
  `clarkeDirDeriv_nonneg_of_mem_ker` and `toReal_clarkeDirDeriv_nonneg_of_mem_ker`.
- `main.tex:237–264` (Hahn–Banach extension and closed-range adjoint representation): proved inside
  `exists_lagrangeMultiplier_eq_constraints`.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set
open scoped Topology NNReal Pointwise ENNReal

namespace Papers.arxiv_2007_02772

/-! ### Part 1: Strict Differentiability and Quadratic-Remainder Lyusternik Curves -/

section QuadraticLyusternik

/-- Quantitative linear approximation on `Metric.ball u₀ r` (`0 < r ≤ α`) from a radial Lipschitz
bound on the Fréchet derivative around `u₀`. -/
theorem approximatesLinearOn_ball_of_lipschitz_fderiv_at
    {U Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {G : U → Z} {u₀ : U} {α K r : ℝ}
    (hDiff : Differentiable ℝ G) (hK : 0 < K) (hr : 0 < r) (hrα : r ≤ α)
    (hLip : ∀ φ : U, ‖φ‖ < α → ‖fderiv ℝ G (u₀ + φ) - fderiv ℝ G u₀‖ ≤ K * ‖φ‖) :
    ApproximatesLinearOn G (fderiv ℝ G u₀) (Metric.ball u₀ r) ⟨K * r, by positivity⟩ := by
  intro x hx y hy
  refine (convex_ball u₀ r).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ ↦ hDiff z) (fun z hz ↦ ?_) hy hx
  have hz_lt : ‖z - u₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
  have h1 := hLip (z - u₀) (hz_lt.trans_le hrα)
  rw [add_sub_cancel] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hz_lt.le hK.le)

/-- Quadratic Taylor remainder bound `‖G (u₀ + w) - G u₀ - fderiv ℝ G u₀ w‖ ≤ K * ‖w‖ ^ 2` for
`‖w‖ < α` under a radial Lipschitz bound on `fderiv ℝ G` at `u₀`. -/
theorem norm_sub_fderiv_le_mul_sq_of_lipschitz_fderiv_at
    {U Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {G : U → Z} {u₀ : U} {α K : ℝ}
    (hDiff : Differentiable ℝ G) (hK : 0 < K)
    (hLip : ∀ φ : U, ‖φ‖ < α → ‖fderiv ℝ G (u₀ + φ) - fderiv ℝ G u₀‖ ≤ K * ‖φ‖)
    {w : U} (hw : ‖w‖ < α) :
    ‖G (u₀ + w) - G u₀ - fderiv ℝ G u₀ w‖ ≤ K * ‖w‖ ^ 2 := by
  have hseg :=
    (convex_segment u₀ (u₀ + w)).norm_image_sub_le_of_norm_fderiv_le'
      (f := G) (φ := fderiv ℝ G u₀) (C := K * ‖w‖)
      (fun z _ ↦ hDiff z) (fun z hz ↦ ?_)
      (left_mem_segment ℝ u₀ (u₀ + w)) (right_mem_segment ℝ u₀ (u₀ + w))
  · simpa [add_sub_cancel_left, sq, mul_assoc] using hseg
  · rw [segment_eq_image'] at hz
    rcases hz with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    rw [add_sub_cancel_left]
    have hθw_le : ‖θ • w‖ ≤ ‖w‖ := by
      rw [norm_smul, Real.norm_of_nonneg hθ0]
      exact mul_le_of_le_one_left (norm_nonneg w) hθ1
    exact (hLip (θ • w) (hθw_le.trans_lt hw)).trans (mul_le_mul_of_nonneg_left hθw_le hK.le)

/-- A Fréchet differentiable map whose derivative satisfies a radial Lipschitz bound around `u₀`
is strictly Fréchet differentiable at `u₀`. -/
theorem hasStrictFDerivAt_of_lipschitz_fderiv_at
    {U Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {G : U → Z} {u₀ : U}
    (hDiff : Differentiable ℝ G)
    (hLipDeriv : ∃ α > 0, ∃ K > 0, ∀ φ : U, ‖φ‖ < α →
      ‖fderiv ℝ G (u₀ + φ) - fderiv ℝ G u₀‖ ≤ K * ‖φ‖) :
    HasStrictFDerivAt G (fderiv ℝ G u₀) u₀ := by
  rcases hLipDeriv with ⟨α, hα, K, hK, hLip⟩
  rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let r : ℝ := min α (c / K)
  have hr : 0 < r := lt_min hα (div_pos hc hK)
  have happr := approximatesLinearOn_ball_of_lipschitz_fderiv_at hDiff hK hr (min_le_left _ _) hLip
  have hKr : K * r ≤ c := by
    calc
      K * r ≤ K * (c / K) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK.le
      _ = c := mul_div_cancel₀ c hK.ne'
  have hmem : Metric.ball u₀ r ×ˢ Metric.ball u₀ r ∈ 𝓝 (u₀, u₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Metric.ball_mem_nhds u₀ hr) (Metric.ball_mem_nhds u₀ hr)
  filter_upwards [hmem] with p ⟨hp₁, hp₂⟩
  exact (happr p.1 hp₁ p.2 hp₂).trans (mul_le_mul_of_nonneg_right hKr (norm_nonneg _))

/-- **Uniform Quadratic-Remainder Lyusternik Tangent Curve Theorem**: let `U, Z` be real Banach
spaces and `G : U → Z` be Fréchet differentiable with `G u₀ = 0`, surjective `fderiv ℝ G u₀`, and
radially Lipschitz `fderiv ℝ G` around `u₀`. For every norm bound `B > 0`, there exist `ε₀ > 0`
and `K₁ > 0` uniformly in `φ` such that every `φ : U` with `fderiv ℝ G u₀ φ = 0` and `‖φ‖ ≤ B`
admits a curve `ψ₀ : ℝ → U` satisfying `‖ψ₀ t‖ ≤ K₁` and `G (u₀ + t • φ + t ^ 2 • ψ₀ t) = 0` for
all `|t| < ε₀`. -/
theorem exists_uniform_lyusternik_quad_curve
    {U Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {G : U → Z} {u₀ : U}
    (hFeas : G u₀ = 0)
    (hDiff : Differentiable ℝ G)
    (hSurj : Function.Surjective (fderiv ℝ G u₀))
    (hLipDeriv : ∃ α > 0, ∃ K > 0, ∀ φ : U, ‖φ‖ < α →
      ‖fderiv ℝ G (u₀ + φ) - fderiv ℝ G u₀‖ ≤ K * ‖φ‖)
    {B : ℝ} (hB : 0 < B) :
    ∃ ε₀ > 0, ∃ K₁ > 0, ∀ φ : U, fderiv ℝ G u₀ φ = 0 → ‖φ‖ ≤ B →
      ∃ ψ₀ : ℝ → U, ∀ t : ℝ, |t| < ε₀ →
        ‖ψ₀ t‖ ≤ K₁ ∧ G (u₀ + t • φ + t ^ 2 • ψ₀ t) = 0 := by
  classical
  rcases hLipDeriv with ⟨α, hα, K, hK, hLip⟩
  let A : U →L[ℝ] Z := fderiv ℝ G u₀
  have hrange : A.range = ⊤ := LinearMap.range_eq_top.mpr hSurj
  let f'symm := A.nonlinearRightInverseOfSurjective hrange
  have hM : 0 < (f'symm.nnNorm : ℝ) :=
    mod_cast A.nonlinearRightInverseOfSurjective_nnNorm_pos hrange
  set M : ℝ := (f'symm.nnNorm : ℝ)
  set r : ℝ := min α ((2 * M * K)⁻¹)
  have hr : 0 < r := lt_min hα (by positivity)
  have happr :=
    approximatesLinearOn_ball_of_lipschitz_fderiv_at hDiff hK hr (min_le_left _ _) hLip
  set K₁ : ℝ := 2 * M * K * B ^ 2
  have hK₁ : 0 < K₁ := by positivity
  set ε₀ : ℝ := min 1 (min (α / B) (r / (2 * (K₁ + B))))
  have hε₀ : 0 < ε₀ := lt_min zero_lt_one (lt_min (div_pos hα hB) (div_pos hr (by positivity)))
  refine ⟨ε₀, hε₀, K₁, hK₁, fun φ hφ hφB ↦ ?_⟩
  have hsolve : ∀ t : ℝ, |t| < ε₀ →
      ∃ z ∈ Metric.closedBall (u₀ + t • φ) (K₁ * t ^ 2), G z = 0 := fun t ht ↦ by
    have ht_le_one : |t| ≤ 1 := ht.le.trans (min_le_left _ _)
    have ht_sq_le : t ^ 2 ≤ |t| := by
      rw [← sq_abs, sq]
      exact mul_le_of_le_one_right (abs_nonneg t) ht_le_one
    have htφ_norm : ‖t • φ‖ ≤ |t| * B := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hφB (abs_nonneg t)
    have htφ_lt_α : ‖t • φ‖ < α := by
      have ht_αB : |t| < α / B := ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      exact htφ_norm.trans_lt ((lt_div_iff₀ hB).mp ht_αB)
    have hGb_le : ‖G (u₀ + t • φ)‖ ≤ K * B ^ 2 * t ^ 2 := by
      have hquad := norm_sub_fderiv_le_mul_sq_of_lipschitz_fderiv_at hDiff hK hLip htφ_lt_α
      rw [hFeas, sub_zero, map_smul, hφ, smul_zero, sub_zero] at hquad
      refine hquad.trans ?_
      have hsq : ‖t • φ‖ ^ 2 ≤ (|t| * B) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htφ_norm 2
      calc
        K * ‖t • φ‖ ^ 2 ≤ K * (|t| * B) ^ 2 := mul_le_mul_of_nonneg_left hsq hK.le
        _ = K * B ^ 2 * t ^ 2 := by rw [mul_pow, sq_abs]; ring
    set ρ : ℝ := K₁ * t ^ 2
    have hρ0 : 0 ≤ ρ := by positivity
    have hcb_sub : Metric.closedBall (u₀ + t • φ) ρ ⊆ Metric.ball u₀ r := fun w hw ↦ by
      rw [Metric.mem_ball]
      have ht_r : |t| < r / (2 * (K₁ + B)) :=
        ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hdist_bu₀ : dist (u₀ + t • φ) u₀ ≤ B * |t| := by
        rw [dist_eq_norm, add_sub_cancel_left]
        linarith
      have hρ_le : ρ ≤ K₁ * |t| := mul_le_mul_of_nonneg_left ht_sq_le hK₁.le
      calc
        dist w u₀ ≤ dist w (u₀ + t • φ) + dist (u₀ + t • φ) u₀ := dist_triangle _ _ _
        _ ≤ ρ + B * |t| := add_le_add (Metric.mem_closedBall.mp hw) hdist_bu₀
        _ ≤ (K₁ + B) * |t| := by linarith
        _ < (K₁ + B) * (r / (2 * (K₁ + B))) := mul_lt_mul_of_pos_left ht_r (by positivity)
        _ = r / 2 := by field_simp
        _ < r := half_lt_self hr
    have hsurj_cb := happr.surjOn_closedBall_of_nonlinearRightInverse f'symm hρ0 hcb_sub
    have hKr_le : K * r ≤ (2 * M)⁻¹ := by
      have hr_le : r ≤ (2 * M * K)⁻¹ := min_le_right _ _
      calc
        K * r ≤ K * (2 * M * K)⁻¹ := mul_le_mul_of_nonneg_left hr_le hK.le
        _ = (2 * M)⁻¹ := by field_simp
    have hrad_ge : K * B ^ 2 * t ^ 2 ≤ (M⁻¹ - K * r) * ρ := by
      have hcoef : (2 * M)⁻¹ ≤ M⁻¹ - K * r := by
        have hhalf : M⁻¹ - (2 * M)⁻¹ = (2 * M)⁻¹ := by field_simp; ring
        linarith
      calc
        K * B ^ 2 * t ^ 2 = (2 * M)⁻¹ * (2 * M * K * B ^ 2 * t ^ 2) := by field_simp
        _ ≤ (M⁻¹ - K * r) * ρ := mul_le_mul_of_nonneg_right hcoef hρ0
    have hzero_mem : (0 : Z) ∈ Metric.closedBall (G (u₀ + t • φ)) ((M⁻¹ - K * r) * ρ) := by
      rw [Metric.mem_closedBall, dist_zero_left]
      exact hGb_le.trans hrad_ge
    exact hsurj_cb hzero_mem
  let ψ₀ : ℝ → U := fun t ↦
    if ht : t ≠ 0 ∧ |t| < ε₀ then
      (t ^ 2)⁻¹ • ((hsolve t ht.2).choose - (u₀ + t • φ))
    else 0
  refine ⟨ψ₀, fun t ht ↦ ?_⟩
  by_cases ht0 : t = 0
  · subst ht0
    simp [ψ₀, hK₁.le, hFeas]
  · have hcond : t ≠ 0 ∧ |t| < ε₀ := ⟨ht0, ht⟩
    have hψ_eq : ψ₀ t = (t ^ 2)⁻¹ • ((hsolve t ht).choose - (u₀ + t • φ)) :=
      dite_eq_left_of_eq_true (eq_true hcond)
    have hz_spec := (hsolve t ht).choose_spec
    have ht2_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
    rw [hψ_eq]
    refine ⟨?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht2_pos.le)]
      have hz_dist : ‖(hsolve t ht).choose - (u₀ + t • φ)‖ ≤ K₁ * t ^ 2 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz_spec.1
      calc
        (t ^ 2)⁻¹ * ‖(hsolve t ht).choose - (u₀ + t • φ)‖
          ≤ (t ^ 2)⁻¹ * (K₁ * t ^ 2) :=
            mul_le_mul_of_nonneg_left hz_dist (inv_nonneg.mpr ht2_pos.le)
        _ = K₁ := by field_simp
    · rw [smul_inv_smul₀ ht2_pos.ne', add_sub_cancel]
      exact hz_spec.2

/-- **Single-Direction Quadratic-Remainder Lyusternik Tangent Curve Theorem**: for any kernel
direction `φ : U` satisfying `fderiv ℝ G u₀ φ = 0`, there exist `ε₀ > 0`, `K₁ > 0`, and
`ψ₀ : ℝ → U` such that `‖ψ₀ t‖ ≤ K₁` and `G (u₀ + t • φ + t ^ 2 • ψ₀ t) = 0` for all `|t| < ε₀`. -/
theorem exists_lyusternik_quad_curve
    {U Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {G : U → Z} {u₀ : U}
    (hFeas : G u₀ = 0)
    (hDiff : Differentiable ℝ G)
    (hSurj : Function.Surjective (fderiv ℝ G u₀))
    (hLipDeriv : ∃ α > 0, ∃ K > 0, ∀ φ : U, ‖φ‖ < α →
      ‖fderiv ℝ G (u₀ + φ) - fderiv ℝ G u₀‖ ≤ K * ‖φ‖)
    {φ : U} (hφ : fderiv ℝ G u₀ φ = 0) :
    ∃ ε₀ > 0, ∃ K₁ > 0, ∃ ψ₀ : ℝ → U, ∀ t : ℝ, |t| < ε₀ →
      ‖ψ₀ t‖ ≤ K₁ ∧ G (u₀ + t • φ + t ^ 2 • ψ₀ t) = 0 := by
  obtain ⟨ε₀, hε₀, K₁, hK₁, H⟩ :=
    exists_uniform_lyusternik_quad_curve hFeas hDiff hSurj hLipDeriv
      (B := ‖φ‖ + 1) (by positivity)
  obtain ⟨ψ₀, hψ₀⟩ := H φ hφ (by linarith)
  exact ⟨ε₀, hε₀, K₁, hK₁, ψ₀, hψ₀⟩

end QuadraticLyusternik

/-! ### Part 2: Kernel Clarke Stationarity and Equality-Constrained Lagrange Multipliers -/

section EqualityLagrangeMultipliers

private lemma ereal_le_limsup_of_tendsto {α β : Type*} {l : Filter α} [l.NeBot] {l' : Filter β}
    {Φ : α → β} (hΦ : Tendsto Φ l l') {g : β → EReal} {a : EReal}
    (hev : ∀ᶠ x in l, a ≤ g (Φ x)) : a ≤ Filter.limsup g l' := by
  refine le_of_eq_of_le (Filter.limsup_const (f := l) a).symm ?_
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hb ↦ (hev.and (hΦ.eventually hb)).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

/-- At a constrained local minimizer `u₀` of a locally Lipschitz functional `F : U → ℝ` on
`{u | G u = 0}`, the real-valued Clarke generalized directional derivative is nonnegative on
`LinearMap.ker (fderiv ℝ G u₀)`. -/
theorem toReal_clarkeDirDeriv_nonneg_of_mem_ker
    {U Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {F : U → ℝ} {G : U → Z} {u₀ : U}
    (hFeas : G u₀ = 0)
    (hMin : IsLocalMinOn F {u : U | G u = 0} u₀)
    (hLip : VariationalAnalysis.IsLocallyLipschitzAt F u₀)
    (hDiff : Differentiable ℝ G)
    (hSurj : Function.Surjective (fderiv ℝ G u₀))
    (hLipDeriv : ∃ α > 0, ∃ K > 0, ∀ φ : U, ‖φ‖ < α →
      ‖fderiv ℝ G (u₀ + φ) - fderiv ℝ G u₀‖ ≤ K * ‖φ‖)
    {φ : U} (hφ : fderiv ℝ G u₀ φ = 0) :
    0 ≤ (VariationalAnalysis.clarkeDirDeriv F u₀ φ).toReal := by
  obtain ⟨KF, hKF⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.mp hLip
  obtain ⟨hKF0, VF, hVF, hLipV⟩ := VariationalAnalysis.isLocallyLipschitzWithAt_iff.mp hKF
  obtain ⟨rF, hrF, hballF⟩ := Metric.mem_nhds_iff.mp hVF
  obtain ⟨rM, hrM, hballM⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hMin)
  obtain ⟨ε₀, hε₀, K₁, hK₁, ψ₀, hψ₀⟩ :=
    exists_lyusternik_quad_curve hFeas hDiff hSurj hLipDeriv hφ
  let y : ℝ → U := fun t ↦ u₀ + t ^ 2 • ψ₀ t
  have hy_lim : Tendsto y (𝓝[>] (0 : ℝ)) (𝓝 u₀) := Metric.tendsto_nhds.mpr fun δ hδ ↦ by
    let η : ℝ := min ε₀ (min 1 (δ / K₁))
    have hη : 0 < η := lt_min hε₀ (lt_min zero_lt_one (div_pos hδ hK₁))
    filter_upwards [Ioo_mem_nhdsGT hη] with t ⟨ht0, htη⟩
    have htε₀ : |t| < ε₀ := by
      rw [abs_of_pos ht0]
      exact htη.trans_le (min_le_left _ _)
    have ht1 : t ≤ 1 := htη.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have ht_δK₁ : t < δ / K₁ := htη.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [dist_eq_norm, show y t - u₀ = t ^ 2 • ψ₀ t from add_sub_cancel_left _ _,
      norm_smul, Real.norm_of_nonneg (sq_nonneg t)]
    have htsq : t ^ 2 ≤ t := by rw [sq]; exact mul_le_of_le_one_right ht0.le ht1
    calc
      t ^ 2 * ‖ψ₀ t‖ ≤ t ^ 2 * K₁ := mul_le_mul_of_nonneg_left (hψ₀ t htε₀).1 (sq_nonneg t)
      _ ≤ t * K₁ := mul_le_mul_of_nonneg_right htsq hK₁.le
      _ < (δ / K₁) * K₁ := mul_lt_mul_of_pos_right ht_δK₁ hK₁
      _ = δ := div_mul_cancel₀ δ hK₁.ne'
  have hcurve_lim : Tendsto (fun t : ℝ ↦ u₀ + t • φ + t ^ 2 • ψ₀ t) (𝓝[>] (0 : ℝ)) (𝓝 u₀) := by
    have hshift : (fun t : ℝ ↦ u₀ + t • φ + t ^ 2 • ψ₀ t) = fun t ↦ y t + t • φ := by
      ext t; dsimp [y]; abel
    rw [hshift]
    simpa using hy_lim.add ((continuous_id.smul continuous_const).tendsto (0 : ℝ) |>.mono_left
      nhdsWithin_le_nhds)
  have hΦ : Tendsto (fun t : ℝ ↦ (y t, t)) (𝓝[>] (0 : ℝ)) (𝓝 u₀ ×ˢ 𝓝[>] (0 : ℝ)) :=
    hy_lim.prodMk tendsto_id
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  suffices hE : ((-δ : ℝ) : EReal) ≤ VariationalAnalysis.clarkeDirDeriv F u₀ φ by
    rw [← hKF.coe_toReal_clarkeDirDeriv φ, EReal.coe_le_coe_iff] at hE
    linarith
  rw [VariationalAnalysis.clarkeDirDeriv_def]
  refine ereal_le_limsup_of_tendsto hΦ ?_
  let η₁ : ℝ := min ε₀ (δ / ((KF + 1) * K₁))
  have hη₁ : 0 < η₁ := lt_min hε₀ (div_pos hδ (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hη₁,
    hy_lim.eventually (Metric.ball_mem_nhds u₀ hrF),
    hcurve_lim.eventually (Metric.ball_mem_nhds u₀ hrM)] with t ⟨ht0, htη₁⟩ hyt_ball hcur_ball
  have htε₀ : |t| < ε₀ := by
    rw [abs_of_pos ht0]
    exact htη₁.trans_le (min_le_left _ _)
  obtain ⟨hψ_norm, hG_zero⟩ := hψ₀ t htε₀
  have hcur_eq : y t + t • φ = u₀ + t • φ + t ^ 2 • ψ₀ t := by dsimp [y]; abel
  have hF_min : F u₀ ≤ F (y t + t • φ) := by
    rw [hcur_eq]
    exact hballM (by simpa [dist_eq_norm] using Metric.mem_ball.mp hcur_ball) hG_zero
  have hy_VF : y t ∈ VF := hballF hyt_ball
  have hu₀_VF : u₀ ∈ VF := hballF (Metric.mem_ball_self hrF)
  have hF_lip : |F (y t) - F u₀| ≤ KF * K₁ * t ^ 2 := by
    calc
      |F (y t) - F u₀| ≤ KF * ‖y t - u₀‖ := hLipV (y t) hy_VF u₀ hu₀_VF
      _ = KF * (t ^ 2 * ‖ψ₀ t‖) := by
        rw [show y t - u₀ = t ^ 2 • ψ₀ t from add_sub_cancel_left _ _,
          norm_smul, Real.norm_of_nonneg (sq_nonneg t)]
      _ ≤ KF * (t ^ 2 * K₁) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hψ_norm (sq_nonneg t)) hKF0
      _ = KF * K₁ * t ^ 2 := by ring
  have hKFK₁t_le : KF * K₁ * t ≤ δ := by
    have ht_bd : t ≤ δ / ((KF + 1) * K₁) := htη₁.le.trans (min_le_right _ _)
    calc
      KF * K₁ * t ≤ (KF + 1) * K₁ * t := by nlinarith [ht0.le, hK₁.le]
      _ ≤ (KF + 1) * K₁ * (δ / ((KF + 1) * K₁)) :=
        mul_le_mul_of_nonneg_left ht_bd (by positivity)
      _ = δ := mul_div_cancel₀ δ (by positivity)
  rw [EReal.coe_le_coe_iff, le_div_iff₀ ht0]
  have h1 : F (y t) - F u₀ ≤ KF * K₁ * t ^ 2 := (le_abs_self _).trans hF_lip
  have h2 : KF * K₁ * t ^ 2 ≤ δ * t := by
    calc
      KF * K₁ * t ^ 2 = (KF * K₁ * t) * t := by ring
      _ ≤ δ * t := mul_le_mul_of_nonneg_right hKFK₁t_le ht0.le
  linarith

/-- `EReal`-valued Clarke directional derivative nonnegativity on `LinearMap.ker (fderiv ℝ G u₀)`
at an equality-constrained local minimizer. -/
theorem clarkeDirDeriv_nonneg_of_mem_ker
    {U Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {F : U → ℝ} {G : U → Z} {u₀ : U}
    (hFeas : G u₀ = 0)
    (hMin : IsLocalMinOn F {u : U | G u = 0} u₀)
    (hLip : VariationalAnalysis.IsLocallyLipschitzAt F u₀)
    (hDiff : Differentiable ℝ G)
    (hSurj : Function.Surjective (fderiv ℝ G u₀))
    (hLipDeriv : ∃ α > 0, ∃ K > 0, ∀ φ : U, ‖φ‖ < α →
      ‖fderiv ℝ G (u₀ + φ) - fderiv ℝ G u₀‖ ≤ K * ‖φ‖)
    {φ : U} (hφ : fderiv ℝ G u₀ φ = 0) :
    (0 : EReal) ≤ VariationalAnalysis.clarkeDirDeriv F u₀ φ := by
  obtain ⟨KF, hKF⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.mp hLip
  rw [← hKF.coe_toReal_clarkeDirDeriv φ, EReal.coe_nonneg]
  exact toReal_clarkeDirDeriv_nonneg_of_mem_ker hFeas hMin hLip hDiff hSurj hLipDeriv hφ

/-- **Lagrange Multiplier Theorem for Nonsmooth Optimization with Equality Constraints**: let `U`
and `Z` be real Banach spaces, `F : U → ℝ` be locally Lipschitz at `u₀`, and `G : U → Z` be Fréchet
differentiable such that `G u₀ = 0`, `u₀` is a local minimizer of `F` on `{u | G u = 0}`,
`fderiv ℝ G u₀` is surjective, and `fderiv ℝ G` is radially Lipschitz around `u₀`. Then there exist
`uStar ∈ VariationalAnalysis.clarkeSubdiff F u₀` and `z₀Star : StrongDual ℝ Z` such that
`uStar + VariationalAnalysis.adjointCLM (fderiv ℝ G u₀) z₀Star = 0`, equivalently
`uStar φ + z₀Star (fderiv ℝ G u₀ φ) = 0` for all `φ : U`. -/
theorem exists_lagrangeMultiplier_eq_constraints
    {U Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {F : U → ℝ} {G : U → Z} {u₀ : U}
    (hFeas : G u₀ = 0)
    (hMin : IsLocalMinOn F {u : U | G u = 0} u₀)
    (hLip : VariationalAnalysis.IsLocallyLipschitzAt F u₀)
    (hDiff : Differentiable ℝ G)
    (hSurj : Function.Surjective (fderiv ℝ G u₀))
    (hLipDeriv : ∃ α > 0, ∃ K > 0, ∀ φ : U, ‖φ‖ < α →
      ‖fderiv ℝ G (u₀ + φ) - fderiv ℝ G u₀‖ ≤ K * ‖φ‖) :
    ∃ uStar ∈ VariationalAnalysis.clarkeSubdiff F u₀,
      ∃ z₀Star : StrongDual ℝ Z,
        uStar + VariationalAnalysis.adjointCLM (fderiv ℝ G u₀) z₀Star = 0 ∧
        ∀ φ : U, uStar φ + z₀Star (fderiv ℝ G u₀ φ) = 0 := by
  obtain ⟨KF, hKF⟩ := VariationalAnalysis.isLocallyLipschitzAt_iff.mp hLip
  let A : U →L[ℝ] Z := fderiv ℝ G u₀
  let p : U → ℝ := fun φ ↦ (VariationalAnalysis.clarkeDirDeriv F u₀ φ).toReal
  have hp_smul : ∀ c : ℝ, 0 < c → ∀ φ : U, p (c • φ) = c * p φ := fun c hc φ ↦ by
    dsimp only [p]
    conv_lhs =>
      rw [VariationalAnalysis.clarkeDirDeriv_smul_right_of_pos F u₀ φ hc,
        ← hKF.coe_toReal_clarkeDirDeriv φ, ← EReal.coe_mul, EReal.toReal_coe]
  let f₀ : U →ₗ.[ℝ] ℝ := ⟨LinearMap.ker A.toLinearMap, 0⟩
  have hf₀_le : ∀ v : f₀.domain, f₀ v ≤ p v := fun ⟨φ, hφ⟩ ↦
    toReal_clarkeDirDeriv_nonneg_of_mem_ker hFeas hMin hLip hDiff hSurj hLipDeriv hφ
  obtain ⟨f₁, hf₁_ext, hf₁_le⟩ :=
    exists_extension_of_le_sublinear f₀ p hp_smul
      (fun v w ↦ hKF.toReal_clarkeDirDeriv_add_le v w) hf₀_le
  let uStar : StrongDual ℝ U := f₁.mkContinuous KF fun φ ↦ by
    rw [Real.norm_eq_abs, abs_le]
    have hbd : ∀ w : U, f₁ w ≤ KF * ‖w‖ := fun w ↦
      (hf₁_le w).trans ((le_abs_self _).trans (hKF.abs_toReal_clarkeDirDeriv_le w))
    have hneg := hbd (-φ)
    rw [map_neg, norm_neg] at hneg
    exact ⟨by linarith, hbd φ⟩
  have huStar_mem : uStar ∈ VariationalAnalysis.clarkeSubdiff F u₀ := by
    rw [VariationalAnalysis.mem_clarkeSubdiff_iff]
    intro φ
    rw [← hKF.coe_toReal_clarkeDirDeriv φ, EReal.coe_le_coe_iff]
    exact hf₁_le φ
  have huStar_ker : ∀ φ : U, A φ = 0 → uStar φ = 0 := fun φ hφ ↦ hf₁_ext ⟨φ, hφ⟩
  obtain ⟨wStar, hwStar⟩ :=
    (VariationalAnalysis.mem_range_adjointCLM_iff_ker_le hSurj).mpr huStar_ker
  refine ⟨uStar, huStar_mem, -wStar, ?_, ?_⟩
  · rw [map_neg, hwStar, add_neg_cancel]
  · intro φ
    have hzero : (uStar + VariationalAnalysis.adjointCLM A (-wStar)) φ = 0 := by
      rw [map_neg, hwStar, add_neg_cancel]
      rfl
    simpa [add_apply, VariationalAnalysis.adjointCLM_apply_apply] using hzero

/-- Pointwise-sum inclusion form of `exists_lagrangeMultiplier_eq_constraints`: under the same
hypotheses, there exists `z₀Star : StrongDual ℝ Z` such that
`(0 : StrongDual ℝ U) ∈ VariationalAnalysis.clarkeSubdiff F u₀ +
  {VariationalAnalysis.adjointCLM (fderiv ℝ G u₀) z₀Star}`. -/
theorem zero_mem_clarkeSubdiff_add_adjoint_of_eq_constraints
    {U Z : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {F : U → ℝ} {G : U → Z} {u₀ : U}
    (hFeas : G u₀ = 0)
    (hMin : IsLocalMinOn F {u : U | G u = 0} u₀)
    (hLip : VariationalAnalysis.IsLocallyLipschitzAt F u₀)
    (hDiff : Differentiable ℝ G)
    (hSurj : Function.Surjective (fderiv ℝ G u₀))
    (hLipDeriv : ∃ α > 0, ∃ K > 0, ∀ φ : U, ‖φ‖ < α →
      ‖fderiv ℝ G (u₀ + φ) - fderiv ℝ G u₀‖ ≤ K * ‖φ‖) :
    ∃ z₀Star : StrongDual ℝ Z,
      (0 : StrongDual ℝ U) ∈ VariationalAnalysis.clarkeSubdiff F u₀ +
        {VariationalAnalysis.adjointCLM (fderiv ℝ G u₀) z₀Star} := by
  obtain ⟨uStar, huStar, z₀Star, hsum, -⟩ :=
    exists_lagrangeMultiplier_eq_constraints hFeas hMin hLip hDiff hSurj hLipDeriv
  exact ⟨z₀Star, Set.mem_add.mpr ⟨uStar, huStar, _, rfl, hsum⟩⟩

end EqualityLagrangeMultipliers

/-! ### Part 3: Sharpness of Surjectivity of `fderiv ℝ G u₀` -/

section SurjectivitySharpness

/-- **Sharpness of surjectivity of `fderiv ℝ G u₀`**: for `U = Z = ℝ`, `F u = u`, `G u = u ^ 2`,
and `u₀ = 0`, feasibility, constrained local optimality, local Lipschitzness of `F`, global
Fréchet differentiability of `G`, and Lipschitz continuity of `fderiv ℝ G` all hold, while
`fderiv ℝ G 0` is not surjective and no normal-form Lagrange multiplier `z₀Star : StrongDual ℝ ℝ`
satisfies `uStar + VariationalAnalysis.adjointCLM (fderiv ℝ G 0) z₀Star = 0` for any
`uStar ∈ VariationalAnalysis.clarkeSubdiff F 0`. -/
theorem not_exists_lagrangeMultiplier_of_not_surjective :
    let F : ℝ → ℝ := fun u ↦ u
    let G : ℝ → ℝ := fun u ↦ u ^ 2
    G 0 = 0 ∧
      IsLocalMinOn F {u : ℝ | G u = 0} 0 ∧
      VariationalAnalysis.IsLocallyLipschitzAt F 0 ∧
      Differentiable ℝ G ∧
      (∃ α > 0, ∃ K > 0, ∀ φ : ℝ, ‖φ‖ < α →
        ‖fderiv ℝ G (0 + φ) - fderiv ℝ G 0‖ ≤ K * ‖φ‖) ∧
      ¬ Function.Surjective (fderiv ℝ G 0) ∧
      ¬ (∃ uStar ∈ VariationalAnalysis.clarkeSubdiff F 0,
          ∃ z₀Star : StrongDual ℝ ℝ,
            uStar + VariationalAnalysis.adjointCLM (fderiv ℝ G 0) z₀Star = 0) := by
  dsimp only
  have hfderiv : ∀ u : ℝ,
      fderiv ℝ (fun x : ℝ ↦ x ^ 2) u = (2 * u) • ContinuousLinearMap.id ℝ ℝ := fun u ↦ by
    refine HasFDerivAt.fderiv ?_
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with h hh
    have hh_lt : |h| < c := by simpa [Metric.mem_ball, Real.dist_eq] using hh
    have hdiff : (u + h) ^ 2 - u ^ 2 - ((2 * u) • ContinuousLinearMap.id ℝ ℝ) h = h ^ 2 := by
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      ring
    rw [hdiff, Real.norm_eq_abs, abs_sq, ← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right hh_lt.le (abs_nonneg h)
  have hfderiv0 : fderiv ℝ (fun x : ℝ ↦ x ^ 2) 0 = 0 := by simp [hfderiv 0]
  refine ⟨by norm_num, ?_, ?_, differentiable_id.pow 2, ?_, ?_, ?_⟩
  · refine eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun u hu ↦ ?_)
    have hu0 : u = 0 := sq_eq_zero_iff.mp hu
    simp [hu0]
  · rw [VariationalAnalysis.isLocallyLipschitzAt_iff]
    refine ⟨1, VariationalAnalysis.isLocallyLipschitzWithAt_iff.mpr ⟨zero_le_one, Set.univ,
      Filter.univ_mem, fun y _ z _ ↦ ?_⟩⟩
    simp [Real.norm_eq_abs]
  · refine ⟨1, zero_lt_one, 2, zero_lt_two, fun φ _ ↦ ?_⟩
    rw [zero_add, hfderiv φ, hfderiv0, sub_zero, norm_smul, ContinuousLinearMap.norm_id, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
  · rw [hfderiv0]
    intro hsurj
    obtain ⟨x, hx⟩ := hsurj 1
    exact one_ne_zero hx.symm
  · rintro ⟨uStar, huStar, z₀Star, hsum⟩
    have hclarke :
        VariationalAnalysis.clarkeSubdiff (fun u : ℝ ↦ u) 0 = {ContinuousLinearMap.id ℝ ℝ} :=
      (hasStrictFDerivAt_id (0 : ℝ)).clarkeSubdiff_eq_singleton
    rw [hclarke, Set.mem_singleton_iff] at huStar
    rw [huStar, hfderiv0, VariationalAnalysis.adjointCLM_zero, zero_apply, add_zero] at hsum
    have h10 : (ContinuousLinearMap.id ℝ ℝ) (1 : ℝ) = (0 : ℝ →L[ℝ] ℝ) (1 : ℝ) :=
      DFunLike.congr_fun hsum 1
    exact one_ne_zero h10

end SurjectivitySharpness

/-! ### Part 4: Genuine Infinite-Dimensional Banach Witness on `ℓ²(ℕ, ℝ)` -/

section InfiniteDimensionalL2Witness

/-- The real Hilbert sequence space `ℓ²(ℕ, ℝ)`, used as an infinite-dimensional Banach carrier
for nonlinear equality constraints and nonsmooth objectives. -/
abbrev L2Seq : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- `L2Seq = ℓ²(ℕ, ℝ)` is infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_l2Seq : ¬ FiniteDimensional ℝ L2Seq := fun hfd ↦ by
  let _ : FiniteDimensional ℝ L2Seq := hfd
  have : Finite ℕ := (lp.linearIndependent_single_one (ι := ℕ) (𝕜 := ℝ) (p := 2)).finite
  exact _root_.not_finite ℕ

/-- The unilateral left-shift operator `L2Seq →L[ℝ] L2Seq` sending `u` to `n ↦ u (n + 1)`. -/
def l2LeftShift : L2Seq →L[ℝ] L2Seq :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun n ↦ u (n + 1), by
        have hind := (lp.memℓp u).indicator_comp (s := (Set.univ : Set ℕ))
          (g := fun n : ℕ ↦ n + 1) (fun _ _ _ _ h ↦ Nat.succ.inj h)
        rwa [Set.indicator_univ] at hind⟩
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl }
    1
    (fun u ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_eq_indicator_comp
        (s := (Set.univ : Set ℕ)) (g := fun n : ℕ ↦ n + 1)
        (fun _ _ _ _ h ↦ Nat.succ.inj h) (fun _ ↦ by simp))

/-- Definitional unfolding of `l2LeftShift` via its underlying bounded linear map. -/
theorem l2LeftShift_def :
    l2LeftShift =
      LinearMap.mkContinuous
        { toFun := fun u ↦ ⟨fun n ↦ u (n + 1), by
            have hind := (lp.memℓp u).indicator_comp (s := (Set.univ : Set ℕ))
              (g := fun n : ℕ ↦ n + 1) (fun _ _ _ _ h ↦ Nat.succ.inj h)
            rwa [Set.indicator_univ] at hind⟩
          map_add' := fun _ _ ↦ by ext; rfl
          map_smul' := fun _ _ ↦ by ext; rfl }
        1
        (fun u ↦ by
          rw [one_mul]
          exact lp.norm_le_of_forall_eq_indicator_comp
            (s := (Set.univ : Set ℕ)) (g := fun n : ℕ ↦ n + 1)
            (fun _ _ _ _ h ↦ Nat.succ.inj h) (fun _ ↦ by simp)) := rfl

/-- Coordinatewise evaluation of `l2LeftShift`: `(l2LeftShift u) n = u (n + 1)`. -/
@[simp, grind =]
theorem l2LeftShift_apply (u : L2Seq) (n : ℕ) : l2LeftShift u n = u (n + 1) := rfl

/-- The operator norm of `l2LeftShift` is at most `1`. -/
theorem norm_l2LeftShift_le : ‖l2LeftShift‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `l2LeftShift` annihilates the initial standard basis vector `lp.single 2 0 c`. -/
@[simp]
theorem l2LeftShift_single_zero (c : ℝ) : l2LeftShift (lp.single 2 0 c) = 0 := by
  ext n
  simp [lp.single_apply]

/-- `l2LeftShift` shifts `lp.single 2 (n + 1) c` to `lp.single 2 n c`. -/
@[simp]
theorem l2LeftShift_single_succ (n : ℕ) (c : ℝ) :
    l2LeftShift (lp.single 2 (n + 1) c) = lp.single 2 n c := by
  ext k
  simp [lp.single_apply, Pi.single_apply]

/-- Surjectivity of `l2LeftShift : L2Seq →L[ℝ] L2Seq` via right-shift extension by zero at `0`. -/
theorem surjective_l2LeftShift : Function.Surjective l2LeftShift := fun v ↦ by
  let s : Set ℕ := {n : ℕ | 1 ≤ n}
  have hinj : s.InjOn (fun n : ℕ ↦ n - 1) := fun a ha b hb h ↦ by
    change 1 ≤ a at ha
    change 1 ≤ b at hb
    dsimp only at h
    omega
  let u : L2Seq := ⟨s.indicator (v ∘ fun n : ℕ ↦ n - 1), (lp.memℓp v).indicator_comp hinj⟩
  refine ⟨u, ?_⟩
  ext n
  have hn : n + 1 ∈ s := Nat.le_add_left 1 n
  rw [l2LeftShift_apply]
  change s.indicator (v ∘ fun k : ℕ ↦ k - 1) (n + 1) = v n
  simp [Set.indicator_of_mem hn]

/-- Nonlinear Fréchet-smooth constraint map `l2QuadShiftMap : L2Seq → L2Seq` sending `u` to
`l2LeftShift u + (u 0 ^ 2) • lp.single 2 0 1`. -/
def l2QuadShiftMap (u : L2Seq) : L2Seq :=
  l2LeftShift u + (u 0 ^ 2) • lp.single 2 0 (1 : ℝ)

/-- Definitional unfolding of `l2QuadShiftMap`. -/
theorem l2QuadShiftMap_def (u : L2Seq) :
    l2QuadShiftMap u = l2LeftShift u + (u 0 ^ 2) • lp.single 2 0 (1 : ℝ) := rfl

/-- `l2QuadShiftMap` maps `0` to `0`. -/
@[simp, grind =]
theorem l2QuadShiftMap_zero : l2QuadShiftMap 0 = 0 := by
  simp [l2QuadShiftMap]

/-- Initial coordinate of `l2QuadShiftMap u`: `(l2QuadShiftMap u) 0 = u 1 + u 0 ^ 2`. -/
@[simp, grind =]
theorem l2QuadShiftMap_apply_zero (u : L2Seq) :
    l2QuadShiftMap u 0 = u 1 + u 0 ^ 2 := by
  rw [l2QuadShiftMap_def, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    l2LeftShift_apply, lp.single_apply_self, smul_eq_mul, mul_one]

/-- Higher coordinates of `l2QuadShiftMap u`: `(l2QuadShiftMap u) (n + 1) = u (n + 2)`. -/
@[simp, grind =]
theorem l2QuadShiftMap_apply_succ (u : L2Seq) (n : ℕ) :
    l2QuadShiftMap u (n + 1) = u (n + 2) := by
  rw [l2QuadShiftMap_def, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    l2LeftShift_apply, lp.single_apply_ne 2 0 1 (Nat.succ_ne_zero n), smul_zero, add_zero]

/-- Parabolic feasible curve: for every `c : ℝ`, `lp.single 2 0 c - lp.single 2 1 (c ^ 2)` solves
`l2QuadShiftMap u = 0`. -/
theorem l2QuadShiftMap_parabola (c : ℝ) :
    l2QuadShiftMap (lp.single 2 0 c - lp.single 2 1 (c ^ 2)) = 0 := by
  ext n
  cases n with
  | zero => simp [lp.single_apply]
  | succ k => simp [lp.single_apply]

/-- Explicit Fréchet derivative of `l2QuadShiftMap` at any `u : L2Seq`. -/
theorem hasFDerivAt_l2QuadShiftMap (u : L2Seq) :
    HasFDerivAt l2QuadShiftMap
      (l2LeftShift +
        ((2 * u 0) • lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0).smulRight (lp.single 2 0 (1 : ℝ))) u := by
  let e₀ : L2Seq := lp.single 2 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let L : L2Seq →L[ℝ] L2Seq :=
    l2LeftShift + ((2 * u 0) • lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 0).smulRight e₀
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : L2Seq) hc] with h hh
  have hh_lt : ‖h‖ < c := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have hdiff : l2QuadShiftMap (u + h) - l2QuadShiftMap u - L h = (h 0 ^ 2) • e₀ := by
    ext n
    cases n with
    | zero =>
      simp only [L, e₀, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
        lp.evalCLM_apply, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, l2QuadShiftMap_apply_zero, l2LeftShift_apply, lp.single_apply_self,
        smul_eq_mul, mul_one]
      ring
    | succ k =>
      simp only [L, e₀, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
        lp.evalCLM_apply, lp.coeFn_add, lp.coeFn_sub, lp.coeFn_smul, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, l2QuadShiftMap_apply_succ, l2LeftShift_apply,
        lp.single_apply_ne 2 0 1 (Nat.succ_ne_zero k), smul_zero, add_zero]
      ring
  rw [hdiff, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_sq]
  have hh0 : |h 0| ≤ ‖h‖ := by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) h 0
  calc
    h 0 ^ 2 = |h 0| ^ 2 := (sq_abs _).symm
    _ ≤ ‖h‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hh0 2
    _ = ‖h‖ * ‖h‖ := sq ‖h‖
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hh_lt.le (norm_nonneg h)

/-- `l2QuadShiftMap` is globally Fréchet differentiable on `L2Seq`. -/
theorem differentiable_l2QuadShiftMap : Differentiable ℝ l2QuadShiftMap :=
  fun u ↦ (hasFDerivAt_l2QuadShiftMap u).differentiableAt

/-- At `0 : L2Seq`, the Fréchet derivative of `l2QuadShiftMap` equals `l2LeftShift`. -/
@[simp]
theorem fderiv_l2QuadShiftMap_zero : fderiv ℝ l2QuadShiftMap 0 = l2LeftShift := by
  refine (hasFDerivAt_l2QuadShiftMap 0).fderiv.trans ?_
  ext h n
  simp

/-- Surjectivity of `fderiv ℝ l2QuadShiftMap 0`. -/
theorem surjective_fderiv_l2QuadShiftMap_zero :
    Function.Surjective (fderiv ℝ l2QuadShiftMap 0) := by
  rw [fderiv_l2QuadShiftMap_zero]
  exact surjective_l2LeftShift

/-- Global `2`-Lipschitz bound `‖fderiv ℝ l2QuadShiftMap u - fderiv ℝ l2QuadShiftMap 0‖ ≤ 2 * ‖u‖`
at `0 : L2Seq`. -/
theorem norm_fderiv_l2QuadShiftMap_sub_zero_le (u : L2Seq) :
    ‖fderiv ℝ l2QuadShiftMap u - fderiv ℝ l2QuadShiftMap 0‖ ≤ 2 * ‖u‖ := by
  let e₀ : L2Seq := lp.single 2 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  rw [(hasFDerivAt_l2QuadShiftMap u).fderiv, fderiv_l2QuadShiftMap_zero, add_sub_cancel_left]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
  change ‖(2 * u 0 * h 0) • e₀‖ ≤ 2 * ‖u‖ * ‖h‖
  rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos zero_lt_two]
  have hu0 : |u 0| ≤ ‖u‖ := by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) u 0
  have hh0 : |h 0| ≤ ‖h‖ := by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) h 0
  calc
    2 * |u 0| * |h 0| ≤ 2 * ‖u‖ * |h 0| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu0 zero_le_two) (abs_nonneg _)
    _ ≤ 2 * ‖u‖ * ‖h‖ := mul_le_mul_of_nonneg_left hh0 (by positivity)

/-- Radial Lipschitz derivative witness for `l2QuadShiftMap` around `0 : L2Seq`. -/
theorem exists_lipschitz_fderiv_l2QuadShiftMap_zero :
    ∃ α > 0, ∃ K > 0, ∀ φ : L2Seq, ‖φ‖ < α →
      ‖fderiv ℝ l2QuadShiftMap (0 + φ) - fderiv ℝ l2QuadShiftMap 0‖ ≤ K * ‖φ‖ :=
  ⟨1, zero_lt_one, 2, zero_lt_two, fun φ _ ↦ by
    simpa [zero_add] using norm_fderiv_l2QuadShiftMap_sub_zero_le φ⟩

/-- Nonsmooth locally Lipschitz objective `l2NonsmoothObj u = ‖u‖ + (1 / 2) * u 0` on `L2Seq`. -/
def l2NonsmoothObj (u : L2Seq) : ℝ :=
  ‖u‖ + (1 / 2 : ℝ) * u 0

/-- Definitional unfolding of `l2NonsmoothObj`. -/
theorem l2NonsmoothObj_def (u : L2Seq) :
    l2NonsmoothObj u = ‖u‖ + (1 / 2 : ℝ) * u 0 := rfl

/-- Evaluation formula for `l2NonsmoothObj`. -/
theorem l2NonsmoothObj_apply (u : L2Seq) :
    l2NonsmoothObj u = ‖u‖ + (1 / 2 : ℝ) * u 0 := rfl

/-- `l2NonsmoothObj` vanishes at `0 : L2Seq`. -/
@[simp, grind =]
theorem l2NonsmoothObj_zero : l2NonsmoothObj 0 = 0 := by
  simp [l2NonsmoothObj]

/-- Quantitative lower bound `(1 / 2) * |u 0| ≤ l2NonsmoothObj u` for every `u : L2Seq`. -/
theorem half_abs_le_l2NonsmoothObj (u : L2Seq) :
    (1 / 2 : ℝ) * |u 0| ≤ l2NonsmoothObj u := by
  have hu0 : |u 0| ≤ ‖u‖ := by
    simpa [Real.norm_eq_abs] using lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) u 0
  have hneg : -|u 0| ≤ u 0 := neg_abs_le (u 0)
  rw [l2NonsmoothObj_def]
  linarith

/-- Global nonnegativity `0 ≤ l2NonsmoothObj u` for every `u : L2Seq`. -/
theorem l2NonsmoothObj_nonneg (u : L2Seq) : 0 ≤ l2NonsmoothObj u :=
  (mul_nonneg (by positivity) (abs_nonneg (u 0))).trans (half_abs_le_l2NonsmoothObj u)

/-- `l2NonsmoothObj` is locally `(3 / 2)`-Lipschitz at every point `u : L2Seq`. -/
theorem isLocallyLipschitzWithAt_l2NonsmoothObj (u : L2Seq) :
    VariationalAnalysis.IsLocallyLipschitzWithAt (3 / 2) l2NonsmoothObj u := by
  have hlin : VariationalAnalysis.IsLocallyLipschitzWithAt (1 / 2)
      (fun w : L2Seq ↦ (1 / 2 : ℝ) * w 0) u := by
    rw [VariationalAnalysis.isLocallyLipschitzWithAt_iff]
    refine ⟨by norm_num, Set.univ, Filter.univ_mem, fun y _ z _ ↦ ?_⟩
    have hyz : |y 0 - z 0| ≤ ‖y - z‖ := by
      simpa [Real.norm_eq_abs] using
        lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (y - z) 0
    calc
      |(1 / 2 : ℝ) * y 0 - (1 / 2 : ℝ) * z 0|
        = (1 / 2 : ℝ) * |y 0 - z 0| := by
          rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      _ ≤ (1 / 2 : ℝ) * ‖y - z‖ := mul_le_mul_of_nonneg_left hyz (by norm_num)
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
  exact (VariationalAnalysis.isLocallyLipschitzWithAt_norm u).add hlin

/-- `l2NonsmoothObj` is locally Lipschitz at `0 : L2Seq`. -/
theorem isLocallyLipschitzAt_l2NonsmoothObj_zero :
    VariationalAnalysis.IsLocallyLipschitzAt l2NonsmoothObj 0 :=
  (isLocallyLipschitzWithAt_l2NonsmoothObj 0).isLocallyLipschitzAt

/-- `l2NonsmoothObj` is genuinely nonsmooth (not Fréchet differentiable) at `0 : L2Seq`. -/
theorem not_differentiableAt_l2NonsmoothObj_zero :
    ¬ DifferentiableAt ℝ l2NonsmoothObj 0 := by
  intro hd
  have hf := hd.hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hf
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hf (c := 1 / 4) (by norm_num))
  let e₀ : L2Seq := lp.single 2 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let t : ℝ := δ / 2
  have ht_pos : 0 < t := half_pos hδ
  have hpos_mem : dist (t • e₀) 0 < δ := by
    rw [dist_zero_right, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg ht_pos.le]
    exact half_lt_self hδ
  have hneg_mem : dist ((-t) • e₀) 0 < δ := by
    rw [dist_zero_right, neg_smul, norm_neg, norm_smul, he₀_norm, mul_one,
      Real.norm_of_nonneg ht_pos.le]
    exact half_lt_self hδ
  have h1 := hball hpos_mem
  have h2 := hball hneg_mem
  let L : L2Seq →L[ℝ] ℝ := fderiv ℝ l2NonsmoothObj 0
  have hval_pos : l2NonsmoothObj (0 + t • e₀) - l2NonsmoothObj 0 - L (t • e₀) =
      t * ((3 / 2 : ℝ) - L e₀) := by
    rw [zero_add, l2NonsmoothObj_zero, sub_zero, l2NonsmoothObj_def, norm_smul, he₀_norm, mul_one,
      Real.norm_of_nonneg ht_pos.le, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      show e₀ 0 = 1 from lp.single_apply_self 2 0 1, mul_one, map_smul, smul_eq_mul]
    ring
  have hval_neg : l2NonsmoothObj (0 + (-t) • e₀) - l2NonsmoothObj 0 - L ((-t) • e₀) =
      t * ((1 / 2 : ℝ) + L e₀) := by
    rw [zero_add, l2NonsmoothObj_zero, sub_zero, l2NonsmoothObj_def, neg_smul, norm_neg,
      norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg ht_pos.le, lp.coeFn_neg, Pi.neg_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, show e₀ 0 = 1 from lp.single_apply_self 2 0 1,
      mul_one, map_neg, map_smul, smul_eq_mul]
    ring
  change ‖l2NonsmoothObj (0 + t • e₀) - l2NonsmoothObj 0 - L (t • e₀)‖ ≤
    (1 / 4 : ℝ) * ‖t • e₀‖ at h1
  change ‖l2NonsmoothObj (0 + (-t) • e₀) - l2NonsmoothObj 0 - L ((-t) • e₀)‖ ≤
    (1 / 4 : ℝ) * ‖(-t) • e₀‖ at h2
  rw [hval_pos, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg ht_pos.le, Real.norm_eq_abs,
    abs_mul, abs_of_pos ht_pos] at h1
  rw [hval_neg, neg_smul, norm_neg, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg ht_pos.le,
    Real.norm_eq_abs, abs_mul, abs_of_pos ht_pos] at h2
  have h1' : |(3 / 2 : ℝ) - L e₀| ≤ 1 / 4 := le_of_mul_le_mul_left (by linarith) ht_pos
  have h2' : |(1 / 2 : ℝ) + L e₀| ≤ 1 / 4 := le_of_mul_le_mul_left (by linarith) ht_pos
  linarith [(abs_le.mp h1').2, (abs_le.mp h2').2]

/-- `0 : L2Seq` is a local (and global) minimizer of `l2NonsmoothObj` on the curved manifold
`{u : L2Seq | l2QuadShiftMap u = 0}`. -/
theorem isLocalMinOn_l2NonsmoothObj_zero :
    IsLocalMinOn l2NonsmoothObj {u : L2Seq | l2QuadShiftMap u = 0} 0 :=
  Filter.Eventually.of_forall fun u ↦ by
    change l2NonsmoothObj 0 ≤ l2NonsmoothObj u
    rw [l2NonsmoothObj_zero]
    exact l2NonsmoothObj_nonneg u

/-- **Infinite-Dimensional Banach Non-Vacuity Witness for Equality-Constrained Nonsmooth
Optimization**: on `L2Seq = ℓ²(ℕ, ℝ)` (infinite-dimensional over `ℝ`), the nonsmooth locally
Lipschitz functional `l2NonsmoothObj` (non-differentiable at `0`) and the nonlinear constraint map
`l2QuadShiftMap` (with curved feasible points `u ≠ 0` solving `l2QuadShiftMap u = 0`) jointly
satisfy every hypothesis of `exists_lagrangeMultiplier_eq_constraints` at `u₀ = 0`, yielding a
generalized gradient `uStar ∈ VariationalAnalysis.clarkeSubdiff l2NonsmoothObj 0` and Lagrange
multiplier `z₀Star : StrongDual ℝ L2Seq` solving
`uStar + VariationalAnalysis.adjointCLM (fderiv ℝ l2QuadShiftMap 0) z₀Star = 0`. -/
theorem exists_lagrangeMultiplier_l2QuadShiftMap_witness :
    ¬ FiniteDimensional ℝ L2Seq ∧
      ¬ DifferentiableAt ℝ l2NonsmoothObj 0 ∧
      l2QuadShiftMap ((2 : ℝ) • lp.single 2 0 (1 : ℝ)) ≠
        (2 : ℝ) • l2QuadShiftMap (lp.single 2 0 (1 : ℝ)) ∧
      (∃ u : L2Seq, u ≠ 0 ∧ l2QuadShiftMap u = 0) ∧
      ∃ uStar ∈ VariationalAnalysis.clarkeSubdiff l2NonsmoothObj 0,
        ∃ z₀Star : StrongDual ℝ L2Seq,
          uStar + VariationalAnalysis.adjointCLM (fderiv ℝ l2QuadShiftMap 0) z₀Star = 0 ∧
          ∀ φ : L2Seq, uStar φ + z₀Star (fderiv ℝ l2QuadShiftMap 0 φ) = 0 := by
  refine ⟨not_finiteDimensional_l2Seq, not_differentiableAt_l2NonsmoothObj_zero, ?_, ?_, ?_⟩
  · intro hlin
    have h0 := congrArg (fun w : L2Seq ↦ w 0) hlin
    simp [l2QuadShiftMap_apply_zero, lp.single_apply] at h0
    norm_num at h0
  · refine ⟨lp.single 2 0 (1 : ℝ) - lp.single 2 1 ((1 : ℝ) ^ 2), ?_, l2QuadShiftMap_parabola 1⟩
    intro h0
    have hc := congrArg (fun w : L2Seq ↦ w 0) h0
    simp [lp.single_apply] at hc
  · exact exists_lagrangeMultiplier_eq_constraints
      l2QuadShiftMap_zero
      isLocalMinOn_l2NonsmoothObj_zero
      isLocallyLipschitzAt_l2NonsmoothObj_zero
      differentiable_l2QuadShiftMap
      surjective_fderiv_l2QuadShiftMap_zero
      exists_lipschitz_fderiv_l2QuadShiftMap_zero

end InfiniteDimensionalL2Witness

end Papers.arxiv_2007_02772
