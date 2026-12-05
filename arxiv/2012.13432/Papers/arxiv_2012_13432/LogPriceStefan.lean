module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dimitra C. Antonopoulou, Marina Bitsaki, and Georgia Karali, "The multi-dimensional Stochastic
Stefan Financial Model for a portfolio of assets", arXiv:2012.13432 (v1),
https://arxiv.org/abs/2012.13432v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Portfolio Log-Price Geometry and Outer Parabolic Stefan Differential Operators

Formalization of the multi-asset log-price geometry and deterministic outer Stefan differential
operators from Sections 2.1 and 2.2 of Dimitra C. Antonopoulou, Marina Bitsaki, and Georgia
Karali, *The multi-dimensional Stochastic Stefan Financial Model for a portfolio of assets*
(`arXiv:2012.13432v1`), proved under standard Lean axioms.

We model multi-asset log-price space on `EuclideanSpace ℝ (Fin n)` with its canonical Euclidean
norm and distance-to-interface functional `Metric.infDist`, construct the coordinatewise
logarithm homeomorphism from the positive price orthant `{p : Fin n → ℝ // ∀ i, 0 < p i}` onto
`EuclideanSpace ℝ (Fin n)`, and prove that every positive-radius ball in log-price coordinates is
the coordinatewise logarithmic image of a nonempty, open, bounded, path-connected, contractible,
and simply connected domain in real asset-price coordinates.

We then formalize the deterministic differential operators appearing in the multi-dimensional
outer Stefan system on `EuclideanSpace ℝ (Fin n)` (the parabolic heat residual `∂_t w - α Δ w` and
the Stefan interface normal velocity `-⟪∇ w, η⟫`), establishing unconditional invariance under the
constant-delay shift `w ↦ w - w₀` and exact transformation laws under the sign flip `v := -w`,
together with a smooth `n`-dimensional quadratic-linear heat solution benchmark.

## Main declarations

* `Papers.arxiv_2012_13432.logPriceHomeomorph`: coordinatewise `Real.log` / `Real.exp`
  homeomorphism `{p : Fin n → ℝ // ∀ i, 0 < p i} ≃ₜ EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2012_13432.preimageLogBall`,
  `Papers.arxiv_2012_13432.preimageLogBallHomeomorphBall`: positive-orthant preimage of
  `Metric.ball xc R` under coordinatewise `Real.log`, together with
  `Papers.arxiv_2012_13432.image_log_preimageLogBall`,
  `Papers.arxiv_2012_13432.isOpen_preimageLogBall`,
  `Papers.arxiv_2012_13432.isBounded_preimageLogBall`,
  `Papers.arxiv_2012_13432.preimageLogBall_nonempty`,
  `Papers.arxiv_2012_13432.isPathConnected_preimageLogBall`,
  `Papers.arxiv_2012_13432.contractibleSpace_preimageLogBall`, and
  `Papers.arxiv_2012_13432.simplyConnectedSpace_preimageLogBall`.
* `Papers.arxiv_2012_13432.interfaceVolatility`,
  `Papers.arxiv_2012_13432.heatResidual`,
  `Papers.arxiv_2012_13432.interfaceNormalVelocity`: distance-driven volatility, outer parabolic
  heat residual, and Stefan normal velocity on `EuclideanSpace ℝ (Fin n)`, with shift/sign laws
  `Papers.arxiv_2012_13432.heatResidual_sub_const`,
  `Papers.arxiv_2012_13432.interfaceNormalVelocity_sub_const`,
  `Papers.arxiv_2012_13432.gibbsThomson_sub_const_iff`,
  `Papers.arxiv_2012_13432.heatResidual_neg`,
  `Papers.arxiv_2012_13432.inner_gradient_neg_eq_interfaceNormalVelocity`,
  `Papers.arxiv_2012_13432.contDiff_norm_sq_add_two_dim_mul`, and
  `Papers.arxiv_2012_13432.heatResidual_norm_sq_add_two_dim_mul`.

## Source correspondence

* Section 2.1 (`stefan_abk_forarxiv.tex`, lines 366–417, 456–470): `logPriceHomeomorph`,
  `norm_logPriceHomeomorph`, `isGLB_infDist_interface`, `interfaceVolatility`,
  `interfaceVolatility_fin_one_singleton`.
* Section 2.1  and Remark 2.2 (lines 419–517): `heatResidual`,
  `interfaceNormalVelocity`, `heatResidual_sub_const`, `interfaceNormalVelocity_sub_const`,
  `gibbsThomson_sub_const_iff`, `contDiff_norm_sq_add_two_dim_mul`,
  `heatResidual_norm_sq_add_two_dim_mul`.
* Section 2.2  `v := -w` and Remark 2.4 (lines 605–641): `heatResidual_neg`,
  `inner_gradient_neg_eq_interfaceNormalVelocity`, `interfaceNormalVelocity_neg`,
  `inv_mul_deriv_neg_sub_laplacian_neg`, `preimageLogBall`, `image_log_preimageLogBall`,
  `preimageLogBallHomeomorphBall`, `isOpen_preimageLogBall`, `isBounded_preimageLogBall`,
  `preimageLogBall_nonempty`, `isPathConnected_preimageLogBall`,
  `contractibleSpace_preimageLogBall`, `simplyConnectedSpace_preimageLogBall`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_13432

/-! ### 1. Euclidean Portfolio Log-Price Geometry & Coordinatewise Logarithm Homeomorphism -/

/-- Coordinatewise logarithm homeomorphism mapping a vector of strictly positive asset prices
`p : {p : Fin n → ℝ // ∀ i, 0 < p i}` to its Euclidean log-price vector
`x = (log p₁, …, log pₙ)` in `EuclideanSpace ℝ (Fin n)`, with coordinatewise exponential
inverse. -/
def logPriceHomeomorph (n : ℕ) : {p : Fin n → ℝ // ∀ i, 0 < p i} ≃ₜ EuclideanSpace ℝ (Fin n) where
  toFun p := WithLp.toLp 2 (fun i ↦ Real.log (p.1 i))
  invFun x := ⟨fun i ↦ Real.exp (x.ofLp i), fun i ↦ Real.exp_pos (x.ofLp i)⟩
  left_inv p := Subtype.ext (funext fun i ↦ Real.exp_log (p.2 i))
  right_inv x := by ext i; exact Real.log_exp (x.ofLp i)
  continuous_toFun :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp <|
      continuous_pi fun i ↦
        Real.continuousOn_log.comp_continuous ((continuous_apply i).comp continuous_subtype_val)
          fun p ↦ (p.2 i).ne'
  continuous_invFun :=
    Continuous.subtype_mk
      (continuous_pi fun i ↦
        Real.continuous_exp.comp
          ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ))))
      _

/-- Definitional unfolding of `logPriceHomeomorph`. -/
theorem logPriceHomeomorph_def (n : ℕ) (p : {p : Fin n → ℝ // ∀ i, 0 < p i}) :
    logPriceHomeomorph n p = WithLp.toLp 2 (fun i ↦ Real.log (p.1 i)) := by rfl

@[simp, grind =]
theorem logPriceHomeomorph_apply (n : ℕ) (p : {p : Fin n → ℝ // ∀ i, 0 < p i}) :
    logPriceHomeomorph n p = WithLp.toLp 2 (fun i ↦ Real.log (p.1 i)) := by rfl

@[simp, grind =]
theorem logPriceHomeomorph_symm_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (logPriceHomeomorph n).symm x =
      ⟨fun i ↦ Real.exp (x.ofLp i), fun i ↦ Real.exp_pos (x.ofLp i)⟩ := by rfl

/-- Total Euclidean log-price norm `‖x‖ = √(∑ i, (log pᵢ)²)` of a positive asset-price vector. -/
theorem norm_logPriceHomeomorph {n : ℕ} (p : {p : Fin n → ℝ // ∀ i, 0 < p i}) :
    ‖logPriceHomeomorph n p‖ = √(∑ i, Real.log (p.1 i) ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp only [logPriceHomeomorph_apply, PiLp.toLp_apply, Real.norm_eq_abs, sq_abs]

/-- For any nonempty interface `Γ ⊆ EuclideanSpace ℝ (Fin n)`, `Metric.infDist x Γ` is the
greatest lower bound of the Euclidean distances `‖x - y‖` for `y ∈ Γ`. -/
theorem isGLB_infDist_interface {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    {Γ : Set (EuclideanSpace ℝ (Fin n))} (hΓ : Γ.Nonempty) :
    IsGLB ((fun y ↦ ‖x - y‖) '' Γ) (Metric.infDist x Γ) := by
  simpa only [dist_eq_norm] using Metric.isGLB_infDist (x := x) hΓ

/-- Distance-dependent portfolio volatility `σ(dist(x, Γ))` evaluated on the Euclidean log-price
vector `x` and liquidity interface `Γ`. -/
def interfaceVolatility {n : ℕ} (σ : ℝ → ℝ) (Γ : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  σ (Metric.infDist x Γ)

/-- Definitional unfolding of `interfaceVolatility`. -/
theorem interfaceVolatility_def {n : ℕ} (σ : ℝ → ℝ) (Γ : Set (EuclideanSpace ℝ (Fin n))) :
    interfaceVolatility σ Γ = fun x ↦ σ (Metric.infDist x Γ) := by rfl

@[simp, grind =]
theorem interfaceVolatility_apply {n : ℕ} (σ : ℝ → ℝ) (Γ : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    interfaceVolatility σ Γ x = σ (Metric.infDist x Γ) := by rfl

/-- Specialization of `interfaceVolatility` to a singleton interface `{y}`. -/
theorem interfaceVolatility_singleton {n : ℕ} (σ : ℝ → ℝ) (y x : EuclideanSpace ℝ (Fin n)) :
    interfaceVolatility σ {y} x = σ (dist x y) := by
  rw [interfaceVolatility_apply, Metric.infDist_singleton]

/-- One-dimensional zero-spread specialization of `interfaceVolatility`: when `n = 1` and the
interface is a singleton mid-price `{sStar}`, the volatility reduces to `σ |x 0 - sStar 0|`. -/
theorem interfaceVolatility_fin_one_singleton (σ : ℝ → ℝ) (sStar x : EuclideanSpace ℝ (Fin 1)) :
    interfaceVolatility σ {sStar} x = σ |x 0 - sStar 0| := by
  rw [interfaceVolatility_singleton, EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.dist_eq,
    Real.sqrt_sq_eq_abs, abs_abs]

/-- Positive-orthant domain in asset-price space mapped onto `Metric.ball xc R` by coordinatewise
`Real.log`. -/
def preimageLogBall {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) (R : ℝ) : Set (Fin n → ℝ) :=
  {p | (∀ i, 0 < p i) ∧ dist (WithLp.toLp 2 (fun i ↦ Real.log (p i))) xc < R}

/-- Definitional unfolding of `preimageLogBall`. -/
theorem preimageLogBall_def {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    preimageLogBall xc R =
      {p | (∀ i, 0 < p i) ∧ dist (WithLp.toLp 2 (fun i ↦ Real.log (p i))) xc < R} := by rfl

@[simp, grind =]
theorem mem_preimageLogBall {n : ℕ} {xc : EuclideanSpace ℝ (Fin n)} {R : ℝ} {p : Fin n → ℝ} :
    p ∈ preimageLogBall xc R ↔
      (∀ i, 0 < p i) ∧ dist (WithLp.toLp 2 (fun i ↦ Real.log (p i))) xc < R := by rfl

/-- For nonpositive radius `R ≤ 0`, `preimageLogBall xc R` is empty. -/
theorem preimageLogBall_eq_empty_of_nonpos {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    (hR : R ≤ 0) : preimageLogBall xc R = ∅ := by
  ext p
  simp only [mem_preimageLogBall, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
  exact fun _ ↦ hR.trans dist_nonneg

/-- Coordinatewise `Real.log` maps `preimageLogBall xc R` onto `Metric.ball xc R`. -/
theorem image_log_preimageLogBall {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    (fun p : Fin n → ℝ ↦ WithLp.toLp 2 (fun i ↦ Real.log (p i))) '' preimageLogBall xc R =
      Metric.ball xc R := by
  ext y
  simp only [Set.mem_image, mem_preimageLogBall, Metric.mem_ball]
  constructor
  · rintro ⟨p, ⟨-, hpR⟩, rfl⟩
    exact hpR
  · intro hy
    have hlog : WithLp.toLp 2 (fun i ↦ Real.log (Real.exp (y i))) = y := by
      ext i; exact Real.log_exp (y i)
    exact ⟨fun i ↦ Real.exp (y i), ⟨fun i ↦ Real.exp_pos (y i), hlog.symm ▸ hy⟩, hlog⟩

/-- Restricted homeomorphism between `↥(preimageLogBall xc R)` in positive asset-price coordinates
and the Euclidean open ball `↥(Metric.ball xc R)` in log-price coordinates. -/
def preimageLogBallHomeomorphBall {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    ↥(preimageLogBall xc R) ≃ₜ ↥(Metric.ball xc R) where
  toFun p := ⟨logPriceHomeomorph n ⟨p.1, (mem_preimageLogBall.mp p.2).1⟩,
    Metric.mem_ball.mpr (mem_preimageLogBall.mp p.2).2⟩
  invFun y :=
    ⟨((logPriceHomeomorph n).symm y.1).1,
      mem_preimageLogBall.mpr ⟨((logPriceHomeomorph n).symm y.1).2, by
        convert Metric.mem_ball.mp y.2 using 2
        ext i; exact Real.log_exp (y.1 i)⟩⟩
  left_inv p := by ext i; exact Real.exp_log ((mem_preimageLogBall.mp p.2).1 i)
  right_inv y := by ext i; exact Real.log_exp (y.1 i)
  continuous_toFun :=
    Continuous.subtype_mk
      ((logPriceHomeomorph n).continuous.comp (Continuous.subtype_mk continuous_subtype_val _)) _
  continuous_invFun :=
    Continuous.subtype_mk
      (continuous_subtype_val.comp
        ((logPriceHomeomorph n).symm.continuous.comp continuous_subtype_val))
      _

/-- Definitional unfolding of `preimageLogBallHomeomorphBall`. -/
theorem preimageLogBallHomeomorphBall_def {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (p : ↥(preimageLogBall xc R)) :
    (preimageLogBallHomeomorphBall xc R p).1 =
      logPriceHomeomorph n ⟨p.1, (mem_preimageLogBall.mp p.2).1⟩ := by rfl

@[simp, grind =]
theorem preimageLogBallHomeomorphBall_apply {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (p : ↥(preimageLogBall xc R)) :
    (preimageLogBallHomeomorphBall xc R p).1 = WithLp.toLp 2 (fun i ↦ Real.log (p.1 i)) := by rfl

@[simp, grind =]
theorem preimageLogBallHomeomorphBall_symm_apply {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (y : ↥(Metric.ball xc R)) (i : Fin n) :
    ((preimageLogBallHomeomorphBall xc R).symm y).1 i = Real.exp (y.1 i) := by rfl

/-- `preimageLogBall xc R` is an open subset of `Fin n → ℝ`. -/
theorem isOpen_preimageLogBall {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    IsOpen (preimageLogBall xc R) := by
  have hpos : IsOpen {p : Fin n → ℝ | ∀ i, 0 < p i} := by
    have hEq :
        {p : Fin n → ℝ | ∀ i, 0 < p i} =
          ⋂ i : Fin n, (fun p : Fin n → ℝ ↦ p i) ⁻¹' Set.Ioi 0 := by
      ext p; simp
    rw [hEq]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)
  let U : Set {p : Fin n → ℝ // ∀ i, 0 < p i} := logPriceHomeomorph n ⁻¹' Metric.ball xc R
  have hU : IsOpen U := Metric.isOpen_ball.preimage (logPriceHomeomorph n).continuous
  have himg : Subtype.val '' U = preimageLogBall xc R := by
    ext p
    simp only [U, Set.mem_image, Set.mem_preimage, Metric.mem_ball, Subtype.exists,
      logPriceHomeomorph_apply, mem_preimageLogBall]
    exact ⟨fun ⟨_, hqpos, hqball, hqp⟩ ↦ hqp ▸ ⟨hqpos, hqball⟩,
      fun ⟨hppos, hpball⟩ ↦ ⟨p, hppos, hpball, rfl⟩⟩
  rw [← himg]
  exact hpos.isOpenEmbedding_subtypeVal.isOpenMap U hU

/-- `preimageLogBall xc R` is bounded in `Fin n → ℝ`. -/
theorem isBounded_preimageLogBall {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    Bornology.IsBounded (preimageLogBall xc R) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ)]
  refine ⟨∑ j : Fin n, Real.exp (xc j + |R|), fun p hp ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ ↦ (Real.exp_pos _).le)]
  intro i
  rw [mem_preimageLogBall] at hp
  have hcoord : |Real.log (p i) - xc i| ≤ dist (WithLp.toLp 2 (fun j ↦ Real.log (p j))) xc := by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply, PiLp.toLp_apply, dist_eq_norm] using
      PiLp.norm_apply_le (WithLp.toLp 2 (fun j ↦ Real.log (p j)) - xc) i
  have hlog : Real.log (p i) ≤ xc i + |R| := by
    linarith [le_abs_self (Real.log (p i) - xc i), hp.2.le.trans (le_abs_self R), hcoord]
  have hpi : p i ≤ Real.exp (xc i + |R|) := by
    rw [← Real.exp_log (hp.1 i)]
    exact Real.exp_le_exp.mpr hlog
  have hsum : Real.exp (xc i + |R|) ≤ ∑ j : Fin n, Real.exp (xc j + |R|) :=
    Finset.single_le_sum (f := fun j : Fin n ↦ Real.exp (xc j + |R|))
      (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i)
  rw [Real.norm_eq_abs, abs_of_pos (hp.1 i)]
  exact hpi.trans hsum

/-- For `0 < R`, `preimageLogBall xc R` is nonempty (containing `i ↦ exp (xc i)`). -/
theorem preimageLogBall_nonempty {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    (preimageLogBall xc R).Nonempty := by
  refine ⟨fun i ↦ Real.exp (xc i), mem_preimageLogBall.mpr ⟨fun i ↦ Real.exp_pos (xc i), ?_⟩⟩
  have hEq : WithLp.toLp 2 (fun i ↦ Real.log (Real.exp (xc i))) = xc := by
    ext i; exact Real.log_exp (xc i)
  simpa only [hEq, dist_self] using hR

/-- For `0 < R`, `↥(preimageLogBall xc R)` is a contractible topological space, obtained by
transferring contractibility of `Metric.ball xc R` along `preimageLogBallHomeomorphBall`. -/
theorem contractibleSpace_preimageLogBall {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    (hR : 0 < R) : ContractibleSpace ↥(preimageLogBall xc R) :=
  @Homeomorph.contractibleSpace _ _ _ _ (Metric.contractibleSpace_ball hR)
    (preimageLogBallHomeomorphBall xc R)

/-- For `0 < R`, `preimageLogBall xc R` is path-connected. -/
theorem isPathConnected_preimageLogBall {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    (hR : 0 < R) : IsPathConnected (preimageLogBall xc R) :=
  @isPathConnected_iff_pathConnectedSpace _ _ (preimageLogBall xc R) |>.mpr
    (@ContractibleSpace.instPathConnectedSpace _ _ (contractibleSpace_preimageLogBall xc hR))

/-- For `0 < R`, `↥(preimageLogBall xc R)` is simply connected. -/
theorem simplyConnectedSpace_preimageLogBall {n : ℕ} (xc : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    (hR : 0 < R) : SimplyConnectedSpace ↥(preimageLogBall xc R) :=
  @SimplyConnectedSpace.ofContractible _ _ (contractibleSpace_preimageLogBall xc hR)

/-! ### 2. Outer Parabolic Stefan Differential Operators, Shift & Sign Transformation -/

/-- Parabolic heat residual `(∂_t w - α Δ_x w)(x, t)` of the outer Stefan equation on
`EuclideanSpace ℝ (Fin n)`. -/
def heatResidual {n : ℕ} (α : ℝ) (w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  deriv (fun s ↦ w x s) t - α * Laplacian.laplacian (fun y ↦ w y t) x

/-- Definitional unfolding of `heatResidual`. -/
theorem heatResidual_def {n : ℕ} (α : ℝ) (w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    heatResidual α w x t =
      deriv (fun s ↦ w x s) t - α * Laplacian.laplacian (fun y ↦ w y t) x := by rfl

@[simp, grind =]
theorem heatResidual_zero_field {n : ℕ} (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    heatResidual α (fun _ _ ↦ 0) x t = 0 := by
  simp [heatResidual_def, InnerProductSpace.laplacian_const]

/-- Interface normal velocity `V(x, t) = -⟪∇_x w(x, t), η(x)⟫` in the one-phase outer Stefan
boundary condition on `EuclideanSpace ℝ (Fin n)`. -/
def interfaceNormalVelocity {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  -inner ℝ (gradient (fun y ↦ w y t) x) (η x)

/-- Definitional unfolding of `interfaceNormalVelocity`. -/
theorem interfaceNormalVelocity_def {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    interfaceNormalVelocity w η x t = -inner ℝ (gradient (fun y ↦ w y t) x) (η x) := by rfl

@[simp, grind =]
theorem interfaceNormalVelocity_zero_field {n : ℕ}
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    interfaceNormalVelocity (fun _ _ ↦ 0) η x t = 0 := by
  simp [interfaceNormalVelocity_def]

/-- Unconditional spatial Laplacian invariance under subtracting a constant scalar `w₀`. -/
private lemma laplacian_sub_const_euclidean {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (w₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Laplacian.laplacian (fun y ↦ f y - w₀) x = Laplacian.laplacian f x := by
  have hfderiv : fderiv ℝ (fun y ↦ f y - w₀) = fderiv ℝ f := funext fun _ ↦ fderiv_sub_const w₀
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis _) x,
    congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis f) x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, hfderiv]

/-- Subtracting a constant transaction-delay level `w₀` leaves the outer parabolic heat residual
invariant at every space-time point `(x, t)` without regularity hypotheses on `w`. -/
@[simp]
theorem heatResidual_sub_const {n : ℕ} (α : ℝ) (w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (w₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    heatResidual α (fun y s ↦ w y s - w₀) x t = heatResidual α w x t := by
  rw [heatResidual_def, heatResidual_def, deriv_sub_const, laplacian_sub_const_euclidean]

/-- Subtracting a constant transaction-delay level `w₀` leaves the Stefan interface normal velocity
invariant at every space-time point `(x, t)` without regularity hypotheses on `w`. -/
@[simp]
theorem interfaceNormalVelocity_sub_const {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (w₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    interfaceNormalVelocity (fun y s ↦ w y s - w₀) η x t = interfaceNormalVelocity w η x t := by
  rw [interfaceNormalVelocity_def, interfaceNormalVelocity_def, inner_gradient_left,
    inner_gradient_left, fderiv_sub_const]

/-- Subtracting the constant solid-phase density `w₀` reduces the delayed Gibbs-Thomson condition
`w(x, t) = -k + w₀` to the zero-delay Gibbs-Thomson condition `(w - w₀)(x, t) = -k`. -/
theorem gibbsThomson_sub_const_iff {n : ℕ} (w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (k w₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    w x t = -k + w₀ ↔ w x t - w₀ = -k :=
  ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Under the sign transformation `v := -w`, the parabolic heat residual negates unconditionally:
`heatResidual α (-w) x t = -heatResidual α w x t`. -/
@[simp]
theorem heatResidual_neg {n : ℕ} (α : ℝ) (w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    heatResidual α (fun y s ↦ -w y s) x t = -heatResidual α w x t := by
  have hderiv : deriv (fun s ↦ -w x s) t = -deriv (fun s ↦ w x s) t :=
    deriv.neg (f := fun s ↦ w x s)
  have hlap : Laplacian.laplacian (fun y ↦ -w y t) x = -Laplacian.laplacian (fun y ↦ w y t) x :=
    congrFun (InnerProductSpace.laplacian_neg (f := fun y ↦ w y t)) x
  rw [heatResidual_def, heatResidual_def, hderiv, hlap]
  ring

/-- Under the sign transformation `v := -w`, the normal derivative `⟪∇_x (-w)(x, t), η(x)⟫` equals
the Stefan interface normal velocity `interfaceNormalVelocity w η x t`. -/
theorem inner_gradient_neg_eq_interfaceNormalVelocity {n : ℕ}
    (w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    inner ℝ (gradient (fun y ↦ -w y t) x) (η x) = interfaceNormalVelocity w η x t := by
  have hfderiv : fderiv ℝ (fun y ↦ -w y t) x = -fderiv ℝ (fun y ↦ w y t) x :=
    fderiv_neg (f := fun y ↦ w y t)
  rw [interfaceNormalVelocity_def, inner_gradient_left, inner_gradient_left, hfderiv]
  rfl

/-- Negating the density field negates `interfaceNormalVelocity`. -/
@[simp]
theorem interfaceNormalVelocity_neg {n : ℕ}
    (w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    interfaceNormalVelocity (fun y s ↦ -w y s) η x t = -interfaceNormalVelocity w η x t := by
  have hfderiv : fderiv ℝ (fun y ↦ -w y t) x = -fderiv ℝ (fun y ↦ w y t) x :=
    fderiv_neg (f := fun y ↦ w y t)
  rw [interfaceNormalVelocity_def, interfaceNormalVelocity_def, inner_gradient_left,
    inner_gradient_left, hfderiv, neg_apply, neg_neg]

/-- Rescaled heat-equation identity for `v := -w`: when `α ≠ 0`,
`α⁻¹ ∂_t (-w) - Δ_x (-w) = -α⁻¹ heatResidual α w`. -/
theorem inv_mul_deriv_neg_sub_laplacian_neg {n : ℕ} {α : ℝ} (hα : α ≠ 0)
    (w : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    α⁻¹ * deriv (fun s ↦ -w x s) t - Laplacian.laplacian (fun y ↦ -w y t) x =
      -α⁻¹ * heatResidual α w x t := by
  have hderiv : deriv (fun s ↦ -w x s) t = -deriv (fun s ↦ w x s) t :=
    deriv.neg (f := fun s ↦ w x s)
  have hlap : Laplacian.laplacian (fun y ↦ -w y t) x = -Laplacian.laplacian (fun y ↦ w y t) x :=
    congrFun (InnerProductSpace.laplacian_neg (f := fun y ↦ w y t)) x
  rw [hderiv, hlap, heatResidual_def]
  field_simp [hα]
  ring

/-- The quadratic-linear heat profile `(x, t) ↦ ‖x‖² + 2 n α t` is `C^∞` smooth on
`EuclideanSpace ℝ (Fin n) × ℝ`. -/
theorem contDiff_norm_sq_add_two_dim_mul {n : ℕ} (α : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ ‖p.1‖ ^ 2 + 2 * (n : ℝ) * α * p.2) :=
  ((contDiff_norm_sq ℝ).comp contDiff_fst).add (contDiff_const.mul contDiff_snd)

/-- Genuine `n`-dimensional parabolic heat-equation benchmark: the quadratic-linear profile
`w(x, t) = ‖x‖² + 2 n α t` satisfies `heatResidual α w x t = 0` everywhere on
`EuclideanSpace ℝ (Fin n) × ℝ`. -/
theorem heatResidual_norm_sq_add_two_dim_mul {n : ℕ} (α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    heatResidual α (fun y s ↦ ‖y‖ ^ 2 + 2 * (n : ℝ) * α * s) x t = 0 := by
  have hdt : deriv (fun s : ℝ ↦ ‖x‖ ^ 2 + 2 * (n : ℝ) * α * s) t = 2 * (n : ℝ) * α := by
    simpa only [mul_one] using
      (((hasDerivAt_id' t).const_mul (2 * (n : ℝ) * α)).const_add (‖x‖ ^ 2)).deriv
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ‖y‖ ^ 2 + 2 * (n : ℝ) * α * t
  have hlap : Laplacian.laplacian g x = 2 * (n : ℝ) := by
    have hsub : g = fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 - -(2 * (n : ℝ) * α * t) := by
      ext y; simp only [g, sub_neg_eq_add]
    rw [hsub, laplacian_sub_const_euclidean, TauCeti.laplacian_norm_sq,
      finrank_euclideanSpace_fin]
  rw [heatResidual_def, hdt]
  change 2 * (n : ℝ) * α - α * Laplacian.laplacian g x = 0
  rw [hlap]
  ring

end Papers.arxiv_2012_13432

end
