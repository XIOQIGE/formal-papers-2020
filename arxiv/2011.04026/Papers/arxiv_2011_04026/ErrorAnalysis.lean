module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James T. Wilson, Viacheslav Borovitskiy,
   Alexander Terenin, Peter Mostowsky, Marc Peter Deisenroth, "Pathwise Conditioning of Gaussian
   Processes", Journal of Machine Learning Research 22(105):1-47 (2021), arXiv:2011.04026v1,
   https://arxiv.org/abs/2011.04026. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_2011_04026.ProcessConditioning
public import Papers.arxiv_2011_04026.RFFConcentration
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Sequences

/-!
# Posterior Approximation Error Bounds for Pathwise Conditioning

This module formalizes Section 6.1 ("Posterior approximation errors") of James T. Wilson,
Viacheslav Borovitskiy, Alexander Terenin, Peter Mostowsky, and Marc Peter Deisenroth, *Pathwise
Conditioning of Gaussian Processes* (JMLR 22(105):1–47, 2021; `arXiv:2011.04026v1`).

## Main definitions

* `Papers.arxiv_2011_04026.weightFun`: the canonical kernel weight vector
  `\xi(x) = K_{n,n}^{-1} k(X_n, x)` used in decoupled pathwise updates.
* `Papers.arxiv_2011_04026.linfToL1OpNorm`: the induced matrix operator norm from `\ell^\infty`
  to `\ell^1`.
* `Papers.arxiv_2011_04026.kernelSupNorm`: the supremum norm on continuous two-argument kernels
  over a compact domain.
* `Papers.arxiv_2011_04026.pathwiseCondContinuousMap` and
  `Papers.arxiv_2011_04026.continuousToLp`: the decoupled pathwise conditioning operator on
  `C(s, ℝ)` and the canonical embedding into `L^2(s)`.
* `Papers.arxiv_2011_04026.covUpdateOp` and `Papers.arxiv_2011_04026.rffContKernel`: the
  bounded linear posterior covariance operator on `C(s × s, ℝ)` induced by the decoupled pathwise
  update and the continuous RFF prior kernel on `s × s`.

## Main results

* `Papers.arxiv_2011_04026.wasserstein_L2_posterior_le`: the `2`-Wasserstein bound between
  decoupled approximate and exact Gaussian process posteriors in `L^2(s)` in terms of the prior
  `2`-Wasserstein distance in `C(s)` (Proposition 5).
* `Papers.arxiv_2011_04026.norm_covUpdateOp_apply_le`,
  `Papers.arxiv_2011_04026.integral_norm_covUpdateOp_sub_le`, and
  `Papers.arxiv_2011_04026.exists_rff_posterior_cov_error_bound`: operator norm bound on the
  posterior covariance update map, expected posterior covariance error bound, and its
  `O(\ell^{-1/2})` specialization to random Fourier feature priors (Proposition 6).

## Source correspondence

* Decoupled pathwise update and weight function (Section 6.1):
  `weightFun`, `linfToL1OpNorm`, `kernelSupNorm`, `matheronGPUpdate_eq_sum_weightFun`.
* `L^2` `2`-Wasserstein posterior bound (Section 6.1, Proposition 5):
  `volume_le_ofReal_diam_pow`, `pathwiseCondContinuousMap`, `continuousToLp`,
  `norm_continuousToLp_pathwiseCond_sub_le`, `wasserstein_L2_posterior_le`.
* Posterior covariance error bound (Section 6.1, Proposition 6):
  `covUpdateOp`, `covUpdateOp_self_eq_gpCondKernel`, `cov_decoupledUpdate_eq_covUpdateOp`,
  `norm_covUpdateOp_apply_le`, `integral_norm_covUpdateOp_sub_le`, `rffContKernel`,
  `exists_rff_posterior_cov_error_bound`.

## Formalization notes

* In Section 6.1, Proposition 6 attaches the subscript `\mathcal{C}(\mathcal{X}^2)` to the
  `n \times n` matrix `K_{n,n}^{-1}` in the display formula for `C_2`, whereas lines 1042–1088 of
  the proof define and use the induced matrix operator norm
  `‖K_{n,n}^{-1}‖_{L(\ell^\infty; \ell^1)}`; `covUpdateConst` formalizes this operator norm via
  `linfToL1OpNorm`. Moreover, because `C_2 = 0` at `n = 0` while `covUpdateOp` is the identity
  map (norm `1`), the bound theorems include the explicit domain guard `hn : 1 ≤ n` (see
  `README.md`, `## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace Papers.arxiv_2011_04026

private lemma continuous_finset_sum {ι α β : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) {f : ι → α → β} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

section DecoupledPathwiseUpdate

/-- Canonical kernel-basis weight vector `\xi(x) = \mathbf{K}_{n,n}^{-1} k(\mathbf{X}_n, x)`
used in decoupled pathwise Gaussian process updates. -/
noncomputable def weightFun {X : Type*} {n : ℕ} (k : X → X → ℝ) (xn : Fin n → X) (x : X)
    (i : Fin n) : ℝ :=
  ∑ j : Fin n, (gramMatrix k xn)⁻¹ i j * k (xn j) x

/-- Defining formula for `weightFun`. -/
theorem weightFun_def {X : Type*} {n : ℕ} (k : X → X → ℝ) (xn : Fin n → X) (x : X)
    (i : Fin n) :
    weightFun k xn x i = ∑ j : Fin n, (gramMatrix k xn)⁻¹ i j * k (xn j) x := rfl

/-- `weightFun k xn x` equals the matrix-vector product
`\mathbf{K}_{n,n}^{-1} k(\mathbf{X}_n, x)`. -/
theorem weightFun_eq_mulVec {X : Type*} {n : ℕ} (k : X → X → ℝ) (xn : Fin n → X) (x : X) :
    weightFun k xn x = (gramMatrix k xn)⁻¹.mulVec (fun j ↦ k (xn j) x) := rfl

/-- For a symmetric kernel `k`, Matheron's pathwise update admits the decoupled weight-function
representation `(f \mid \mathbf{y})(x) = f(x) + \xi(x)^\top (\mathbf{y} - f(\mathbf{X}_n))`. -/
theorem matheronGPUpdate_eq_sum_weightFun {X Ω : Type*} {n : ℕ}
    {k : X → X → ℝ} (hk_symm : ∀ x x', k x x' = k x' x)
    (xn : Fin n → X) (y : EuclideanSpace ℝ (Fin n)) (f : X → Ω → ℝ) (x : X) (ω : Ω) :
    matheronGPUpdate k xn y f x ω =
      f x ω + ∑ i : Fin n, weightFun k xn x i * (y.ofLp i - f (xn i) ω) := by
  have hK_tr : (gramMatrix k xn)ᵀ = gramMatrix k xn := by ext i j; exact hk_symm (xn j) (xn i)
  have hKinv_symm : ∀ i j : Fin n, (gramMatrix k xn)⁻¹ i j = (gramMatrix k xn)⁻¹ j i := fun i j ↦ by
    have htr : (gramMatrix k xn)⁻¹ᵀ = (gramMatrix k xn)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, hK_tr]
    exact congrFun (congrFun htr j) i
  simp only [matheronGPUpdate_def, weightFun_def, Finset.sum_mul]
  congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hk_symm x (xn j), hKinv_symm i j]; ring

/-- Quadratic expansion of the exact posterior covariance kernel in terms of `weightFun`. -/
theorem sum_weightFun_quad_eq {X : Type*} {n : ℕ} {k : X → X → ℝ}
    (hk_symm : ∀ x x', k x x' = k x' x) {xn : Fin n → X} (hK : (gramMatrix k xn).PosDef)
    (x x' : X) :
    k x x' - ∑ j : Fin n, k x (xn j) * weightFun k xn x' j -
      ∑ i : Fin n, weightFun k xn x i * k (xn i) x' +
      ∑ i : Fin n, ∑ j : Fin n,
        weightFun k xn x i * weightFun k xn x' j * k (xn i) (xn j) =
    gpCondKernel k xn x x' := by
  let K : Matrix (Fin n) (Fin n) ℝ := gramMatrix k xn
  have hK_tr : Kᵀ = K := by ext i j; exact hk_symm (xn j) (xn i)
  have hKinv_symm : ∀ i j : Fin n, K⁻¹ i j = K⁻¹ j i := fun i j ↦ by
    have htr : K⁻¹ᵀ = K⁻¹ := by rw [Matrix.transpose_nonsing_inv, hK_tr]
    exact congrFun (congrFun htr j) i
  have hKinvK : K⁻¹ * K = 1 :=
    Matrix.nonsing_inv_mul K ((Matrix.isUnit_iff_isUnit_det K).mp hK.isUnit)
  simp only [gpCondKernel_def, weightFun_def]
  have h1 : ∑ j : Fin n, k x (xn j) * ∑ m : Fin n, K⁻¹ j m * k (xn m) x' =
      ∑ i : Fin n, ∑ j : Fin n, k x (xn i) * K⁻¹ i j * k (xn j) x' := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ i : Fin n, (∑ m : Fin n, K⁻¹ i m * k (xn m) x) * k (xn i) x' =
      ∑ i : Fin n, ∑ j : Fin n, k x (xn i) * K⁻¹ i j * k (xn j) x' := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hk_symm (xn i) x, hKinv_symm j i]; ring
  have h3 : ∑ i : Fin n, ∑ j : Fin n,
      (∑ m : Fin n, K⁻¹ i m * k (xn m) x) * (∑ r : Fin n, K⁻¹ j r * k (xn r) x') * k (xn i) (xn j) =
      ∑ i : Fin n, ∑ j : Fin n, k x (xn i) * K⁻¹ i j * k (xn j) x' := by
    have h_in : ∀ i j : Fin n,
        (∑ m : Fin n, K⁻¹ i m * k (xn m) x) *
          (∑ r : Fin n, K⁻¹ j r * k (xn r) x') * k (xn i) (xn j) =
        ∑ m : Fin n, ∑ r : Fin n, k x (xn m) * (K⁻¹ m i * K i j * K⁻¹ j r) * k (xn r) x' := by
      intro i j
      rw [Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hk_symm (xn m) x, hKinv_symm i m]
      change K⁻¹ m i * k x (xn m) * (K⁻¹ j r * k (xn r) x') * K i j =
        k x (xn m) * (K⁻¹ m i * K i j * K⁻¹ j r) * k (xn r) x'
      ring
    simp_rw [h_in]
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    calc
      ∑ i : Fin n, ∑ j : Fin n, k x (xn m) * (K⁻¹ m i * K i j * K⁻¹ j r) * k (xn r) x'
        = k x (xn m) * (∑ j : Fin n, (∑ i : Fin n, K⁻¹ m i * K i j) * K⁻¹ j r) * k (xn r) x' := by
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      _ = k x (xn m) * (∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) m j * K⁻¹ j r) *
            k (xn r) x' := by
            congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [show ∑ i : Fin n, K⁻¹ m i * K i j = (K⁻¹ * K) m j from rfl, hKinvK]
      _ = k x (xn m) * K⁻¹ m r * k (xn r) x' := by simp [Matrix.one_apply]
  rw [h1, h2, h3]; ring

/-- Induced operator norm of a real `n × n` matrix acting from `\ell^\infty(\mathrm{Fin}\, n)` to
`\ell^1(\mathrm{Fin}\, n)`. -/
noncomputable def linfToL1OpNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ v : Fin n → ℝ, (∀ i, |v i| ≤ 1) ∧ r = ∑ i, |A.mulVec v i|}

/-- Defining formula for `linfToL1OpNorm`. -/
theorem linfToL1OpNorm_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    linfToL1OpNorm A =
      sSup {r : ℝ | ∃ v : Fin n → ℝ, (∀ i, |v i| ≤ 1) ∧ r = ∑ i, |A.mulVec v i|} :=
  rfl

private lemma bddAbove_linfToL1Set {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove {r : ℝ | ∃ v : Fin n → ℝ, (∀ i, |v i| ≤ 1) ∧ r = ∑ i, |A.mulVec v i|} := by
  refine ⟨∑ i : Fin n, ∑ j : Fin n, |A i j|, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hv j))

/-- `linfToL1OpNorm A` is always nonnegative. -/
theorem linfToL1OpNorm_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ linfToL1OpNorm A :=
  (le_csSup (bddAbove_linfToL1Set A) ⟨0, fun _ ↦ by simp, by simp⟩)

/-- `\ell^1` norm bound for `A.mulVec v` given an entrywise bound `|v i| ≤ c` with `0 ≤ c`. -/
theorem sum_abs_mulVec_le_of_abs_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) {c : ℝ} (hc : 0 ≤ c) (hv : ∀ i, |v i| ≤ c) :
    ∑ i : Fin n, |A.mulVec v i| ≤ linfToL1OpNorm A * c := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · have hv0 : v = 0 := funext fun i ↦ abs_nonpos_iff.mp (hv i)
    simp [hv0]
  · let w : Fin n → ℝ := fun i ↦ c⁻¹ * v i
    have hw : ∀ i, |w i| ≤ 1 := fun i ↦ by
      simp only [w, abs_mul, abs_of_pos (inv_pos.mpr hc_pos)]
      exact (mul_le_mul_of_nonneg_left (hv i) (inv_nonneg.mpr hc_pos.le)).trans_eq
        (inv_mul_cancel₀ hc_pos.ne')
    have hsup : ∑ i : Fin n, |A.mulVec w i| ≤ linfToL1OpNorm A :=
      le_csSup (bddAbove_linfToL1Set A) ⟨w, hw, rfl⟩
    have hscale : ∑ i : Fin n, |A.mulVec w i| = c⁻¹ * ∑ i : Fin n, |A.mulVec v i| := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmul : A.mulVec w i = c⁻¹ * A.mulVec v i := by
        simp only [w, Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hmul, abs_mul, abs_of_pos (inv_pos.mpr hc_pos)]
    rw [hscale] at hsup
    calc
      ∑ i : Fin n, |A.mulVec v i| = (c⁻¹ * ∑ i : Fin n, |A.mulVec v i|) * c := by
        field_simp [hc_pos.ne']
      _ ≤ linfToL1OpNorm A * c := mul_le_mul_of_nonneg_right hsup hc_pos.le

/-- `\ell^1` norm bound for `A.mulVec v` in terms of `linfToL1OpNorm A` and `⨆ i, |v i|`. -/
theorem sum_abs_mulVec_le_linfToL1OpNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    ∑ i : Fin n, |A.mulVec v i| ≤ linfToL1OpNorm A * (⨆ i : Fin n, |v i|) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hb : BddAbove (Set.range fun i : Fin n ↦ |v i|) := Finite.bddAbove_range _
    exact sum_abs_mulVec_le_of_abs_le A v ((abs_nonneg (v ⟨0, hn⟩)).trans (le_ciSup hb ⟨0, hn⟩))
      (fun i ↦ le_ciSup hb i)

/-- `\ell^1` norm bound on the weight vector `weightFun k xn x` given an entrywise bound on
`k (xn j) x`. -/
theorem sum_abs_weightFun_le {X : Type*} {n : ℕ} (k : X → X → ℝ) (xn : Fin n → X) (x : X)
    {c : ℝ} (hc : 0 ≤ c) (hk : ∀ j : Fin n, |k (xn j) x| ≤ c) :
    ∑ i : Fin n, |weightFun k xn x i| ≤ linfToL1OpNorm (gramMatrix k xn)⁻¹ * c :=
  sum_abs_mulVec_le_of_abs_le (gramMatrix k xn)⁻¹ (fun j ↦ k (xn j) x) hc hk

/-- Supremum norm on continuous two-variable kernels over a compact space. -/
noncomputable def kernelSupNorm {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (c : C(X × X, ℝ)) : ℝ :=
  ‖c‖

/-- Defining formula for `kernelSupNorm`. -/
theorem kernelSupNorm_def {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (c : C(X × X, ℝ)) :
    kernelSupNorm c = ‖c‖ :=
  rfl

end DecoupledPathwiseUpdate

section WassersteinPosteriorBound

/-- The Lebesgue measure of a compact subset `s` of `EuclideanSpace ℝ (Fin d)` is bounded above
by `(Metric.diam s) ^ d`. -/
theorem volume_le_ofReal_diam_pow {d : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : IsCompact s) :
    MeasureTheory.volume s ≤ ENNReal.ofReal (Metric.diam s ^ d) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · let coord (i : Fin d) : Set ℝ := (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i) '' s
    have hcoord_ne (i : Fin d) : (coord i).Nonempty := ⟨x₀.ofLp i, x₀, hx₀, rfl⟩
    have hcoord_bdd (i : Fin d) : Bornology.IsBounded (coord i) := by
      refine isBounded_iff_forall_norm_le.mpr ⟨‖x₀‖ + Metric.diam s, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have hd : dist x x₀ ≤ Metric.diam s := Metric.dist_le_diam_of_mem hs.isBounded hx hx₀
      rw [dist_eq_norm] at hd
      exact (PiLp.norm_apply_le x i).trans (by linarith [norm_sub_norm_le x x₀])
    let a : Fin d → ℝ := fun i ↦ sInf (coord i)
    let b : Fin d → ℝ := fun i ↦ sSup (coord i)
    have hsub : s ⊆ {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x.ofLp i ∈ Set.Icc (a i) (b i)} :=
      fun x hx i ↦ ⟨csInf_le (hcoord_bdd i).bddBelow ⟨x, hx, rfl⟩,
        le_csSup (hcoord_bdd i).bddAbove ⟨x, hx, rfl⟩⟩
    have hwidth (i : Fin d) : 0 ≤ b i - a i ∧ b i - a i ≤ Metric.diam s := by
      have ha_le : a i ≤ x₀.ofLp i := csInf_le (hcoord_bdd i).bddBelow ⟨x₀, hx₀, rfl⟩
      have hle_b : x₀.ofLp i ≤ b i := le_csSup (hcoord_bdd i).bddAbove ⟨x₀, hx₀, rfl⟩
      refine ⟨by linarith, ?_⟩
      have hb_le : b i ≤ a i + Metric.diam s := by
        refine csSup_le (hcoord_ne i) ?_
        rintro _ ⟨x, hx, rfl⟩
        have hle_a : x.ofLp i - Metric.diam s ≤ a i := by
          refine le_csInf (hcoord_ne i) ?_
          rintro _ ⟨y, hy, rfl⟩
          have h1 : |x.ofLp i - y.ofLp i| ≤ ‖x - y‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
          have hxy := h1.trans ((dist_eq_norm x y).symm.le.trans
            (Metric.dist_le_diam_of_mem hs.isBounded hx hy))
          linarith [(abs_sub_le_iff.mp hxy).1]
        linarith
      linarith
    have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
    have hbox_vol :
        MeasureTheory.volume
          {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x.ofLp i ∈ Set.Icc (a i) (b i)} =
        ∏ i : Fin d, ENNReal.ofReal (b i - a i) := by
      have hbox_eq :
          (⇑(MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm) ⁻¹'
            (Set.univ.pi fun i : Fin d ↦ Set.Icc (a i) (b i)) =
          {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x.ofLp i ∈ Set.Icc (a i) (b i)} := by
        ext x; simp [Pi.le_def, forall_and]
      rw [← hbox_eq, hmp.measure_preimage
        (MeasurableSet.univ_pi fun i ↦ measurableSet_Icc).nullMeasurableSet,
        MeasureTheory.volume_pi_pi]
      exact Finset.prod_congr rfl fun i _ ↦ Real.volume_Icc
    calc
      MeasureTheory.volume s
        ≤ MeasureTheory.volume
            {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x.ofLp i ∈ Set.Icc (a i) (b i)} :=
          measure_mono hsub
      _ = ∏ i : Fin d, ENNReal.ofReal (b i - a i) := hbox_vol
      _ ≤ ∏ _ : Fin d, ENNReal.ofReal (Metric.diam s) :=
          Finset.prod_le_prod fun i _ ↦ ENNReal.ofReal_le_ofReal (hwidth i).2
      _ = ENNReal.ofReal (Metric.diam s) ^ d := by simp
      _ = ENNReal.ofReal (Metric.diam s ^ d) :=
          (ENNReal.ofReal_pow Metric.diam_nonneg d).symm

/-- Decoupled pathwise conditioning operator mapping continuous sample paths `g : C(s, ℝ)` to
updated continuous sample paths `x ↦ g x + \sum_i \xi_i(x) (y_i - g(x_i))`. -/
noncomputable def pathwiseCondContinuousMap {d n : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k_cont : C(s × s, ℝ)) (hk_cont : ∀ p : s × s, k_cont p = k p.1.1 p.2.1)
    (xn : Fin n → s) (y : EuclideanSpace ℝ (Fin n)) (g : C(s, ℝ)) : C(s, ℝ) where
  toFun x := g x + ∑ i : Fin n, weightFun k (fun j ↦ (xn j).1) x.1 i * (y.ofLp i - g (xn i))
  continuous_toFun := by
    refine g.continuous.add (continuous_finset_sum Finset.univ fun i _ ↦ ?_)
    have hw : Continuous (fun x : s ↦ weightFun k (fun j ↦ (xn j).1) x.1 i) := by
      simp only [weightFun_def]
      refine continuous_finset_sum Finset.univ fun j _ ↦ continuous_const.mul ?_
      have heq : (fun x : s ↦ k (xn j).1 x.1) = fun x : s ↦ k_cont (xn j, x) :=
        funext fun x ↦ (hk_cont (xn j, x)).symm
      rw [heq]
      exact k_cont.continuous.comp ((continuous_const (y := xn j)).prodMk continuous_id)
    exact hw.mul continuous_const

/-- Pointwise evaluation of `pathwiseCondContinuousMap`. -/
@[simp]
theorem pathwiseCondContinuousMap_apply {d n : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k_cont : C(s × s, ℝ)) (hk_cont : ∀ p : s × s, k_cont p = k p.1.1 p.2.1)
    (xn : Fin n → s) (y : EuclideanSpace ℝ (Fin n)) (g : C(s, ℝ)) (x : s) :
    pathwiseCondContinuousMap k k_cont hk_cont xn y g x =
      g x + ∑ i : Fin n, weightFun k (fun j ↦ (xn j).1) x.1 i * (y.ofLp i - g (xn i)) :=
  rfl

private lemma comap_subtype_volume_univ {d : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : IsCompact s) :
    (MeasureTheory.volume.comap (Subtype.val : s → EuclideanSpace ℝ (Fin d))) Set.univ =
      MeasureTheory.volume s :=
  ((MeasurableEmbedding.subtype_coe hs.measurableSet).comap_apply
    MeasureTheory.volume Set.univ).trans (by simp)

/-- Canonical embedding of continuous functions on a compact subset `s` of `ℝ^d` into `L^2(s)`. -/
noncomputable def continuousToLp {d : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace s]
    (f : C(s, ℝ)) :
    MeasureTheory.Lp ℝ 2
      (MeasureTheory.volume.comap (Subtype.val : s → EuclideanSpace ℝ (Fin d))) :=
  have : IsFiniteMeasure
      (MeasureTheory.volume.comap (Subtype.val : s → EuclideanSpace ℝ (Fin d))) :=
    ⟨by rw [comap_subtype_volume_univ (isCompact_iff_compactSpace.mpr ‹CompactSpace s›)]
        exact (isCompact_iff_compactSpace.mpr ‹CompactSpace s›).measure_lt_top⟩
  (MemLp.of_bound
    (f.continuous.aestronglyMeasurable :
      AEStronglyMeasurable (fun x : s ↦ f x)
        (MeasureTheory.volume.comap (Subtype.val : s → EuclideanSpace ℝ (Fin d)))) ‖f‖
    (ae_of_all _ fun x : s ↦ by
      simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f x)).toLp
    (fun x : s ↦ f x)

/-- Almost-everywhere representative of `continuousToLp f` on `s`. -/
theorem continuousToLp_coeFn {d : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace s]
    (f : C(s, ℝ)) :
    (continuousToLp f : s → ℝ) =ᵐ[MeasureTheory.volume.comap
      (Subtype.val : s → EuclideanSpace ℝ (Fin d))] fun x : s ↦ f x := by
  have : IsFiniteMeasure
      (MeasureTheory.volume.comap (Subtype.val : s → EuclideanSpace ℝ (Fin d))) :=
    ⟨by rw [comap_subtype_volume_univ (isCompact_iff_compactSpace.mpr ‹CompactSpace s›)]
        exact (isCompact_iff_compactSpace.mpr ‹CompactSpace s›).measure_lt_top⟩
  have hf_mem : MemLp (fun x : s ↦ f x) 2
      (MeasureTheory.volume.comap (Subtype.val : s → EuclideanSpace ℝ (Fin d))) :=
    MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun x : s ↦ by
        simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f x)
  exact hf_mem.coeFn_toLp

/-- `L^2(s)` norm bound for `continuousToLp f` in terms of `‖f‖` and `(volume s).toReal`. -/
theorem norm_continuousToLp_le_sqrt_volume {d : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace s] (f : C(s, ℝ)) :
    ‖continuousToLp f‖ ≤ Real.sqrt (MeasureTheory.volume s).toReal * ‖f‖ := by
  have hs : IsCompact s := isCompact_iff_compactSpace.mpr ‹CompactSpace s›
  have : IsFiniteMeasure
      (MeasureTheory.volume.comap (Subtype.val : s → EuclideanSpace ℝ (Fin d))) :=
    ⟨by rw [comap_subtype_volume_univ hs]; exact hs.measure_lt_top⟩
  have hnorm_eq : ‖continuousToLp f‖ =
      (eLpNorm (fun x : s ↦ f x) 2
        (MeasureTheory.volume.comap (Subtype.val : s → EuclideanSpace ℝ (Fin d)))).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (continuousToLp_coeFn f)]
  have hel_le : eLpNorm (fun x : s ↦ f x) 2
        (MeasureTheory.volume.comap (Subtype.val : s → EuclideanSpace ℝ (Fin d))) ≤
      (MeasureTheory.volume.comap (Subtype.val : s → EuclideanSpace ℝ (Fin d))) Set.univ ^
        ((2 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal ‖f‖ :=
    eLpNorm_le_of_ae_bound f.continuous.aestronglyMeasurable (ae_of_all _ fun x : s ↦ by
      simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f x)
  rw [hnorm_eq]
  have hne_top :
      (MeasureTheory.volume.comap (Subtype.val : s → EuclideanSpace ℝ (Fin d))) Set.univ ^
        ((2 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal ‖f‖ ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (measure_ne_top (MeasureTheory.volume.comap (Subtype.val : s → EuclideanSpace ℝ (Fin d)))
          Set.univ)) ENNReal.ofReal_ne_top
  have htoReal := ENNReal.toReal_mono hne_top hel_le
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (norm_nonneg f),
    comap_subtype_volume_univ hs, ENNReal.toReal_ofNat] at htoReal
  rw [Real.sqrt_eq_rpow, one_div]
  exact htoReal

/-- `L^2(s)` norm bound for `continuousToLp f` in terms of `(Metric.diam s) ^ (d / 2)` and
`‖f‖`. -/
theorem norm_continuousToLp_le {d : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace s] (f : C(s, ℝ)) :
    ‖continuousToLp f‖ ≤ (Metric.diam s) ^ ((d : ℝ) / 2) * ‖f‖ := by
  have hvol : (MeasureTheory.volume s).toReal ≤ Metric.diam s ^ d :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (volume_le_ofReal_diam_pow (isCompact_iff_compactSpace.mpr ‹CompactSpace s›))).trans_eq
      (ENNReal.toReal_ofReal (pow_nonneg Metric.diam_nonneg d))
  have hsqrt : Real.sqrt (MeasureTheory.volume s).toReal ≤ (Metric.diam s) ^ ((d : ℝ) / 2) := by
    calc
      Real.sqrt (MeasureTheory.volume s).toReal
        ≤ Real.sqrt (Metric.diam s ^ d) := Real.sqrt_le_sqrt hvol
      _ = ((Metric.diam s) ^ (d : ℝ)) ^ ((1 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, Real.rpow_natCast]
      _ = (Metric.diam s) ^ ((d : ℝ) / 2) := by rw [← Real.rpow_mul Metric.diam_nonneg]; ring_nf
  exact (norm_continuousToLp_le_sqrt_volume f).trans
    (mul_le_mul_of_nonneg_right hsqrt (norm_nonneg f))

/-- Lipschitz constant `C₁ = √2 · diam(s)^{d/2} · √(1 + ‖k‖_{C(s^2)}^2 · ‖K_{n,n}^{-1}‖_{∞→1}^2)`
for the decoupled pathwise conditioning map from `C(s, ℝ)` to `L^2(s)`. -/
noncomputable def wassersteinLipschitzConst {d n : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace s] (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k_cont : C(s × s, ℝ)) (xn : Fin n → s) : ℝ :=
  Real.sqrt 2 * (Metric.diam s) ^ ((d : ℝ) / 2) *
    Real.sqrt (1 + ‖k_cont‖ ^ 2 * linfToL1OpNorm (gramMatrix k (fun j ↦ (xn j).1))⁻¹ ^ 2)

/-- `wassersteinLipschitzConst` is nonnegative. -/
theorem wassersteinLipschitzConst_nonneg {d n : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace s] (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k_cont : C(s × s, ℝ)) (xn : Fin n → s) :
    0 ≤ wassersteinLipschitzConst k k_cont xn := by
  unfold wassersteinLipschitzConst
  have h1 : 0 ≤ (Metric.diam s) ^ ((d : ℝ) / 2) := Real.rpow_nonneg Metric.diam_nonneg _
  positivity

/-- Pathwise Lipschitz bound for `continuousToLp ∘ pathwiseCondContinuousMap` from `C(s, ℝ)`
into `L^2(s)`. -/
theorem norm_continuousToLp_pathwiseCond_sub_le {d n : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace s]
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k_cont : C(s × s, ℝ)) (hk_cont : ∀ p : s × s, k_cont p = k p.1.1 p.2.1)
    (xn : Fin n → s) (y : EuclideanSpace ℝ (Fin n)) (g₁ g₂ : C(s, ℝ)) :
    ‖continuousToLp (pathwiseCondContinuousMap k k_cont hk_cont xn y g₁) -
        continuousToLp (pathwiseCondContinuousMap k k_cont hk_cont xn y g₂)‖ ≤
      wassersteinLipschitzConst k k_cont xn * ‖g₁ - g₂‖ := by
  let φ₁ := pathwiseCondContinuousMap k k_cont hk_cont xn y g₁
  let φ₂ := pathwiseCondContinuousMap k k_cont hk_cont xn y g₂
  have hsub_lp : continuousToLp φ₁ - continuousToLp φ₂ = continuousToLp (φ₁ - φ₂) := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (continuousToLp φ₁) (continuousToLp φ₂),
      continuousToLp_coeFn φ₁, continuousToLp_coeFn φ₂, continuousToLp_coeFn (φ₁ - φ₂)] with
      x hx h1 h2 h12
    rw [hx, Pi.sub_apply, h1, h2, h12]; rfl
  rw [hsub_lp]
  let A : ℝ := linfToL1OpNorm (gramMatrix k (fun j ↦ (xn j).1))⁻¹
  let B : ℝ := Real.sqrt 2 * Real.sqrt (1 + ‖k_cont‖ ^ 2 * A ^ 2)
  have hB_nonneg : 0 ≤ B := by positivity
  have hpt (x : s) : |(φ₁ - φ₂) x| ≤ B * ‖g₁ - g₂‖ := by
    have hdiff : (φ₁ - φ₂) x =
        (g₁ - g₂) x - ∑ i : Fin n, weightFun k (fun j ↦ (xn j).1) x.1 i * (g₁ - g₂) (xn i) := by
      simp only [φ₁, φ₂, ContinuousMap.sub_apply, pathwiseCondContinuousMap_apply]
      have hsub_sum :
          (∑ i : Fin n, weightFun k (fun j ↦ (xn j).1) x.1 i * (y.ofLp i - g₁ (xn i))) -
            (∑ i : Fin n, weightFun k (fun j ↦ (xn j).1) x.1 i * (y.ofLp i - g₂ (xn i))) =
          -(∑ i : Fin n, weightFun k (fun j ↦ (xn j).1) x.1 i * (g₁ (xn i) - g₂ (xn i))) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith [hsub_sum]
    have hw_sum : ∑ i : Fin n, |weightFun k (fun j ↦ (xn j).1) x.1 i| ≤ A * ‖k_cont‖ := by
      refine sum_abs_weightFun_le k (fun j ↦ (xn j).1) x.1 (norm_nonneg k_cont) fun j ↦ ?_
      rw [← hk_cont (xn j, x)]; exact ContinuousMap.norm_coe_le_norm k_cont (xn j, x)
    have hsum_le :
        |∑ i : Fin n, weightFun k (fun j ↦ (xn j).1) x.1 i * (g₁ - g₂) (xn i)| ≤
          A * ‖k_cont‖ * ‖g₁ - g₂‖ := by
      calc
        |∑ i : Fin n, weightFun k (fun j ↦ (xn j).1) x.1 i * (g₁ - g₂) (xn i)|
          ≤ ∑ i : Fin n, |weightFun k (fun j ↦ (xn j).1) x.1 i * (g₁ - g₂) (xn i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, |weightFun k (fun j ↦ (xn j).1) x.1 i| * ‖g₁ - g₂‖ :=
            Finset.sum_le_sum fun i _ ↦ by
              rw [abs_mul]; gcongr; exact ContinuousMap.norm_coe_le_norm (g₁ - g₂) (xn i)
        _ = (∑ i : Fin n, |weightFun k (fun j ↦ (xn j).1) x.1 i|) * ‖g₁ - g₂‖ :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ (A * ‖k_cont‖) * ‖g₁ - g₂‖ := mul_le_mul_of_nonneg_right hw_sum (norm_nonneg _)
    have h1 : |(g₁ - g₂) x| ≤ ‖g₁ - g₂‖ := ContinuousMap.norm_coe_le_norm (g₁ - g₂) x
    have hsq : |(φ₁ - φ₂) x| ^ 2 ≤ (B * ‖g₁ - g₂‖) ^ 2 := by
      have habs : |(φ₁ - φ₂) x| ≤ ‖g₁ - g₂‖ + A * ‖k_cont‖ * ‖g₁ - g₂‖ := by
        rw [hdiff]; exact (abs_sub _ _).trans (add_le_add h1 hsum_le)
      have hB_sq : B ^ 2 = 2 * (1 + ‖k_cont‖ ^ 2 * A ^ 2) := by
        simp only [B, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖k_cont‖ ^ 2 * A ^ 2)]
      calc
        |(φ₁ - φ₂) x| ^ 2
          ≤ (‖g₁ - g₂‖ + A * ‖k_cont‖ * ‖g₁ - g₂‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ ≤ 2 * ‖g₁ - g₂‖ ^ 2 + 2 * (A * ‖k_cont‖ * ‖g₁ - g₂‖) ^ 2 := by
            nlinarith [sq_nonneg (‖g₁ - g₂‖ - A * ‖k_cont‖ * ‖g₁ - g₂‖)]
        _ = 2 * (1 + ‖k_cont‖ ^ 2 * A ^ 2) * ‖g₁ - g₂‖ ^ 2 := by ring
        _ = B ^ 2 * ‖g₁ - g₂‖ ^ 2 := by rw [hB_sq]
        _ = (B * ‖g₁ - g₂‖) ^ 2 := by ring
    nlinarith [abs_nonneg ((φ₁ - φ₂) x), mul_nonneg hB_nonneg (norm_nonneg (g₁ - g₂))]
  have hnorm_phi : ‖φ₁ - φ₂‖ ≤ B * ‖g₁ - g₂‖ :=
    (ContinuousMap.norm_le _ (mul_nonneg hB_nonneg (norm_nonneg _))).mpr hpt
  calc
    ‖continuousToLp (φ₁ - φ₂)‖
      ≤ (Metric.diam s) ^ ((d : ℝ) / 2) * ‖φ₁ - φ₂‖ := norm_continuousToLp_le (φ₁ - φ₂)
    _ ≤ (Metric.diam s) ^ ((d : ℝ) / 2) * (B * ‖g₁ - g₂‖) :=
        mul_le_mul_of_nonneg_left hnorm_phi (Real.rpow_nonneg Metric.diam_nonneg _)
    _ = wassersteinLipschitzConst k k_cont xn * ‖g₁ - g₂‖ := by
        simp only [wassersteinLipschitzConst, B, A]; ring

/-- **`L^2` `2`-Wasserstein posterior bound**: pushing forward prior path laws
`μtilde` and `μ` on `C(s, ℝ)` through the decoupled pathwise conditioning map and `L^2(s)`
embedding increases the `2`-Wasserstein distance by at most `wassersteinLipschitzConst k k_cont xn`.
-/
theorem wasserstein_L2_posterior_le {d n : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace s]
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (k_cont : C(s × s, ℝ)) (hk_cont : ∀ p : s × s, k_cont p = k p.1.1 p.2.1)
    (xn : Fin n → s) (y : EuclideanSpace ℝ (Fin n))
    [MeasurableSpace C(s, ℝ)] [OpensMeasurableSpace C(s, ℝ)]
    [MeasurableSpace (MeasureTheory.Lp ℝ 2
      (MeasureTheory.volume.comap (Subtype.val : s → EuclideanSpace ℝ (Fin d))))]
    [BorelSpace (MeasureTheory.Lp ℝ 2
      (MeasureTheory.volume.comap (Subtype.val : s → EuclideanSpace ℝ (Fin d))))]
    (μtilde μ : Measure C(s, ℝ)) [IsProbabilityMeasure μtilde] [IsProbabilityMeasure μ] :
    TauCeti.wassersteinEDist 2
        (μtilde.map (continuousToLp ∘ pathwiseCondContinuousMap k k_cont hk_cont xn y))
        (μ.map (continuousToLp ∘ pathwiseCondContinuousMap k k_cont hk_cont xn y)) ≤
      ENNReal.ofReal (wassersteinLipschitzConst k k_cont xn) *
        TauCeti.wassersteinEDist 2 μtilde μ := by
  have hs : IsCompact s := isCompact_iff_compactSpace.mpr ‹CompactSpace s›
  let ν : Measure s := MeasureTheory.volume.comap (Subtype.val : s → EuclideanSpace ℝ (Fin d))
  have : IsFiniteMeasure ν :=
    ⟨by rw [comap_subtype_volume_univ hs]; exact hs.measure_lt_top⟩
  have : SecondCountableTopology (EuclideanSpace ℝ (Fin d)) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.secondCountableTopology
  have : SecondCountableTopology s := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology (MeasureTheory.Lp ℝ 2 ν) := inferInstance
  let C₁ : ℝ := wassersteinLipschitzConst k k_cont xn
  have hC₁ : 0 ≤ C₁ := wassersteinLipschitzConst_nonneg k k_cont xn
  let K : ℝ≥0 := ⟨C₁, hC₁⟩
  have hLip :
      LipschitzWith K (continuousToLp ∘ pathwiseCondContinuousMap k k_cont hk_cont xn y) := by
    refine LipschitzWith.of_dist_le_mul fun g₁ g₂ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [dist_eq_norm, dist_eq_norm g₁ g₂]
    exact norm_continuousToLp_pathwiseCond_sub_le k k_cont hk_cont xn y g₁ g₂
  have hMeas : Measurable (continuousToLp ∘ pathwiseCondContinuousMap k k_cont hk_cont xn y) :=
    hLip.continuous.measurable
  have hK_eq : (K : ℝ≥0∞) = ENNReal.ofReal C₁ := (ENNReal.ofReal_eq_coe_nnreal hC₁).symm
  rw [← hK_eq]
  exact TauCeti.wassersteinEDist_map_le_mul (p := 2) measurable_edist hMeas hLip μtilde μ

end WassersteinPosteriorBound

section PosteriorCovarianceError

/-- Continuity of the pointwise posterior covariance update expression on `s × s`. -/
theorem continuous_covUpdateLinearMap_apply {X : Type*} [TopologicalSpace X] {n : ℕ}
    {s : Set X} (k : X → X → ℝ) (k_cont : C(s × s, ℝ))
    (hk_cont : ∀ p : s × s, k_cont p = k p.1.1 p.2.1) (xn : Fin n → s) (c : C(s × s, ℝ)) :
    Continuous (fun p : s × s ↦
      c p - ∑ j : Fin n, c (p.1, xn j) * weightFun k (fun r ↦ (xn r).1) p.2.1 j -
        ∑ i : Fin n, weightFun k (fun r ↦ (xn r).1) p.1.1 i * c (xn i, p.2) +
        ∑ i : Fin n, ∑ j : Fin n,
          weightFun k (fun r ↦ (xn r).1) p.1.1 i * c (xn i, xn j) *
            weightFun k (fun r ↦ (xn r).1) p.2.1 j) := by
  let ξ (x : s) (i : Fin n) : ℝ := weightFun k (fun r ↦ (xn r).1) x.1 i
  have hξ_cont (i : Fin n) : Continuous (fun x : s ↦ ξ x i) := by
    simp only [ξ, weightFun_def]
    refine continuous_finset_sum Finset.univ fun m _ ↦
      (continuous_const (y := (gramMatrix k (fun r ↦ (xn r).1))⁻¹ i m)).mul ?_
    have heq : (fun x : s ↦ k (xn m).1 x.1) = fun x : s ↦ k_cont (xn m, x) :=
      funext fun x ↦ (hk_cont (xn m, x)).symm
    rw [heq]; exact k_cont.continuous.comp ((continuous_const (y := xn m)).prodMk continuous_id)
  refine ((c.continuous.sub ?_).sub ?_).add ?_
  · exact continuous_finset_sum Finset.univ fun j _ ↦
      (c.continuous.comp (continuous_fst.prodMk (continuous_const (y := xn j)))).mul
        ((hξ_cont j).comp continuous_snd)
  · exact continuous_finset_sum Finset.univ fun i _ ↦
      ((hξ_cont i).comp continuous_fst).mul
        (c.continuous.comp ((continuous_const (y := xn i)).prodMk continuous_snd))
  · exact continuous_finset_sum Finset.univ fun i _ ↦
      continuous_finset_sum Finset.univ fun j _ ↦
        (((hξ_cont i).comp continuous_fst).mul
          (continuous_const (y := c (xn i, xn j)))).mul
          ((hξ_cont j).comp continuous_snd)

/-- Underlying `ℝ`-linear map of the posterior covariance update operator on `C(s × s, ℝ)`. -/
noncomputable def covUpdateLinearMap {X : Type*} [TopologicalSpace X] {n : ℕ} {s : Set X}
    (k : X → X → ℝ) (k_cont : C(s × s, ℝ)) (hk_cont : ∀ p : s × s, k_cont p = k p.1.1 p.2.1)
    (xn : Fin n → s) : C(s × s, ℝ) →ₗ[ℝ] C(s × s, ℝ) :=
  let ξ (x : s) (i : Fin n) : ℝ := weightFun k (fun r ↦ (xn r).1) x.1 i
  { toFun := fun c ↦
      { toFun := fun p ↦
          c p - ∑ j : Fin n, c (p.1, xn j) * ξ p.2 j -
            ∑ i : Fin n, ξ p.1 i * c (xn i, p.2) +
            ∑ i : Fin n, ∑ j : Fin n, ξ p.1 i * c (xn i, xn j) * ξ p.2 j
        continuous_toFun := continuous_covUpdateLinearMap_apply k k_cont hk_cont xn c }
    map_add' := fun c₁ c₂ ↦ by
      ext p; simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply]
      simp_rw [show ∀ j : Fin n, (c₁ (p.1, xn j) + c₂ (p.1, xn j)) * ξ p.2 j =
          c₁ (p.1, xn j) * ξ p.2 j + c₂ (p.1, xn j) * ξ p.2 j from fun _ ↦ by ring,
        show ∀ i : Fin n, ξ p.1 i * (c₁ (xn i, p.2) + c₂ (xn i, p.2)) =
          ξ p.1 i * c₁ (xn i, p.2) + ξ p.1 i * c₂ (xn i, p.2) from fun _ ↦ by ring,
        show ∀ i j : Fin n, ξ p.1 i * (c₁ (xn i, xn j) + c₂ (xn i, xn j)) * ξ p.2 j =
          ξ p.1 i * c₁ (xn i, xn j) * ξ p.2 j + ξ p.1 i * c₂ (xn i, xn j) * ξ p.2 j from
          fun _ _ ↦ by ring, Finset.sum_add_distrib]; ring
    map_smul' := fun r c ↦ by
      ext p
      simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
      simp_rw [show ∀ j : Fin n, r * c (p.1, xn j) * ξ p.2 j =
          r * (c (p.1, xn j) * ξ p.2 j) from fun _ ↦ by ring,
        show ∀ i : Fin n, ξ p.1 i * (r * c (xn i, p.2)) =
          r * (ξ p.1 i * c (xn i, p.2)) from fun _ ↦ by ring,
        show ∀ i j : Fin n, ξ p.1 i * (r * c (xn i, xn j)) * ξ p.2 j =
          r * (ξ p.1 i * c (xn i, xn j) * ξ p.2 j) from fun _ _ ↦ by ring,
        ← Finset.mul_sum]; ring }

/-- Supremum norm bound for `covUpdateLinearMap k k_cont hk_cont xn c`. -/
theorem norm_covUpdateLinearMap_apply_le {X : Type*} [TopologicalSpace X] {n : ℕ}
    {s : Set X} [CompactSpace s]
    (k : X → X → ℝ) (k_cont : C(s × s, ℝ)) (hk_cont : ∀ p : s × s, k_cont p = k p.1.1 p.2.1)
    (xn : Fin n → s) (c : C(s × s, ℝ)) :
    ‖covUpdateLinearMap k k_cont hk_cont xn c‖ ≤
      (1 + linfToL1OpNorm (gramMatrix k (fun r ↦ (xn r).1))⁻¹ * ‖k_cont‖) ^ 2 * ‖c‖ := by
  let ξ (x : s) (i : Fin n) : ℝ := weightFun k (fun r ↦ (xn r).1) x.1 i
  let A : ℝ := linfToL1OpNorm (gramMatrix k (fun r ↦ (xn r).1))⁻¹
  have hA : 0 ≤ A := linfToL1OpNorm_nonneg _
  have hξ_sum (x : s) : ∑ i : Fin n, |ξ x i| ≤ A * ‖k_cont‖ := by
    refine sum_abs_weightFun_le k (fun r ↦ (xn r).1) x.1 (norm_nonneg k_cont) fun j ↦ ?_
    rw [← hk_cont (xn j, x)]; exact ContinuousMap.norm_coe_le_norm k_cont (xn j, x)
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun p ↦ ?_
  simp only [covUpdateLinearMap, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk,
    Real.norm_eq_abs]
  have h0 : |c p| ≤ ‖c‖ := ContinuousMap.norm_coe_le_norm c p
  have h1 : |∑ j : Fin n, c (p.1, xn j) * ξ p.2 j| ≤ ‖c‖ * (A * ‖k_cont‖) := by
    calc
      |∑ j : Fin n, c (p.1, xn j) * ξ p.2 j|
        ≤ ∑ j : Fin n, |c (p.1, xn j) * ξ p.2 j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin n, ‖c‖ * |ξ p.2 j| := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right
            (ContinuousMap.norm_coe_le_norm c (p.1, xn j)) (abs_nonneg _)
      _ = ‖c‖ * ∑ j : Fin n, |ξ p.2 j| := (Finset.mul_sum _ _ _).symm
      _ ≤ ‖c‖ * (A * ‖k_cont‖) := mul_le_mul_of_nonneg_left (hξ_sum p.2) (norm_nonneg c)
  have h2 : |∑ i : Fin n, ξ p.1 i * c (xn i, p.2)| ≤ ‖c‖ * (A * ‖k_cont‖) := by
    calc
      |∑ i : Fin n, ξ p.1 i * c (xn i, p.2)|
        ≤ ∑ i : Fin n, |ξ p.1 i * c (xn i, p.2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, |ξ p.1 i| * ‖c‖ := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left
            (ContinuousMap.norm_coe_le_norm c (xn i, p.2)) (abs_nonneg _)
      _ = ‖c‖ * ∑ i : Fin n, |ξ p.1 i| := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ ‖c‖ * (A * ‖k_cont‖) := mul_le_mul_of_nonneg_left (hξ_sum p.1) (norm_nonneg c)
  have h3 : |∑ i : Fin n, ∑ j : Fin n, ξ p.1 i * c (xn i, xn j) * ξ p.2 j| ≤
      ‖c‖ * (A * ‖k_cont‖) ^ 2 := by
    have hprod : ‖c‖ * (∑ i : Fin n, |ξ p.1 i|) * (∑ j : Fin n, |ξ p.2 j|) =
        ∑ i : Fin n, ∑ j : Fin n, |ξ p.1 i| * ‖c‖ * |ξ p.2 j| := by
      rw [Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    calc
      |∑ i : Fin n, ∑ j : Fin n, ξ p.1 i * c (xn i, xn j) * ξ p.2 j|
        ≤ ∑ i : Fin n, ∑ j : Fin n, |ξ p.1 i * c (xn i, xn j) * ξ p.2 j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, |ξ p.1 i| * ‖c‖ * |ξ p.2 j| :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, abs_mul]; gcongr; exact ContinuousMap.norm_coe_le_norm c (xn i, xn j)
      _ = ‖c‖ * (∑ i : Fin n, |ξ p.1 i|) * (∑ j : Fin n, |ξ p.2 j|) := hprod.symm
      _ ≤ ‖c‖ * (A * ‖k_cont‖) * (A * ‖k_cont‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hξ_sum p.1) (norm_nonneg c))
            (hξ_sum p.2) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (mul_nonneg (norm_nonneg c) (mul_nonneg hA (norm_nonneg k_cont)))
      _ = ‖c‖ * (A * ‖k_cont‖) ^ 2 := by ring
  have htri1 := abs_add_le
    (c p - ∑ j : Fin n, c (p.1, xn j) * ξ p.2 j - ∑ i : Fin n, ξ p.1 i * c (xn i, p.2))
    (∑ i : Fin n, ∑ j : Fin n, ξ p.1 i * c (xn i, xn j) * ξ p.2 j)
  have htri2 := abs_sub
    (c p - ∑ j : Fin n, c (p.1, xn j) * ξ p.2 j) (∑ i : Fin n, ξ p.1 i * c (xn i, p.2))
  have htri3 := abs_sub (c p) (∑ j : Fin n, c (p.1, xn j) * ξ p.2 j)
  linarith [show ‖c‖ + ‖c‖ * (A * ‖k_cont‖) + ‖c‖ * (A * ‖k_cont‖) +
      ‖c‖ * (A * ‖k_cont‖) ^ 2 = (1 + A * ‖k_cont‖) ^ 2 * ‖c‖ by ring]

/-- Bounded linear operator on `C(s × s, ℝ)` sending a prior covariance kernel `c` to the
posterior covariance kernel under decoupled pathwise conditioning with weights `weightFun k xn`. -/
noncomputable def covUpdateOp {X : Type*} [TopologicalSpace X] {n : ℕ} {s : Set X} [CompactSpace s]
    (k : X → X → ℝ) (k_cont : C(s × s, ℝ)) (hk_cont : ∀ p : s × s, k_cont p = k p.1.1 p.2.1)
    (xn : Fin n → s) : C(s × s, ℝ) →L[ℝ] C(s × s, ℝ) :=
  LinearMap.mkContinuous (covUpdateLinearMap k k_cont hk_cont xn)
    ((1 + linfToL1OpNorm (gramMatrix k (fun r ↦ (xn r).1))⁻¹ * ‖k_cont‖) ^ 2)
    (norm_covUpdateLinearMap_apply_le k k_cont hk_cont xn)

/-- Pointwise evaluation of `covUpdateOp`. -/
@[simp]
theorem covUpdateOp_apply {X : Type*} [TopologicalSpace X] {n : ℕ} {s : Set X} [CompactSpace s]
    (k : X → X → ℝ) (k_cont : C(s × s, ℝ)) (hk_cont : ∀ p : s × s, k_cont p = k p.1.1 p.2.1)
    (xn : Fin n → s) (c : C(s × s, ℝ)) (p : s × s) :
    covUpdateOp k k_cont hk_cont xn c p =
      c p - ∑ j : Fin n, c (p.1, xn j) * weightFun k (fun r ↦ (xn r).1) p.2.1 j -
        ∑ i : Fin n, weightFun k (fun r ↦ (xn r).1) p.1.1 i * c (xn i, p.2) +
        ∑ i : Fin n, ∑ j : Fin n,
          weightFun k (fun r ↦ (xn r).1) p.1.1 i * c (xn i, xn j) *
            weightFun k (fun r ↦ (xn r).1) p.2.1 j := rfl

/-- Applying `covUpdateOp` to the prior kernel `k_cont` itself recovers the exact posterior
covariance kernel `gpCondKernel` whenever `k` is symmetric and `gramMatrix k xn` is positive
definite. -/
theorem covUpdateOp_self_eq_gpCondKernel {X : Type*} [TopologicalSpace X] {n : ℕ} {s : Set X}
    [CompactSpace s] {k : X → X → ℝ} (hk_symm : ∀ x x', k x x' = k x' x)
    (k_cont : C(s × s, ℝ)) (hk_cont : ∀ p : s × s, k_cont p = k p.1.1 p.2.1)
    {xn : Fin n → s} (hK : (gramMatrix k (fun i ↦ (xn i).1)).PosDef) (p : s × s) :
    covUpdateOp k k_cont hk_cont xn k_cont p =
      gpCondKernel k (fun i ↦ (xn i).1) p.1.1 p.2.1 := by
  simp only [covUpdateOp_apply, hk_cont]
  simp_rw [show ∀ i j : Fin n,
    weightFun k (fun r ↦ (xn r).1) p.1.1 i * k (xn i).1 (xn j).1 *
      weightFun k (fun r ↦ (xn r).1) p.2.1 j =
    weightFun k (fun r ↦ (xn r).1) p.1.1 i * weightFun k (fun r ↦ (xn r).1) p.2.1 j *
      k (xn i).1 (xn j).1 from fun _ _ ↦ by ring]
  exact sum_weightFun_quad_eq hk_symm hK p.1.1 p.2.1

/-- General covariance identity for a linear pathwise update
`g(x) + \sum_i \xi_i(x) (y_i - g(x_i))` when `g` has covariance kernel `c`. -/
theorem cov_decoupledUpdate_eq {X Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {g : X → Ω → ℝ} {c : X → X → ℝ}
    (hg_mem : ∀ a : X, MemLp (g a) 2 P)
    (hg_cov : ∀ a b : X, cov[g a, g b; P] = c a b)
    (ξ : X → Fin n → ℝ) (xn : Fin n → X) (y : EuclideanSpace ℝ (Fin n)) (x x' : X) :
    cov[fun ω ↦ g x ω + ∑ i : Fin n, ξ x i * (y.ofLp i - g (xn i) ω),
        fun ω ↦ g x' ω + ∑ j : Fin n, ξ x' j * (y.ofLp j - g (xn j) ω); P] =
      c x x' - ∑ j : Fin n, c x (xn j) * ξ x' j - ∑ i : Fin n, ξ x i * c (xn i) x' +
        ∑ i : Fin n, ∑ j : Fin n, ξ x i * c (xn i) (xn j) * ξ x' j := by
  let S (z : X) (ω : Ω) : ℝ := ∑ i : Fin n, ξ z i * g (xn i) ω
  have hS_mem (z : X) : MemLp (S z) 2 P := by
    have hS_eq : S z = ∑ i : Fin n, fun ω ↦ ξ z i * g (xn i) ω := by ext ω; simp [S]
    rw [hS_eq]; exact memLp_finsetSum' Finset.univ fun i _ ↦ (hg_mem (xn i)).const_mul (ξ z i)
  have hrew (z : X) :
      (fun ω ↦ g z ω + ∑ i : Fin n, ξ z i * (y.ofLp i - g (xn i) ω)) =
      fun ω ↦ (g z - S z) ω + ∑ i : Fin n, ξ z i * y.ofLp i := by
    funext ω; simp only [S, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
  rw [hrew x, hrew x',
    covariance_add_const_left ((hg_mem x).sub (hS_mem x) |>.integrable (by simp)),
    covariance_add_const_right ((hg_mem x').sub (hS_mem x') |>.integrable (by simp))]
  change cov[fun ω ↦ g x ω - S x ω, fun ω ↦ g x' ω - S x' ω; P] = _
  rw [covariance_fun_sub_fun_sub (hg_mem x) (hS_mem x) (hg_mem x') (hS_mem x'),
    covariance_fun_sum_right (fun j ↦ (hg_mem (xn j)).const_mul (ξ x' j)) (hg_mem x),
    covariance_fun_sum_left (fun i ↦ (hg_mem (xn i)).const_mul (ξ x i)) (hg_mem x'),
    covariance_fun_sum_left (fun i ↦ (hg_mem (xn i)).const_mul (ξ x i)) (hS_mem x')]
  simp_rw [covariance_const_mul_right, covariance_const_mul_left, hg_cov]
  refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ rfl ?_) ?_) ?_
  · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  · rfl
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [covariance_fun_sum_right (fun j ↦ (hg_mem (xn j)).const_mul (ξ x' j)) (hg_mem (xn i))]
    simp_rw [covariance_const_mul_right, hg_cov]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For any stochastic process `g` whose covariance kernel on `s` is `c : C(s × s, ℝ)`,
`covUpdateOp k k_cont hk_cont xn c` is the posterior covariance kernel of the decoupled pathwise
update `g(x) + \sum_i \xi_i(x) (y_i - g(x_i))`. -/
theorem cov_decoupledUpdate_eq_covUpdateOp {X Ω : Type*} [TopologicalSpace X] [MeasurableSpace Ω]
    {n : ℕ} {s : Set X} [CompactSpace s] {P : Measure Ω} [IsProbabilityMeasure P]
    (k : X → X → ℝ) (k_cont : C(s × s, ℝ)) (hk_cont : ∀ p : s × s, k_cont p = k p.1.1 p.2.1)
    (xn : Fin n → s) (y : EuclideanSpace ℝ (Fin n))
    {g : X → Ω → ℝ} {c : C(s × s, ℝ)}
    (hg_mem : ∀ a : s, MemLp (g a.1) 2 P)
    (hg_cov : ∀ a b : s, cov[g a.1, g b.1; P] = c (a, b)) (p : s × s) :
    cov[fun ω ↦ g p.1.1 ω +
          ∑ i : Fin n, weightFun k (fun r ↦ (xn r).1) p.1.1 i * (y.ofLp i - g (xn i).1 ω),
        fun ω ↦ g p.2.1 ω +
          ∑ j : Fin n, weightFun k (fun r ↦ (xn r).1) p.2.1 j * (y.ofLp j - g (xn j).1 ω); P] =
      covUpdateOp k k_cont hk_cont xn c p := by
  rw [covUpdateOp_apply]
  exact cov_decoupledUpdate_eq (g := fun a : s ↦ g a.1) (c := fun a b : s ↦ c (a, b)) hg_mem hg_cov
    (fun a : s ↦ weightFun k (fun r ↦ (xn r).1) a.1) xn y p.1 p.2

/-- Constant `C₂ = n (1 + ‖K_{n,n}^{-1}‖_{∞→1} ‖k‖_{C(s^2)})^2` bounding the operator norm of
`covUpdateOp` on `C(s × s, ℝ)`. -/
noncomputable def covUpdateConst {X : Type*} [TopologicalSpace X] {n : ℕ} {s : Set X}
    [CompactSpace s] (k : X → X → ℝ) (k_cont : C(s × s, ℝ)) (xn : Fin n → s) : ℝ :=
  (n : ℝ) * (1 + linfToL1OpNorm (gramMatrix k (fun i ↦ (xn i).1))⁻¹ * ‖k_cont‖) ^ 2

/-- `covUpdateConst` is nonnegative. -/
theorem covUpdateConst_nonneg {X : Type*} [TopologicalSpace X] {n : ℕ} {s : Set X}
    [CompactSpace s] (k : X → X → ℝ) (k_cont : C(s × s, ℝ)) (xn : Fin n → s) :
    0 ≤ covUpdateConst k k_cont xn := by
  unfold covUpdateConst
  positivity

/-- Operator norm bound `‖covUpdateOp k k_cont hk_cont xn c‖ ≤ C₂ * ‖c‖` for `1 ≤ n`, where
`C₂ = n (1 + ‖K_{n,n}^{-1}‖_{∞→1} ‖k‖_{C(s^2)})^2` (`covUpdateConst`). -/
theorem norm_covUpdateOp_apply_le {X : Type*} [TopologicalSpace X] {n : ℕ} (hn : 1 ≤ n)
    {s : Set X} [CompactSpace s]
    (k : X → X → ℝ) (k_cont : C(s × s, ℝ)) (hk_cont : ∀ p : s × s, k_cont p = k p.1.1 p.2.1)
    (xn : Fin n → s) (c : C(s × s, ℝ)) :
    ‖covUpdateOp k k_cont hk_cont xn c‖ ≤ covUpdateConst k k_cont xn * ‖c‖ := by
  have h1 : ‖covUpdateOp k k_cont hk_cont xn c‖ ≤
      (1 + linfToL1OpNorm (gramMatrix k (fun i ↦ (xn i).1))⁻¹ * ‖k_cont‖) ^ 2 * ‖c‖ :=
    ContinuousLinearMap.le_of_opNorm_le (covUpdateOp k k_cont hk_cont xn)
      (LinearMap.mkContinuous_norm_le (covUpdateLinearMap k k_cont hk_cont xn) (by positivity)
        (norm_covUpdateLinearMap_apply_le k k_cont hk_cont xn)) c
  have hB : 0 ≤ (1 + linfToL1OpNorm (gramMatrix k (fun i ↦ (xn i).1))⁻¹ * ‖k_cont‖) ^ 2 * ‖c‖ :=
    by positivity
  exact (le_mul_of_one_le_left hB (Nat.one_le_cast.mpr hn)).trans' h1 |>.trans_eq
    (by unfold covUpdateConst; ring)

/-- **Expected posterior covariance error bound**: for a random continuous
prior covariance kernel `k_tilde : Φ → C(s × s, ℝ)` with integrable prior supremum error
`‖k_tilde φ - k_cont‖`, the expected supremum error between the decoupled approximate posterior
covariance `covUpdateOp k k_cont hk_cont xn (k_tilde φ)` and the exact posterior covariance
`covUpdateOp k k_cont hk_cont xn k_cont` is at most `C₂ * E[‖k_tilde φ - k_cont‖]`. -/
theorem integral_norm_covUpdateOp_sub_le {X Φ : Type*} [TopologicalSpace X] [MeasurableSpace Φ]
    {P : Measure Φ} {n : ℕ} (hn : 1 ≤ n) {s : Set X} [CompactSpace s]
    (k : X → X → ℝ) (k_cont : C(s × s, ℝ)) (hk_cont : ∀ p : s × s, k_cont p = k p.1.1 p.2.1)
    (xn : Fin n → s) {k_tilde : Φ → C(s × s, ℝ)}
    (hk_meas :
      AEStronglyMeasurable (fun φ ↦ covUpdateOp k k_cont hk_cont xn (k_tilde φ - k_cont)) P)
    (hint : Integrable (fun φ ↦ ‖k_tilde φ - k_cont‖) P) :
    ∫ φ, ‖covUpdateOp k k_cont hk_cont xn (k_tilde φ) -
        covUpdateOp k k_cont hk_cont xn k_cont‖ ∂P ≤
      covUpdateConst k k_cont xn * ∫ φ, ‖k_tilde φ - k_cont‖ ∂P := by
  have hsub (φ : Φ) :
      covUpdateOp k k_cont hk_cont xn (k_tilde φ) - covUpdateOp k k_cont hk_cont xn k_cont =
        covUpdateOp k k_cont hk_cont xn (k_tilde φ - k_cont) :=
    (map_sub (covUpdateOp k k_cont hk_cont xn) (k_tilde φ) k_cont).symm
  simp_rw [hsub]
  have hpt (φ : Φ) :
      ‖covUpdateOp k k_cont hk_cont xn (k_tilde φ - k_cont)‖ ≤
        covUpdateConst k k_cont xn * ‖k_tilde φ - k_cont‖ :=
    norm_covUpdateOp_apply_le hn k k_cont hk_cont xn (k_tilde φ - k_cont)
  have hint_lhs :
      Integrable (fun φ ↦ ‖covUpdateOp k k_cont hk_cont xn (k_tilde φ - k_cont)‖) P :=
    (hint.const_mul (covUpdateConst k k_cont xn)).mono' hk_meas.norm
      (ae_of_all _ fun φ ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact hpt φ)
  exact (integral_mono hint_lhs (hint.const_mul _) hpt).trans_eq (integral_const_mul _ _)

/-- Continuous two-argument empirical random Fourier feature kernel on `s × s`. -/
noncomputable def rffContKernel {d ℓ : ℕ} (s : Set (EuclideanSpace ℝ (Fin d)))
    (param : (Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ)) : C(s × s, ℝ) where
  toFun p := rffKernel ℓ param.1 param.2 p.1.1 p.2.1
  continuous_toFun := by
    simp only [rffKernel_def, rffFeature_def]
    fun_prop

/-- Pointwise evaluation of `rffContKernel`. -/
@[simp]
theorem rffContKernel_apply {d ℓ : ℕ} (s : Set (EuclideanSpace ℝ (Fin d)))
    (param : (Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ)) (p : s × s) :
    rffContKernel s param p = rffKernel ℓ param.1 param.2 p.1.1 p.2.1 :=
  rfl

/-- Continuity of the stationary kernel `spectralKernel ρ` on `ℝ^d`. -/
theorem continuous_spectralKernel {d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ] :
    Continuous (spectralKernel ρ) :=
  continuous_iff_seqContinuous.2 fun u z hu ↦
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun _ ↦ Continuous.aestronglyMeasurable (by fun_prop)) (integrable_const 1)
      (fun _ ↦ ae_of_all _ fun _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
      (ae_of_all _ fun w ↦
        ((by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦
          Real.cos (2 * Real.pi * ⟪w, y⟫)).tendsto z).comp hu)

/-- Continuous stationary kernel `(x, x') ↦ spectralKernel ρ (x - x')` restricted to `s × s`. -/
noncomputable def spectralContKernel {d : ℕ} (s : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ] : C(s × s, ℝ) where
  toFun p := spectralKernel ρ (p.1.1 - p.2.1)
  continuous_toFun :=
    (continuous_spectralKernel ρ).comp
      (continuous_subtype_val.fst'.sub continuous_subtype_val.snd')

/-- Pointwise evaluation of `spectralContKernel`. -/
@[simp]
theorem spectralContKernel_apply {d : ℕ} (s : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ] (p : s × s) :
    spectralContKernel s ρ p = spectralKernel ρ (p.1.1 - p.2.1) :=
  rfl

private lemma continuous_rffContKernel {d ℓ : ℕ} {s : Set (EuclideanSpace ℝ (Fin d))} :
    Continuous (rffContKernel s :
      ((Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ)) → C(s × s, ℝ)) :=
  ContinuousMap.continuous_of_continuous_uncurry (rffContKernel s) (by
    simp only [Function.uncurry_def, rffContKernel_apply, rffKernel_def, rffFeature_def]
    fun_prop)

/-- **`O(\ell^{-1/2})` posterior covariance error bound for Random Fourier Features**: for any
spectral probability measure `ρ` on `ℝ^d` with finite second moment, compact domain `s ⊆ ℝ^d`, and
`n ≥ 1` training points `xn : Fin n → s`, there exists `C₃ ≥ 0` (independent of `n`, `xn`, and `ℓ`)
such that for every `ℓ ≥ 1`, the expected supremum error between the RFF-updated posterior
covariance kernel and the exact posterior covariance kernel is bounded by `ℓ^{-1/2} * C₂ * C₃`. -/
theorem exists_rff_posterior_cov_error_bound {d : ℕ}
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ]
    (hρ_moment : Integrable (fun w ↦ ‖w‖ ^ 2) ρ)
    {s : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace s] :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ {n : ℕ} (_ : 1 ≤ n) (xn : Fin n → s) (ℓ : ℕ), 1 ≤ ℓ →
      ∫ param,
          ‖covUpdateOp (fun x x' ↦ spectralKernel ρ (x - x')) (spectralContKernel s ρ)
              (fun _ ↦ rfl) xn (rffContKernel s param) -
            covUpdateOp (fun x x' ↦ spectralKernel ρ (x - x')) (spectralContKernel s ρ)
              (fun _ ↦ rfl) xn (spectralContKernel s ρ)‖
        ∂(rffLaw ℓ ρ) ≤
        (ℓ : ℝ) ^ (-(1 : ℝ) / 2) *
          covUpdateConst (fun x x' ↦ spectralKernel ρ (x - x')) (spectralContKernel s ρ) xn *
          C₃ := by
  have hs : IsCompact s := isCompact_iff_compactSpace.mpr ‹CompactSpace s›
  obtain ⟨C₃, hC₃_nonneg, hC₃⟩ := exists_rff_uniform_error_bound ρ hρ_moment hs
  refine ⟨C₃, hC₃_nonneg, fun {n} hn xn ℓ hℓ ↦ ?_⟩
  let k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x x' ↦ spectralKernel ρ (x - x')
  let k_cont : C(s × s, ℝ) := spectralContKernel s ρ
  let hk_cont : ∀ p : s × s, k_cont p = k p.1.1 p.2.1 := fun _ ↦ rfl
  have hcont_diff : Continuous (fun param : (Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ) ↦
      rffContKernel s param - k_cont) :=
    continuous_rffContKernel.sub continuous_const
  have hcont_op : Continuous (fun param : (Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ) ↦
      covUpdateOp k k_cont hk_cont xn (rffContKernel s param - k_cont)) :=
    (covUpdateOp k k_cont hk_cont xn).continuous.comp hcont_diff
  have hint_prior :
      Integrable (fun param : (Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ) ↦
        ‖rffContKernel s param - k_cont‖) (rffLaw ℓ ρ) := by
    refine Integrable.of_bound hcont_diff.norm.aestronglyMeasurable 3 (ae_of_all _ fun param ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (ContinuousMap.norm_le _ (by norm_num)).mpr fun p ↦ ?_
    simp only [ContinuousMap.sub_apply, rffContKernel_apply, k_cont, spectralContKernel_apply,
      Real.norm_eq_abs]
    have h1 := rffKernel_abs_le_two param.1 param.2 p.1.1 p.2.1
    have h2 := spectralKernel_abs_le_one ρ (p.1.1 - p.2.1)
    linarith [abs_sub (rffKernel ℓ param.1 param.2 p.1.1 p.2.1) (spectralKernel ρ (p.1.1 - p.2.1))]
  have hstep1 := integral_norm_covUpdateOp_sub_le hn k k_cont hk_cont xn
    hcont_op.aestronglyMeasurable hint_prior
  have hnorm_eq (param : (Fin ℓ → EuclideanSpace ℝ (Fin d)) × (Fin ℓ → ℝ)) :
      ‖rffContKernel s param - k_cont‖ =
        ⨆ p : s × s,
          |rffKernel ℓ param.1 param.2 p.1.1 p.2.1 - spectralKernel ρ (p.1.1 - p.2.1)| := by
    rw [ContinuousMap.norm_eq_iSup_norm]
    rfl
  simp_rw [hnorm_eq] at hstep1
  have hC₂_nonneg : 0 ≤ covUpdateConst k k_cont xn := covUpdateConst_nonneg k k_cont xn
  calc
    ∫ param, ‖covUpdateOp k k_cont hk_cont xn (rffContKernel s param) -
        covUpdateOp k k_cont hk_cont xn k_cont‖ ∂(rffLaw ℓ ρ)
      ≤ covUpdateConst k k_cont xn *
          ∫ param, (⨆ p : s × s,
            |rffKernel ℓ param.1 param.2 p.1.1 p.2.1 - spectralKernel ρ (p.1.1 - p.2.1)|)
            ∂(rffLaw ℓ ρ) := hstep1
    _ ≤ covUpdateConst k k_cont xn * (C₃ * (ℓ : ℝ) ^ (-(1 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left (hC₃ ℓ hℓ) hC₂_nonneg
    _ = (ℓ : ℝ) ^ (-(1 : ℝ) / 2) * covUpdateConst k k_cont xn * C₃ := by ring

end PosteriorCovarianceError

end Papers.arxiv_2011_04026
