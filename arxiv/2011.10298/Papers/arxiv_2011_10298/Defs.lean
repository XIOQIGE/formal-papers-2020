module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matilde Gargiani, Andrea Zanelli, Quoc
   Tran-Dinh, Moritz Diehl, Frank Hutter, "Convergence Analysis of Homotopy-SGD for non-convex
   optimization", arXiv:2011.10298 (v1), https://arxiv.org/abs/2011.10298. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Katyusha
public import PaperLib.Probability.StochasticGeometry.EuclideanTour.Basic
public import Mathlib.Topology.Connected.PathConnected

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Problem Formulation, Mini-Batch Oracle, and Homotopy-SGD Algorithm

Core optimization problem and algorithm definitions from Sections 1–2 and Algorithm 1 of
*Convergence Analysis of Homotopy-SGD for non-convex optimization* (`arXiv:2011.10298v1`,
`iclr2021_conference.tex`):

1. **Homotopy parameter cube $[0, 1]^z$**:
   - Target homotopy parameter `targetParam z` ($(1, \dots, 1) \in [0, 1]^z$), scalar embedding
     `scalarParam s`, convexity `convex_unitCube`, and connectedness `isConnected_unitCube`.
2. **Finite-sum problem and mini-batch stochastic gradient oracle (Section 1)**:
   - Finite-sum objective `TauCeti.finiteSumObj` and full gradient `TauCeti.finiteSumGrad`, with
     derivative `hasFDerivAt_finiteSumObj` and $L$-smoothness
     `hasLipschitzGrad_finiteSumObj`.
   - Mini-batch masks `IsMiniBatchMask` and mini-batch gradient estimator `miniBatchGrad`, with
     full-batch recovery `miniBatchGrad_fullBatch` and unbiasedness `miniBatchGrad_unbiased`.
3. **Homotopy-Stochastic Gradient Descent (Section 2, Algorithm 1)**:
   - Homotopy step schedules `IsHomotopySchedule`, cumulative parameter trajectories
     `homotopyParamSeq` and `homotopyScalarSeq`, inner SGD steps `sgdStep` / `sgdIter`, and
     outer H-SGD trajectories `hsgdIter` / `hsgdInnerIter`.

## Main declarations

- `Papers.arxiv_2011_10298.targetParam`, `Papers.arxiv_2011_10298.scalarParam`,
  `Papers.arxiv_2011_10298.convex_unitCube`, `Papers.arxiv_2011_10298.isConnected_unitCube`.
- `Papers.arxiv_2011_10298.hasFDerivAt_finiteSumObj`,
  `Papers.arxiv_2011_10298.hasLipschitzGrad_finiteSumObj`,
  `Papers.arxiv_2011_10298.IsMiniBatchMask`, `Papers.arxiv_2011_10298.miniBatchGrad`,
  `Papers.arxiv_2011_10298.miniBatchGrad_fullBatch`,
  `Papers.arxiv_2011_10298.miniBatchGrad_unbiased`.
- `Papers.arxiv_2011_10298.IsHomotopySchedule`, `Papers.arxiv_2011_10298.homotopyParamSeq`,
  `Papers.arxiv_2011_10298.homotopyScalarSeq`, `Papers.arxiv_2011_10298.sgdStep`,
  `Papers.arxiv_2011_10298.sgdIter`, `Papers.arxiv_2011_10298.hsgdIter`,
  `Papers.arxiv_2011_10298.hsgdInnerIter`.

## Source correspondence

- `\label{eq: main_problem}` (`iclr2021_conference.tex:107-112`): `TauCeti.finiteSumObj`,
  `TauCeti.finiteSumGrad`, `hasFDerivAt_finiteSumObj`, `hasLipschitzGrad_finiteSumObj`,
  `IsMiniBatchMask`, `miniBatchGrad`, `miniBatchGrad_unbiased`.
- `\label{eq:main_sgd_iter}` (`iclr2021_conference.tex:114-117`): `sgdStep`, `sgdIter`.
- `\label{alg:hsgd}` (`iclr2021_conference.tex:152-168`): `IsHomotopySchedule`,
  `homotopyParamSeq`, `homotopyScalarSeq`, `hsgdIter`, `hsgdInnerIter`.

## Formalization Notes

None in this module. -/

@[expose] public section

noncomputable section

open Finset MeasureTheory Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2011_10298

/-! ### Homotopy parameter cube $[0, 1]^z$ -/

/-- The target homotopy parameter $(1, \dots, 1) \in [0, 1]^z$. -/
def targetParam (z : ℕ) : EuclideanSpace ℝ (Fin z) :=
  WithLp.toLp 2 (fun _ : Fin z ↦ (1 : ℝ))

/-- Defining formula for `targetParam`. -/
theorem targetParam_def (z : ℕ) :
    targetParam z = WithLp.toLp 2 (fun _ : Fin z ↦ (1 : ℝ)) := rfl

@[simp, grind =]
theorem targetParam_apply (z : ℕ) (j : Fin z) : targetParam z j = 1 := rfl

/-- The target homotopy parameter $(1, \dots, 1)$ lies in $[0, 1]^z$. -/
theorem targetParam_mem_unitCube (z : ℕ) : targetParam z ∈ EuclideanSpace.unitCube z :=
  fun _ ↦ ⟨zero_le_one, le_rfl⟩

/-- Embedding of a scalar homotopy parameter $\lambda \in \mathbb{R}$ into the 1D parameter space
`EuclideanSpace ℝ (Fin 1)`. -/
def scalarParam (s : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ s)

/-- Defining formula for `scalarParam`. -/
theorem scalarParam_def (s : ℝ) :
    scalarParam s = WithLp.toLp 2 (fun _ : Fin 1 ↦ s) := rfl

@[simp, grind =]
theorem scalarParam_apply (s : ℝ) (j : Fin 1) : scalarParam s j = s := rfl

@[simp]
theorem scalarParam_zero : scalarParam 0 = 0 := by
  ext j; simp

@[simp]
theorem scalarParam_one : scalarParam 1 = targetParam 1 := by
  ext j; simp

@[grind =]
theorem scalarParam_mem_unitCube_iff {s : ℝ} :
    scalarParam s ∈ EuclideanSpace.unitCube 1 ↔ 0 ≤ s ∧ s ≤ 1 := by
  simp [EuclideanSpace.mem_unitCube_iff]

@[simp]
theorem norm_scalarParam_sub (s₁ s₂ : ℝ) :
    ‖scalarParam s₁ - scalarParam s₂‖ = |s₁ - s₂| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

/-- The parameter cube $[0, 1]^z$ is convex. -/
theorem convex_unitCube (z : ℕ) : Convex ℝ (EuclideanSpace.unitCube z) := by
  intro x hx y hy a b ha hb hab j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact (convex_Icc (0 : ℝ) 1) (hx j) (hy j) ha hb hab

/-- The parameter cube $[0, 1]^z$ is connected. -/
theorem isConnected_unitCube (z : ℕ) : IsConnected (EuclideanSpace.unitCube z) :=
  ⟨⟨0, EuclideanSpace.zero_mem_unitCube z⟩, (convex_unitCube z).isPreconnected⟩

/-! ### Finite-sum objective and mini-batch stochastic gradient oracle (Section 1) -/

section FiniteSum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Fréchet derivative of `TauCeti.finiteSumObj f_j` is
`innerSL ℝ (TauCeti.finiteSumGrad grad_j w)`. -/
theorem hasFDerivAt_finiteSumObj {N : ℕ} {f_j : Fin N → E → ℝ} {grad_j : Fin N → E → E} {w : E}
    (hderiv : ∀ j : Fin N, HasFDerivAt (f_j j) (innerSL ℝ (grad_j j w)) w) :
    HasFDerivAt (TauCeti.finiteSumObj f_j) (innerSL ℝ (TauCeti.finiteSumGrad grad_j w)) w := by
  have hsum : HasFDerivAt (fun x : E ↦ ∑ j : Fin N, f_j j x)
      (∑ j : Fin N, innerSL ℝ (grad_j j w)) w :=
    HasFDerivAt.fun_sum (fun j _ ↦ hderiv j)
  have hconst := hsum.const_mul (N : ℝ)⁻¹
  refine (hconst.congr_fderiv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u ↦ by simp [TauCeti.finiteSumObj_def])
  ext v
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
    innerSL_apply_apply, TauCeti.finiteSumGrad_def, real_inner_smul_left, smul_eq_mul]
  rw [sum_inner]

/-- If each component $f_j$ is $L$-smooth (`TauCeti.HasLipschitzGrad L (f_j j) (grad_j j)`),
then the finite-sum objective `TauCeti.finiteSumObj f_j` is $L$-smooth with gradient
`TauCeti.finiteSumGrad grad_j` (covering also `N = 0` via `0 ≤ L`). -/
theorem hasLipschitzGrad_finiteSumObj {N : ℕ} {L : ℝ} {f_j : Fin N → E → ℝ}
    {grad_j : Fin N → E → E} (hL : 0 ≤ L)
    (hsmooth : ∀ j : Fin N, TauCeti.HasLipschitzGrad L (f_j j) (grad_j j)) :
    TauCeti.HasLipschitzGrad L (TauCeti.finiteSumObj f_j) (TauCeti.finiteSumGrad grad_j) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨hL, fun w ↦ hasFDerivAt_finiteSumObj (fun j ↦ (hsmooth j).hasFDerivAt w),
      fun x y ↦ ?_⟩
    simp only [TauCeti.finiteSumGrad_def, CharP.cast_eq_zero, inv_zero, univ_eq_empty, sum_empty,
      smul_zero, sub_self, norm_zero]
    exact mul_nonneg hL (norm_nonneg _)
  · exact TauCeti.hasLipschitzGrad_finiteSumObj hN hsmooth

/-- Predicate for a mini-batch subsampling vector $\xi \in \{0, 1\}^N$ of size
$\|\xi\|_1 = M$ (`iclr2021_conference.tex:112`). -/
def IsMiniBatchMask {N : ℕ} (M : ℕ) (ξ : Fin N → ℝ) : Prop :=
  (∀ j : Fin N, ξ j = 0 ∨ ξ j = 1) ∧ ∑ j : Fin N, ξ j = (M : ℝ)

/-- Defining formula for `IsMiniBatchMask`. -/
theorem isMiniBatchMask_def {N : ℕ} (M : ℕ) (ξ : Fin N → ℝ) :
    IsMiniBatchMask M ξ = ((∀ j : Fin N, ξ j = 0 ∨ ξ j = 1) ∧ ∑ j : Fin N, ξ j = (M : ℝ)) := rfl

@[simp, grind =]
theorem isMiniBatchMask_iff {N : ℕ} {M : ℕ} {ξ : Fin N → ℝ} :
    IsMiniBatchMask M ξ ↔ (∀ j : Fin N, ξ j = 0 ∨ ξ j = 1) ∧ ∑ j : Fin N, ξ j = (M : ℝ) :=
  Iff.rfl

/-- Mini-batch stochastic gradient estimate
$g(w, \xi) = \frac{1}{M} \sum_{j=1}^N \xi_j \nabla f_j(w)$ (`iclr2021_conference.tex:112`). -/
def miniBatchGrad {N : ℕ} (grad_j : Fin N → E → E) (M : ℕ) (w : E) (ξ : Fin N → ℝ) : E :=
  (M : ℝ)⁻¹ • ∑ j : Fin N, ξ j • grad_j j w

/-- Defining formula for `miniBatchGrad`. -/
theorem miniBatchGrad_def {N : ℕ} (grad_j : Fin N → E → E) (M : ℕ) (w : E) (ξ : Fin N → ℝ) :
    miniBatchGrad grad_j M w ξ = (M : ℝ)⁻¹ • ∑ j : Fin N, ξ j • grad_j j w := rfl

@[simp, grind =]
theorem miniBatchGrad_apply {N : ℕ} (grad_j : Fin N → E → E) (M : ℕ) (w : E) (ξ : Fin N → ℝ) :
    miniBatchGrad grad_j M w ξ = (M : ℝ)⁻¹ • ∑ j : Fin N, ξ j • grad_j j w := rfl

/-- When $M = N$ and $\xi = (1, \dots, 1)$, the mini-batch gradient equals the full finite-sum
gradient `TauCeti.finiteSumGrad`. -/
theorem miniBatchGrad_fullBatch {N : ℕ} (grad_j : Fin N → E → E) (w : E) :
    miniBatchGrad grad_j N w (fun _ ↦ 1) = TauCeti.finiteSumGrad grad_j w := by
  simp [miniBatchGrad, TauCeti.finiteSumGrad_def]

/-- Unbiasedness of the mini-batch stochastic gradient estimator under uniform marginal inclusion
probabilities $\mathbb{E}[\xi_j] = M / N$. -/
theorem miniBatchGrad_unbiased {Ω : Type*} [MeasurableSpace Ω] [CompleteSpace E]
    (P : Measure Ω) {N M : ℕ} (hM : 0 < M) (grad_j : Fin N → E → E) (w : E)
    (ξ : Ω → Fin N → ℝ) (hint : ∀ j : Fin N, Integrable (fun ω ↦ ξ ω j) P)
    (hmean : ∀ j : Fin N, ∫ ω, ξ ω j ∂P = (M : ℝ) / (N : ℝ)) :
    ∫ ω, miniBatchGrad grad_j M w (ξ ω) ∂P = TauCeti.finiteSumGrad grad_j w := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  simp only [miniBatchGrad_apply, TauCeti.finiteSumGrad_def]
  rw [integral_smul]
  have hsum : ∫ ω, ∑ j : Fin N, ξ ω j • grad_j j w ∂P =
      ((M : ℝ) / (N : ℝ)) • ∑ j : Fin N, grad_j j w := by
    rw [integral_finsetSum _ (fun j _ ↦ (hint j).smul_const (grad_j j w)), Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul_const, hmean j]
  rw [hsum, smul_smul]
  congr 1
  field_simp [hM_ne]

end FiniteSum

/-! ### Homotopy-Stochastic Gradient Descent (Section 2, Algorithm 1) -/

section HomotopySGD

/-- A scalar homotopy increment schedule $h : \mathbb{N} \to (0, 1]$ across $n$ outer steps
satisfying $\sum_{i=1}^n h(i) = 1$ (Algorithm 1). -/
def IsHomotopySchedule (n : ℕ) (h : ℕ → ℝ) : Prop :=
  (∀ i ∈ Finset.Icc 1 n, h i ∈ Ioc (0 : ℝ) 1) ∧ ∑ i ∈ Finset.Icc 1 n, h i = 1

/-- Defining formula for `IsHomotopySchedule`. -/
theorem isHomotopySchedule_def (n : ℕ) (h : ℕ → ℝ) :
    IsHomotopySchedule n h =
      ((∀ i ∈ Finset.Icc 1 n, h i ∈ Ioc (0 : ℝ) 1) ∧ ∑ i ∈ Finset.Icc 1 n, h i = 1) := rfl

@[simp, grind =]
theorem isHomotopySchedule_iff {n : ℕ} {h : ℕ → ℝ} :
    IsHomotopySchedule n h ↔
      (∀ i ∈ Finset.Icc 1 n, 0 < h i ∧ h i ≤ 1) ∧ ∑ i ∈ Finset.Icc 1 n, h i = 1 := Iff.rfl

/-- Cumulative homotopy parameter sequence $\lambda_0 = 0$,
$\lambda_i = \lambda_{i-1} + \Delta\lambda_i = \sum_{m=1}^i h(m)$
(Algorithm 1, lines 2–5). -/
def homotopyParamSeq {z : ℕ} (h : ℕ → EuclideanSpace ℝ (Fin z)) (i : ℕ) :
    EuclideanSpace ℝ (Fin z) :=
  ∑ m ∈ Finset.Icc 1 i, h m

/-- Defining formula for `homotopyParamSeq`. -/
theorem homotopyParamSeq_def {z : ℕ} (h : ℕ → EuclideanSpace ℝ (Fin z)) (i : ℕ) :
    homotopyParamSeq h i = ∑ m ∈ Finset.Icc 1 i, h m := rfl

@[simp, grind =]
theorem homotopyParamSeq_zero {z : ℕ} (h : ℕ → EuclideanSpace ℝ (Fin z)) :
    homotopyParamSeq h 0 = 0 := by
  simp [homotopyParamSeq]

/-- Recursive update $\lambda_{i+1} = \lambda_i + h(i+1)$ (Algorithm 1, line 5). -/
theorem homotopyParamSeq_succ {z : ℕ} (h : ℕ → EuclideanSpace ℝ (Fin z)) (i : ℕ) :
    homotopyParamSeq h (i + 1) = homotopyParamSeq h i + h (i + 1) := by
  simp only [homotopyParamSeq]
  have hIcc : Finset.Icc 1 (i + 1) = insert (i + 1) (Finset.Icc 1 i) := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : i + 1 ∉ Finset.Icc 1 i := by simp
  rw [hIcc, Finset.sum_insert hnotmem, add_comm]

@[simp, grind =]
theorem homotopyParamSeq_succ_sub {z : ℕ} (h : ℕ → EuclideanSpace ℝ (Fin z)) (i : ℕ) :
    homotopyParamSeq h (i + 1) - homotopyParamSeq h i = h (i + 1) := by
  rw [homotopyParamSeq_succ, add_sub_cancel_left]

/-- Scalar homotopy parameter sequence $\lambda_i = \sum_{m=1}^i h(m)$ embedded in
`EuclideanSpace ℝ (Fin 1)`. -/
def homotopyScalarSeq (h : ℕ → ℝ) (i : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  scalarParam (∑ m ∈ Finset.Icc 1 i, h m)

/-- Defining formula for `homotopyScalarSeq`. -/
theorem homotopyScalarSeq_def (h : ℕ → ℝ) (i : ℕ) :
    homotopyScalarSeq h i = scalarParam (∑ m ∈ Finset.Icc 1 i, h m) := rfl

@[simp, grind =]
theorem homotopyScalarSeq_zero (h : ℕ → ℝ) : homotopyScalarSeq h 0 = 0 := by
  simp [homotopyScalarSeq]

@[simp, grind =]
theorem homotopyScalarSeq_apply (h : ℕ → ℝ) (i : ℕ) (j : Fin 1) :
    homotopyScalarSeq h i j = ∑ m ∈ Finset.Icc 1 i, h m := rfl

/-- Under `IsHomotopySchedule n h`, the terminal parameter satisfies $\lambda_n = 1$
(`iclr2021_conference.tex:200`). -/
theorem homotopyScalarSeq_at_n {n : ℕ} {h : ℕ → ℝ} (hsched : IsHomotopySchedule n h) :
    homotopyScalarSeq h n = targetParam 1 := by
  rw [homotopyScalarSeq_def, hsched.2, scalarParam_one]

/-- Under `IsHomotopySchedule n h`, the scalar homotopy parameters are strictly increasing:
$\lambda_i < \lambda_{i+1}$ for $i < n$ (`iclr2021_conference.tex:200`). -/
theorem homotopyScalarSeq_strictMono {n : ℕ} {h : ℕ → ℝ} (hsched : IsHomotopySchedule n h)
    {i : ℕ} (hi : i < n) :
    homotopyScalarSeq h i 0 < homotopyScalarSeq h (i + 1) 0 := by
  simp only [homotopyScalarSeq_apply]
  have hIcc : Finset.Icc 1 (i + 1) = insert (i + 1) (Finset.Icc 1 i) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : i + 1 ∉ Finset.Icc 1 i := by simp
  rw [hIcc, Finset.sum_insert hnotmem]
  have hpos : 0 < h (i + 1) := (hsched.1 (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1
  linarith

/-- Under `IsHomotopySchedule n h`, every homotopy parameter $\lambda_i$ ($i \le n$) lies in
$[0, 1]^1$. -/
theorem homotopyScalarSeq_mem_unitCube {n : ℕ} {h : ℕ → ℝ} (hsched : IsHomotopySchedule n h)
    {i : ℕ} (hi : i ≤ n) :
    homotopyScalarSeq h i ∈ EuclideanSpace.unitCube 1 := by
  rw [homotopyScalarSeq_def, scalarParam_mem_unitCube_iff]
  have hsub : Finset.Icc 1 i ⊆ Finset.Icc 1 n := fun m hm ↦ by
    simp only [Finset.mem_Icc] at hm ⊢; exact ⟨hm.1, hm.2.trans hi⟩
  refine ⟨Finset.sum_nonneg fun m hm ↦ (hsched.1 m (hsub hm)).1.le, ?_⟩
  calc ∑ m ∈ Finset.Icc 1 i, h m
      ≤ ∑ m ∈ Finset.Icc 1 n, h m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ ↦ (hsched.1 m hm).1.le
    _ = 1 := hsched.2

variable {Ω E Ξ : Type*} {z : ℕ} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One step of Stochastic Gradient Descent (Equation (2)):
$w_{t+1} \coloneqq w_t - \alpha g(w_t, \xi_t, \lambda)$. -/
def sgdStep (g : E → Ξ → EuclideanSpace ℝ (Fin z) → E) (α : ℝ)
    (lam : EuclideanSpace ℝ (Fin z)) (w : E) (ξ : Ξ) : E :=
  w - α • g w ξ lam

/-- Defining formula for `sgdStep`. -/
theorem sgdStep_def (g : E → Ξ → EuclideanSpace ℝ (Fin z) → E) (α : ℝ)
    (lam : EuclideanSpace ℝ (Fin z)) (w : E) (ξ : Ξ) :
    sgdStep g α lam w ξ = w - α • g w ξ lam := rfl

@[simp, grind =]
theorem sgdStep_apply (g : E → Ξ → EuclideanSpace ℝ (Fin z) → E) (α : ℝ)
    (lam : EuclideanSpace ℝ (Fin z)) (w : E) (ξ : Ξ) :
    sgdStep g α lam w ξ = w - α • g w ξ lam := rfl

/-- Inner-loop SGD trajectory `sgdIter g α lam w₀ ξ t` executing $t$ stochastic gradient steps on
$f(\cdot, \lambda)$ from random initial iterate $w_0$ with noise sequence $\xi$
(`\label{eq:main_sgd_iter}`, Algorithm 1 line 6). -/
def sgdIter (g : E → Ξ → EuclideanSpace ℝ (Fin z) → E) (α : ℝ)
    (lam : EuclideanSpace ℝ (Fin z)) (w₀ : Ω → E) (ξ : ℕ → Ω → Ξ) : ℕ → Ω → E
  | 0 => w₀
  | t + 1 => fun ω ↦ sgdStep g α lam (sgdIter g α lam w₀ ξ t ω) (ξ t ω)

@[simp, grind =]
theorem sgdIter_zero (g : E → Ξ → EuclideanSpace ℝ (Fin z) → E) (α : ℝ)
    (lam : EuclideanSpace ℝ (Fin z)) (w₀ : Ω → E) (ξ : ℕ → Ω → Ξ) :
    sgdIter g α lam w₀ ξ 0 = w₀ := rfl

@[simp, grind =]
theorem sgdIter_succ (g : E → Ξ → EuclideanSpace ℝ (Fin z) → E) (α : ℝ)
    (lam : EuclideanSpace ℝ (Fin z)) (w₀ : Ω → E) (ξ : ℕ → Ω → Ξ) (t : ℕ) (ω : Ω) :
    sgdIter g α lam w₀ ξ (t + 1) ω =
      sgdStep g α lam (sgdIter g α lam w₀ ξ t ω) (ξ t ω) := rfl

/-- Outer-loop Homotopy-SGD iterate sequence $w_i$ (Algorithm 1):
at homotopy stage $i + 1$, $w_{i+1}$ is obtained by running $k$ inner iterations of SGD on
$f(\cdot, \lambda_{i+1})$ warm-started from $w_i$. -/
def hsgdIter (g : E → Ξ → EuclideanSpace ℝ (Fin z) → E) (α : ℝ) (k : ℕ)
    (lam : ℕ → EuclideanSpace ℝ (Fin z)) (w₀ : Ω → E) (ξ : ℕ → ℕ → Ω → Ξ) : ℕ → Ω → E
  | 0 => w₀
  | i + 1 => sgdIter g α (lam (i + 1)) (hsgdIter g α k lam w₀ ξ i) (ξ i) k

@[simp, grind =]
theorem hsgdIter_zero (g : E → Ξ → EuclideanSpace ℝ (Fin z) → E) (α : ℝ) (k : ℕ)
    (lam : ℕ → EuclideanSpace ℝ (Fin z)) (w₀ : Ω → E) (ξ : ℕ → ℕ → Ω → Ξ) :
    hsgdIter g α k lam w₀ ξ 0 = w₀ := rfl

@[simp, grind =]
theorem hsgdIter_succ (g : E → Ξ → EuclideanSpace ℝ (Fin z) → E) (α : ℝ) (k : ℕ)
    (lam : ℕ → EuclideanSpace ℝ (Fin z)) (w₀ : Ω → E) (ξ : ℕ → ℕ → Ω → Ξ) (i : ℕ) :
    hsgdIter g α k lam w₀ ξ (i + 1) =
      sgdIter g α (lam (i + 1)) (hsgdIter g α k lam w₀ ξ i) (ξ i) k := rfl

/-- Intermediate inner-loop iterate $w_{i, t}$ generated during the $(i+1)$-th homotopy stage
after $t$ SGD steps on $f(\cdot, \lambda_{i+1})$ (`iclr2021_conference.tex:204`). -/
def hsgdInnerIter (g : E → Ξ → EuclideanSpace ℝ (Fin z) → E) (α : ℝ) (k : ℕ)
    (lam : ℕ → EuclideanSpace ℝ (Fin z)) (w₀ : Ω → E) (ξ : ℕ → ℕ → Ω → Ξ) (i t : ℕ) : Ω → E :=
  sgdIter g α (lam (i + 1)) (hsgdIter g α k lam w₀ ξ i) (ξ i) t

/-- Defining formula for `hsgdInnerIter`. -/
theorem hsgdInnerIter_def (g : E → Ξ → EuclideanSpace ℝ (Fin z) → E) (α : ℝ) (k : ℕ)
    (lam : ℕ → EuclideanSpace ℝ (Fin z)) (w₀ : Ω → E) (ξ : ℕ → ℕ → Ω → Ξ) (i t : ℕ) :
    hsgdInnerIter g α k lam w₀ ξ i t =
      sgdIter g α (lam (i + 1)) (hsgdIter g α k lam w₀ ξ i) (ξ i) t := rfl

@[simp, grind =]
theorem hsgdInnerIter_zero (g : E → Ξ → EuclideanSpace ℝ (Fin z) → E) (α : ℝ) (k : ℕ)
    (lam : ℕ → EuclideanSpace ℝ (Fin z)) (w₀ : Ω → E) (ξ : ℕ → ℕ → Ω → Ξ) (i : ℕ) :
    hsgdInnerIter g α k lam w₀ ξ i 0 = hsgdIter g α k lam w₀ ξ i := rfl

@[simp, grind =]
theorem hsgdInnerIter_succ (g : E → Ξ → EuclideanSpace ℝ (Fin z) → E) (α : ℝ) (k : ℕ)
    (lam : ℕ → EuclideanSpace ℝ (Fin z)) (w₀ : Ω → E) (ξ : ℕ → ℕ → Ω → Ξ)
    (i t : ℕ) (ω : Ω) :
    hsgdInnerIter g α k lam w₀ ξ i (t + 1) ω =
      sgdStep g α (lam (i + 1)) (hsgdInnerIter g α k lam w₀ ξ i t ω) (ξ i t ω) := rfl

/-- At inner step $t = k$, $w_{i, k} = w_{i+1}$ (`iclr2021_conference.tex:204`). -/
@[simp, grind =]
theorem hsgdInnerIter_at_k (g : E → Ξ → EuclideanSpace ℝ (Fin z) → E) (α : ℝ) (k : ℕ)
    (lam : ℕ → EuclideanSpace ℝ (Fin z)) (w₀ : Ω → E) (ξ : ℕ → ℕ → Ω → Ξ) (i : ℕ) :
    hsgdInnerIter g α k lam w₀ ξ i k = hsgdIter g α k lam w₀ ξ (i + 1) := rfl

end HomotopySGD

end Papers.arxiv_2011_10298

end
