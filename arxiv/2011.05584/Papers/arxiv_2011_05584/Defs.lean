module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: R. P. Pakshirajan and M. Sreehari,
"An elementary construction of the Wiener measure", arXiv:2011.05584 (v1),
https://arxiv.org/abs/2011.05584. Original paper copyright (c) 2020 R. P. Pakshirajan and
M. Sreehari, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap

/-!
# Preliminary Definitions for the Elementary Wiener Measure Construction

This module formalizes the foundational spaces, projections, finite-dimensional Gaussian laws,
cylinder measures, and compact-regular set functions for the elementary construction of the Wiener
measure on $C_0([0, 1])$ given by R. P. Pakshirajan and M. Sreehari (`arXiv:2011.05584v1`).

## Main declarations

* `Papers.arxiv_2011_05584.wienerSubmodule0` and
  `Papers.arxiv_2011_05584.WienerPath0`: the closed Banach subspace
  $\mathbf{C} = \{x \in C([0, 1], \mathbb{R}) : x(0) = 0\}$ endowed with the supremum norm and its
  Polish and Borel structures, together with `not_finiteDimensional_wienerPath0`.
* `Papers.arxiv_2011_05584.coordProj`: the finite-dimensional evaluation projection
  $\pi_{t_1, \dots, t_k} : \mathbf{C} \to \mathbb{R}^k$ into `EuclideanSpace ℝ (Fin k)`, with
  continuity, measurability, linearity, and surjectivity for distinct positive time points
  (`surjective_coordProj`).
* `Papers.arxiv_2011_05584.bmCovMatrix`,
  `Papers.arxiv_2011_05584.fddGaussian`,
  `Papers.arxiv_2011_05584.fddDensityReal`, and
  `Papers.arxiv_2011_05584.fddDensity`: the Brownian covariance matrix
  $(\min\{t_j, t_r\})_{j, r}$, its positive-definiteness for distinct positive times
  (`posDef_bmCovMatrix`), the centered $k$-variate Gaussian law $\nu_{t_1, \dots, t_k}$, and its
  Lebesgue density $f_{t_1, \dots, t_k}$.
* `Papers.arxiv_2011_05584.euclideanInit`,
  `Papers.arxiv_2011_05584.cylMeasurableSpace`, and
  `Papers.arxiv_2011_05584.cylMeasure`: marginal coordinate projection from
  $\mathbb{R}^{n + 1}$ to $\mathbb{R}^n$, pullback cylinder $\sigma$-fields
  $\pi_{t_1, \dots, t_k}^{-1}(\mathfrak{R}^k)$, and cylinder probability measures
  $\alpha_{t_1, \dots, t_k}$ with marginal consistency across $n \to n + 1$.
* `Papers.arxiv_2011_05584.prefixTime`,
  `Papers.arxiv_2011_05584.compactPhi`,
  `Papers.arxiv_2011_05584.compactPhiReal`,
  `Papers.arxiv_2011_05584.wienerOuterSetFun`,
  `Papers.arxiv_2011_05584.wienerSetFunReal`, and
  `Papers.arxiv_2011_05584.ratDenseSeq`: the compact set function $\varphi$, the
  inner-regular set function $\mu$, and a concrete injective enumeration of the rationals in
  $(0, 1]$ whose range is dense in $[0, 1]$.

## Source correspondence

* Section 1 (`main.tex`, lines 45–57): path space $\mathbf{C}$, projections
  $\pi_{t_1, \dots, t_k}$, normal laws $\nu_{t_1, \dots, t_k}$, densities
  $f_{t_1, \dots, t_k}$, and cylinder measures $\alpha_{t_1, \dots, t_k}$.
* Equation (2) (`main.tex`, lines 91–96): compact set function $\varphi$.
* Section 2, Equation (4) (`main.tex`, lines 176–182): inner-regular set function $\mu$.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2011_05584

/-! ### 1. Path space $\mathbf{C} = \mathbf{C}[0, 1]$ -/

/-- The subspace of continuous functions $f : [0, 1] \to \mathbb{R}$ vanishing at $0$, defined as
the kernel of the continuous linear evaluation map at $0$. -/
def wienerSubmodule0 : Submodule ℝ C(unitInterval, ℝ) :=
  LinearMap.ker (ContinuousMap.evalCLM ℝ (0 : unitInterval)).toLinearMap

/-- Unfolding identity for `wienerSubmodule0`. -/
theorem wienerSubmodule0_def :
    wienerSubmodule0 = LinearMap.ker (ContinuousMap.evalCLM ℝ (0 : unitInterval)).toLinearMap :=
  (rfl)

@[simp, grind =]
theorem mem_wienerSubmodule0_iff {f : C(unitInterval, ℝ)} :
    f ∈ wienerSubmodule0 ↔ f 0 = 0 :=
  (Iff.rfl)

/-- The Wiener path space $\mathbf{C} = \{x \in C([0, 1], \mathbb{R}) : x(0) = 0\}$ endowed with
the supremum norm and Borel $\sigma$-field induced from $C([0, 1], \mathbb{R})$. -/
abbrev WienerPath0 : Type := ↥wienerSubmodule0

@[ext]
theorem WienerPath0.ext {x y : WienerPath0}
    (h : ∀ t : unitInterval, (x : C(unitInterval, ℝ)) t = (y : C(unitInterval, ℝ)) t) :
    x = y :=
  Subtype.ext (ContinuousMap.ext h)

@[simp, grind =]
theorem WienerPath0.eval_zero (x : WienerPath0) : (x : C(unitInterval, ℝ)) 0 = 0 :=
  mem_wienerSubmodule0_iff.mp x.2

/-- Pointwise evaluation at $t \in [0, 1]$ is continuous on `WienerPath0`. -/
@[fun_prop]
theorem WienerPath0.continuous_eval (t : unitInterval) :
    Continuous (fun x : WienerPath0 ↦ (x : C(unitInterval, ℝ)) t) :=
  (ContinuousMap.evalCLM ℝ t).continuous.comp continuous_subtype_val

/-- The norm on `WienerPath0` agrees with the ambient supremum norm on $C([0, 1], \mathbb{R})$. -/
theorem WienerPath0.norm_eq_coe (x : WienerPath0) : ‖x‖ = ‖(x : C(unitInterval, ℝ))‖ :=
  (rfl)

/-- The metric $\rho(x, y)$ on `WienerPath0` is $\|x - y\|$. -/
theorem WienerPath0.dist_eq_norm_sub (x y : WienerPath0) : dist x y = ‖x - y‖ :=
  dist_eq_norm x y

/-- The norm on `WienerPath0` equals $\sup_{t \in [0, 1]} |x(t)|$. -/
theorem WienerPath0.norm_eq_sSup (x : WienerPath0) :
    ‖x‖ = sSup (Set.range fun t : unitInterval ↦ |(x : C(unitInterval, ℝ)) t|) := by
  rw [WienerPath0.norm_eq_coe, ContinuousMap.norm_eq_iSup_norm, sSup_range]
  rfl

/-- Pointwise bound $|x(t)| \le \|x\|$ for $x \in \mathbf{C}$ and $t \in [0, 1]$. -/
theorem WienerPath0.abs_eval_le_norm (x : WienerPath0) (t : unitInterval) :
    |(x : C(unitInterval, ℝ)) t| ≤ ‖x‖ :=
  ContinuousMap.norm_coe_le_norm (x : C(unitInterval, ℝ)) t

/-- Pointwise distance bound $|x(t) - y(t)| \le \mathrm{dist}(x, y)$ on `WienerPath0`. -/
theorem WienerPath0.abs_eval_sub_le_dist (x y : WienerPath0) (t : unitInterval) :
    |(x : C(unitInterval, ℝ)) t - (y : C(unitInterval, ℝ)) t| ≤ dist x y := by
  rw [WienerPath0.dist_eq_norm_sub]
  exact ContinuousMap.norm_coe_le_norm ((x - y : WienerPath0) : C(unitInterval, ℝ)) t

/-- The submodule `wienerSubmodule0` is closed in $C([0, 1], \mathbb{R})$. -/
theorem isClosed_wienerSubmodule0 : IsClosed (wienerSubmodule0 : Set C(unitInterval, ℝ)) :=
  ContinuousLinearMap.isClosed_ker (ContinuousMap.evalCLM ℝ (0 : unitInterval))

/-- The submodule `wienerSubmodule0` is a Borel-measurable subset of $C([0, 1], \mathbb{R})$. -/
theorem measurableSet_wienerSubmodule0 :
    MeasurableSet (wienerSubmodule0 : Set C(unitInterval, ℝ)) :=
  isClosed_wienerSubmodule0.measurableSet

/-- `WienerPath0` is complete under the supremum metric as a closed subspace of
$C([0, 1], \mathbb{R})$. -/
instance instCompleteSpaceWienerPath0 : CompleteSpace WienerPath0 :=
  isClosed_wienerSubmodule0.completeSpace_coe

/-- `WienerPath0` is a Polish space as a closed subspace of the Polish space
$C([0, 1], \mathbb{R})$. -/
instance instPolishSpaceWienerPath0 : PolishSpace WienerPath0 :=
  isClosed_wienerSubmodule0.polishSpace

/-! ### 2. Coordinate projections $\pi_{t_1, \dots, t_k}$ -/

/-- The coordinate projection $\pi_{t_1, \dots, t_k} : \mathbf{C} \to \mathbb{R}^k$ mapping a path
$x$ to $(x(t_1), \dots, x(t_k))$ in `EuclideanSpace ℝ (Fin k)`. -/
def coordProj {k : ℕ} (t : Fin k → unitInterval) (x : WienerPath0) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun j ↦ (x : C(unitInterval, ℝ)) (t j))

/-- Unfolding identity for `coordProj`. -/
theorem coordProj_def {k : ℕ} (t : Fin k → unitInterval) (x : WienerPath0) :
    coordProj t x = WithLp.toLp 2 (fun j ↦ (x : C(unitInterval, ℝ)) (t j)) :=
  (rfl)

@[simp, grind =]
theorem coordProj_apply {k : ℕ} (t : Fin k → unitInterval) (x : WienerPath0) (j : Fin k) :
    coordProj t x j = (x : C(unitInterval, ℝ)) (t j) :=
  (rfl)

@[simp, grind =]
theorem coordProj_zero {k : ℕ} (t : Fin k → unitInterval) :
    coordProj t 0 = 0 := by
  ext j
  rfl

@[simp, grind =]
theorem coordProj_add {k : ℕ} (t : Fin k → unitInterval) (x y : WienerPath0) :
    coordProj t (x + y) = coordProj t x + coordProj t y := by
  ext j
  rfl

@[simp, grind =]
theorem coordProj_smul {k : ℕ} (t : Fin k → unitInterval) (c : ℝ) (x : WienerPath0) :
    coordProj t (c • x) = c • coordProj t x := by
  ext j
  rfl

@[simp, grind =]
theorem coordProj_neg {k : ℕ} (t : Fin k → unitInterval) (x : WienerPath0) :
    coordProj t (-x) = -coordProj t x := by
  ext j
  rfl

@[simp, grind =]
theorem coordProj_sub {k : ℕ} (t : Fin k → unitInterval) (x y : WienerPath0) :
    coordProj t (x - y) = coordProj t x - coordProj t y := by
  ext j
  rfl

/-- The coordinate projection $\pi_{t_1, \dots, t_k}$ is continuous. -/
@[fun_prop]
theorem continuous_coordProj {k : ℕ} (t : Fin k → unitInterval) :
    Continuous (coordProj t) := by
  unfold coordProj
  fun_prop

/-- The coordinate projection $\pi_{t_1, \dots, t_k}$ is Borel measurable. -/
@[fun_prop]
theorem measurable_coordProj {k : ℕ} (t : Fin k → unitInterval) :
    Measurable (coordProj t) :=
  (continuous_coordProj t).measurable

/-- For distinct positive time points $t_1, \dots, t_k \in (0, 1]$, the coordinate projection
$\pi_{t_1, \dots, t_k} : \mathbf{C} \to \mathbb{R}^k$ is surjective. -/
theorem surjective_coordProj {k : ℕ} {t : Fin k → unitInterval}
    (ht_pos : ∀ j, 0 < (t j : ℝ)) (ht_inj : Function.Injective t) :
    Function.Surjective (coordProj t) := by
  intro y
  let nodes : Option (Fin k) → ℝ := Option.elim' 0 (fun j ↦ (t j : ℝ))
  let vals : Option (Fin k) → ℝ := Option.elim' 0 (fun j ↦ y j)
  have hnodes_inj : Function.Injective nodes := by
    rintro (_ | i) (_ | j) h
    · rfl
    · exact absurd h.symm (ht_pos j).ne'
    · exact absurd h (ht_pos i).ne'
    · exact congr_arg some (ht_inj (Subtype.ext h))
  obtain ⟨q, hq⟩ := (Polynomial.exists_eval_eq_iff nodes vals).mpr fun _ _ h ↦
    congr_arg vals (hnodes_inj h)
  refine ⟨⟨⟨fun u : unitInterval ↦ q.eval (u : ℝ), q.continuous.comp continuous_subtype_val⟩, ?_⟩,
    ?_⟩
  · simpa only [mem_wienerSubmodule0_iff, ContinuousMap.coe_mk, Set.Icc.coe_zero,
      Option.elim'_none, nodes, vals] using hq none
  · ext j
    simpa only [coordProj_apply, ContinuousMap.coe_mk, Option.elim'_some, nodes, vals]
      using hq (some j)

/-- The path space `WienerPath0` is infinite-dimensional over $\mathbb{R}$. -/
theorem not_finiteDimensional_wienerPath0 : ¬ FiniteDimensional ℝ WienerPath0 := by
  intro hfd
  let d : ℕ := Module.finrank ℝ WienerPath0
  let t : Fin (d + 1) → unitInterval := fun j ↦
    ⟨((j : ℝ) + 1) / ((d : ℝ) + 2),
      ⟨by positivity, div_le_one_of_le₀
        (by
          have hj : (j : ℝ) < (d : ℝ) + 1 := by exact_mod_cast j.isLt
          linarith)
        (by positivity)⟩⟩
  have ht_pos : ∀ j, 0 < (t j : ℝ) := fun j ↦ by
    dsimp only [t]
    positivity
  have ht_inj : Function.Injective t := by
    intro i j hij
    have hval : ((i : ℝ) + 1) / ((d : ℝ) + 2) = ((j : ℝ) + 1) / ((d : ℝ) + 2) :=
      congr_arg Subtype.val hij
    have hden : ((d : ℝ) + 2) ≠ 0 := by positivity
    have hnum : (i : ℝ) + 1 = (j : ℝ) + 1 := (div_left_inj₀ hden).mp hval
    have hnat : (i : ℕ) = (j : ℕ) := Nat.cast_injective (add_right_cancel hnum)
    exact Fin.ext hnat
  let L : WienerPath0 →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    { toFun := coordProj t
      map_add' := coordProj_add t
      map_smul' := coordProj_smul t }
  have hrange : LinearMap.range L = ⊤ :=
    LinearMap.range_eq_top.mpr (surjective_coordProj ht_pos ht_inj)
  have hle : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) ≤ d := by
    calc Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1)))
        = Module.finrank ℝ ↥(⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1)))) :=
          (finrank_top ℝ _).symm
      _ = Module.finrank ℝ ↥(LinearMap.range L) := by rw [hrange]
      _ ≤ Module.finrank ℝ WienerPath0 := LinearMap.finrank_range_le L
  rw [finrank_euclideanSpace_fin] at hle
  omega

/-! ### 3. Brownian covariance matrix, Gaussian laws, densities, and cylinder measures -/

/-- The $k \times k$ Brownian motion covariance matrix with entries $\min\{t_j, t_r\}$. -/
def bmCovMatrix {k : ℕ} (t : Fin k → unitInterval) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun j r ↦ min (t j : ℝ) (t r : ℝ)

/-- Unfolding identity for `bmCovMatrix`. -/
theorem bmCovMatrix_def {k : ℕ} (t : Fin k → unitInterval) :
    bmCovMatrix t = Matrix.of fun j r ↦ min (t j : ℝ) (t r : ℝ) :=
  (rfl)

@[simp, grind =]
theorem bmCovMatrix_apply {k : ℕ} (t : Fin k → unitInterval) (j r : Fin k) :
    bmCovMatrix t j r = min (t j : ℝ) (t r : ℝ) :=
  (rfl)

/-- The Brownian covariance matrix `bmCovMatrix t` is symmetric. -/
theorem isSymm_bmCovMatrix {k : ℕ} (t : Fin k → unitInterval) :
    (bmCovMatrix t).IsSymm := by
  ext j r
  simp only [Matrix.transpose_apply, bmCovMatrix_apply, min_comm]

/-- The Brownian covariance matrix `bmCovMatrix t` is positive semidefinite for any time tuple
$t : \mathrm{Fin}\; k \to [0, 1]$. -/
theorem posSemidef_bmCovMatrix {k : ℕ} (t : Fin k → unitInterval) :
    (bmCovMatrix t).PosSemidef := by
  have h : bmCovMatrix t =
      Matrix.of fun j r ↦ volume.real (Set.Icc (0 : ℝ) (t j : ℝ) ∩ Set.Icc (0 : ℝ) (t r : ℝ)) := by
    ext j r
    simp [Set.Icc_inter_Icc, unitInterval.nonneg]
  rw [h]
  exact posSemidef_matrix_measure_inter (fun _ ↦ measurableSet_Icc)
    (fun _ ↦ isCompact_Icc.measure_ne_top)

/-- For distinct positive time points $t_1, \dots, t_k \in (0, 1]$, the Brownian covariance matrix
`bmCovMatrix t` is strictly positive definite. -/
theorem posDef_bmCovMatrix {k : ℕ} {t : Fin k → unitInterval}
    (ht_pos : ∀ j, 0 < (t j : ℝ)) (ht_inj : Function.Injective t) :
    (bmCovMatrix t).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (posSemidef_bmCovMatrix t).isHermitian fun x hx ↦ ?_
  let ind : Fin k → ℝ → ℝ := fun j ↦ (Set.Ioc (0 : ℝ) (t j : ℝ)).indicator (fun _ ↦ 1)
  let g : ℝ → ℝ := fun u ↦ ∑ j : Fin k, x j * ind j u
  have hprod (j r : Fin k) :
      (fun u ↦ (x j * ind j u) * (x r * ind r u)) =
        (Set.Ioc (0 : ℝ) (min (t j : ℝ) (t r : ℝ))).indicator (fun _ ↦ x j * x r) := by
    ext u
    have hinter : Set.Ioc (0 : ℝ) (min (t j : ℝ) (t r : ℝ)) =
        Set.Ioc (0 : ℝ) (t j : ℝ) ∩ Set.Ioc (0 : ℝ) (t r : ℝ) := by
      rw [Set.Ioc_inter_Ioc, max_self]
    rw [hinter]
    by_cases hj : u ∈ Set.Ioc (0 : ℝ) (t j : ℝ) <;>
      by_cases hr : u ∈ Set.Ioc (0 : ℝ) (t r : ℝ) <;>
      simp [ind, hj, hr]
  have hind_intble (j r : Fin k) :
      IntegrableOn (fun u ↦ (x j * ind j u) * (x r * ind r u)) (Set.Ioc (0 : ℝ) 1) := by
    rw [hprod j r]
    exact ((integrableOn_const isCompact_Icc.measure_lt_top.ne).mono_set
      Set.Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
  have hind_int (j r : Fin k) :
      ∫ u in Set.Ioc (0 : ℝ) 1, (x j * ind j u) * (x r * ind r u) =
        x j * x r * min (t j : ℝ) (t r : ℝ) := by
    have hsub : Set.Ioc (0 : ℝ) (min (t j : ℝ) (t r : ℝ)) ⊆ Set.Ioc (0 : ℝ) 1 :=
      Set.Ioc_subset_Ioc_right (min_le_of_left_le (t j).2.2)
    rw [hprod j r, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub,
      setIntegral_const, Real.volume_real_Ioc_of_le (le_min (t j).2.1 (t r).2.1)]
    ring
  have hexp : (fun u ↦ (g u) ^ 2) =
      fun u ↦ ∑ j : Fin k, ∑ r : Fin k, (x j * ind j u) * (x r * ind r u) := by
    ext u
    dsimp only [g]
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  have hg_sq_intble : IntegrableOn (fun u ↦ (g u) ^ 2) (Set.Ioc (0 : ℝ) 1) := by
    rw [hexp]
    exact integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun r _ ↦ hind_intble j r
  have hg_sq : ∫ u in Set.Ioc (0 : ℝ) 1, (g u) ^ 2 = star x ⬝ᵥ (bmCovMatrix t).mulVec x := by
    rw [hexp, integral_finsetSum _ fun j _ ↦
      integrable_finsetSum _ fun r _ ↦ hind_intble j r]
    simp_rw [integral_finsetSum _ fun r _ ↦ hind_intble _ r, hind_int]
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, conj_trivial, Matrix.mulVec,
      bmCovMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [← hg_sq]
  classical
  let S : Finset (Fin k) := Finset.univ.filter (fun j ↦ x j ≠ 0)
  have hS_ne : S.Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  obtain ⟨j₀, hj₀S, hj₀_max⟩ := S.exists_max_image (fun j ↦ (t j : ℝ)) hS_ne
  have hj₀_ne : x j₀ ≠ 0 := (Finset.mem_filter.mp hj₀S).2
  let s : ℝ := (S.erase j₀).fold max 0 (fun j ↦ (t j : ℝ))
  have hs_nonneg : 0 ≤ s := by
    rw [Finset.le_fold_max]
    exact Or.inl le_rfl
  have hs_lt : s < (t j₀ : ℝ) := by
    rw [Finset.fold_max_lt]
    refine ⟨ht_pos j₀, fun j hj ↦ ?_⟩
    obtain ⟨hj_ne, hjS⟩ := Finset.mem_erase.mp hj
    exact lt_of_le_of_ne (hj₀_max j hjS) fun heq ↦ hj_ne (ht_inj (Subtype.ext heq))
  have hIoc_sub : Set.Ioc s (t j₀ : ℝ) ⊆ Set.Ioc (0 : ℝ) 1 :=
    Set.Ioc_subset_Ioc hs_nonneg (t j₀).2.2
  have hg_on : ∀ u ∈ Set.Ioc s (t j₀ : ℝ), (g u) ^ 2 = (x j₀) ^ 2 := by
    intro u hu
    have hg_eq : g u = x j₀ := by
      dsimp only [g]
      rw [Finset.sum_eq_single j₀]
      · have hu_mem : u ∈ Set.Ioc (0 : ℝ) (t j₀ : ℝ) :=
          ⟨lt_of_le_of_lt hs_nonneg hu.1, hu.2⟩
        simp [ind, hu_mem]
      · intro j _ hj_ne
        by_cases hxj : x j = 0
        · simp [hxj]
        · have hj_er : j ∈ S.erase j₀ :=
            Finset.mem_erase.mpr ⟨hj_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩⟩
          have htj_le : (t j : ℝ) ≤ s := by
            rw [Finset.le_fold_max]
            exact Or.inr ⟨j, hj_er, le_rfl⟩
          have hu_not : u ∉ Set.Ioc (0 : ℝ) (t j : ℝ) := fun hmem ↦
            not_lt_of_ge (hmem.2.trans htj_le) hu.1
          simp [ind, hu_not]
      · intro h
        exact absurd (Finset.mem_univ j₀) h
    rw [hg_eq]
  calc 0 < ((t j₀ : ℝ) - s) * (x j₀) ^ 2 :=
        mul_pos (sub_pos.mpr hs_lt) (sq_pos_of_ne_zero hj₀_ne)
    _ = ∫ _ in Set.Ioc s (t j₀ : ℝ), (x j₀) ^ 2 := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le hs_lt.le, smul_eq_mul]
    _ = ∫ u in Set.Ioc s (t j₀ : ℝ), (g u) ^ 2 :=
        (setIntegral_congr_fun measurableSet_Ioc hg_on).symm
    _ ≤ ∫ u in Set.Ioc (0 : ℝ) 1, (g u) ^ 2 :=
        setIntegral_mono_set hg_sq_intble (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Filter.Eventually.of_forall fun _ hx ↦ hIoc_sub hx)

/-- The centered $k$-variate Gaussian measure $\nu_{t_1, \dots, t_k}$ on
`EuclideanSpace ℝ (Fin k)` with covariance matrix `bmCovMatrix t`. -/
noncomputable def fddGaussian {k : ℕ} (t : Fin k → unitInterval) :
    Measure (EuclideanSpace ℝ (Fin k)) :=
  ProbabilityTheory.multivariateGaussian 0 (bmCovMatrix t)

/-- Unfolding identity for `fddGaussian`. -/
theorem fddGaussian_def {k : ℕ} (t : Fin k → unitInterval) :
    fddGaussian t = ProbabilityTheory.multivariateGaussian 0 (bmCovMatrix t) :=
  (rfl)

/-- `fddGaussian t` is a Gaussian measure on `EuclideanSpace ℝ (Fin k)`. -/
instance isGaussian_fddGaussian {k : ℕ} (t : Fin k → unitInterval) :
    IsGaussian (fddGaussian t) := by
  rw [fddGaussian_def]
  infer_instance

/-- `fddGaussian t` is a probability measure on `EuclideanSpace ℝ (Fin k)`. -/
instance isProbabilityMeasure_fddGaussian {k : ℕ} (t : Fin k → unitInterval) :
    IsProbabilityMeasure (fddGaussian t) :=
  inferInstance

/-- Each coordinate of `fddGaussian t` has mean zero. -/
@[simp]
theorem integral_eval_fddGaussian {k : ℕ} (t : Fin k → unitInterval) (j : Fin k) :
    ∫ u, u j ∂fddGaussian t = 0 := by
  simpa only [fddGaussian_def, PiLp.zero_apply] using
    TauCeti.Probability.integral_eval_multivariateGaussian 0 (bmCovMatrix t) j

/-- The covariance between coordinates $j$ and $r$ under `fddGaussian t` is $\min\{t_j, t_r\}$. -/
theorem covariance_eval_fddGaussian {k : ℕ} (t : Fin k → unitInterval) (j r : Fin k) :
    cov[fun u ↦ u j, fun u ↦ u r; fddGaussian t] = min (t j : ℝ) (t r : ℝ) := by
  rw [fddGaussian_def, covariance_eval_multivariateGaussian (posSemidef_bmCovMatrix t) j r,
    bmCovMatrix_apply]

/-- Characteristic function of `fddGaussian t`. -/
theorem charFun_fddGaussian {k : ℕ} (t : Fin k → unitInterval) (v : EuclideanSpace ℝ (Fin k)) :
    charFun (fddGaussian t) v =
      Complex.exp (-((v.ofLp ⬝ᵥ (bmCovMatrix t).mulVec v.ofLp : ℝ) : ℂ) / 2) := by
  rw [fddGaussian_def, charFun_multivariateGaussian (posSemidef_bmCovMatrix t) v]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, neg_div]

/-- The real-valued Gaussian frequency function $f_{t_1, \dots, t_k}$ on
`EuclideanSpace ℝ (Fin k)` associated with covariance matrix `bmCovMatrix t`. -/
noncomputable def fddDensityReal {k : ℕ} (t : Fin k → unitInterval) :
    EuclideanSpace ℝ (Fin k) → ℝ :=
  TauCeti.Probability.multivariateGaussianPDFReal 0 (bmCovMatrix t)

/-- The `ℝ≥0∞`-valued Gaussian density on `EuclideanSpace ℝ (Fin k)` associated with covariance
matrix `bmCovMatrix t`. -/
noncomputable def fddDensity {k : ℕ} (t : Fin k → unitInterval) :
    EuclideanSpace ℝ (Fin k) → ℝ≥0∞ :=
  TauCeti.Probability.multivariateGaussianPDF 0 (bmCovMatrix t)

/-- Unfolding identity for `fddDensityReal`. -/
theorem fddDensityReal_def {k : ℕ} (t : Fin k → unitInterval) :
    fddDensityReal t = TauCeti.Probability.multivariateGaussianPDFReal 0 (bmCovMatrix t) :=
  (rfl)

/-- Unfolding identity for `fddDensity`. -/
theorem fddDensity_def {k : ℕ} (t : Fin k → unitInterval) :
    fddDensity t = TauCeti.Probability.multivariateGaussianPDF 0 (bmCovMatrix t) :=
  (rfl)

/-- `fddDensity` is the `ENNReal.ofReal` lift of `fddDensityReal`. -/
theorem fddDensity_apply {k : ℕ} (t : Fin k → unitInterval) (u : EuclideanSpace ℝ (Fin k)) :
    fddDensity t u = ENNReal.ofReal (fddDensityReal t u) := by
  rw [fddDensity_def, fddDensityReal_def, TauCeti.Probability.multivariateGaussianPDF_def]

/-- The frequency function `fddDensityReal t` is nonnegative everywhere. -/
theorem fddDensityReal_nonneg {k : ℕ} (t : Fin k → unitInterval) (u : EuclideanSpace ℝ (Fin k)) :
    0 ≤ fddDensityReal t u :=
  TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 (bmCovMatrix t) u

/-- The real-valued frequency function `fddDensityReal t` is Borel measurable. -/
@[fun_prop]
theorem measurable_fddDensityReal {k : ℕ} (t : Fin k → unitInterval) :
    Measurable (fddDensityReal t) :=
  TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 (bmCovMatrix t)

/-- The `ℝ≥0∞`-valued density `fddDensity t` is Borel measurable. -/
@[fun_prop]
theorem measurable_fddDensity {k : ℕ} (t : Fin k → unitInterval) :
    Measurable (fddDensity t) :=
  TauCeti.Probability.measurable_multivariateGaussianPDF 0 (bmCovMatrix t)

/-- For distinct positive time points $t_1, \dots, t_k \in (0, 1]$, the Gaussian measure
`fddGaussian t` equals Lebesgue measure weighted by `fddDensity t`. -/
theorem fddGaussian_eq_withDensity {k : ℕ} {t : Fin k → unitInterval}
    (ht_pos : ∀ j, 0 < (t j : ℝ)) (ht_inj : Function.Injective t) :
    fddGaussian t = volume.withDensity (fddDensity t) :=
  TauCeti.Probability.multivariateGaussian_eq_withDensity (posDef_bmCovMatrix ht_pos ht_inj) 0

/-- For distinct positive time points, `fddDensityReal t` is integrable with respect to Lebesgue
measure on `EuclideanSpace ℝ (Fin k)`. -/
theorem integrable_fddDensityReal {k : ℕ} {t : Fin k → unitInterval}
    (ht_pos : ∀ j, 0 < (t j : ℝ)) (ht_inj : Function.Injective t) :
    Integrable (fddDensityReal t) volume := by
  refine ⟨(measurable_fddDensityReal t).aestronglyMeasurable, ?_⟩
  have htop : ∫⁻ u, fddDensity t u ∂volume < ⊤ := by
    rw [← Measure.restrict_univ (μ := volume), ← withDensity_apply _ MeasurableSet.univ,
      ← fddGaussian_eq_withDensity ht_pos ht_inj]
    exact measure_lt_top (fddGaussian t) Set.univ
  refine lt_of_le_of_lt (lintegral_mono fun u ↦ ?_) htop
  rw [Real.eNorm_eq_ofReal (fddDensityReal_nonneg t u), ← fddDensity_apply]

/-- For distinct positive time points and any Borel set $B \subseteq \mathbb{R}^k$, the real
measure $(\nu_{t_1, \dots, t_k})(B)$ equals the Lebesgue integral of $f_{t_1, \dots, t_k}$ over
$B$. -/
theorem fddGaussian_real_eq_setIntegral_fddDensityReal {k : ℕ} {t : Fin k → unitInterval}
    (ht_pos : ∀ j, 0 < (t j : ℝ)) (ht_inj : Function.Injective t)
    {B : Set (EuclideanSpace ℝ (Fin k))} (hB : MeasurableSet B) :
    (fddGaussian t).real B = ∫ u in B, fddDensityReal t u := by
  rw [Measure.real, fddGaussian_eq_withDensity ht_pos ht_inj, withDensity_apply _ hB,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fddDensityReal_nonneg t))
      (measurable_fddDensityReal t).aestronglyMeasurable]
  simp_rw [fddDensity_apply]

/-- Absolute continuity of `fddGaussian t` with respect to Lebesgue measure for distinct positive
time points: sets of Lebesgue measure zero have `fddGaussian t`-measure zero. -/
theorem fddGaussian_eq_zero_of_volume_eq_zero {k : ℕ} {t : Fin k → unitInterval}
    (ht_pos : ∀ j, 0 < (t j : ℝ)) (ht_inj : Function.Injective t)
    {B : Set (EuclideanSpace ℝ (Fin k))} (hB : volume B = 0) :
    fddGaussian t B = 0 := by
  rw [fddGaussian_eq_withDensity ht_pos ht_inj]
  exact withDensity_absolutelyContinuous volume (fddDensity t) hB

/-- Marginal projection from `EuclideanSpace ℝ (Fin (n + 1))` onto its first $n$ coordinates in
`EuclideanSpace ℝ (Fin n)`. -/
def euclideanInit {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j : Fin n ↦ u j.castSucc)

/-- Unfolding identity for `euclideanInit`. -/
theorem euclideanInit_def {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1))) :
    euclideanInit u = WithLp.toLp 2 (fun j : Fin n ↦ u j.castSucc) :=
  (rfl)

@[simp, grind =]
theorem euclideanInit_apply {n : ℕ} (u : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin n) :
    euclideanInit u j = u j.castSucc :=
  (rfl)

/-- The marginal projection `euclideanInit` is continuous. -/
@[fun_prop]
theorem continuous_euclideanInit {n : ℕ} :
    Continuous (euclideanInit (n := n)) := by
  unfold euclideanInit
  fun_prop

/-- The marginal projection `euclideanInit` is Borel measurable. -/
@[fun_prop]
theorem measurable_euclideanInit {n : ℕ} :
    Measurable (euclideanInit (n := n)) :=
  continuous_euclideanInit.measurable

@[simp]
theorem euclideanInit_coordProj {n : ℕ} (t : Fin (n + 1) → unitInterval) (x : WienerPath0) :
    euclideanInit (coordProj t x) = coordProj (fun j : Fin n ↦ t j.castSucc) x := by
  ext j
  rfl

/-- Pushing forward `fddGaussian t` on $\mathbb{R}^{n + 1}$ along `euclideanInit` yields the
$n$-dimensional marginal `fddGaussian (fun j ↦ t j.castSucc)`. -/
theorem map_euclideanInit_fddGaussian {n : ℕ} (t : Fin (n + 1) → unitInterval) :
    (fddGaussian t).map euclideanInit = fddGaussian (fun j : Fin n ↦ t j.castSucc) := by
  let L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := euclideanInit
      map_add' := fun u v ↦ by ext j; simp
      map_smul' := fun c u ↦ by ext j; simp
      cont := continuous_euclideanInit }
  change (fddGaussian t).map L = fddGaussian (fun j : Fin n ↦ t j.castSucc)
  apply IsGaussian.ext
  · simp only [id_eq]
    rw [ContinuousLinearMap.integral_id_map IsGaussian.integrable_id, fddGaussian_def,
      fddGaussian_def, integral_id_multivariateGaussian, integral_id_multivariateGaussian,
      map_zero]
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis fun i j ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covariance_map (by fun_prop) (by fun_prop) L.measurable.aemeasurable]
    have heval (m : Fin n) :
        (fun u ↦ ⟪(EuclideanSpace.basisFun (Fin n) ℝ).toBasis m, u⟫) ∘ L =
          fun u : EuclideanSpace ℝ (Fin (n + 1)) ↦ u m.castSucc := by
      ext u
      simp [L, PiLp.inner_apply]
    rw [heval i, heval j, covariance_eval_fddGaussian t, fddGaussian_def,
      covarianceBilin_multivariateGaussian (posSemidef_bmCovMatrix _)]
    simp [bmCovMatrix_apply]

/-- The pullback cylinder sub-$\sigma$-field $\pi_{t_1, \dots, t_k}^{-1}(\mathfrak{R}^k)$ on
`WienerPath0` generated by `coordProj t`. -/
@[instance_reducible]
def cylMeasurableSpace {k : ℕ} (t : Fin k → unitInterval) : MeasurableSpace WienerPath0 :=
  MeasurableSpace.comap (coordProj t) inferInstance

/-- Unfolding identity for `cylMeasurableSpace`. -/
theorem cylMeasurableSpace_def {k : ℕ} (t : Fin k → unitInterval) :
    cylMeasurableSpace t = MeasurableSpace.comap (coordProj t) inferInstance :=
  (rfl)

@[simp]
theorem measurableSet_cylMeasurableSpace_iff {k : ℕ} {t : Fin k → unitInterval}
    {A : Set WienerPath0} :
    @MeasurableSet WienerPath0 (cylMeasurableSpace t) A ↔
      ∃ B : Set (EuclideanSpace ℝ (Fin k)), MeasurableSet B ∧ coordProj t ⁻¹' B = A :=
  (Iff.rfl)

/-- Every Borel preimage $\pi_{t_1, \dots, t_k}^{-1}(B)$ is measurable in `cylMeasurableSpace t`. -/
theorem measurableSet_cylMeasurableSpace_preimage {k : ℕ} {t : Fin k → unitInterval}
    {B : Set (EuclideanSpace ℝ (Fin k))} (hB : MeasurableSet B) :
    @MeasurableSet WienerPath0 (cylMeasurableSpace t) (coordProj t ⁻¹' B) :=
  ⟨B, hB, rfl⟩

/-- `cylMeasurableSpace t` is a sub-$\sigma$-field of the Borel $\sigma$-field on `WienerPath0`. -/
theorem cylMeasurableSpace_le {k : ℕ} (t : Fin k → unitInterval) :
    cylMeasurableSpace t ≤ (inferInstance : MeasurableSpace WienerPath0) :=
  (measurable_coordProj t).comap_le

/-- The $n$-coordinate cylinder $\sigma$-field is contained in the $(n + 1)$-coordinate cylinder
$\sigma$-field. -/
theorem cylMeasurableSpace_init_le {n : ℕ} (t : Fin (n + 1) → unitInterval) :
    cylMeasurableSpace (fun j : Fin n ↦ t j.castSucc) ≤ cylMeasurableSpace t := by
  intro A hA
  obtain ⟨B, hB, rfl⟩ := measurableSet_cylMeasurableSpace_iff.mp hA
  refine ⟨euclideanInit ⁻¹' B, measurable_euclideanInit hB, ?_⟩
  ext x
  simp only [Set.mem_preimage, euclideanInit_coordProj]

/-- The cylinder measure $\alpha_{t_1, \dots, t_k}$ generated on the sub-$\sigma$-field
`cylMeasurableSpace t` by `coordProj t` and the Gaussian law `fddGaussian t` for distinct positive
time points $t_1, \dots, t_k \in (0, 1]$. -/
noncomputable def cylMeasure {k : ℕ} (t : Fin k → unitInterval)
    (ht_pos : ∀ j, 0 < (t j : ℝ)) (ht_inj : Function.Injective t) :
    @Measure WienerPath0 (cylMeasurableSpace t) :=
  @Measure.ofMeasurable WienerPath0 (cylMeasurableSpace t)
    (fun A _ ↦ fddGaussian t (coordProj t '' A))
    (by simp)
    (by
      intro f hf hdisj
      rw [Set.image_iUnion]
      refine measure_iUnion ?_ ?_
      · intro m r hmr
        obtain ⟨Bm, _, hm_eq⟩ := hf m
        obtain ⟨Br, _, hr_eq⟩ := hf r
        dsimp only [Function.onFun]
        rw [Set.disjoint_iff]
        rintro y ⟨⟨xm, hxm, rfl⟩, ⟨xr, hxr, hxy⟩⟩
        have hxm_r : xm ∈ f r := by
          rw [← hr_eq, Set.mem_preimage, ← hxy]
          rw [← hr_eq] at hxr
          exact hxr
        exact Set.disjoint_left.mp (hdisj hmr) hxm hxm_r
      · intro m
        obtain ⟨Bm, hBm, hm_eq⟩ := hf m
        rw [← hm_eq, Set.image_preimage_eq Bm (surjective_coordProj ht_pos ht_inj)]
        exact hBm)

/-- On preimages $\pi_{t_1, \dots, t_k}^{-1}(B)$ of Borel sets $B \subseteq \mathbb{R}^k$, the
cylinder measure `cylMeasure` evaluates to `fddGaussian t B`. -/
theorem cylMeasure_preimage {k : ℕ} {t : Fin k → unitInterval}
    {ht_pos : ∀ j, 0 < (t j : ℝ)} {ht_inj : Function.Injective t}
    {B : Set (EuclideanSpace ℝ (Fin k))} (hB : MeasurableSet B) :
    cylMeasure t ht_pos ht_inj (coordProj t ⁻¹' B) = fddGaussian t B := by
  have hmeas : @MeasurableSet WienerPath0 (cylMeasurableSpace t) (coordProj t ⁻¹' B) :=
    measurableSet_cylMeasurableSpace_preimage hB
  rw [cylMeasure, @Measure.ofMeasurable_apply WienerPath0 (cylMeasurableSpace t) _ _ _ _ hmeas,
    Set.image_preimage_eq B (surjective_coordProj ht_pos ht_inj)]

/-- The cylinder measure `cylMeasure t ht_pos ht_inj` is a probability measure on
`(WienerPath0, cylMeasurableSpace t)`. -/
theorem isProbabilityMeasure_cylMeasure {k : ℕ} (t : Fin k → unitInterval)
    (ht_pos : ∀ j, 0 < (t j : ℝ)) (ht_inj : Function.Injective t) :
    @IsProbabilityMeasure WienerPath0 (cylMeasurableSpace t) (cylMeasure t ht_pos ht_inj) := by
  refine @IsProbabilityMeasure.mk WienerPath0 (cylMeasurableSpace t) (cylMeasure t ht_pos ht_inj) ?_
  have huniv : (Set.univ : Set WienerPath0) = coordProj t ⁻¹' Set.univ := rfl
  rw [huniv, cylMeasure_preimage MeasurableSet.univ, measure_univ]

/-- For any compact subset $K \subseteq \mathbf{C}$, the cylinder measure of
$\pi_{t_1, \dots, t_k}^{-1}(\pi_{t_1, \dots, t_k}(K))$ equals
$\nu_{t_1, \dots, t_k}(\pi_{t_1, \dots, t_k}(K))$. -/
theorem cylMeasure_preimage_image_of_isCompact {k : ℕ} {t : Fin k → unitInterval}
    {ht_pos : ∀ j, 0 < (t j : ℝ)} {ht_inj : Function.Injective t}
    {K : Set WienerPath0} (hK : IsCompact K) :
    cylMeasure t ht_pos ht_inj (coordProj t ⁻¹' (coordProj t '' K)) =
      fddGaussian t (coordProj t '' K) :=
  cylMeasure_preimage (hK.image (continuous_coordProj t)).isClosed.measurableSet

/-- Consistency of cylinder measures across $n \to n + 1$: for every event $A$ in the $n$-coordinate
sub-$\sigma$-field, $\alpha_{t_1, \dots, t_{n + 1}}(A) = \alpha_{t_1, \dots, t_n}(A)$. -/
theorem cylMeasure_eq_init {n : ℕ} {t : Fin (n + 1) → unitInterval}
    {ht_pos : ∀ j, 0 < (t j : ℝ)} {ht_inj : Function.Injective t}
    {A : Set WienerPath0}
    (hA : @MeasurableSet WienerPath0 (cylMeasurableSpace (fun j : Fin n ↦ t j.castSucc)) A) :
    cylMeasure t ht_pos ht_inj A =
      cylMeasure (fun j : Fin n ↦ t j.castSucc) (fun j ↦ ht_pos j.castSucc)
        (ht_inj.comp (Fin.castSucc_injective n)) A := by
  obtain ⟨B, hB, rfl⟩ := measurableSet_cylMeasurableSpace_iff.mp hA
  have hpre : coordProj (fun j : Fin n ↦ t j.castSucc) ⁻¹' B =
      coordProj t ⁻¹' (euclideanInit ⁻¹' B) := by
    ext x
    simp only [Set.mem_preimage, euclideanInit_coordProj]
  rw [cylMeasure_preimage hB, hpre, cylMeasure_preimage (measurable_euclideanInit hB),
    ← Measure.map_apply measurable_euclideanInit hB, map_euclideanInit_fddGaussian]

/-- Corollary of `cylMeasure_eq_init`: on the $n$-coordinate cylinder $\sigma$-field, the cylinder
measure is non-increasing when passing from $n$ to $n + 1$ coordinates. -/
theorem cylMeasure_le_init {n : ℕ} {t : Fin (n + 1) → unitInterval}
    {ht_pos : ∀ j, 0 < (t j : ℝ)} {ht_inj : Function.Injective t}
    {A : Set WienerPath0}
    (hA : @MeasurableSet WienerPath0 (cylMeasurableSpace (fun j : Fin n ↦ t j.castSucc)) A) :
    cylMeasure t ht_pos ht_inj A ≤
      cylMeasure (fun j : Fin n ↦ t j.castSucc) (fun j ↦ ht_pos j.castSucc)
        (ht_inj.comp (Fin.castSucc_injective n)) A :=
  (cylMeasure_eq_init hA).le

/-! ### 4. Set functions $\varphi$ and $\mu$, and concrete dense rational sequence -/

/-- The $(n + 1)$-tuple $(t_0, \dots, t_n)$ extracted as an initial prefix of a sequence
$t : \mathbb{N} \to [0, 1]$. -/
def prefixTime (t : ℕ → unitInterval) (n : ℕ) : Fin (n + 1) → unitInterval :=
  fun j ↦ t j

/-- Unfolding identity for `prefixTime`. -/
theorem prefixTime_def (t : ℕ → unitInterval) (n : ℕ) :
    prefixTime t n = fun j : Fin (n + 1) ↦ t j :=
  (rfl)

@[simp, grind =]
theorem prefixTime_apply (t : ℕ → unitInterval) (n : ℕ) (j : Fin (n + 1)) :
    prefixTime t n j = t j :=
  (rfl)

/-- Marginal restriction of `prefixTime t (n + 1)` along `Fin.castSucc` recovers
`prefixTime t n`. -/
theorem prefixTime_succ_castSucc (t : ℕ → unitInterval) (n : ℕ) :
    (fun j : Fin (n + 1) ↦ prefixTime t (n + 1) j.castSucc) = prefixTime t n :=
  (rfl)

/-- The `ℝ≥0∞`-valued set function
$\varphi(K) = \inf_{n \ge 0} \nu_{t_0, \dots, t_n}(\pi_{t_0, \dots, t_n}(K))$ constructed strictly
from the finite-dimensional Gaussian laws and coordinate projections. -/
noncomputable def compactPhi (t : ℕ → unitInterval) (K : Set WienerPath0) : ℝ≥0∞ :=
  ⨅ n : ℕ, fddGaussian (prefixTime t n) (coordProj (prefixTime t n) '' K)

/-- The `ℝ`-valued companion of `compactPhi`. -/
noncomputable def compactPhiReal (t : ℕ → unitInterval) (K : Set WienerPath0) : ℝ :=
  (compactPhi t K).toReal

/-- Unfolding identity for `compactPhi`. -/
theorem compactPhi_def (t : ℕ → unitInterval) (K : Set WienerPath0) :
    compactPhi t K = ⨅ n : ℕ, fddGaussian (prefixTime t n) (coordProj (prefixTime t n) '' K) :=
  (rfl)

/-- Unfolding identity for `compactPhiReal`. -/
theorem compactPhiReal_def (t : ℕ → unitInterval) (K : Set WienerPath0) :
    compactPhiReal t K = (compactPhi t K).toReal :=
  (rfl)

@[simp]
theorem compactPhi_empty (t : ℕ → unitInterval) : compactPhi t ∅ = 0 := by
  simp [compactPhi_def]

@[simp]
theorem compactPhiReal_empty (t : ℕ → unitInterval) : compactPhiReal t ∅ = 0 := by
  simp [compactPhiReal_def]

/-- `compactPhi t K` is bounded above by $1$. -/
theorem compactPhi_le_one (t : ℕ → unitInterval) (K : Set WienerPath0) :
    compactPhi t K ≤ 1 :=
  (iInf_le _ 0).trans (prob_le_one (μ := fddGaussian (prefixTime t 0)))

/-- `compactPhi t K` is always finite. -/
theorem compactPhi_ne_top (t : ℕ → unitInterval) (K : Set WienerPath0) :
    compactPhi t K ≠ ⊤ :=
  ((compactPhi_le_one t K).trans_lt ENNReal.one_lt_top).ne

/-- `compactPhiReal t K` is nonnegative. -/
theorem compactPhiReal_nonneg (t : ℕ → unitInterval) (K : Set WienerPath0) :
    0 ≤ compactPhiReal t K :=
  ENNReal.toReal_nonneg

/-- `compactPhiReal t K` is bounded above by $1$. -/
theorem compactPhiReal_le_one (t : ℕ → unitInterval) (K : Set WienerPath0) :
    compactPhiReal t K ≤ 1 := by
  rw [compactPhiReal_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (compactPhi_le_one t K)

/-- `compactPhi t` is monotone with respect to set inclusion. -/
theorem compactPhi_mono {t : ℕ → unitInterval} {K₁ K₂ : Set WienerPath0} (h : K₁ ⊆ K₂) :
    compactPhi t K₁ ≤ compactPhi t K₂ :=
  iInf_mono fun _ ↦ measure_mono (Set.image_mono h)

/-- `compactPhiReal t` is monotone with respect to set inclusion. -/
theorem compactPhiReal_mono {t : ℕ → unitInterval} {K₁ K₂ : Set WienerPath0} (h : K₁ ⊆ K₂) :
    compactPhiReal t K₁ ≤ compactPhiReal t K₂ :=
  ENNReal.toReal_mono (compactPhi_ne_top t K₂) (compactPhi_mono h)

/-- The `ℝ≥0∞`-valued inner-regular set function
$\mu(A) = \sup\{\varphi(K) : K \subseteq A,\; K\text{ compact}\}$. -/
noncomputable def wienerOuterSetFun (t : ℕ → unitInterval) (A : Set WienerPath0) : ℝ≥0∞ :=
  ⨆ (K : Set WienerPath0) (_ : K ⊆ A) (_ : IsCompact K), compactPhi t K

/-- The `ℝ`-valued companion of `wienerOuterSetFun`. -/
noncomputable def wienerSetFunReal (t : ℕ → unitInterval) (A : Set WienerPath0) : ℝ :=
  (wienerOuterSetFun t A).toReal

/-- Unfolding identity for `wienerOuterSetFun`. -/
theorem wienerOuterSetFun_def (t : ℕ → unitInterval) (A : Set WienerPath0) :
    wienerOuterSetFun t A =
      ⨆ (K : Set WienerPath0) (_ : K ⊆ A) (_ : IsCompact K), compactPhi t K :=
  (rfl)

/-- Unfolding identity for `wienerSetFunReal`. -/
theorem wienerSetFunReal_def (t : ℕ → unitInterval) (A : Set WienerPath0) :
    wienerSetFunReal t A = (wienerOuterSetFun t A).toReal :=
  (rfl)

@[simp]
theorem wienerOuterSetFun_empty (t : ℕ → unitInterval) : wienerOuterSetFun t ∅ = 0 := by
  rw [wienerOuterSetFun_def]
  refine le_antisymm (iSup₂_le fun K hK ↦ iSup_le fun _ ↦ ?_) zero_le
  rw [Set.subset_empty_iff.mp hK, compactPhi_empty]

@[simp]
theorem wienerSetFunReal_empty (t : ℕ → unitInterval) : wienerSetFunReal t ∅ = 0 := by
  simp [wienerSetFunReal_def]

/-- `wienerOuterSetFun t A` is bounded above by $1$. -/
theorem wienerOuterSetFun_le_one (t : ℕ → unitInterval) (A : Set WienerPath0) :
    wienerOuterSetFun t A ≤ 1 :=
  iSup₂_le fun K _ ↦ iSup_le fun _ ↦ compactPhi_le_one t K

/-- `wienerOuterSetFun t A` is always finite. -/
theorem wienerOuterSetFun_ne_top (t : ℕ → unitInterval) (A : Set WienerPath0) :
    wienerOuterSetFun t A ≠ ⊤ :=
  ((wienerOuterSetFun_le_one t A).trans_lt ENNReal.one_lt_top).ne

/-- `wienerSetFunReal t A` is nonnegative. -/
theorem wienerSetFunReal_nonneg (t : ℕ → unitInterval) (A : Set WienerPath0) :
    0 ≤ wienerSetFunReal t A :=
  ENNReal.toReal_nonneg

/-- `wienerSetFunReal t A` is bounded above by $1$. -/
theorem wienerSetFunReal_le_one (t : ℕ → unitInterval) (A : Set WienerPath0) :
    wienerSetFunReal t A ≤ 1 := by
  rw [wienerSetFunReal_def, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top (wienerOuterSetFun_le_one t A)

/-- For any compact subset $K \subseteq A$, $\varphi(K) \le \mu(A)$ in `ℝ≥0∞`. -/
theorem compactPhi_le_wienerOuterSetFun_of_subset {t : ℕ → unitInterval}
    {K A : Set WienerPath0} (hKA : K ⊆ A) (hK : IsCompact K) :
    compactPhi t K ≤ wienerOuterSetFun t A :=
  le_iSup₂_of_le K hKA (le_iSup_of_le hK le_rfl)

/-- For any compact subset $K \subseteq A$, $\varphi(K) \le \mu(A)$ in `ℝ`. -/
theorem compactPhiReal_le_wienerSetFunReal_of_subset {t : ℕ → unitInterval}
    {K A : Set WienerPath0} (hKA : K ⊆ A) (hK : IsCompact K) :
    compactPhiReal t K ≤ wienerSetFunReal t A :=
  ENNReal.toReal_mono (wienerOuterSetFun_ne_top t A)
    (compactPhi_le_wienerOuterSetFun_of_subset hKA hK)

/-- `wienerOuterSetFun t` is monotone with respect to set inclusion. -/
theorem wienerOuterSetFun_mono {t : ℕ → unitInterval} {A B : Set WienerPath0} (h : A ⊆ B) :
    wienerOuterSetFun t A ≤ wienerOuterSetFun t B :=
  iSup₂_le fun _ hKA ↦ iSup_le fun hK ↦
    compactPhi_le_wienerOuterSetFun_of_subset (hKA.trans h) hK

/-- `wienerSetFunReal t` is monotone with respect to set inclusion. -/
theorem wienerSetFunReal_mono {t : ℕ → unitInterval} {A B : Set WienerPath0} (h : A ⊆ B) :
    wienerSetFunReal t A ≤ wienerSetFunReal t B :=
  ENNReal.toReal_mono (wienerOuterSetFun_ne_top t B) (wienerOuterSetFun_mono h)

/-- On any compact subset $K \subseteq \mathbf{C}$, `wienerOuterSetFun t K` agrees with
`compactPhi t K`. -/
theorem wienerOuterSetFun_eq_compactPhi_of_isCompact {t : ℕ → unitInterval}
    {K : Set WienerPath0} (hK : IsCompact K) :
    wienerOuterSetFun t K = compactPhi t K :=
  le_antisymm
    (iSup₂_le fun _ hsub ↦ iSup_le fun _ ↦ compactPhi_mono hsub)
    (compactPhi_le_wienerOuterSetFun_of_subset Set.Subset.rfl hK)

/-- On any compact subset $K \subseteq \mathbf{C}$, `wienerSetFunReal t K` agrees with
`compactPhiReal t K`. -/
theorem wienerSetFunReal_eq_compactPhiReal_of_isCompact {t : ℕ → unitInterval}
    {K : Set WienerPath0} (hK : IsCompact K) :
    wienerSetFunReal t K = compactPhiReal t K :=
  congr_arg ENNReal.toReal (wienerOuterSetFun_eq_compactPhi_of_isCompact hK)

/-- Real supremum characterization of $\mu(A)$:
$\mu(A) = \sup\{\varphi(K) : K \subseteq A,\; K\text{ compact}\}$. -/
theorem wienerSetFunReal_eq_sSup (t : ℕ → unitInterval) (A : Set WienerPath0) :
    wienerSetFunReal t A = sSup {r : ℝ | ∃ K ⊆ A, IsCompact K ∧ compactPhiReal t K = r} := by
  let S : Set ℝ := {r : ℝ | ∃ K ⊆ A, IsCompact K ∧ compactPhiReal t K = r}
  have h0S : (0 : ℝ) ∈ S := ⟨∅, Set.empty_subset A, isCompact_empty, compactPhiReal_empty t⟩
  have hbdd : BddAbove S := ⟨1, by
    rintro r ⟨K, _, _, rfl⟩
    exact compactPhiReal_le_one t K⟩
  have hsSup_nonneg : 0 ≤ sSup S := le_csSup hbdd h0S
  refine le_antisymm ?_ (csSup_le ⟨0, h0S⟩ ?_)
  · rw [wienerSetFunReal_def]
    refine ENNReal.toReal_le_of_le_ofReal hsSup_nonneg ?_
    refine iSup₂_le fun K hKA ↦ iSup_le fun hK ↦ ?_
    rw [← ENNReal.ofReal_toReal (compactPhi_ne_top t K), ← compactPhiReal_def]
    exact ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨K, hKA, hK, rfl⟩)
  · rintro r ⟨K, hKA, hK, rfl⟩
    exact compactPhiReal_le_wienerSetFunReal_of_subset hKA hK

/-! ### Concrete dense rational sequence in $(0, 1]$ -/

private abbrev PosUnitRat : Type := {r : ℚ // 0 < r ∧ r ≤ 1}

private instance instInfinitePosUnitRat : Infinite PosUnitRat := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ (⟨1 / ((n : ℚ) + 1), by positivity,
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℚ) n]) (by positivity)⟩ : PosUnitRat))
    fun m n h ↦ ?_
  have hval : (1 : ℚ) / ((m : ℚ) + 1) = 1 / ((n : ℚ) + 1) := congr_arg Subtype.val h
  have heq : (m : ℚ) + 1 = (n : ℚ) + 1 := by
    rwa [one_div, one_div, inv_inj] at hval
  exact Nat.cast_injective (add_right_cancel heq)

private noncomputable def posUnitRatEquiv : ℕ ≃ PosUnitRat :=
  (nonempty_equiv_of_countable (α := ℕ) (β := PosUnitRat)).some

/-- A concrete enumeration of all rational numbers in $(0, 1]$ as elements of `unitInterval`. -/
noncomputable def ratDenseSeq (n : ℕ) : unitInterval :=
  ⟨((posUnitRatEquiv n : ℚ) : ℝ),
    ⟨by exact_mod_cast (posUnitRatEquiv n).2.1.le, by exact_mod_cast (posUnitRatEquiv n).2.2⟩⟩

/-- Every term of `ratDenseSeq` lies strictly inside $(0, 1]$. -/
theorem ratDenseSeq_pos (n : ℕ) : 0 < (ratDenseSeq n : ℝ) := by
  dsimp only [ratDenseSeq]
  exact_mod_cast (posUnitRatEquiv n).2.1

/-- `ratDenseSeq` is injective. -/
theorem injective_ratDenseSeq : Function.Injective ratDenseSeq := by
  intro m n h
  have hreal : ((posUnitRatEquiv m : ℚ) : ℝ) = ((posUnitRatEquiv n : ℚ) : ℝ) :=
    congr_arg Subtype.val h
  exact posUnitRatEquiv.injective (Subtype.ext (Rat.cast_injective hreal))

/-- The range of `ratDenseSeq` is dense in `unitInterval` ($[0, 1]$). -/
theorem dense_range_ratDenseSeq : Dense (Set.range ratDenseSeq) := by
  rw [Metric.dense_iff]
  intro x ε hε
  by_cases hx : (x : ℝ) = 0
  · obtain ⟨r, hr0, hr_lt⟩ := exists_rat_btwn (lt_min zero_lt_one hε)
    have hr_pos : 0 < r := by exact_mod_cast hr0
    have hr_le : r ≤ 1 := by exact_mod_cast (lt_min_iff.mp hr_lt).1.le
    let n : ℕ := posUnitRatEquiv.symm ⟨r, hr_pos, hr_le⟩
    refine ⟨ratDenseSeq n, ?_, Set.mem_range_self n⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have hval : (ratDenseSeq n : ℝ) = (r : ℝ) := by
      simp [ratDenseSeq, n]
    rw [hval, hx, sub_zero, abs_of_pos hr0]
    exact (lt_min_iff.mp hr_lt).2
  · have hx_pos : 0 < (x : ℝ) := lt_of_le_of_ne x.2.1 (Ne.symm hx)
    obtain ⟨r, hr_low, hr_high⟩ := exists_rat_btwn (max_lt hx_pos (sub_lt_self (x : ℝ) hε))
    have hr0 : (0 : ℝ) < (r : ℝ) := (le_max_left 0 ((x : ℝ) - ε)).trans_lt hr_low
    have hr_pos : 0 < r := by exact_mod_cast hr0
    have hr_le : r ≤ 1 := by exact_mod_cast (hr_high.le.trans x.2.2)
    let n : ℕ := posUnitRatEquiv.symm ⟨r, hr_pos, hr_le⟩
    refine ⟨ratDenseSeq n, ?_, Set.mem_range_self n⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have hval : (ratDenseSeq n : ℝ) = (r : ℝ) := by
      simp [ratDenseSeq, n]
    have hsub : (x : ℝ) - ε < (r : ℝ) := (le_max_right 0 ((x : ℝ) - ε)).trans_lt hr_low
    rw [hval, abs_sub_lt_iff]
    constructor <;> linarith

end Papers.arxiv_2011_05584
