module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Andrei Bobu,
   Maximilien Dreveton, "Higher-Order Spectral Clustering for Geometric Graphs",
   arXiv:2009.11353 (accepted author version, Journal of Fourier Analysis and Applications 27:22,
   2021), https://arxiv.org/abs/2009.11353, DOI:
   https://doi.org/10.1007/s00041-021-09825-2. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Data.Fintype.Perm
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
public import PaperLib.Analysis.Fourier.TorusMultiplier

/-!
# Core Definitions for Higher-Order Spectral Clustering on SGBM

Defines the flat unit torus `Torus d = UnitAddTorus (Fin d)`, its induced $\ell_\infty$ norm,
Fourier coefficients and iterated convolution, the Soft Geometric Block Model (SGBM) on
`2 * k` vertices with balanced communities, Examples 1–3 (Stochastic Block Model, Geometric
Block Model, and Waxman Block Model), clustering misclassification loss, Higher-Order Spectral
Clustering (HOSC) and its local-improvement variant (HOSC-LI), and the spectral isolation
conditions.

## Main declarations

* `Papers.arxiv_2009_11353.Torus`: flat unit torus $(\mathbb{R}/\mathbb{Z})^d$.
* `Papers.arxiv_2009_11353.torusSupNorm`: induced $\ell_\infty$ norm on $\mathbb{T}^d$.
* `Papers.arxiv_2009_11353.torusFourierCoeff`: $k$-th real Fourier coefficient on $\mathbb{T}^d$.
* `Papers.arxiv_2009_11353.torusConv`, `Papers.arxiv_2009_11353.torusIterConv`: torus
  convolution and $m$-fold iterated convolution.
* `Papers.arxiv_2009_11353.sgbmKernel`, `Papers.arxiv_2009_11353.sgbmMeasure`,
  `Papers.arxiv_2009_11353.sgbmAdjMatrix`: Soft Geometric Block Model kernel, joint probability
  measure, and realized adjacency matrix.
* `Papers.arxiv_2009_11353.clusteringLoss`, `Papers.arxiv_2009_11353.IsWeaklyConsistent`,
  `Papers.arxiv_2009_11353.IsStronglyConsistent`: clustering loss and consistency definitions.
* `Papers.arxiv_2009_11353.hoscAlg`, `Papers.arxiv_2009_11353.hoscLocalImprovementAlg`:
  Higher-Order Spectral Clustering and Local Improvement algorithms.

## Source correspondence

* Section 2.1 (`section:model_definition` in `hosc_main_text_modified_after_reviews.tex:56-67`):
  `Torus`, `torusSupNorm`, `torusFourierCoeff`, `torusConv`, `torusIterConv`.
* Section 2.2 (`section:model_definition` in `hosc_main_text_modified_after_reviews.tex:72-134`):
  `sgbmKernel`, `sgbmMeasure`, `sgbmAdjMatrix`, `edgeDensity`, `sbmConnectivity`/`gbmConnectivity`/
  `wbmConnectivity`, `clusteringLoss`, `IsWeaklyConsistent`, `IsStronglyConsistent`.
* Section 3.2 (`condition:Fourier_mode_different_ideal_mode_meansum`,
  `condition:Fourier_mode_different_ideal_mode_meandifference` at lines 327-328):
  `IsolationCondMeanSum`, `IsolationCondMeanDiff`.
* Algorithms 1 & 2 (`algo:higher_order_sc`, `algo:higher_order_sc_local_improvement` at lines
  433-447 and 661-676): `hoscAlg`, `hoscLocalImprovementAlg`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2009_11353


/-- Flat unit torus `𝕋^d = ℝ^d / ℤ^d` of dimension `d`. -/
abbrev Torus (d : ℕ) : Type := UnitAddTorus (Fin d)

/-- Fundamental-domain coordinate in `(-1/2, 1/2]` of an element of `ℝ / ℤ`. -/
@[expose] def circleCoord (u : UnitAddCircle) : ℝ :=
  (AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) u).1

theorem circleCoord_def (u : UnitAddCircle) :
    circleCoord u = (AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) u).1 := rfl

theorem circleCoord_mem_Ioc (u : UnitAddCircle) :
    circleCoord u ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2) := by
  have h := (AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) u).2
  rw [circleCoord_def, Set.mem_Ioc]
  rw [Set.mem_Ioc] at h
  exact ⟨h.1, by linarith [h.2]⟩

theorem abs_circleCoord_le_half (u : UnitAddCircle) :
    |circleCoord u| ≤ 1 / 2 := by
  rw [abs_le]
  have h := circleCoord_mem_Ioc u
  exact ⟨h.1.le, h.2⟩

theorem circleCoord_coe_of_mem_Ioc {t : ℝ} (ht : t ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2)) :
    circleCoord (t : UnitAddCircle) = t := by
  have ht' : t ∈ Ioc (-(1 / 2 : ℝ)) (-(1 / 2) + 1) := by
    rw [mem_Ioc] at ht ⊢
    exact ⟨ht.1, by linarith [ht.2]⟩
  have h := AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (a := (-(1 / 2 : ℝ))) ht'
  exact congrArg Subtype.val h

theorem circleCoord_zero : circleCoord 0 = 0 := by
  have h0 : ((0 : ℝ) : UnitAddCircle) = 0 := QuotientAddGroup.mk_zero _
  rw [← h0]
  exact circleCoord_coe_of_mem_Ioc (by norm_num)

theorem circleCoord_neg_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
    circleCoord (-(t : UnitAddCircle)) = -t := by
  have hneg : (-(t : UnitAddCircle)) = ((-t : ℝ) : UnitAddCircle) := rfl
  rw [hneg]
  apply circleCoord_coe_of_mem_Ioc
  rw [mem_Ioc]
  rw [mem_Ioo] at ht
  exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- Induced `ℓ_∞` norm `‖x‖ = max_{1 ≤ j ≤ d} |x_j|` on `𝕋^d` via representatives in
`(-1/2, 1/2]^d`. -/
@[expose] def torusSupNorm {d : ℕ} (x : Torus d) : ℝ :=
  ‖fun j : Fin d ↦ circleCoord (x j)‖

theorem torusSupNorm_def {d : ℕ} (x : Torus d) :
    torusSupNorm x = ‖fun j : Fin d ↦ circleCoord (x j)‖ :=
  rfl

@[simp]
theorem torusSupNorm_zero {d : ℕ} : torusSupNorm (0 : Torus d) = 0 := by
  simp only [torusSupNorm_def, Pi.zero_apply, circleCoord_zero]
  exact norm_zero

theorem torusSupNorm_nonneg {d : ℕ} (x : Torus d) : 0 ≤ torusSupNorm x :=
  norm_nonneg _

theorem torusSupNorm_le_iff {d : ℕ} (x : Torus d) {r : ℝ} (hr : 0 ≤ r) :
    torusSupNorm x ≤ r ↔ ∀ j : Fin d, |circleCoord (x j)| ≤ r := by
  rw [torusSupNorm_def, pi_norm_le_iff_of_nonneg hr]
  simp only [Real.norm_eq_abs]

theorem torusSupNorm_le_half {d : ℕ} (x : Torus d) : torusSupNorm x ≤ 1 / 2 :=
  (torusSupNorm_le_iff x (by norm_num)).mpr fun j ↦ abs_circleCoord_le_half (x j)

theorem measurable_circleCoord : Measurable circleCoord :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (1 : ℝ) (-(1 / 2))).measurable

theorem measurable_torusSupNorm {d : ℕ} : Measurable (@torusSupNorm d) :=
  (Measurable.of_eval fun j ↦ measurable_circleCoord.comp (measurable_pi_apply j)).norm

/-- Complex `k`-th Fourier coefficient `∫_{𝕋^d} F(x) e^{-2π i ⟨k, x⟩} dx` of `F : 𝕋^d → ℝ`. -/
@[expose] def torusFourierCoeffC {d : ℕ} (F : Torus d → ℝ) (k : Fin d → ℤ) : ℂ :=
  UnitAddTorus.mFourierCoeff (fun x ↦ (F x : ℂ)) k

theorem torusFourierCoeffC_def {d : ℕ} (F : Torus d → ℝ) (k : Fin d → ℤ) :
    torusFourierCoeffC F k = UnitAddTorus.mFourierCoeff (fun x ↦ (F x : ℂ)) k := rfl

/-- Real part of the `k`-th Fourier coefficient `Re ∫_{𝕋^d} F(x) e^{-2π i ⟨k, x⟩} dx`. -/
@[expose] def torusFourierCoeff {d : ℕ} (F : Torus d → ℝ) (k : Fin d → ℤ) : ℝ :=
  (torusFourierCoeffC F k).re

theorem torusFourierCoeff_def {d : ℕ} (F : Torus d → ℝ) (k : Fin d → ℤ) :
    torusFourierCoeff F k = (torusFourierCoeffC F k).re := rfl

/-- Convolution `(F * G)(y) = ∫_{𝕋^d} F(y - x) G(x) dx` on the flat torus `𝕋^d`, realized as
the real part of `UnitAddTorus.torusConv`. -/
@[expose] def torusConv {d : ℕ} (F G : Torus d → ℝ) (y : Torus d) : ℝ :=
  (UnitAddTorus.torusConv (fun x ↦ (F x : ℂ)) (fun x ↦ (G x : ℂ)) y).re

theorem torusConv_def {d : ℕ} (F G : Torus d → ℝ) (y : Torus d) :
    torusConv F G y = ∫ x : Torus d, F (y - x) * G x := by
  simp only [torusConv, UnitAddTorus.torusConv_apply, ← Complex.ofReal_mul]
  exact congrArg Complex.re
    (integral_ofReal : ∫ x : Torus d, ((F (y - x) * G x : ℝ) : ℂ) =
      ((∫ x : Torus d, F (y - x) * G x : ℝ) : ℂ))

theorem torusConv_ofReal_eq_unitAddTorus {d : ℕ} (F G : Torus d → ℝ) :
    (fun y ↦ (torusConv F G y : ℂ)) =
      UnitAddTorus.torusConv (fun x ↦ (F x : ℂ)) (fun x ↦ (G x : ℂ)) := by
  funext y
  simp only [torusConv_def, UnitAddTorus.torusConv_apply, ← Complex.ofReal_mul]
  exact (integral_ofReal : ∫ x : Torus d, ((F (y - x) * G x : ℝ) : ℂ) =
    ((∫ x : Torus d, F (y - x) * G x : ℝ) : ℂ)).symm

/-- `m`-fold iterated convolution `F^{*m}` on `𝕋^d` (`m = 0` gives `1`, `m = 1` gives `F`,
`m + 1` gives `torusConv F (torusIterConv F m)`). -/
@[expose] def torusIterConv {d : ℕ} (F : Torus d → ℝ) : ℕ → Torus d → ℝ
  | 0 => fun _ ↦ 1
  | 1 => F
  | m + 1 => torusConv F (torusIterConv F m)

@[simp]
theorem torusIterConv_zero {d : ℕ} (F : Torus d → ℝ) :
    torusIterConv F 0 = fun _ ↦ 1 := rfl

@[simp]
theorem torusIterConv_one {d : ℕ} (F : Torus d → ℝ) :
    torusIterConv F 1 = F := rfl

theorem torusIterConv_succ {d : ℕ} (F : Torus d → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    torusIterConv F (m + 1) = torusConv F (torusIterConv F m) := by
  cases m with
  | zero => omega
  | succ k => rfl

/-- Validity predicate for a symmetric `[0, 1]`-valued measurable connectivity function on `𝕋^d`. -/
def IsValidConnectivity {d : ℕ} (F : Torus d → ℝ) : Prop :=
  Measurable F ∧ (∀ x : Torus d, F x ∈ Icc (0 : ℝ) 1) ∧ (∀ x : Torus d, F (-x) = F x)

theorem isValidConnectivity_iff {d : ℕ} (F : Torus d → ℝ) :
    IsValidConnectivity F ↔
      Measurable F ∧ (∀ x : Torus d, F x ∈ Icc (0 : ℝ) 1) ∧ (∀ x : Torus d, F (-x) = F x) :=
  Iff.rfl

/-- Average edge density `μ(F) = ∫_{𝕋^d} F(x) dx = \widehat{F}(0)`. -/
@[expose] def edgeDensity {d : ℕ} (F : Torus d → ℝ) : ℝ :=
  ∫ x : Torus d, F x

theorem edgeDensity_def {d : ℕ} (F : Torus d → ℝ) :
    edgeDensity F = ∫ x : Torus d, F x := rfl

theorem edgeDensity_eq_fourier_zero {d : ℕ} (F : Torus d → ℝ) :
    edgeDensity F = torusFourierCoeff F 0 := by
  simp only [edgeDensity_def, torusFourierCoeff_def, torusFourierCoeffC_def,
    TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_zero, UnitAddTorus.mFourier_zero,
    ContinuousMap.one_apply, one_smul]
  have h : ∫ x : Torus d, (F x : ℂ) = ↑(∫ x : Torus d, F x) := integral_ofReal
  exact congrArg Complex.re h.symm

/-- Two-block SGBM edge probability kernel `F(x, σ, σ')` (eq. (2) of the paper). -/
@[expose] def sgbmKernel {d : ℕ} (FIn FOut : Torus d → ℝ) (x : Torus d) (a b : Fin 2) : ℝ :=
  if a = b then FIn x else FOut x

@[simp]
theorem sgbmKernel_self {d : ℕ} (FIn FOut : Torus d → ℝ) (x : Torus d) (a : Fin 2) :
    sgbmKernel FIn FOut x a a = FIn x := ite_eq_left rfl

@[simp]
theorem sgbmKernel_of_ne {d : ℕ} (FIn FOut : Torus d → ℝ) (x : Torus d) {a b : Fin 2}
    (hab : a ≠ b) : sgbmKernel FIn FOut x a b = FOut x := ite_eq_right hab

/-- Example 1 (`section:model_definition`): Stochastic Block Model constant connectivity. -/
@[expose] def sbmConnectivity {d : ℕ} (p : ℝ) : Torus d → ℝ := fun _ ↦ p

@[simp]
theorem sbmConnectivity_apply {d : ℕ} (p : ℝ) (x : Torus d) :
    sbmConnectivity p x = p := rfl

/-- Example 2 (`example:GBM-d_dimension`): Geometric Block Model indicator `1(‖x‖ ≤ r)`. -/
@[expose] def gbmConnectivity {d : ℕ} (r : ℝ) : Torus d → ℝ :=
  fun x ↦ if torusSupNorm x ≤ r then 1 else 0

@[simp]
theorem gbmConnectivity_apply {d : ℕ} (r : ℝ) (x : Torus d) :
    gbmConnectivity r x = if torusSupNorm x ≤ r then 1 else 0 := rfl

/-- Example 3 (`example:Waxman_Block_Model`): Waxman Block Model `min(1, q * exp(-s * ‖x‖))`. -/
@[expose] def wbmConnectivity {d : ℕ} (q s : ℝ) : Torus d → ℝ :=
  fun x ↦ min 1 (q * Real.exp (-s * torusSupNorm x))

@[simp]
theorem wbmConnectivity_apply {d : ℕ} (q s : ℝ) (x : Torus d) :
    wbmConnectivity q s x = min 1 (q * Real.exp (-s * torusSupNorm x)) := rfl

/-- Balanced two-community labeling on `Fin n` (each community has size `n / 2`). -/
def IsBalancedLabeling (n : ℕ) (σ : Fin n → Fin 2) : Prop :=
  (Finset.univ.filter fun i ↦ σ i = 0).card = n / 2 ∧
    (Finset.univ.filter fun i ↦ σ i = 1).card = n / 2

theorem isBalancedLabeling_iff (n : ℕ) (σ : Fin n → Fin 2) :
    IsBalancedLabeling n σ ↔
      (Finset.univ.filter fun i ↦ σ i = 0).card = n / 2 ∧
        (Finset.univ.filter fun i ↦ σ i = 1).card = n / 2 :=
  Iff.rfl

/-- Canonical balanced labeling on `2 * k` nodes: first `k` nodes in community `0`, last `k`
in community `1`. -/
def canonicalLabeling (k : ℕ) : Fin (2 * k) → Fin 2 :=
  fun i ↦ if i.1 < k then 0 else 1

theorem canonicalLabeling_isBalanced (k : ℕ) :
    IsBalancedLabeling (2 * k) (canonicalLabeling k) := by
  have hcard0 : (Finset.univ.filter fun i : Fin (2 * k) ↦ i.1 < k).card = k := by
    have hmap : (Finset.univ.filter fun i : Fin (2 * k) ↦ i.1 < k) =
        Finset.univ.map ⟨Fin.castLE (by omega : k ≤ 2 * k), Fin.castLE_injective _⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
    rw [hmap, Finset.card_map, Finset.card_fin]
  refine ⟨?_, ?_⟩
  · have hset : (Finset.univ.filter fun i : Fin (2 * k) ↦ canonicalLabeling k i = 0) =
        Finset.univ.filter fun i : Fin (2 * k) ↦ i.1 < k := by
      ext i
      simp [canonicalLabeling]
    rw [hset, hcard0]
    omega
  · have hset : (Finset.univ.filter fun i : Fin (2 * k) ↦ canonicalLabeling k i = 1) =
        Finset.univ.filter fun i : Fin (2 * k) ↦ ¬ i.1 < k := by
      ext i
      simp [canonicalLabeling]
    rw [hset]
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * k)))) (p := fun i : Fin (2 * k) ↦ i.1 < k)
    simp only [Finset.card_fin] at hsum
    omega

/-- Subtype of balanced two-community labelings on `2 * k` nodes. -/
abbrev BalancedLabeling (k : ℕ) : Type :=
  {σ : Fin (2 * k) → Fin 2 // IsBalancedLabeling (2 * k) σ}

instance instNonemptyBalancedLabeling (k : ℕ) : Nonempty (BalancedLabeling k) :=
  ⟨⟨canonicalLabeling k, canonicalLabeling_isBalanced k⟩⟩

instance instFintypeBalancedLabeling (k : ℕ) : Fintype (BalancedLabeling k) := by
  classical
  exact Subtype.fintype _

/-- Upper-triangular vertex pairs `(i, j)` with `i < j` in `Fin n`. -/
abbrev UpperPair (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

/-- Unit interval `[0, 1]` equipped with Lebesgue probability measure. -/
abbrev UnitRand : Type := unitInterval

/-- Canonical product probability space `(σ, X, U)` for the `d`-dimensional SGBM on `2 * k` nodes:
`σ` is uniform over balanced labelings, `X_1, ..., X_{2k}` are i.i.d. uniform on `𝕋^d`, and
`U_{ij}` (`i < j`) are i.i.d. uniform on `[0, 1]` realizing the conditional Bernoulli edges. -/
abbrev SGBMSpace (d k : ℕ) : Type :=
  BalancedLabeling k × (Fin (2 * k) → Torus d) × (UpperPair (2 * k) → UnitRand)

/-- Uniform probability measure on `BalancedLabeling k`. -/
def balancedLabelingMeasure (k : ℕ) : Measure (BalancedLabeling k) :=
  (Fintype.card (BalancedLabeling k) : ℝ≥0∞)⁻¹ • Measure.count

instance instIsProbabilityMeasureBalancedLabeling (k : ℕ) :
    IsProbabilityMeasure (balancedLabelingMeasure k) := by
  refine ⟨?_⟩
  simp only [balancedLabelingMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
  have hpos : 0 < Fintype.card (BalancedLabeling k) := Fintype.card_pos
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hpos.ne') (ENNReal.natCast_ne_top _)

/-- Joint SGBM probability measure on `SGBMSpace d k`. -/
def sgbmMeasure (d k : ℕ) : Measure (SGBMSpace d k) :=
  (balancedLabelingMeasure k).prod
    ((Measure.pi fun _ : Fin (2 * k) ↦ (volume : Measure (Torus d))).prod
      (Measure.pi fun _ : UpperPair (2 * k) ↦ (volume : Measure UnitRand)))

instance instIsProbabilityMeasureSGBM (d k : ℕ) :
    IsProbabilityMeasure (sgbmMeasure d k) := by
  unfold sgbmMeasure
  infer_instance

/-- Realized symmetric `{0, 1}` adjacency matrix `A(σ, X, U)` of an SGBM sample. -/
def sgbmAdjMatrix {d k : ℕ} (FIn FOut : Torus d → ℝ) (ω : SGBMSpace d k) :
    Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
  Matrix.of fun i j ↦
    if hij : i < j then
      if (ω.2.2 ⟨(i, j), hij⟩ : ℝ) ≤ sgbmKernel FIn FOut (ω.2.1 i - ω.2.1 j) (ω.1.1 i) (ω.1.1 j)
      then 1 else 0
    else if hji : j < i then
      if (ω.2.2 ⟨(j, i), hji⟩ : ℝ) ≤ sgbmKernel FIn FOut (ω.2.1 j - ω.2.1 i) (ω.1.1 j) (ω.1.1 i)
      then 1 else 0
    else 0

theorem sgbmAdjMatrix_diag {d k : ℕ} (FIn FOut : Torus d → ℝ) (ω : SGBMSpace d k)
    (i : Fin (2 * k)) : sgbmAdjMatrix FIn FOut ω i i = 0 := by
  simp [sgbmAdjMatrix]

theorem sgbmAdjMatrix_symm {d k : ℕ} (FIn FOut : Torus d → ℝ) (ω : SGBMSpace d k) :
    (sgbmAdjMatrix FIn FOut ω).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, sgbmAdjMatrix, Matrix.of_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hji' : ¬ j < i := not_lt.mpr hij.le
    simp [hij, hji']
  · simp
  · have hij' : ¬ i < j := not_lt.mpr hji.le
    simp [hji, hij']

theorem sgbmAdjMatrix_isHermitian {d k : ℕ} (FIn FOut : Torus d → ℝ) (ω : SGBMSpace d k) :
    (sgbmAdjMatrix FIn FOut ω).IsHermitian :=
  sgbmAdjMatrix_symm FIn FOut ω

theorem sgbmAdjMatrix_mem_zero_one {d k : ℕ} (FIn FOut : Torus d → ℝ) (ω : SGBMSpace d k)
    (i j : Fin (2 * k)) :
    sgbmAdjMatrix FIn FOut ω i j = 0 ∨ sgbmAdjMatrix FIn FOut ω i j = 1 := by
  simp only [sgbmAdjMatrix, Matrix.of_apply]
  split_ifs <;> simp

theorem sgbmAdjMatrix_isAdjMatrix {d k : ℕ} (FIn FOut : Torus d → ℝ) (ω : SGBMSpace d k) :
    (sgbmAdjMatrix FIn FOut ω).IsAdjMatrix :=
  ⟨sgbmAdjMatrix_mem_zero_one FIn FOut ω, sgbmAdjMatrix_symm FIn FOut ω,
    sgbmAdjMatrix_diag FIn FOut ω⟩

/-- Hamming distance `d_Ham(A, B) = ∑_{i, j} 1(A_{ij} ≠ B_{ij})` between two `n × n` matrices. -/
@[expose] def hammingDist {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n ↦ A p.1 p.2 ≠ B p.1 p.2).card

theorem hammingDist_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    hammingDist A B =
      ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n ↦ A p.1 p.2 ≠ B p.1 p.2).card :=
  rfl

@[simp]
theorem hammingDist_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : hammingDist A A = 0 := by
  simp [hammingDist_def]

theorem hammingDist_comm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    hammingDist A B = hammingDist B A := by
  simp only [hammingDist_def, ne_comm]

/-- Misclassification loss `ℓ(σ, \widehat{σ}) = (1/n) min_{π ∈ S_2} ∑_i 1(σ_i ≠ π(\widehat{σ}_i))`.
-/
def clusteringLoss {n : ℕ} (σ σHat : Fin n → Fin 2) : ℝ :=
  if n = 0 then 0 else
    ((min
      ((Finset.univ.filter fun i : Fin n ↦ σ i ≠ σHat i).card)
      ((Finset.univ.filter fun i : Fin n ↦ σ i ≠ 1 - σHat i).card) : ℕ) : ℝ) / (n : ℝ)

theorem clusteringLoss_nonneg {n : ℕ} (σ σHat : Fin n → Fin 2) :
    0 ≤ clusteringLoss σ σHat := by
  unfold clusteringLoss
  split_ifs
  · exact le_rfl
  · positivity

/-- Weak consistency (almost exact recovery):
`∀ ε > 0, lim_{k → ∞} P(ℓ(σ, \widehat{σ}_{2k}) > ε) = 0`. -/
def IsWeaklyConsistent (d : ℕ) (FIn FOut : Torus d → ℝ)
    (est : ∀ k : ℕ, Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ → (Fin (2 * k) → Fin 2)) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun k : ℕ ↦
      (sgbmMeasure d k).real {ω : SGBMSpace d k |
        ε < clusteringLoss ω.1.1 (est k (sgbmAdjMatrix FIn FOut ω))})
      atTop (𝓝 0)

/-- Strong consistency (exact recovery): `lim_{k → ∞} P(ℓ(σ, \widehat{σ}_{2k}) > 0) = 0`. -/
def IsStronglyConsistent (d : ℕ) (FIn FOut : Torus d → ℝ)
    (est : ∀ k : ℕ, Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ → (Fin (2 * k) → Fin 2)) : Prop :=
  Tendsto (fun k : ℕ ↦
    (sgbmMeasure d k).real {ω : SGBMSpace d k |
      0 < clusteringLoss ω.1.1 (est k (sgbmAdjMatrix FIn FOut ω))})
    atTop (𝓝 0)

/-- Index `i^* ∈ Fin n` of an eigenvalue `λ_{i^*}` of a real symmetric matrix `A` closest to
the ideal target eigenvalue `λ_* = ((μ_in - μ_out) / 2) * n`. -/
def idealEigenvalueIndex {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (μIn μOut : ℝ) : Fin n :=
  Classical.choose <| Finset.exists_min_image Finset.univ
    (fun i : Fin n ↦ |hA.eigenvalues i - ((μIn - μOut) / 2) * (n : ℝ)|)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩

theorem idealEigenvalueIndex_spec {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (μIn μOut : ℝ) (j : Fin n) :
    |hA.eigenvalues (idealEigenvalueIndex hn A hA μIn μOut) - ((μIn - μOut) / 2) * (n : ℝ)| ≤
      |hA.eigenvalues j - ((μIn - μOut) / 2) * (n : ℝ)| :=
  (Classical.choose_spec <| Finset.exists_min_image Finset.univ
    (fun i : Fin n ↦ |hA.eigenvalues i - ((μIn - μOut) / 2) * (n : ℝ)|)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩).2 j (Finset.mem_univ j)

/-- Algorithm 1 (`algo:higher_order_sc`): Higher-Order Spectral Clustering (HOSC).
Selects an eigenvector `\widetilde{v}` of `A` corresponding to the eigenvalue closest to
`λ_* = ((μ_in - μ_out) / 2) * n` and thresholds coordinates by sign (`0` if `> 0`, else `1`). -/
def hoscAlg {n : ℕ} (μIn μOut : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) : Fin n → Fin 2 :=
  if hn : 0 < n then
    if hA : A.IsHermitian then
      let iStar := idealEigenvalueIndex hn A hA μIn μOut
      let vTilde := hA.eigenvectorBasis iStar
      fun i ↦ if 0 < vTilde.ofLp i then 0 else 1
    else fun _ ↦ 0
  else fun _ ↦ 0

/-- Algorithm 2 (`algo:higher_order_sc_local_improvement`): Higher-Order Spectral Clustering
with Local Improvement (HOSC-LI). Re-assigns each vertex `i` to the community in which it has
strictly more neighbors under Algorithm 1's preliminary labeling `\widetilde{σ}`. -/
def hoscLocalImprovementAlg {n : ℕ} (μIn μOut : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Fin n → Fin 2 :=
  let σTilde := hoscAlg μIn μOut A
  fun i ↦
    let deg0 := ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ σTilde j = 0), A i j
    let deg1 := ∑ j ∈ Finset.univ.filter (fun j ↦ j ≠ i ∧ σTilde j = 1), A i j
    if deg1 < deg0 then 0 else 1

/-- Fourier isolation condition (9) (`condition:Fourier_mode_different_ideal_mode_meansum`):
`\widehat{F_in}(k) + \widehat{F_out}(k) ≠ μ_in - μ_out` for all `k ∈ ℤ^d`. -/
def IsolationCondMeanSum {d : ℕ} (FIn FOut : Torus d → ℝ) : Prop :=
  ∀ k : Fin d → ℤ,
    torusFourierCoeff FIn k + torusFourierCoeff FOut k ≠ edgeDensity FIn - edgeDensity FOut

/-- Fourier isolation condition (10) (`condition:Fourier_mode_different_ideal_mode_meandifference`):
`\widehat{F_in}(k) - \widehat{F_out}(k) ≠ μ_in - μ_out` for all `k ∈ ℤ^d \ {0}`. -/
def IsolationCondMeanDiff {d : ℕ} (FIn FOut : Torus d → ℝ) : Prop :=
  ∀ k : Fin d → ℤ, k ≠ 0 →
    torusFourierCoeff FIn k - torusFourierCoeff FOut k ≠ edgeDensity FIn - edgeDensity FOut

/-- Condition that `F(0)` equals the sum of its Fourier series evaluated at `0`. -/
def HasFourierSeriesAtZero {d : ℕ} (F : Torus d → ℝ) : Prop :=
  HasSum (torusFourierCoeff F) (F 0)

end Papers.arxiv_2009_11353
