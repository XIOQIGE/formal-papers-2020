module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruoyu Sun, Tiantian Fang, Alex Schwing,
   "Towards a Better Global Loss Landscape of GANs", arXiv:2011.04926 (v1),
   https://arxiv.org/abs/2011.04926. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2011_04926.ParameterSpace

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.DiscreteSubset

/-!
# Multi-Layer Neural Network Realization of the Parameter-Space GAN Loss Landscape

Formalization of the concrete multi-layer neural network sufficient conditions and parameter-space
realization theorems (Appendices K.1, K.4, and K.5 of Sun, Fang, and Schwing, *Towards a Better
Global Loss Landscape of GANs*, `arXiv:2011.04926v1`) under standard Lean axioms.

## Main declarations

- `IsMildlyWide`, `IsSmoothEnoughActivation`, `isSmoothEnoughActivation_exp`:
  Assumptions K.4 (mildly wide architecture) and K.5 (real-analytic activation with non-vanishing
  Taylor derivatives at the origin up to order `m`, instantiated by `Real.exp`), paired directly
  with `Function.Injective` for Assumption K.6 (distinct input vectors).
- `pairCollisionHyperplane`, `projectionCollisionSet`, `volume_projectionCollisionSet_eq_zero`,
  `isClosed_projectionCollisionSet`, `dense_compl_projectionCollisionSet`,
  `exists_inner_injective_of_injective`, `volume_matrixProjectionCollision_eq_zero`,
  `dense_matrixProjectionDistinct`: Claim K.4 proving that the union of pairwise collision
  hyperplanes `{u \mid \exists i \neq j, \langle u, v_i \rangle = \langle u, v_j \rangle}` has
  Lebesgue measure zero and that generic matrices `W \in \mathbb{R}^{d \times d}` (`d \ge 1`) map
  distinct vectors `v_1, \dots, v_m` to vectors with at least one distinct coordinate.
- `countable_zeroSet_of_analyticOnNhd_real`, `ae_ne_zero_of_analyticOnNhd_pi`,
  `volume_zeroSet_eq_zero_of_analyticOnNhd`, `dense_ne_zero_of_analyticOnNhd`: general measure-zero
  and density theorems for the zero locus of a non-identically-zero real-analytic function on a
  finite-dimensional real normed space.
- `iteratedDeriv_sum_mul_comp_zero`, `eq_zero_of_forall_sum_mul_comp_eq_zero`,
  `exists_sum_mul_comp_ne_zero`, `exists_det_comp_mul_ne_zero`, `exists_injective_comp_mul`:
  Vandermonde and Taylor-derivative lemmas showing that `t \mapsto \sigma(a_j t)` spans
  `\mathbb{R}^m` for distinct scalars `a_1, \dots, a_m`.
- `layerStep`, `MultiLayerHiddenWeights`, `evalHiddenLayers`, `postActivationMatrix`,
  `HasFullColumnRank`, `hasFullColumnRank_iff_rank_eq`, `rankDeficientHiddenSet`,
  `mem_rankDeficientHiddenSet_iff_rank_lt`, `volume_rankDeficientHiddenSet_eq_zero`,
  `volume_rank_lt_postActivationMatrix_eq_zero`, `dense_compl_rankDeficientHiddenSet`: multi-layer
  fully connected hidden network evaluation, post-activation matrix `T_H(V)`, and Lemma 2 showing
  that the rank-deficient hidden-weight set `\Omega = \{W \mid \mathrm{rank}(T_H(V)) < \bar{n}\}`
  has Lebesgue measure zero.
- `GenNetWeights`, `evalGenNet`, `fullRankGenWeights`, `dense_fullRankGenWeights`,
  `isOpen_fullRankGenWeights`, `genRepresAssumption1_evalGenNet`, `claim_gen_repres`: Claim K.1
  establishing density of the full-rank generator parameter set `\mathcal{W}` and generator
  representation power.
- `GenPathKeepingAt`, `genPathKeepingAt_evalGenNet`,
  `isGlobalMinReachable_paramRpLoss_of_genPathKeepingAt`: Claim K.2 establishing the continuous
  path-lifting property on `\mathcal{W}`.
- `DiscNetWeights`, `evalDiscNet`, `discRepresAssumption_evalDiscNet`: Claim K.3 establishing
  discriminator representation power `DiscRepresAssumption (evalDiscNet σ) (2 * n)`.
- `prop_first_realization_dense_W`, `prop_first_realization_js_rs_exp`,
  `prop_first_realization_ls_rpLs_exp`, `prop_first_realization_js_rpHinge_exp`: Proposition K.3
  and concrete realizations for exponential activation comparing JS-GAN vs RS-GAN, LS-GAN vs
  Rp-LS-GAN, and JS-GAN vs Rp-Hinge-GAN.

## Source correspondence

- `append4_d_param.tex:96-118, 423-425`: `IsMildlyWide`, `IsSmoothEnoughActivation`,
  `MultiLayerHiddenWeights`, `evalHiddenLayers`, `postActivationMatrix`,
  `GenNetWeights`, `evalGenNet`, `fullRankGenWeights`, `DiscNetWeights`, `evalDiscNet`.
- `append4_d_param.tex:444-454`: `pairCollisionHyperplane`, `projectionCollisionSet`,
  `volume_projectionCollisionSet_eq_zero`, `dense_compl_projectionCollisionSet`,
  `exists_inner_injective_of_injective`, `volume_matrixProjectionCollision_eq_zero`,
  `dense_matrixProjectionDistinct`.
- `append4_d_param.tex:428-436, 466-484`: `rankDeficientHiddenSet`,
  `mem_rankDeficientHiddenSet_iff_rank_lt`, `volume_rankDeficientHiddenSet_eq_zero`,
  `volume_rank_lt_postActivationMatrix_eq_zero`, `dense_compl_rankDeficientHiddenSet`.
- `append4_d_param.tex:121-202, 486-520`: `dense_fullRankGenWeights`,
  `genRepresAssumption1_evalGenNet`, `claim_gen_repres`, `genPathKeepingAt_evalGenNet`,
  `discRepresAssumption_evalDiscNet`, `prop_first_realization_dense_W`,
  `prop_first_realization_js_rs_exp`, `prop_first_realization_ls_rpLs_exp`,
  `prop_first_realization_js_rpHinge_exp`.

## Formalization notes

See `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped Matrix Topology

namespace Papers.arxiv_2011_04926

/-! ### Section 1: Assumptions K.4, K.5, K.6 and Claim K.4 (Generic 1D Projection) -/

/-- Mildly wide architecture condition for a multi-layer network with layer widths
`d : Fin (L + 2) → ℕ` and sample count `m`: every input and intermediate hidden layer has width at
least `1`, and the final hidden layer has width at least `m`. -/
def IsMildlyWide {L : ℕ} (d : Fin (L + 2) → ℕ) (m : ℕ) : Prop :=
  (∀ k : Fin (L + 1), 1 ≤ d k.castSucc) ∧ m ≤ d (Fin.last (L + 1))

lemma isMildlyWide_def {L : ℕ} (d : Fin (L + 2) → ℕ) (m : ℕ) :
    IsMildlyWide d m =
      ((∀ k : Fin (L + 1), 1 ≤ d k.castSucc) ∧ m ≤ d (Fin.last (L + 1))) := by rfl

theorem IsMildlyWide.one_le_castSucc {L : ℕ} {d : Fin (L + 2) → ℕ} {m : ℕ}
    (h : IsMildlyWide d m) (k : Fin (L + 1)) : 1 ≤ d k.castSucc := h.1 k

theorem IsMildlyWide.one_le_input {L : ℕ} {d : Fin (L + 2) → ℕ} {m : ℕ}
    (h : IsMildlyWide d m) : 1 ≤ d 0 := h.1 0

theorem IsMildlyWide.le_last {L : ℕ} {d : Fin (L + 2) → ℕ} {m : ℕ}
    (h : IsMildlyWide d m) : m ≤ d (Fin.last (L + 1)) := h.2

theorem IsMildlyWide.mono {L : ℕ} {d : Fin (L + 2) → ℕ} {m₁ m₂ : ℕ}
    (h : IsMildlyWide d m₂) (hm : m₁ ≤ m₂) : IsMildlyWide d m₁ :=
  ⟨h.1, hm.trans h.2⟩

theorem IsMildlyWide.tail {L : ℕ} {d : Fin (L + 3) → ℕ} {m : ℕ}
    (h : IsMildlyWide d m) : IsMildlyWide (d ∘ Fin.succ) m :=
  ⟨fun k ↦ h.1 k.succ, h.2⟩

/-- Any constant hidden-width architecture of width `max m 1` satisfies `IsMildlyWide` for sample
size `m`. -/
theorem isMildlyWide_const_max (L m : ℕ) :
    IsMildlyWide (fun _ : Fin (L + 2) ↦ max m 1) m :=
  ⟨fun _ ↦ le_max_right m 1, le_max_left m 1⟩

/-- Smooth-enough activation condition up to order `m`: `\sigma : \mathbb{R} \to \mathbb{R}` is
real-analytic on `\mathbb{R}` and has non-zero `k`-th derivative at `0` for all `0 \le k \le m`. -/
def IsSmoothEnoughActivation (σ : ℝ → ℝ) (m : ℕ) : Prop :=
  AnalyticOnNhd ℝ σ Set.univ ∧ ∀ k : ℕ, k ≤ m → iteratedDeriv k σ 0 ≠ 0

lemma isSmoothEnoughActivation_def (σ : ℝ → ℝ) (m : ℕ) :
    IsSmoothEnoughActivation σ m =
      (AnalyticOnNhd ℝ σ Set.univ ∧ ∀ k : ℕ, k ≤ m → iteratedDeriv k σ 0 ≠ 0) := by rfl

theorem IsSmoothEnoughActivation.analyticOnNhd {σ : ℝ → ℝ} {m : ℕ}
    (h : IsSmoothEnoughActivation σ m) : AnalyticOnNhd ℝ σ Set.univ := h.1

theorem IsSmoothEnoughActivation.iteratedDeriv_ne_zero {σ : ℝ → ℝ} {m : ℕ}
    (h : IsSmoothEnoughActivation σ m) {k : ℕ} (hk : k ≤ m) :
    iteratedDeriv k σ 0 ≠ 0 := h.2 k hk

theorem IsSmoothEnoughActivation.contDiff {σ : ℝ → ℝ} {m : ℕ}
    (h : IsSmoothEnoughActivation σ m) {n : WithTop ℕ∞} : ContDiff ℝ n σ :=
  h.1.contDiff

theorem IsSmoothEnoughActivation.continuous {σ : ℝ → ℝ} {m : ℕ}
    (h : IsSmoothEnoughActivation σ m) : Continuous σ :=
  h.1.continuous

theorem IsSmoothEnoughActivation.mono {σ : ℝ → ℝ} {m₁ m₂ : ℕ}
    (h : IsSmoothEnoughActivation σ m₂) (hm : m₁ ≤ m₂) :
    IsSmoothEnoughActivation σ m₁ :=
  ⟨h.1, fun k hk ↦ h.2 k (hk.trans hm)⟩

/-- The real exponential function `\sigma(t) = e^t` satisfies `IsSmoothEnoughActivation Real.exp m`
for every sample size `m : ℕ`. -/
theorem isSmoothEnoughActivation_exp (m : ℕ) :
    IsSmoothEnoughActivation Real.exp m := by
  refine ⟨fun x _ ↦ analyticAt_rexp, fun k _ ↦ ?_⟩
  have hderiv := congrFun (iteratedDeriv_exp_const_mul k 1) 0
  simpa using hderiv.trans_ne (by positivity)

/-- The pairwise projection-collision hyperplane
`\Omega_{ij} = \{u \in \mathbb{R}^d \mid \langle u, v_i \rangle = \langle u, v_j \rangle\}`
as the orthogonal complement of `\mathrm{span}\{v_i - v_j\}`. -/
def pairCollisionHyperplane {m d : ℕ} (v : Fin m → EuclideanSpace ℝ (Fin d))
    (i j : Fin m) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  (Submodule.span ℝ ({v i - v j} : Set (EuclideanSpace ℝ (Fin d))))ᗮ

@[simp]
theorem mem_pairCollisionHyperplane_iff {m d : ℕ}
    {v : Fin m → EuclideanSpace ℝ (Fin d)} {i j : Fin m}
    {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ pairCollisionHyperplane v i j ↔ inner ℝ u (v i) = inner ℝ u (v j) := by
  rw [pairCollisionHyperplane, Submodule.mem_orthogonal_singleton_iff_inner_left,
    inner_sub_right, sub_eq_zero]

/-- When `v` is injective and `i ≠ j`, the hyperplane `pairCollisionHyperplane v i j` is a proper
submodule of `EuclideanSpace ℝ (Fin d)`. -/
theorem pairCollisionHyperplane_ne_top {m d : ℕ}
    {v : Fin m → EuclideanSpace ℝ (Fin d)} (hv : Function.Injective v)
    {i j : Fin m} (hij : i ≠ j) :
    pairCollisionHyperplane v i j ≠ ⊤ := by
  intro htop
  have hmem : v i - v j ∈ pairCollisionHyperplane v i j := by
    rw [htop]; exact Submodule.mem_top
  rw [mem_pairCollisionHyperplane_iff, ← sub_eq_zero, ← inner_sub_right,
    inner_self_eq_zero, sub_eq_zero] at hmem
  exact hij (hv hmem)

/-- Each proper collision hyperplane `\Omega_{ij}` (`i \neq j`) has Lebesgue measure zero. -/
theorem volume_pairCollisionHyperplane_eq_zero {m d : ℕ}
    {v : Fin m → EuclideanSpace ℝ (Fin d)} (hv : Function.Injective v)
    {i j : Fin m} (hij : i ≠ j) :
    volume (pairCollisionHyperplane v i j : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
  addHaar_submodule volume (pairCollisionHyperplane v i j)
    (pairCollisionHyperplane_ne_top hv hij)

/-- The projection collision set
`\Omega_0 = \{u \in \mathbb{R}^d \mid
  \exists i \neq j, \langle u, v_i \rangle = \langle u, v_j \rangle\}`
where the 1D projections `\langle u, v_i \rangle` fail to be distinct. -/
def projectionCollisionSet {m d : ℕ}
    (v : Fin m → EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {u | ∃ i j : Fin m, i ≠ j ∧ inner ℝ u (v i) = inner ℝ u (v j)}

lemma projectionCollisionSet_def {m d : ℕ}
    (v : Fin m → EuclideanSpace ℝ (Fin d)) :
    projectionCollisionSet v =
      {u | ∃ i j : Fin m, i ≠ j ∧ inner ℝ u (v i) = inner ℝ u (v j)} := by rfl

@[simp]
theorem mem_projectionCollisionSet_iff {m d : ℕ}
    {v : Fin m → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ projectionCollisionSet v ↔
      ∃ i j : Fin m, i ≠ j ∧ inner ℝ u (v i) = inner ℝ u (v j) := by rfl

theorem not_mem_projectionCollisionSet_iff {m d : ℕ}
    {v : Fin m → EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin d)} :
    u ∉ projectionCollisionSet v ↔
      Function.Injective (fun i : Fin m ↦ inner ℝ u (v i)) := by
  simp only [mem_projectionCollisionSet_iff, not_exists, not_and, Function.Injective]
  exact ⟨fun h i j hij ↦ by_contra fun hne ↦ h i j hne hij,
    fun h i j hne hij ↦ hne (h hij)⟩

/-- Decomposition of `projectionCollisionSet v` as the finite union of the pairwise collision
hyperplanes `\Omega_{ij}` over `i \neq j`. -/
theorem projectionCollisionSet_eq_biUnion {m d : ℕ}
    (v : Fin m → EuclideanSpace ℝ (Fin d)) :
    projectionCollisionSet v =
      ⋃ i : Fin m, ⋃ j ∈ ({k : Fin m | i ≠ k} : Set (Fin m)),
        (pairCollisionHyperplane v i j : Set (EuclideanSpace ℝ (Fin d))) := by
  ext u
  simp [projectionCollisionSet, mem_pairCollisionHyperplane_iff]

/-- For distinct vectors `v_1, \dots, v_m \in \mathbb{R}^d`, the hyperplane collision set
`\Omega_0 = projectionCollisionSet v` has Lebesgue measure zero. -/
theorem volume_projectionCollisionSet_eq_zero {m d : ℕ}
    {v : Fin m → EuclideanSpace ℝ (Fin d)} (hv : Function.Injective v) :
    volume (projectionCollisionSet v) = 0 := by
  rw [projectionCollisionSet_eq_biUnion, measure_iUnion_null_iff]
  intro i
  rw [measure_biUnion_null_iff (Set.toFinite _).countable]
  intro j hj
  exact volume_pairCollisionHyperplane_eq_zero hv hj

/-- The projection collision set `\Omega_0` is closed in `\mathbb{R}^d`. -/
theorem isClosed_projectionCollisionSet {m d : ℕ}
    (v : Fin m → EuclideanSpace ℝ (Fin d)) :
    IsClosed (projectionCollisionSet v) := by
  rw [projectionCollisionSet_eq_biUnion]
  refine isClosed_iUnion_of_finite fun i ↦ ?_
  refine (Set.toFinite _).isClosed_biUnion fun j _ ↦ ?_
  exact (pairCollisionHyperplane v i j).isClosed_of_finiteDimensional

/-- Any subset of a topological measure space with `[IsOpenPosMeasure volume]` whose complement has
measure zero is dense. -/
private theorem dense_of_volume_compl_eq_zero {E : Type*}
    [TopologicalSpace E] [MeasureSpace E] [IsOpenPosMeasure (volume : Measure E)]
    {s : Set E} (hs : volume sᶜ = 0) : Dense s := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  by_contra hEmpty
  have hsub : U ⊆ sᶜ := fun x hxU hxs ↦ hEmpty ⟨x, hxU, hxs⟩
  exact hU.measure_ne_zero volume hUne (measure_mono_null hsub hs)

/-- For distinct vectors `v_1, \dots, v_m \in \mathbb{R}^d`, the set of projection vectors
`u \in \mathbb{R}^d` for which `\langle u, v_1 \rangle, \dots, \langle u, v_m \rangle` are all
distinct is open and dense in `\mathbb{R}^d`. -/
theorem dense_compl_projectionCollisionSet {m d : ℕ}
    {v : Fin m → EuclideanSpace ℝ (Fin d)} (hv : Function.Injective v) :
    Dense (projectionCollisionSet v)ᶜ :=
  dense_of_volume_compl_eq_zero (by simpa using volume_projectionCollisionSet_eq_zero hv)

/-- For any distinct vectors `v_1, \dots, v_m \in \mathbb{R}^d`, there exists `u \in \mathbb{R}^d`
such that `i \mapsto \langle u, v_i \rangle` is injective. -/
theorem exists_inner_injective_of_injective {m d : ℕ}
    {v : Fin m → EuclideanSpace ℝ (Fin d)} (hv : Function.Injective v) :
    ∃ u : EuclideanSpace ℝ (Fin d), Function.Injective (fun i : Fin m ↦ inner ℝ u (v i)) := by
  rcases (dense_compl_projectionCollisionSet hv).nonempty with ⟨u, hu⟩
  exact ⟨u, not_mem_projectionCollisionSet_iff.mp hu⟩

/-- Claim K.4 (matrix form): for distinct vectors `v_1, \dots, v_m \in \mathbb{R}^d` (`d \ge 1`),
the set of `d \times d` matrices `W` (represented by rows `W j \in \mathbb{R}^d`, so
`(W v_i)_j = \langle W_j, v_i \rangle`) for which no coordinate `j` separates
`\bar{v}_1, \dots, \bar{v}_m` has Lebesgue measure zero. -/
theorem volume_matrixProjectionCollision_eq_zero {m d : ℕ} (hd : 0 < d)
    {v : Fin m → EuclideanSpace ℝ (Fin d)} (hv : Function.Injective v) :
    volume {W : Fin d → EuclideanSpace ℝ (Fin d) |
      ¬∃ j : Fin d, Function.Injective (fun i : Fin m ↦ inner ℝ (W j) (v i))} = 0 := by
  let j₀ : Fin d := ⟨0, hd⟩
  let s : Fin d → Set (EuclideanSpace ℝ (Fin d)) :=
    fun j ↦ if j = j₀ then projectionCollisionSet v else Set.univ
  refine measure_mono_null (t := Set.univ.pi s) (fun W hW ↦ ?_) ?_
  · intro j _
    dsimp only [s]
    split_ifs with hj
    · subst hj
      by_contra hnot
      exact hW ⟨j₀, not_mem_projectionCollisionSet_iff.mp hnot⟩
    · trivial
  · change Measure.pi (fun _ : Fin d ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (Set.univ.pi s) = 0
    rw [Measure.pi_pi]
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    simp [s, volume_projectionCollisionSet_eq_zero hv]

/-- Claim K.4 (density form): for distinct vectors `v_1, \dots, v_m \in \mathbb{R}^d` (`d \ge 1`),
the set of `d \times d` matrices `W` for which `\bar{v}_i = W v_i` has at least one distinct
coordinate is dense. -/
theorem dense_matrixProjectionDistinct {m d : ℕ} (hd : 0 < d)
    {v : Fin m → EuclideanSpace ℝ (Fin d)} (hv : Function.Injective v) :
    Dense {W : Fin d → EuclideanSpace ℝ (Fin d) |
      ∃ j : Fin d, Function.Injective (fun i : Fin m ↦ inner ℝ (W j) (v i))} := by
  have : IsAddHaarMeasure (volume : Measure (Fin d → EuclideanSpace ℝ (Fin d))) :=
    Measure.pi.isAddHaarMeasure _
  exact dense_of_volume_compl_eq_zero (volume_matrixProjectionCollision_eq_zero hd hv)

/-! ### Section 2: Zero Sets of Non-Identically-Zero Real Analytic Functions -/

/-- A real-analytic function `h : ℝ → ℝ` on `\mathbb{R}` that is not identically zero has a
countable zero set `{t : ℝ | h t = 0}`. -/
theorem countable_zeroSet_of_analyticOnNhd_real {h : ℝ → ℝ}
    (hh : AnalyticOnNhd ℝ h Set.univ) {t₀ : ℝ} (ht₀ : h t₀ ≠ 0) :
    Set.Countable {t : ℝ | h t = 0} := by
  have hcod : (h ⁻¹' ({0} : Set ℝ))ᶜ ∈ Filter.codiscrete ℝ :=
    hh.preimage_zero_mem_codiscrete ht₀
  have hdisc : IsDiscrete (h ⁻¹' ({0} : Set ℝ)) :=
    (compl_mem_codiscrete_iff.mp hcod).2
  have : DiscreteTopology (h ⁻¹' ({0} : Set ℝ)) := hdisc.to_subtype
  have hcount : Countable (h ⁻¹' ({0} : Set ℝ)) :=
    (TopologicalSpace.separableSpace_iff_countable).mp inferInstance
  exact Set.countable_coe_iff.mp hcount

/-- A real-analytic function `h : ℝ → ℝ` on `\mathbb{R}` that is not identically zero is non-zero
almost everywhere with respect to 1D Lebesgue measure. -/
theorem ae_ne_zero_of_analyticOnNhd_real {h : ℝ → ℝ}
    (hh : AnalyticOnNhd ℝ h Set.univ) {t₀ : ℝ} (ht₀ : h t₀ ≠ 0) :
    ∀ᵐ t ∂(volume : Measure ℝ), h t ≠ 0 := by
  rw [eventually_iff, mem_ae_iff]
  have hcompl : {t : ℝ | h t ≠ 0}ᶜ = {t : ℝ | h t = 0} := by ext t; simp
  rw [hcompl]
  exact (countable_zeroSet_of_analyticOnNhd_real hh ht₀).measure_zero volume

/-- The linear map `(t, y) ↦ Fin.cons t y` from `ℝ × (Fin n → ℝ)` to `Fin (n + 1) → ℝ` as a
continuous linear map. -/
private def finConsCLM (n : ℕ) : (ℝ × (Fin n → ℝ)) →L[ℝ] (Fin (n + 1) → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    Fin.cases (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ))
      (fun j ↦ (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))) i

@[simp]
private theorem finConsCLM_apply (n : ℕ) (p : ℝ × (Fin n → ℝ)) :
    finConsCLM n p = Fin.cons p.1 p.2 := by
  ext i
  refine Fin.cases ?_ ?_ i <;> simp [finConsCLM]

/-- By induction on dimension `n`, any real-analytic function `F : (Fin n → ℝ) → ℝ` on
`\mathbb{R}^n` that is not identically zero is non-zero almost everywhere with respect to
Lebesgue measure. -/
theorem ae_ne_zero_of_analyticOnNhd_pi :
    ∀ {n : ℕ} {F : (Fin n → ℝ) → ℝ},
      AnalyticOnNhd ℝ F Set.univ →
      ∀ {x₀ : Fin n → ℝ}, F x₀ ≠ 0 →
      ∀ᵐ x ∂(volume : Measure (Fin n → ℝ)), F x ≠ 0
  | 0, F, _, x₀, hx₀ => by
      refine Filter.Eventually.of_forall fun x ↦ ?_
      rw [Subsingleton.elim x x₀]
      exact hx₀
  | n + 1, F, hF, x₀, hx₀ => by
      let t₀ : ℝ := x₀ 0
      let y₀ : Fin n → ℝ := Fin.tail x₀
      have hcons₀ : Fin.cons t₀ y₀ = x₀ := Fin.cons_self_tail x₀
      have hF_cons :
          AnalyticOnNhd ℝ (fun p : ℝ × (Fin n → ℝ) ↦ F (Fin.cons p.1 p.2)) Set.univ := by
        have hcomp := hF.comp ((finConsCLM n).analyticOnNhd Set.univ) (Set.mapsTo_univ _ _)
        simpa [Function.comp_def] using hcomp
      let g : (Fin n → ℝ) → ℝ := fun y ↦ F (Fin.cons t₀ y)
      have hg : AnalyticOnNhd ℝ g Set.univ := by
        have hpair : AnalyticOnNhd ℝ (fun y : Fin n → ℝ ↦ (t₀, y)) Set.univ :=
          analyticOnNhd_const.prod analyticOnNhd_id
        exact hF_cons.comp hpair (Set.mapsTo_univ _ _)
      have hgy₀ : g y₀ ≠ 0 := by dsimp [g]; rwa [hcons₀]
      have hae_y : ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)), g y ≠ 0 :=
        ae_ne_zero_of_analyticOnNhd_pi hg hgy₀
      have hae_yt : ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)), ∀ᵐ t ∂(volume : Measure ℝ),
          F (Fin.cons t y) ≠ 0 := by
        refine hae_y.mono fun y hy ↦ ?_
        let hy_fun : ℝ → ℝ := fun t ↦ F (Fin.cons t y)
        have hhy : AnalyticOnNhd ℝ hy_fun Set.univ := by
          have hpair : AnalyticOnNhd ℝ (fun t : ℝ ↦ (t, y)) Set.univ :=
            analyticOnNhd_id.prod analyticOnNhd_const
          exact hF_cons.comp hpair (Set.mapsTo_univ _ _)
        exact ae_ne_zero_of_analyticOnNhd_real hhy hy
      have hCons_cont : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ F (Fin.cons p.1 p.2)) :=
        hF_cons.continuous
      have hmeas_yt : MeasurableSet {q : (Fin n → ℝ) × ℝ | F (Fin.cons q.2 q.1) ≠ 0} :=
        (isOpen_ne_fun (hCons_cont.comp continuous_swap) continuous_const).measurableSet
      have hae_prod : ∀ᵐ q ∂(volume : Measure (Fin n → ℝ)).prod (volume : Measure ℝ),
          F (Fin.cons q.2 q.1) ≠ 0 :=
        (Measure.ae_prod_iff_ae_ae
          (p := fun q : (Fin n → ℝ) × ℝ ↦ F (Fin.cons q.2 q.1) ≠ 0) hmeas_yt).mpr hae_yt
      have hmp := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
        (ν := (volume : Measure (Fin n → ℝ)))).comp
        (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0)
      refine (hmp.quasiMeasurePreserving.ae hae_prod).mono fun x hx ↦ ?_
      change F (Fin.cons (x 0) (Fin.tail x)) ≠ 0 at hx
      rwa [Fin.cons_self_tail] at hx

/-- On any finite-dimensional real normed space `E` equipped with an additive Haar measure `\mu`,
any real-analytic function `F : E → ℝ` that is not identically zero is non-zero `\mu`-almost
everywhere. -/
theorem ae_ne_zero_of_analyticOnNhd {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ]
    {F : E → ℝ} (hF : AnalyticOnNhd ℝ F Set.univ) {x₀ : E} (hx₀ : F x₀ ≠ 0) :
    ∀ᵐ x ∂μ, F x ≠ 0 := by
  let b := Module.finBasis ℝ E
  let e : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] E := b.equivFun.symm.toContinuousLinearEquiv
  have hFe : AnalyticOnNhd ℝ (F ∘ e) Set.univ :=
    hF.comp (e.analyticOnNhd Set.univ) (Set.mapsTo_univ _ _)
  have hFe₀ : (F ∘ e) (b.equivFun x₀) ≠ 0 := by
    change F (b.equivFun.symm (b.equivFun x₀)) ≠ 0
    simpa using hx₀
  have hae_pi : ∀ᵐ v ∂(volume : Measure (Fin (Module.finrank ℝ E) → ℝ)),
      e.toLinearMap v ∈ {x : E | F x ≠ 0} :=
    ae_ne_zero_of_analyticOnNhd_pi hFe hFe₀
  have hopen : IsOpen {x : E | F x ≠ 0} := isOpen_ne_fun hF.continuous continuous_const
  exact (MeasureTheory.ae_comp_linearMap_mem_iff e.toLinearMap volume μ
    e.surjective hopen.measurableSet).mp hae_pi

/-- The zero set `{x : E | F x = 0}` of a non-identically-zero real-analytic function `F : E → ℝ`
on a finite-dimensional real normed space `E` has additive Haar measure zero. -/
theorem volume_zeroSet_eq_zero_of_analyticOnNhd {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [IsAddHaarMeasure (volume : Measure E)]
    {F : E → ℝ} (hF : AnalyticOnNhd ℝ F Set.univ) {x₀ : E} (hx₀ : F x₀ ≠ 0) :
    volume {x : E | F x = 0} = 0 := by
  have hae := ae_ne_zero_of_analyticOnNhd (volume : Measure E) hF hx₀
  rw [eventually_iff, mem_ae_iff] at hae
  have hcompl : {x : E | F x ≠ 0}ᶜ = {x : E | F x = 0} := by ext x; simp
  rwa [hcompl] at hae

/-- The non-vanishing locus `{x : E | F x ≠ 0}` of a non-identically-zero real-analytic function
`F : E → ℝ` on a finite-dimensional real normed space `E` is dense in `E`. -/
theorem dense_ne_zero_of_analyticOnNhd {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [IsAddHaarMeasure (volume : Measure E)]
    {F : E → ℝ} (hF : AnalyticOnNhd ℝ F Set.univ) {x₀ : E} (hx₀ : F x₀ ≠ 0) :
    Dense {x : E | F x ≠ 0} := by
  refine dense_of_volume_compl_eq_zero ?_
  have hcompl : {x : E | F x ≠ 0}ᶜ = {x : E | F x = 0} := by ext x; simp
  rw [hcompl]
  exact volume_zeroSet_eq_zero_of_analyticOnNhd hF hx₀

/-! ### Section 3: Vandermonde + Taylor Derivative Lemmas for Activation Functions -/

/-- Taylor derivative identity at `0` for a linear combination of scaled activations
`t ↦ ∑ j : Fin m, c j * σ (a j * t)`: its `k`-th derivative at `0` equals
`\sigma^{(k)}(0) \sum_{j=1}^m c_j a_j^k`. -/
theorem iteratedDeriv_sum_mul_comp_zero {m : ℕ} {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ Set.univ) (a c : Fin m → ℝ) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ ↦ ∑ j : Fin m, c j * σ (a j * t)) 0 =
      iteratedDeriv k σ 0 * ∑ j : Fin m, c j * a j ^ k := by
  have hcd : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      ContDiffAt ℝ k (fun t : ℝ ↦ c j * σ (a j * t)) 0 := fun j _ ↦
    (contDiff_const.mul (hσ.contDiff.comp (contDiff_const.mul contDiff_id))).contDiffAt
  rw [iteratedDeriv_fun_sum hcd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDeriv_const_mul_field]
  have hcomp := congrFun (iteratedDeriv_comp_const_mul (n := k) hσ.contDiff (a j)) 0
  simp only [mul_zero] at hcomp
  rw [hcomp]
  ring

/-- By the non-vanishing of the Vandermonde determinant for distinct scalars `a_1, \dots, a_m`,
if `\sigma` satisfies `IsSmoothEnoughActivation σ m` and `\sum_{j=1}^m c_j \sigma(a_j t) = 0` for
all `t \in \mathbb{R}`, then `c = 0`. -/
theorem eq_zero_of_forall_sum_mul_comp_eq_zero {m : ℕ} {σ : ℝ → ℝ}
    (hσ : IsSmoothEnoughActivation σ m) {a : Fin m → ℝ} (ha : Function.Injective a)
    {c : Fin m → ℝ} (hc : ∀ t : ℝ, ∑ j : Fin m, c j * σ (a j * t) = 0) :
    c = 0 := by
  refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero ha fun i ↦ ?_
  have hderiv0 : iteratedDeriv (i : ℕ) (fun t : ℝ ↦ ∑ j : Fin m, c j * σ (a j * t)) 0 = 0 := by
    have hfun : (fun t : ℝ ↦ ∑ j : Fin m, c j * σ (a j * t)) = fun _ ↦ 0 := funext hc
    rw [hfun, iteratedDeriv_const]
    simp
  rw [iteratedDeriv_sum_mul_comp_zero hσ.1 a c (i : ℕ)] at hderiv0
  have hσ_ne : iteratedDeriv (i : ℕ) σ 0 ≠ 0 := hσ.2 (i : ℕ) i.isLt.le
  exact (mul_eq_zero.mp hderiv0).resolve_left hσ_ne

/-- If `a : Fin m → ℝ` is injective, `\sigma` satisfies `IsSmoothEnoughActivation σ m`, and
`c ≠ 0`, then there exists `t : ℝ` such that `\sum_{j=1}^m c_j \sigma(a_j t) \neq 0`. -/
theorem exists_sum_mul_comp_ne_zero {m : ℕ} {σ : ℝ → ℝ}
    (hσ : IsSmoothEnoughActivation σ m) {a : Fin m → ℝ} (ha : Function.Injective a)
    {c : Fin m → ℝ} (hc : c ≠ 0) :
    ∃ t : ℝ, ∑ j : Fin m, c j * σ (a j * t) ≠ 0 := by
  by_contra! hall
  exact hc (eq_zero_of_forall_sum_mul_comp_eq_zero hσ ha hall)

/-- Under `IsSmoothEnoughActivation σ m` and `Function.Injective a`, there exist `m` scalar
multipliers `t : Fin m → ℝ` such that the `m × m` post-activation matrix `(\sigma(a_j t_r))_{r, j}`
has non-zero determinant. -/
theorem exists_det_comp_mul_ne_zero :
    ∀ {m : ℕ} {σ : ℝ → ℝ},
      IsSmoothEnoughActivation σ m →
      ∀ {a : Fin m → ℝ}, Function.Injective a →
      ∃ t : Fin m → ℝ, (Matrix.of fun r j : Fin m ↦ σ (a j * t r)).det ≠ 0
  | 0, _, _, _, _ => ⟨Fin.elim0, by simp⟩
  | m + 1, σ, hσ, a, ha => by
      have ha_tail : Function.Injective (a ∘ Fin.succ) := ha.comp (Fin.succ_injective _)
      rcases exists_det_comp_mul_ne_zero (hσ.mono (Nat.le_succ m)) ha_tail with ⟨t, ht⟩
      let c : Fin (m + 1) → ℝ := fun j ↦
        (-1 : ℝ) ^ (j : ℕ) *
          (Matrix.of fun r (k : Fin m) ↦ σ (a (j.succAbove k) * t r)).det
      have hc0 : c 0 ≠ 0 := by
        dsimp [c]
        simpa using ht
      have hc_ne : c ≠ 0 := fun h ↦ hc0 (congrFun h 0)
      rcases exists_sum_mul_comp_ne_zero hσ ha hc_ne with ⟨τ, hτ⟩
      let t' : Fin (m + 1) → ℝ := Fin.cons τ t
      refine ⟨t', ?_⟩
      rw [Matrix.det_succ_row_zero]
      convert hτ using 2 with j
      have hsub :
          ((Matrix.of fun r j' : Fin (m + 1) ↦ σ (a j' * t' r)).submatrix
            Fin.succ j.succAbove) =
            Matrix.of fun r (k : Fin m) ↦ σ (a (j.succAbove k) * t r) := by
        ext r k
        simp [t']
      simp only [Matrix.of_apply, t', Fin.cons_zero, hsub]
      dsimp [c]
      ring

/-- Under `IsSmoothEnoughActivation σ m` and `Function.Injective a`, there exists a scalar
multiplier `t : ℝ` such that `j ↦ \sigma(a_j t)` is injective on `Fin m`. -/
theorem exists_injective_comp_mul {m : ℕ} {σ : ℝ → ℝ}
    (hσ : IsSmoothEnoughActivation σ m) {a : Fin m → ℝ} (ha : Function.Injective a) :
    ∃ t : ℝ, Function.Injective (fun j : Fin m ↦ σ (a j * t)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, Function.injective_of_subsingleton _⟩
  · have hderiv0 : deriv σ 0 ≠ 0 := by
      simpa [iteratedDeriv_one] using hσ.2 1 hm
    have hcont_deriv : Continuous (deriv σ) :=
      (hσ.contDiff (n := 2)).continuous_deriv (by decide)
    have hopen : IsOpen {x : ℝ | deriv σ x ≠ 0} :=
      isOpen_ne_fun hcont_deriv continuous_const
    rcases Metric.isOpen_iff.mp hopen 0 hderiv0 with ⟨δ, hδ_pos, hδ_ball⟩
    let M : ℝ := (∑ j : Fin m, |a j|) + 1
    have hM_pos : 0 < M := by
      have hsum_nonneg : 0 ≤ ∑ j : Fin m, |a j| :=
        Finset.sum_nonneg fun j _ ↦ abs_nonneg (a j)
      dsimp [M]; linarith
    let t : ℝ := (δ / 2) / M
    have ht_pos : 0 < t := div_pos (half_pos hδ_pos) hM_pos
    refine ⟨t, fun i j hij ↦ ?_⟩
    have hmem_ball : ∀ k : Fin m, a k * t ∈ Metric.ball (0 : ℝ) δ := by
      intro k
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_pos ht_pos]
      have hle_sum : |a k| ≤ ∑ j : Fin m, |a j| :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (a j)) (Finset.mem_univ k)
      have hlt_M : |a k| < M := by dsimp [M]; linarith
      calc
        |a k| * ((δ / 2) / M) ≤ M * ((δ / 2) / M) :=
          mul_le_mul_of_nonneg_right hlt_M.le ht_pos.le
        _ = δ / 2 := mul_div_cancel₀ (δ / 2) hM_pos.ne'
        _ < δ := half_lt_self hδ_pos
    by_contra hne
    have hlt_or : a i * t < a j * t ∨ a j * t < a i * t :=
      lt_or_gt_of_ne fun hEq ↦ hne (ha (mul_right_cancel₀ ht_pos.ne' hEq))
    rcases hlt_or with hlt | hlt
    · rcases exists_deriv_eq_zero hlt hσ.continuous.continuousOn hij with ⟨c, hcIoo, hderiv_c⟩
      have hc_ball : c ∈ Metric.ball (0 : ℝ) δ :=
        (convex_ball (0 : ℝ) δ).ordConnected.out (hmem_ball i) (hmem_ball j)
          ⟨hcIoo.1.le, hcIoo.2.le⟩
      exact hδ_ball hc_ball hderiv_c
    · rcases exists_deriv_eq_zero hlt hσ.continuous.continuousOn hij.symm with
        ⟨c, hcIoo, hderiv_c⟩
      have hc_ball : c ∈ Metric.ball (0 : ℝ) δ :=
        (convex_ball (0 : ℝ) δ).ordConnected.out (hmem_ball j) (hmem_ball i)
          ⟨hcIoo.1.le, hcIoo.2.le⟩
      exact hδ_ball hc_ball hderiv_c

/-! ### Section 4: Multi-Layer Neural Networks, Post-Activation Matrix, and Lemma 2 -/

/-- Single hidden-layer forward step `\sigma(W_k z) \in \mathbb{R}^{d_{\mathrm{out}}}` with row
weights `Wk : Fin dOut → EuclideanSpace ℝ (Fin dIn)` and activation
`\sigma : \mathbb{R} \to \mathbb{R}`. -/
def layerStep (σ : ℝ → ℝ) {dIn dOut : ℕ}
    (Wk : Fin dOut → EuclideanSpace ℝ (Fin dIn))
    (z : EuclideanSpace ℝ (Fin dIn)) : EuclideanSpace ℝ (Fin dOut) :=
  (WithLp.equiv 2 (Fin dOut → ℝ)).symm (fun r ↦ σ (inner ℝ (Wk r) z))

lemma layerStep_def (σ : ℝ → ℝ) {dIn dOut : ℕ}
    (Wk : Fin dOut → EuclideanSpace ℝ (Fin dIn))
    (z : EuclideanSpace ℝ (Fin dIn)) :
    layerStep σ Wk z =
      (WithLp.equiv 2 (Fin dOut → ℝ)).symm (fun r ↦ σ (inner ℝ (Wk r) z)) := by rfl

@[simp]
theorem layerStep_apply (σ : ℝ → ℝ) {dIn dOut : ℕ}
    (Wk : Fin dOut → EuclideanSpace ℝ (Fin dIn))
    (z : EuclideanSpace ℝ (Fin dIn)) (r : Fin dOut) :
    layerStep σ Wk z r = σ (inner ℝ (Wk r) z) := by rfl

theorem continuous_layerStep {E : Type*} [TopologicalSpace E] {σ : ℝ → ℝ}
    (hσ : Continuous σ) {dIn dOut : ℕ}
    {fW : E → Fin dOut → EuclideanSpace ℝ (Fin dIn)} (hfW : Continuous fW)
    {fz : E → EuclideanSpace ℝ (Fin dIn)} (hfz : Continuous fz) :
    Continuous (fun x ↦ layerStep σ (fW x) (fz x)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun r ↦ ?_)
  exact hσ.comp (Continuous.inner ((continuous_apply r).comp hfW) hfz)

theorem analyticOnNhd_layerStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) {dIn dOut : ℕ}
    {fW : E → Fin dOut → EuclideanSpace ℝ (Fin dIn)}
    (hfW : AnalyticOnNhd ℝ fW Set.univ)
    {fz : E → EuclideanSpace ℝ (Fin dIn)}
    (hfz : AnalyticOnNhd ℝ fz Set.univ) :
    AnalyticOnNhd ℝ (fun x ↦ layerStep σ (fW x) (fz x)) Set.univ := by
  let e : (Fin dOut → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin dOut) :=
    (EuclideanSpace.equiv (Fin dOut) ℝ).symm
  have hpi : AnalyticOnNhd ℝ (fun x : E ↦ fun r : Fin dOut ↦ σ (inner ℝ (fW x r) (fz x)))
      Set.univ := by
    refine AnalyticOnNhd.pi fun r ↦ ?_
    have hWr : AnalyticOnNhd ℝ (fun x : E ↦ fW x r) Set.univ :=
      analyticOnNhd_pi_iff.mp hfW r
    have hinner : AnalyticOnNhd ℝ (fun x : E ↦ inner ℝ (fW x r) (fz x)) Set.univ :=
      ((innerSL ℝ).analyticOnNhd_bilinear Set.univ).comp₂ hWr hfz (Set.mapsTo_univ _ _)
    exact hσ.comp hinner (Set.mapsTo_univ _ _)
  exact (e.analyticOnNhd Set.univ).comp hpi (Set.mapsTo_univ _ _)

/-- Parameter space of hidden-layer weight matrices `(W_1, \dots, W_{L+1})` for a multi-layer
fully connected network with layer width profile `d : Fin (L + 2) → ℕ` (where `d 0` is the input
dimension and `d (Fin.last (L + 1))` is the final hidden layer width `d_H`). -/
abbrev MultiLayerHiddenWeights {L : ℕ} (d : Fin (L + 2) → ℕ) : Type :=
  ∀ k : Fin (L + 1), Fin (d k.succ) → EuclideanSpace ℝ (Fin (d k.castSucc))

private local instance instIsAddHaarMeasureFinEuclidean {m n : ℕ} :
    IsAddHaarMeasure (volume : Measure (Fin m → EuclideanSpace ℝ (Fin n))) :=
  Measure.pi.isAddHaarMeasure _

private local instance instIsAddHaarMeasureMultiLayerHiddenWeights {L : ℕ} (d : Fin (L + 2) → ℕ) :
    IsAddHaarMeasure (volume : Measure (MultiLayerHiddenWeights d)) :=
  Measure.pi.isAddHaarMeasure _

/-- Recursive evaluation of the `L + 1` hidden layers
`T_H(z) = \sigma(W_{H-1} \dots W_2 \sigma(W_1 z)) \in \mathbb{R}^{d_H}`. -/
def evalHiddenLayers (σ : ℝ → ℝ) :
    ∀ {L : ℕ} {d : Fin (L + 2) → ℕ},
      MultiLayerHiddenWeights d →
      EuclideanSpace ℝ (Fin (d 0)) →
      EuclideanSpace ℝ (Fin (d (Fin.last (L + 1))))
  | 0, _, Whid, z => layerStep σ (Whid 0) z
  | _ + 1, d, Whid, z =>
      evalHiddenLayers σ (d := d ∘ Fin.succ) (fun k ↦ Whid k.succ) (layerStep σ (Whid 0) z)

@[simp]
theorem evalHiddenLayers_zero (σ : ℝ → ℝ) {d : Fin 2 → ℕ}
    (Whid : MultiLayerHiddenWeights d) (z : EuclideanSpace ℝ (Fin (d 0))) :
    evalHiddenLayers σ (L := 0) Whid z = layerStep σ (Whid 0) z := by rfl

@[simp]
theorem evalHiddenLayers_succ (σ : ℝ → ℝ) {L : ℕ} {d : Fin (L + 3) → ℕ}
    (Whid : MultiLayerHiddenWeights d) (z : EuclideanSpace ℝ (Fin (d 0))) :
    evalHiddenLayers σ (L := L + 1) Whid z =
      evalHiddenLayers σ (L := L) (d := d ∘ Fin.succ)
        (fun k ↦ Whid k.succ) (layerStep σ (Whid 0) z) := by rfl

theorem continuous_evalHiddenLayers {E : Type*} [TopologicalSpace E] {σ : ℝ → ℝ}
    (hσ : Continuous σ) :
    ∀ {L : ℕ} {d : Fin (L + 2) → ℕ}
      {fW : E → MultiLayerHiddenWeights d} (_ : Continuous fW)
      {fz : E → EuclideanSpace ℝ (Fin (d 0))} (_ : Continuous fz),
      Continuous (fun x ↦ evalHiddenLayers σ (fW x) (fz x))
  | 0, _, _, hfW, _, hfz =>
      continuous_layerStep hσ ((continuous_apply 0).comp hfW) hfz
  | _ + 1, _, _, hfW, _, hfz =>
      continuous_evalHiddenLayers hσ
        (continuous_pi fun k ↦ (continuous_apply k.succ).comp hfW)
        (continuous_layerStep hσ ((continuous_apply 0).comp hfW) hfz)

theorem analyticOnNhd_evalHiddenLayers {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : ℝ → ℝ} (hσ : AnalyticOnNhd ℝ σ Set.univ) :
    ∀ {L : ℕ} {d : Fin (L + 2) → ℕ}
      {fW : E → MultiLayerHiddenWeights d} (_ : AnalyticOnNhd ℝ fW Set.univ)
      {fz : E → EuclideanSpace ℝ (Fin (d 0))} (_ : AnalyticOnNhd ℝ fz Set.univ),
      AnalyticOnNhd ℝ (fun x ↦ evalHiddenLayers σ (fW x) (fz x)) Set.univ
  | 0, _, _, hfW, _, hfz =>
      analyticOnNhd_layerStep hσ (analyticOnNhd_pi_iff.mp hfW 0) hfz
  | _ + 1, _, _, hfW, _, hfz =>
      analyticOnNhd_evalHiddenLayers hσ
        (AnalyticOnNhd.pi fun k ↦ analyticOnNhd_pi_iff.mp hfW k.succ)
        (analyticOnNhd_layerStep hσ (analyticOnNhd_pi_iff.mp hfW 0) hfz)

/-- The post-activation matrix `T_H(V) = (T_H(v_1), \dots, T_H(v_m)) \in \mathbb{R}^{d_H \times m}`
of the final hidden layer on an input batch `V : Fin m → EuclideanSpace ℝ (Fin (d 0))`. -/
def postActivationMatrix (σ : ℝ → ℝ) {L m : ℕ} {d : Fin (L + 2) → ℕ}
    (Whid : MultiLayerHiddenWeights d)
    (V : Fin m → EuclideanSpace ℝ (Fin (d 0))) :
    Matrix (Fin (d (Fin.last (L + 1)))) (Fin m) ℝ :=
  fun r j ↦ evalHiddenLayers σ Whid (V j) r

lemma postActivationMatrix_def (σ : ℝ → ℝ) {L m : ℕ} {d : Fin (L + 2) → ℕ}
    (Whid : MultiLayerHiddenWeights d)
    (V : Fin m → EuclideanSpace ℝ (Fin (d 0))) :
    postActivationMatrix σ Whid V =
      fun r j ↦ evalHiddenLayers σ Whid (V j) r := by rfl

@[simp]
theorem postActivationMatrix_apply (σ : ℝ → ℝ) {L m : ℕ} {d : Fin (L + 2) → ℕ}
    (Whid : MultiLayerHiddenWeights d)
    (V : Fin m → EuclideanSpace ℝ (Fin (d 0)))
    (r : Fin (d (Fin.last (L + 1)))) (j : Fin m) :
    postActivationMatrix σ Whid V r j = evalHiddenLayers σ Whid (V j) r := by rfl

theorem analyticOnNhd_postActivationMatrix_entry {σ : ℝ → ℝ}
    (hσ : AnalyticOnNhd ℝ σ Set.univ) {L m : ℕ} {d : Fin (L + 2) → ℕ}
    (V : Fin m → EuclideanSpace ℝ (Fin (d 0)))
    (r : Fin (d (Fin.last (L + 1)))) (j : Fin m) :
    AnalyticOnNhd ℝ (fun Whid : MultiLayerHiddenWeights d ↦ postActivationMatrix σ Whid V r j)
      Set.univ := by
  have heval : AnalyticOnNhd ℝ
      (fun Whid : MultiLayerHiddenWeights d ↦ evalHiddenLayers σ Whid (V j)) Set.univ :=
    analyticOnNhd_evalHiddenLayers hσ analyticOnNhd_id analyticOnNhd_const
  exact ((EuclideanSpace.proj (𝕜 := ℝ) r).analyticOnNhd Set.univ).comp heval
    (Set.mapsTo_univ _ _)

/-- A matrix `M : Matrix (Fin rows) (Fin cols) ℝ` has full column rank `cols` if `Mᵀ.mulVec` is
surjective onto `Fin cols → ℝ` (so any target vector on the `cols` columns can be realized by a
linear readout vector in `Fin rows → ℝ`). -/
def HasFullColumnRank {rows cols : ℕ} (M : Matrix (Fin rows) (Fin cols) ℝ) : Prop :=
  Function.Surjective Mᵀ.mulVec

lemma hasFullColumnRank_def {rows cols : ℕ} (M : Matrix (Fin rows) (Fin cols) ℝ) :
    HasFullColumnRank M = Function.Surjective Mᵀ.mulVec := by rfl

/-- Equivalence of `HasFullColumnRank M` with Mathlib's `Matrix.rank`: `M` has full column rank if
and only if `M.rank = cols`. -/
theorem hasFullColumnRank_iff_rank_eq {rows cols : ℕ} (M : Matrix (Fin rows) (Fin cols) ℝ) :
    HasFullColumnRank M ↔ M.rank = cols := by
  rw [hasFullColumnRank_def, Matrix.mulVec_surjective_iff_rank_eq_card,
    Matrix.rank_transpose, Fintype.card_fin]

/-- The top `cols × cols` square block of a matrix `M : Matrix (Fin rows) (Fin cols) ℝ` when
`cols ≤ rows`. -/
def topSquareBlock {rows cols : ℕ} (M : Matrix (Fin rows) (Fin cols) ℝ)
    (h : cols ≤ rows) : Matrix (Fin cols) (Fin cols) ℝ :=
  fun r j ↦ M (Fin.castLE h r) j

/-- If the top `cols × cols` square block of `M` has non-zero determinant, then `M` has full
column rank. -/
theorem hasFullColumnRank_of_topSquareBlock_det_ne_zero {rows cols : ℕ}
    {M : Matrix (Fin rows) (Fin cols) ℝ} (h : cols ≤ rows)
    (hdet : (topSquareBlock M h).det ≠ 0) :
    HasFullColumnRank M := by
  rw [hasFullColumnRank_def]
  intro b
  let B : Matrix (Fin cols) (Fin cols) ℝ := (topSquareBlock M h)ᵀ
  have hB_det : B.det ≠ 0 := by dsimp [B]; rw [Matrix.det_transpose]; exact hdet
  have hB_surj : Function.Surjective B.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hB_det))
  rcases hB_surj b with ⟨u, hBu⟩
  let w : Fin rows → ℝ := fun r ↦ ∑ k : Fin cols, if r = Fin.castLE h k then u k else 0
  refine ⟨w, ?_⟩
  ext j
  calc
    Mᵀ.mulVec w j =
        ∑ r : Fin rows, M r j * ∑ k : Fin cols, if r = Fin.castLE h k then u k else 0 := by
      simp [Matrix.mulVec, dotProduct, w]
    _ = ∑ k : Fin cols, ∑ r : Fin rows, if r = Fin.castLE h k then M r j * u k else 0 := by
      simp_rw [Finset.mul_sum, mul_ite, mul_zero]
      exact Finset.sum_comm
    _ = ∑ k : Fin cols, M (Fin.castLE h k) j * u k := by simp
    _ = B.mulVec u j := by simp [B, topSquareBlock, Matrix.mulVec, dotProduct]
    _ = b j := congrFun hBu j

/-- Conversely, `HasFullColumnRank M` implies that `M.mulVec` is injective. -/
theorem injective_mulVec_of_hasFullColumnRank {rows cols : ℕ}
    {M : Matrix (Fin rows) (Fin cols) ℝ} (hM : HasFullColumnRank M) :
    Function.Injective M.mulVec := by
  intro v₁ v₂ hv
  have hsub : M.mulVec (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, hv, sub_self]
  rcases hM (v₁ - v₂) with ⟨w, hw⟩
  have hdot : dotProduct (v₁ - v₂) (v₁ - v₂) = 0 := by
    calc
      dotProduct (v₁ - v₂) (v₁ - v₂) = dotProduct (v₁ - v₂) (Mᵀ.mulVec w) := by rw [hw]
      _ = dotProduct (M.mulVec (v₁ - v₂)) w := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = 0 := by rw [hsub, zero_dotProduct]
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp hdot)

/-- Equivalence between `HasFullColumnRank M` and non-vanishing of the Gram determinant
`(Mᵀ * M).det ≠ 0`. -/
theorem hasFullColumnRank_iff_det_transpose_mul_ne_zero {rows cols : ℕ}
    (M : Matrix (Fin rows) (Fin cols) ℝ) :
    HasFullColumnRank M ↔ (Mᵀ * M).det ≠ 0 := by
  constructor
  · intro hM hdet
    have hinj := injective_mulVec_of_hasFullColumnRank hM
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet with ⟨v, hv_ne, hv0⟩
    have hdot : dotProduct (M.mulVec v) (M.mulVec v) = 0 := by
      calc
        dotProduct (M.mulVec v) (M.mulVec v) = dotProduct ((M.mulVec v) ᵥ* M) v := by
          rw [Matrix.dotProduct_mulVec]
        _ = dotProduct ((Mᵀ * M).mulVec v) v := by
          rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
        _ = 0 := by rw [hv0, zero_dotProduct]
    exact hv_ne (hinj ((dotProduct_self_eq_zero.mp hdot).trans M.mulVec_zero.symm))
  · intro hdet b
    have hG_surj : Function.Surjective (Mᵀ * M).mulVec :=
      Matrix.mulVec_surjective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det (Mᵀ * M)).mpr (isUnit_iff_ne_zero.mpr hdet))
    rcases hG_surj b with ⟨u, hGu⟩
    refine ⟨M.mulVec u, ?_⟩
    rwa [Matrix.mulVec_mulVec]

/-- For any finite-dimensional real normed space `E` and any matrix of real-analytic functions
`A : E → Matrix (Fin m) (Fin m) ℝ`, the determinant `x ↦ (A x).det` is real-analytic on `E`. -/
theorem analyticOnNhd_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {A : E → Matrix (Fin m) (Fin m) ℝ}
    (hA : ∀ i j : Fin m, AnalyticOnNhd ℝ (fun x ↦ A x i j) Set.univ) :
    AnalyticOnNhd ℝ (fun x ↦ (A x).det) Set.univ := by
  have hsum : ∀ (S : Finset (Equiv.Perm (Fin m))),
      AnalyticOnNhd ℝ
        (fun x : E ↦ ∑ σ ∈ S, (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin m, A x (σ i) i)
        Set.univ := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simpa using analyticOnNhd_const
    | insert σ S hσ ih =>
        simp only [Finset.sum_insert hσ]
        refine AnalyticOnNhd.add ?_ ih
        have hprod : ∀ (T : Finset (Fin m)),
            AnalyticOnNhd ℝ (fun x : E ↦ ∏ i ∈ T, A x (σ i) i) Set.univ := by
          intro T
          induction T using Finset.induction_on with
          | empty => simpa using analyticOnNhd_const
          | insert i T hi ihT =>
              simp only [Finset.prod_insert hi]
              exact (hA (σ i) i).mul ihT
        exact analyticOnNhd_const.mul (hprod Finset.univ)
  have hdet_eq : (fun x : E ↦ (A x).det) =
      fun x : E ↦ ∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin m, A x (σ i) i := by
    ext x
    simp [Matrix.det_apply']
  rw [hdet_eq]
  exact hsum Finset.univ

/-- Single-layer injectivity preservation: if `1 ≤ dOut`, `Function.Injective V`, and
`IsSmoothEnoughActivation σ m`, there exists a layer weight
`W₀ : Fin dOut → EuclideanSpace ℝ (Fin dIn)` such that `j ↦ layerStep σ W₀ (V j)` is injective. -/
theorem exists_layerStep_injective {m dIn dOut : ℕ} {σ : ℝ → ℝ}
    (hdOut : 1 ≤ dOut) (hσ : IsSmoothEnoughActivation σ m)
    {V : Fin m → EuclideanSpace ℝ (Fin dIn)} (hV : Function.Injective V) :
    ∃ W₀ : Fin dOut → EuclideanSpace ℝ (Fin dIn),
      Function.Injective (fun j : Fin m ↦ layerStep σ W₀ (V j)) := by
  rcases exists_inner_injective_of_injective hV with ⟨u, hu⟩
  rcases exists_injective_comp_mul hσ hu with ⟨t, ht⟩
  refine ⟨fun _ ↦ t • u, fun i j hij ↦ ?_⟩
  let r₀ : Fin dOut := ⟨0, hdOut⟩
  have hcoord := congrFun (congrArg WithLp.ofLp hij) r₀
  simp only [layerStep_apply, inner_smul_left, RCLike.conj_to_real, mul_comm t] at hcoord
  exact ht hcoord

/-- By induction on the number of hidden layers `L`, under `IsMildlyWide d m`,
`IsSmoothEnoughActivation σ m`, and `Function.Injective V`, there exists a hidden weight
configuration `Whid : MultiLayerHiddenWeights d` for which the top `m × m` block of
`postActivationMatrix σ Whid V` has non-zero determinant. -/
theorem exists_topSquareBlock_det_postActivationMatrix_ne_zero :
    ∀ {L m : ℕ} {d : Fin (L + 2) → ℕ} {σ : ℝ → ℝ},
      (hd : IsMildlyWide d m) →
      IsSmoothEnoughActivation σ m →
      ∀ {V : Fin m → EuclideanSpace ℝ (Fin (d 0))}, Function.Injective V →
      ∃ Whid : MultiLayerHiddenWeights d,
        (topSquareBlock (postActivationMatrix σ Whid V) hd.le_last).det ≠ 0
  | 0, m, d, σ, hd, hσ, V, hV => by
      rcases exists_inner_injective_of_injective hV with ⟨u, hu⟩
      rcases exists_det_comp_mul_ne_zero hσ hu with ⟨t, ht⟩
      let W₀ : Fin (d 1) → EuclideanSpace ℝ (Fin (d 0)) := fun r ↦
        if hr : r.1 < m then t ⟨r.1, hr⟩ • u else 0
      refine ⟨Fin.cases W₀ (fun i : Fin 0 ↦ i.elim0), ?_⟩
      convert ht using 2
      ext r j
      simp [topSquareBlock, postActivationMatrix, evalHiddenLayers, layerStep_apply, W₀, r.isLt,
        inner_smul_left, mul_comm (t r)]
  | L + 1, m, d, σ, hd, hσ, V, hV => by
      have hd1 : 1 ≤ d 1 := hd.1 (1 : Fin (L + 2))
      rcases exists_layerStep_injective hd1 hσ hV with ⟨W₀, hW₀_inj⟩
      rcases exists_topSquareBlock_det_postActivationMatrix_ne_zero hd.tail hσ hW₀_inj with
        ⟨Wrest, hWrest⟩
      refine ⟨Fin.cons W₀ Wrest, ?_⟩
      have hhead : (Fin.cons W₀ Wrest : MultiLayerHiddenWeights d) 0 = W₀ := rfl
      have htail :
          (fun k : Fin (L + 1) ↦ (Fin.cons W₀ Wrest : MultiLayerHiddenWeights d) k.succ) =
            Wrest := funext fun _ ↦ rfl
      have hEq :
          topSquareBlock (postActivationMatrix σ (Fin.cons W₀ Wrest) V) hd.le_last =
            topSquareBlock (postActivationMatrix σ Wrest (fun j ↦ layerStep σ W₀ (V j)))
              hd.tail.le_last := by
        ext r j
        simp [topSquareBlock, postActivationMatrix, evalHiddenLayers, hhead, htail]
      rwa [hEq]

/-- Under `IsMildlyWide d m`, `IsSmoothEnoughActivation σ m`, and `Function.Injective V`, there
exists `Whid : MultiLayerHiddenWeights d` such that `postActivationMatrix σ Whid V` has full column
rank `m`. -/
theorem exists_hasFullColumnRank_postActivationMatrix {L m : ℕ} {d : Fin (L + 2) → ℕ} {σ : ℝ → ℝ}
    (hd : IsMildlyWide d m) (hσ : IsSmoothEnoughActivation σ m)
    {V : Fin m → EuclideanSpace ℝ (Fin (d 0))} (hV : Function.Injective V) :
    ∃ Whid : MultiLayerHiddenWeights d, HasFullColumnRank (postActivationMatrix σ Whid V) := by
  rcases exists_topSquareBlock_det_postActivationMatrix_ne_zero hd hσ hV with ⟨Whid, hdet⟩
  exact ⟨Whid, hasFullColumnRank_of_topSquareBlock_det_ne_zero hd.le_last hdet⟩

/-- The rank-deficient hidden-weight set
`\Omega = \{W \in \mathrm{MultiLayerHiddenWeights}\ d \mid \mathrm{rank}(T_H(V)) < m\}` where the
post-activation matrix `T_H(V)` fails to have full column rank `m`. -/
def rankDeficientHiddenSet (σ : ℝ → ℝ) {L m : ℕ} {d : Fin (L + 2) → ℕ}
    (V : Fin m → EuclideanSpace ℝ (Fin (d 0))) : Set (MultiLayerHiddenWeights d) :=
  {Whid | ¬HasFullColumnRank (postActivationMatrix σ Whid V)}

lemma rankDeficientHiddenSet_def (σ : ℝ → ℝ) {L m : ℕ} {d : Fin (L + 2) → ℕ}
    (V : Fin m → EuclideanSpace ℝ (Fin (d 0))) :
    rankDeficientHiddenSet σ V =
      {Whid | ¬HasFullColumnRank (postActivationMatrix σ Whid V)} := by rfl

/-- Under `IsMildlyWide d m`, `IsSmoothEnoughActivation σ m`, and `Function.Injective V`, the
rank-deficient hidden-weight set `\Omega = rankDeficientHiddenSet σ V` has Lebesgue measure zero. -/
theorem volume_rankDeficientHiddenSet_eq_zero {L m : ℕ} {d : Fin (L + 2) → ℕ} {σ : ℝ → ℝ}
    (hd : IsMildlyWide d m) (hσ : IsSmoothEnoughActivation σ m)
    {V : Fin m → EuclideanSpace ℝ (Fin (d 0))} (hV : Function.Injective V) :
    volume (rankDeficientHiddenSet σ V) = 0 := by
  let D : MultiLayerHiddenWeights d → ℝ := fun Whid ↦
    (topSquareBlock (postActivationMatrix σ Whid V) hd.le_last).det
  have hD_anal : AnalyticOnNhd ℝ D Set.univ := by
    refine analyticOnNhd_matrix_det fun r j ↦ ?_
    exact analyticOnNhd_postActivationMatrix_entry hσ.1 V (Fin.castLE hd.le_last r) j
  rcases exists_topSquareBlock_det_postActivationMatrix_ne_zero hd hσ hV with ⟨W₀, hW₀⟩
  have hzero : volume {Whid : MultiLayerHiddenWeights d | D Whid = 0} = 0 :=
    volume_zeroSet_eq_zero_of_analyticOnNhd hD_anal hW₀
  refine measure_mono_null (fun Whid hWhid ↦ ?_) hzero
  change D Whid = 0
  by_contra hne
  exact hWhid (hasFullColumnRank_of_topSquareBlock_det_ne_zero hd.le_last hne)

/-- Membership in `rankDeficientHiddenSet σ V` is equivalent to the rank inequality
`\mathrm{rank}(T_H(V)) < m`. -/
theorem mem_rankDeficientHiddenSet_iff_rank_lt {L m : ℕ} {d : Fin (L + 2) → ℕ} {σ : ℝ → ℝ}
    {V : Fin m → EuclideanSpace ℝ (Fin (d 0))} {Whid : MultiLayerHiddenWeights d} :
    Whid ∈ rankDeficientHiddenSet σ V ↔ (postActivationMatrix σ Whid V).rank < m := by
  have hle : (postActivationMatrix σ Whid V).rank ≤ m := by
    simpa using Matrix.rank_le_width (postActivationMatrix σ Whid V)
  change ¬HasFullColumnRank (postActivationMatrix σ Whid V) ↔ _
  rw [hasFullColumnRank_iff_rank_eq]
  omega

/-- Lemma 2 in terms of Mathlib's `Matrix.rank`: under `IsMildlyWide d m`,
`IsSmoothEnoughActivation σ m`, and `Function.Injective V`, the set
`\Omega = \{W \mid \mathrm{rank}(T_H(V)) < m\}` has Lebesgue measure zero. -/
theorem volume_rank_lt_postActivationMatrix_eq_zero {L m : ℕ} {d : Fin (L + 2) → ℕ} {σ : ℝ → ℝ}
    (hd : IsMildlyWide d m) (hσ : IsSmoothEnoughActivation σ m)
    {V : Fin m → EuclideanSpace ℝ (Fin (d 0))} (hV : Function.Injective V) :
    volume {Whid : MultiLayerHiddenWeights d | (postActivationMatrix σ Whid V).rank < m} = 0 := by
  have hEq : {Whid : MultiLayerHiddenWeights d | (postActivationMatrix σ Whid V).rank < m} =
      rankDeficientHiddenSet σ V := by
    ext Whid
    exact mem_rankDeficientHiddenSet_iff_rank_lt.symm
  rw [hEq]
  exact volume_rankDeficientHiddenSet_eq_zero hd hσ hV

/-- The complement `(rankDeficientHiddenSet σ V)ᶜ` of full-rank hidden weights is dense in
`MultiLayerHiddenWeights d`. -/
theorem dense_compl_rankDeficientHiddenSet {L m : ℕ} {d : Fin (L + 2) → ℕ} {σ : ℝ → ℝ}
    (hd : IsMildlyWide d m) (hσ : IsSmoothEnoughActivation σ m)
    {V : Fin m → EuclideanSpace ℝ (Fin (d 0))} (hV : Function.Injective V) :
    Dense (rankDeficientHiddenSet σ V)ᶜ :=
  dense_of_volume_compl_eq_zero
    (by simpa using volume_rankDeficientHiddenSet_eq_zero hd hσ hV)

/-- For any continuous activation `\sigma`, the full-rank hidden-weight set
`(rankDeficientHiddenSet σ V)ᶜ` is open in `MultiLayerHiddenWeights d`. -/
theorem isOpen_compl_rankDeficientHiddenSet {L m : ℕ} {d : Fin (L + 2) → ℕ} {σ : ℝ → ℝ}
    (hσ : Continuous σ) (V : Fin m → EuclideanSpace ℝ (Fin (d 0))) :
    IsOpen (rankDeficientHiddenSet σ V)ᶜ := by
  have hEq : (rankDeficientHiddenSet σ V)ᶜ =
      {Whid : MultiLayerHiddenWeights d |
        ((postActivationMatrix σ Whid V)ᵀ * postActivationMatrix σ Whid V).det ≠ 0} := by
    ext Whid
    simp [rankDeficientHiddenSet, hasFullColumnRank_iff_det_transpose_mul_ne_zero]
  rw [hEq]
  have hcont_mat : Continuous (fun Whid : MultiLayerHiddenWeights d ↦
      postActivationMatrix σ Whid V) := by
    refine continuous_pi fun r ↦ continuous_pi fun j ↦ ?_
    exact (PiLp.continuous_apply 2 _ r).comp
      (continuous_evalHiddenLayers hσ continuous_id continuous_const)
  have hcont_gram : Continuous (fun Whid : MultiLayerHiddenWeights d ↦
      ((postActivationMatrix σ Whid V)ᵀ * postActivationMatrix σ Whid V).det) :=
    Continuous.matrix_det (Continuous.matrix_mul hcont_mat.matrix_transpose hcont_mat)
  exact isOpen_ne_fun hcont_gram continuous_const

/-! ### Section 5: Generator & Discriminator Representation, Path-Keeping, and Realization -/

/-- Full parameter space
`W = \mathrm{MultiLayerHiddenWeights}\ d \times
  (\mathrm{Fin}\ d_{\mathrm{out}} \to \mathbb{R}^{d_H})`
of a multi-layer generator neural network `G_w(z) = W_H T_H(z)` mapping `\mathbb{R}^{d_z}` to
`\mathbb{R}^{d_{\mathrm{out}}}`. -/
abbrev GenNetWeights {L : ℕ} (d : Fin (L + 2) → ℕ) (dOut : ℕ) : Type :=
  MultiLayerHiddenWeights d × (Fin dOut → EuclideanSpace ℝ (Fin (d (Fin.last (L + 1)))))

/-- Multi-layer generator evaluation `G_w(z) = W_H \sigma(W_{H-1} \dots W_2 \sigma(W_1 z))`. -/
def evalGenNet (σ : ℝ → ℝ) {L : ℕ} {d : Fin (L + 2) → ℕ} {dOut : ℕ}
    (w : GenNetWeights d dOut) (z : EuclideanSpace ℝ (Fin (d 0))) :
    EuclideanSpace ℝ (Fin dOut) :=
  (WithLp.equiv 2 (Fin dOut → ℝ)).symm (fun r ↦ inner ℝ (w.2 r) (evalHiddenLayers σ w.1 z))

lemma evalGenNet_def (σ : ℝ → ℝ) {L : ℕ} {d : Fin (L + 2) → ℕ} {dOut : ℕ}
    (w : GenNetWeights d dOut) (z : EuclideanSpace ℝ (Fin (d 0))) :
    evalGenNet σ w z =
      (WithLp.equiv 2 (Fin dOut → ℝ)).symm
        (fun r ↦ inner ℝ (w.2 r) (evalHiddenLayers σ w.1 z)) := by rfl

@[simp]
theorem evalGenNet_apply (σ : ℝ → ℝ) {L : ℕ} {d : Fin (L + 2) → ℕ} {dOut : ℕ}
    (w : GenNetWeights d dOut) (z : EuclideanSpace ℝ (Fin (d 0))) (r : Fin dOut) :
    evalGenNet σ w z r = inner ℝ (w.2 r) (evalHiddenLayers σ w.1 z) := by rfl

theorem continuous_evalGenNet_left {σ : ℝ → ℝ} (hσ : Continuous σ)
    {L : ℕ} {d : Fin (L + 2) → ℕ} {dOut : ℕ}
    (z : EuclideanSpace ℝ (Fin (d 0))) :
    Continuous (fun w : GenNetWeights d dOut ↦ evalGenNet σ w z) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun r ↦ ?_)
  exact Continuous.inner ((continuous_apply r).comp continuous_snd)
    (continuous_evalHiddenLayers hσ continuous_fst continuous_const)

theorem continuous_genBatch_evalGenNet {σ : ℝ → ℝ} (hσ : Continuous σ)
    {L n : ℕ} {d : Fin (L + 2) → ℕ} {dOut : ℕ}
    (Z : Fin n → EuclideanSpace ℝ (Fin (d 0))) :
    Continuous (genBatch (evalGenNet σ (d := d) (dOut := dOut)) Z) :=
  continuous_genBatch Z fun i ↦ continuous_evalGenNet_left hσ (Z i)

/-- The full-rank generator parameter set
`\mathcal{W} = \{w = (W_{\mathrm{hid}}, W_H) \mid T_H(Z) \text{ has full rank } n\}`. -/
def fullRankGenWeights (σ : ℝ → ℝ) {L n dOut : ℕ} {d : Fin (L + 2) → ℕ}
    (Z : Fin n → EuclideanSpace ℝ (Fin (d 0))) : Set (GenNetWeights d dOut) :=
  {w | HasFullColumnRank (postActivationMatrix σ w.1 Z)}

lemma fullRankGenWeights_def (σ : ℝ → ℝ) {L n dOut : ℕ} {d : Fin (L + 2) → ℕ}
    (Z : Fin n → EuclideanSpace ℝ (Fin (d 0))) :
    fullRankGenWeights σ (dOut := dOut) Z =
      {w | HasFullColumnRank (postActivationMatrix σ w.1 Z)} := by rfl

@[simp]
theorem mem_fullRankGenWeights_iff {σ : ℝ → ℝ} {L n dOut : ℕ} {d : Fin (L + 2) → ℕ}
    {Z : Fin n → EuclideanSpace ℝ (Fin (d 0))} {w : GenNetWeights d dOut} :
    w ∈ fullRankGenWeights σ (dOut := dOut) Z ↔
      HasFullColumnRank (postActivationMatrix σ w.1 Z) := by rfl

theorem fullRankGenWeights_eq_prod (σ : ℝ → ℝ) {L n dOut : ℕ} {d : Fin (L + 2) → ℕ}
    (Z : Fin n → EuclideanSpace ℝ (Fin (d 0))) :
    fullRankGenWeights σ (dOut := dOut) Z =
      (rankDeficientHiddenSet σ Z)ᶜ ×ˢ Set.univ := by
  ext ⟨Whid, WH⟩
  simp [fullRankGenWeights, rankDeficientHiddenSet]

/-- Under `IsMildlyWide d n`, `IsSmoothEnoughActivation σ n`, and `Function.Injective Z`, the
complement `(fullRankGenWeights σ Z)ᶜ` has Lebesgue measure zero in `GenNetWeights d dOut`. -/
theorem volume_compl_fullRankGenWeights_eq_zero {L n dOut : ℕ} {d : Fin (L + 2) → ℕ} {σ : ℝ → ℝ}
    (hd : IsMildlyWide d n) (hσ : IsSmoothEnoughActivation σ n)
    {Z : Fin n → EuclideanSpace ℝ (Fin (d 0))} (hZ : Function.Injective Z) :
    volume (fullRankGenWeights σ (dOut := dOut) Z)ᶜ = 0 := by
  have hcompl : (fullRankGenWeights σ (dOut := dOut) Z)ᶜ =
      rankDeficientHiddenSet σ Z ×ˢ Set.univ := by
    ext ⟨Whid, WH⟩
    simp [fullRankGenWeights, rankDeficientHiddenSet]
  rw [hcompl, Measure.volume_eq_prod, Measure.prod_prod,
    volume_rankDeficientHiddenSet_eq_zero hd hσ hZ, zero_mul]

/-- For any continuous activation `\sigma`, `fullRankGenWeights σ Z` is an open subset of
`GenNetWeights d dOut`. -/
theorem isOpen_fullRankGenWeights {σ : ℝ → ℝ} (hσ : Continuous σ)
    {L n dOut : ℕ} {d : Fin (L + 2) → ℕ}
    (Z : Fin n → EuclideanSpace ℝ (Fin (d 0))) :
    IsOpen (fullRankGenWeights σ (dOut := dOut) Z) := by
  rw [fullRankGenWeights_eq_prod]
  exact (isOpen_compl_rankDeficientHiddenSet hσ Z).prod isOpen_univ

/-- Under `IsMildlyWide d n`, `IsSmoothEnoughActivation σ n`, and `Function.Injective Z`, the
full-rank parameter set `\mathcal{W} = fullRankGenWeights σ Z` is dense in
`GenNetWeights d dOut`. -/
theorem dense_fullRankGenWeights {L n dOut : ℕ} {d : Fin (L + 2) → ℕ} {σ : ℝ → ℝ}
    (hd : IsMildlyWide d n) (hσ : IsSmoothEnoughActivation σ n)
    {Z : Fin n → EuclideanSpace ℝ (Fin (d 0))} (hZ : Function.Injective Z) :
    Dense (fullRankGenWeights σ (dOut := dOut) Z) := by
  rw [fullRankGenWeights_eq_prod]
  exact (dense_compl_rankDeficientHiddenSet hd hσ hZ).prod dense_univ

/-- Given any hidden weight `Whid` whose post-activation matrix `postActivationMatrix σ Whid Z` has
full column rank `n`, and any target output batch `Y : Fin n → EuclideanSpace ℝ (Fin dOut)`, there
exists an output weight matrix `WH` such that `genBatch (evalGenNet σ) Z (Whid, WH) = Y`. -/
theorem exists_outputLayer_genBatch_eq {L n dOut : ℕ} {d : Fin (L + 2) → ℕ} {σ : ℝ → ℝ}
    {Whid : MultiLayerHiddenWeights d} {Z : Fin n → EuclideanSpace ℝ (Fin (d 0))}
    (hrank : HasFullColumnRank (postActivationMatrix σ Whid Z))
    (Y : Fin n → EuclideanSpace ℝ (Fin dOut)) :
    ∃ WH : Fin dOut → EuclideanSpace ℝ (Fin (d (Fin.last (L + 1)))),
      genBatch (evalGenNet σ (d := d) (dOut := dOut)) Z (Whid, WH) = Y := by
  have hrow : ∀ r : Fin dOut,
      ∃ wr : Fin (d (Fin.last (L + 1))) → ℝ,
        (postActivationMatrix σ Whid Z)ᵀ.mulVec wr = fun i ↦ Y i r :=
    fun r ↦ hrank (fun i ↦ Y i r)
  choose wFun hwFun using hrow
  refine ⟨fun r ↦ (WithLp.equiv 2 _).symm (wFun r), ?_⟩
  ext i r
  have hi := congrFun (hwFun r) i
  simpa [genBatch_apply, evalGenNet_apply, Matrix.mulVec, dotProduct, postActivationMatrix_apply,
     EuclideanSpace.inner_eq_star_dotProduct] using hi

/-- Under `IsMildlyWide d n`, `IsSmoothEnoughActivation σ n`, and `Function.Injective Z`, the
generator `evalGenNet σ` satisfies
`GenRepresAssumption1 (evalGenNet σ) (fullRankGenWeights σ Z)`. -/
theorem genRepresAssumption1_evalGenNet {L n dOut : ℕ} {d : Fin (L + 2) → ℕ} {σ : ℝ → ℝ}
    (hd : IsMildlyWide d n) (hσ : IsSmoothEnoughActivation σ n)
    {Z : Fin n → EuclideanSpace ℝ (Fin (d 0))} (hZ : Function.Injective Z) :
    GenRepresAssumption1 (n := n)
      (evalGenNet σ (d := d) (dOut := dOut)) (fullRankGenWeights σ Z) := by
  rw [genRepresAssumption1_def]
  intro Z' hZ' Y
  have hnull : volume (rankDeficientHiddenSet σ Z ∪ rankDeficientHiddenSet σ Z') = 0 :=
    measure_union_null
      (volume_rankDeficientHiddenSet_eq_zero hd hσ hZ)
      (volume_rankDeficientHiddenSet_eq_zero hd hσ hZ')
  have hdense : Dense (rankDeficientHiddenSet σ Z ∪ rankDeficientHiddenSet σ Z')ᶜ :=
    dense_of_volume_compl_eq_zero (by simpa using hnull)
  rcases hdense.nonempty with ⟨Whid, hWhid⟩
  rw [Set.mem_compl_iff, Set.mem_union, not_or] at hWhid
  have hrankZ : HasFullColumnRank (postActivationMatrix σ Whid Z) :=
    not_not.mp hWhid.1
  have hrankZ' : HasFullColumnRank (postActivationMatrix σ Whid Z') :=
    not_not.mp hWhid.2
  rcases exists_outputLayer_genBatch_eq hrankZ' Y with ⟨WH, hWH⟩
  exact ⟨(Whid, WH), by rw [mem_genPreimage_iff]; exact ⟨hrankZ, hWH⟩⟩

/-- Under `IsMildlyWide d n`, `IsSmoothEnoughActivation σ n`, and `Function.Injective Z`,
`\mathcal{W} = fullRankGenWeights σ Z` is dense in `GenNetWeights d dOut` and
`GenRepresAssumption1 (evalGenNet σ) (fullRankGenWeights σ Z)` holds. -/
theorem claim_gen_repres {L n dOut : ℕ} {d : Fin (L + 2) → ℕ} {σ : ℝ → ℝ}
    (hd : IsMildlyWide d n) (hσ : IsSmoothEnoughActivation σ n)
    {Z : Fin n → EuclideanSpace ℝ (Fin (d 0))} (hZ : Function.Injective Z) :
    Dense (fullRankGenWeights σ (dOut := dOut) Z) ∧
      GenRepresAssumption1 (n := n)
        (evalGenNet σ (d := d) (dOut := dOut)) (fullRankGenWeights σ Z) :=
  ⟨dense_fullRankGenWeights hd hσ hZ, genRepresAssumption1_evalGenNet hd hσ hZ⟩

/-- Path-keeping property of a generator family `G` at a latent batch `Z` on a parameter subset
`Wset : Set W`: any continuous batch path
`\gamma_Y : C(\mathbb{R}, \mathrm{Fin}\ n \to \mathbb{R}^d)` and initial parameter
`w_0 \in G^{-1}(\gamma_Y(0); Z, \mathcal{W})` lift to a continuous parameter path
`\gamma_w : C(\mathbb{R}, W)` with `\gamma_w(0) = w_0` and `G_{\gamma_w(t)}(Z) = \gamma_Y(t)`
for all `t \in [0, 1]`. -/
def GenPathKeepingAt {W : Type*} [TopologicalSpace W] {n dz d : ℕ}
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (Wset : Set W) : Prop :=
  ∀ (γY : C(ℝ, Fin n → EuclideanSpace ℝ (Fin d))) (w₀ : W),
    w₀ ∈ genPreimage G Z Wset (γY 0) →
    ∃ γw : C(ℝ, W), γw 0 = w₀ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, genBatch G Z (γw t) = γY t

lemma genPathKeepingAt_def {W : Type*} [TopologicalSpace W] {n dz d : ℕ}
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d))
    (Z : Fin n → EuclideanSpace ℝ (Fin dz)) (Wset : Set W) :
    GenPathKeepingAt G Z Wset =
      (∀ (γY : C(ℝ, Fin n → EuclideanSpace ℝ (Fin d))) (w₀ : W),
        w₀ ∈ genPreimage G Z Wset (γY 0) →
        ∃ γw : C(ℝ, W), γw 0 = w₀ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, genBatch G Z (γw t) = γY t) := by rfl

theorem genPathKeepingAssumption_iff_forall_genPathKeepingAt
    {W : Type*} [TopologicalSpace W] {n dz d : ℕ}
    (G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d)) (Wset : Set W) :
    GenPathKeepingAssumption (n := n) G Wset ↔
      ∀ (Z : Fin n → EuclideanSpace ℝ (Fin dz)), Function.Injective Z →
        GenPathKeepingAt G Z Wset := by
  rw [genPathKeepingAssumption_def]
  rfl

/-- The multi-layer generator `evalGenNet σ` satisfies the path-keeping property
`GenPathKeepingAt (evalGenNet σ) Z (fullRankGenWeights σ Z)` on
`\mathcal{W} = fullRankGenWeights σ Z`. -/
theorem genPathKeepingAt_evalGenNet {L n dOut : ℕ} {d : Fin (L + 2) → ℕ}
    (σ : ℝ → ℝ) (Z : Fin n → EuclideanSpace ℝ (Fin (d 0))) :
    GenPathKeepingAt (evalGenNet σ (d := d) (dOut := dOut)) Z
      (fullRankGenWeights σ (dOut := dOut) Z) := by
  intro γY w₀ hw₀
  rw [mem_genPreimage_iff] at hw₀
  have hrank : HasFullColumnRank (postActivationMatrix σ w₀.1 Z) := hw₀.1
  have hγY0 : genBatch (evalGenNet σ) Z w₀ = γY 0 := hw₀.2
  have hsurj : Function.Surjective (postActivationMatrix σ w₀.1 Z)ᵀ.mulVecLin := hrank
  rcases LinearMap.exists_rightInverse_of_surjective _
      (LinearMap.range_eq_top.mpr hsurj) with ⟨R, hR⟩
  have hR_apply : ∀ b : Fin n → ℝ,
      (postActivationMatrix σ w₀.1 Z)ᵀ.mulVec (R b) = b := fun b ↦
    congrFun (congrArg DFunLike.coe hR) b
  have hR_cont : Continuous R := LinearMap.continuous_of_finiteDimensional R
  let γWH : ℝ → Fin dOut → EuclideanSpace ℝ (Fin (d (Fin.last (L + 1)))) :=
    fun t r ↦ w₀.2 r + WithLp.toLp 2 (R (fun i : Fin n ↦ γY t i r - γY 0 i r))
  have hγWH_cont : Continuous γWH := by
    refine continuous_pi fun r ↦ continuous_const.add ?_
    refine (PiLp.continuous_toLp 2 _).comp (hR_cont.comp (continuous_pi fun i ↦ ?_))
    have hti : Continuous (fun t : ℝ ↦ γY t i r) :=
      (PiLp.continuous_apply 2 _ r).comp ((continuous_apply i).comp γY.continuous)
    exact hti.sub continuous_const
  let γw : C(ℝ, GenNetWeights d dOut) :=
    ⟨fun t ↦ (w₀.1, γWH t), continuous_const.prodMk hγWH_cont⟩
  refine ⟨γw, ?_, ?_⟩
  · ext : 1
    · rfl
    · ext r j
      have hsub0 : (fun i : Fin n ↦ γY 0 i r - γY 0 i r) = 0 := by ext i; simp
      change (w₀.2 r + WithLp.toLp 2 (R (fun i ↦ γY 0 i r - γY 0 i r))) j = w₀.2 r j
      rw [hsub0, map_zero]
      simp
  · intro t _
    ext i r
    simp only [genBatch_apply, evalGenNet_apply]
    change inner ℝ (γWH t r) (evalHiddenLayers σ w₀.1 (Z i)) = γY t i r
    have h0 : inner ℝ (w₀.2 r) (evalHiddenLayers σ w₀.1 (Z i)) = γY 0 i r := by
      have hEq := congrFun (congrArg WithLp.ofLp (congrFun hγY0 i)) r
      simpa [genBatch_apply, evalGenNet_apply] using hEq
    have hdelta :
        inner ℝ (WithLp.toLp 2 (R (fun k : Fin n ↦ γY t k r - γY 0 k r)))
          (evalHiddenLayers σ w₀.1 (Z i)) = γY t i r - γY 0 i r := by
      have hmul := congrFun (hR_apply (fun k : Fin n ↦ γY t k r - γY 0 k r)) i
      simpa [Matrix.mulVec, dotProduct, postActivationMatrix_apply,
        EuclideanSpace.inner_eq_star_dotProduct] using hmul
    dsimp [γWH]
    rw [inner_add_left, h0, hdelta, add_sub_cancel]

/-- Path-lifting transfer of global-min-reachability for `paramRpLoss` at a fixed batch `Z` under
`GenPathKeepingAt G Z Wset`. -/
theorem isGlobalMinReachable_paramRpLoss_of_genPathKeepingAt
    {W Θ : Type*} [TopologicalSpace W] {n dz d : ℕ} {h : ℝ → ℝ}
    {G : W → EuclideanSpace ℝ (Fin dz) → EuclideanSpace ℝ (Fin d)}
    {Z : Fin n → EuclideanSpace ℝ (Fin dz)} {Wset : Set W}
    (hG_path : GenPathKeepingAt G Z Wset)
    {f : Θ → EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : ∀ θ : Θ, Continuous (f θ))
    (hf_repres : DiscRepresAssumption f (2 * n))
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : Function.Injective X)
    (hA1 : RpAssumption1 h) (hA2 : RpAssumption2 h) {w : W} (hw : w ∈ Wset) :
    IsGlobalMinReachable (paramRpLoss h G f X Z) w := by
  have hfun_eq : paramRpLoss h G f X Z = fun w' ↦ empRpLoss h X (genBatch G Z w') :=
    funext (paramRpLoss_eq_empRpLoss h G hf_cont hf_repres X Z)
  rw [hfun_eq, isGlobalMinReachable_def]
  have hreach := isGlobalMinReachable_empRpLoss hX hA1 hA2 (genBatch G Z w)
  rw [isGlobalMinReachable_def] at hreach
  rcases hreach with ⟨YStar, γY, hmin, hγY0, hγY1, hanti⟩
  have hw_pre : w ∈ genPreimage G Z Wset (γY 0) := by
    rw [mem_genPreimage_iff]
    exact ⟨hw, hγY0.symm⟩
  rcases hG_path γY w hw_pre with ⟨γw, hγw0, hγw_eq⟩
  have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hγw1_batch : genBatch G Z (γw 1) = YStar := (hγw_eq 1 h1_mem).trans hγY1
  refine ⟨γw 1, γw, ?_, hγw0, rfl, ?_⟩
  · rw [isGlobalMin_iff] at hmin ⊢
    intro w'
    rw [hγw1_batch]
    exact hmin (genBatch G Z w')
  · intro t₁ ht₁ t₂ ht₂ ht₁₂
    change empRpLoss h X (genBatch G Z (γw t₂)) ≤ empRpLoss h X (genBatch G Z (γw t₁))
    rw [hγw_eq t₂ ht₂, hγw_eq t₁ ht₁]
    exact hanti ht₁ ht₂ ht₁₂

/-- Full parameter space `\Theta = \mathrm{MultiLayerHiddenWeights}\ d \times \mathbb{R}^{d_H}` of a
multi-layer scalar-output discriminator neural network
`f_\theta(u) = \theta_H \sigma(\theta_{H-1} \dots \theta_2 \sigma(\theta_1 u))`. -/
abbrev DiscNetWeights {L : ℕ} (d : Fin (L + 2) → ℕ) : Type :=
  MultiLayerHiddenWeights d × EuclideanSpace ℝ (Fin (d (Fin.last (L + 1))))

/-- Multi-layer discriminator evaluation
`f_\theta(u) = \langle \theta_H, \sigma(\theta_{H-1} \dots \theta_2 \sigma(\theta_1 u)) \rangle`. -/
def evalDiscNet (σ : ℝ → ℝ) {L : ℕ} {d : Fin (L + 2) → ℕ}
    (θ : DiscNetWeights d) (u : EuclideanSpace ℝ (Fin (d 0))) : ℝ :=
  inner ℝ θ.2 (evalHiddenLayers σ θ.1 u)

lemma evalDiscNet_def (σ : ℝ → ℝ) {L : ℕ} {d : Fin (L + 2) → ℕ}
    (θ : DiscNetWeights d) (u : EuclideanSpace ℝ (Fin (d 0))) :
    evalDiscNet σ θ u = inner ℝ θ.2 (evalHiddenLayers σ θ.1 u) := by rfl

theorem continuous_evalDiscNet {σ : ℝ → ℝ} (hσ : Continuous σ)
    {L : ℕ} {d : Fin (L + 2) → ℕ} (θ : DiscNetWeights d) :
    Continuous (evalDiscNet σ θ) :=
  Continuous.inner continuous_const
    (continuous_evalHiddenLayers hσ continuous_const continuous_id)

/-- Under `IsMildlyWide d m` and `IsSmoothEnoughActivation σ m`, the multi-layer discriminator
`evalDiscNet σ` satisfies `DiscRepresAssumption (evalDiscNet σ) m`. -/
theorem discRepresAssumption_evalDiscNet {L m : ℕ} {d : Fin (L + 2) → ℕ} {σ : ℝ → ℝ}
    (hd : IsMildlyWide d m) (hσ : IsSmoothEnoughActivation σ m) :
    DiscRepresAssumption (evalDiscNet σ (d := d)) m := by
  rw [discRepresAssumption_def]
  intro k hk v hv b
  rcases exists_hasFullColumnRank_postActivationMatrix (hd.mono hk) (hσ.mono hk) hv with
    ⟨θhid, hrank⟩
  rcases hrank b with ⟨θH_fun, hθH_fun⟩
  refine ⟨(θhid, (WithLp.equiv 2 _).symm θH_fun), fun i ↦ ?_⟩
  have hi := congrFun hθH_fun i
  simpa [evalDiscNet, Matrix.mulVec, dotProduct, postActivationMatrix_apply,
    EuclideanSpace.inner_eq_star_dotProduct] using hi

/-- Parameter-space landscape realization on the dense full-rank generator parameter set
`\mathcal{W} = fullRankGenWeights σ Z`: for multi-layer generator and discriminator neural networks
`evalGenNet σ` and `evalDiscNet σ` satisfying `IsMildlyWide dGen n`, `IsMildlyWide dDisc (2 * n)`,
and `IsSmoothEnoughActivation σ (2 * n)` on distinct real samples `X` and distinct latent vectors
`Z`, under the separable and relativistic scalar loss assumptions:
(1) the full-rank generator parameter set `\mathcal{W} = fullRankGenWeights σ Z` is dense,
(2) there exists a finite subset `S ⊆ fullRankGenWeights σ Z` of cardinality `n^n - n!` such that
    no `w ∈ S` is global-min-reachable for `paramSepLoss h₁ h₂ (evalGenNet σ) (evalDiscNet σ) X Z`,
    and
(3) every `w ∈ fullRankGenWeights σ Z` is global-min-reachable for
    `paramRpLoss h (evalGenNet σ) (evalDiscNet σ) X Z`. -/
theorem prop_first_realization_dense_W
    {LGen LDisc n : ℕ} {dGen : Fin (LGen + 2) → ℕ} {dDisc : Fin (LDisc + 2) → ℕ}
    {σ h₁ h₂ h : ℝ → ℝ}
    (hdGen : IsMildlyWide dGen n) (hdDisc : IsMildlyWide dDisc (2 * n))
    (hσ : IsSmoothEnoughActivation σ (2 * n))
    {X : Fin n → EuclideanSpace ℝ (Fin (dDisc 0))} (hX : Function.Injective X)
    {Z : Fin n → EuclideanSpace ℝ (Fin (dGen 0))} (hZ : Function.Injective Z)
    (hSep1 : SepAssumption1 h₁ h₂) (hSep2 : SepAssumption2 h₁ h₂ n)
    (hSep3 : SepAssumption3 h₁ h₂ n)
    (hRp1 : RpAssumption1 h) (hRp2 : RpAssumption2 h) :
    Dense (fullRankGenWeights σ (dOut := dDisc 0) Z) ∧
    (∃ S : Finset (GenNetWeights dGen (dDisc 0)),
      S.card = n ^ n - Nat.factorial n ∧
      ∀ w ∈ S, w ∈ fullRankGenWeights σ (dOut := dDisc 0) Z ∧
        ¬IsGlobalMinReachable
          (paramSepLoss h₁ h₂
            (evalGenNet σ (d := dGen) (dOut := dDisc 0))
            (evalDiscNet σ (d := dDisc)) X Z) w) ∧
    (∀ w ∈ fullRankGenWeights σ (dOut := dDisc 0) Z,
      IsGlobalMinReachable
        (paramRpLoss h
          (evalGenNet σ (d := dGen) (dOut := dDisc 0))
          (evalDiscNet σ (d := dDisc)) X Z) w) := by
  have hσ_n : IsSmoothEnoughActivation σ n := hσ.mono (by omega)
  have hG_repres : GenRepresAssumption1 (n := n)
      (evalGenNet σ (d := dGen) (dOut := dDisc 0))
      (fullRankGenWeights σ (dOut := dDisc 0) Z) :=
    genRepresAssumption1_evalGenNet hdGen hσ_n hZ
  have hf_cont : ∀ θ : DiscNetWeights dDisc, Continuous (evalDiscNet σ θ) :=
    fun θ ↦ continuous_evalDiscNet hσ.continuous θ
  have hf_repres : DiscRepresAssumption (evalDiscNet σ (d := dDisc)) (2 * n) :=
    discRepresAssumption_evalDiscNet hdDisc hσ
  have hG_cont : Continuous (genBatch (evalGenNet σ (d := dGen) (dOut := dDisc 0)) Z) :=
    continuous_genBatch_evalGenNet hσ.continuous Z
  refine ⟨dense_fullRankGenWeights hdGen hσ_n hZ,
    exists_finset_not_isGlobalMinReachable_paramSepLoss
      hG_repres hf_cont hf_repres hX hZ hG_cont hSep1 hSep2 hSep3,
    fun w hw ↦ isGlobalMinReachable_paramRpLoss_of_genPathKeepingAt
      (genPathKeepingAt_evalGenNet σ Z) hf_cont hf_repres hX hRp1 hRp2 hw⟩

/-- Concrete multi-layer realization for JS-GAN vs RS-GAN (`h₁ = h₂ = h = jsScalarLoss`) with
exponential activation `\sigma = \mathrm{Real.exp}`. -/
theorem prop_first_realization_js_rs_exp
    {LGen LDisc n : ℕ} {dGen : Fin (LGen + 2) → ℕ} {dDisc : Fin (LDisc + 2) → ℕ}
    (hdGen : IsMildlyWide dGen n) (hdDisc : IsMildlyWide dDisc (2 * n))
    {X : Fin n → EuclideanSpace ℝ (Fin (dDisc 0))} (hX : Function.Injective X)
    {Z : Fin n → EuclideanSpace ℝ (Fin (dGen 0))} (hZ : Function.Injective Z) :
    Dense (fullRankGenWeights Real.exp (dOut := dDisc 0) Z) ∧
    (∃ S : Finset (GenNetWeights dGen (dDisc 0)),
      S.card = n ^ n - Nat.factorial n ∧
      ∀ w ∈ S, w ∈ fullRankGenWeights Real.exp (dOut := dDisc 0) Z ∧
        ¬IsGlobalMinReachable
          (paramSepLoss jsScalarLoss jsScalarLoss
            (evalGenNet Real.exp (d := dGen) (dOut := dDisc 0))
            (evalDiscNet Real.exp (d := dDisc)) X Z) w) ∧
    (∀ w ∈ fullRankGenWeights Real.exp (dOut := dDisc 0) Z,
      IsGlobalMinReachable
        (paramRpLoss jsScalarLoss
          (evalGenNet Real.exp (d := dGen) (dOut := dDisc 0))
          (evalDiscNet Real.exp (d := dDisc)) X Z) w) :=
  prop_first_realization_dense_W hdGen hdDisc (isSmoothEnoughActivation_exp (2 * n)) hX hZ
    sepAssumption1_jsScalarLoss (sepAssumption2_jsScalarLoss n) (sepAssumption3_jsScalarLoss n)
    rpAssumption1_jsScalarLoss rpAssumption2_jsScalarLoss

/-- Concrete multi-layer realization for LS-GAN vs Rp-LS-GAN (`a > 0`) with exponential activation
`\sigma = \mathrm{Real.exp}`. -/
theorem prop_first_realization_ls_rpLs_exp
    {LGen LDisc n : ℕ} {dGen : Fin (LGen + 2) → ℕ} {dDisc : Fin (LDisc + 2) → ℕ}
    {a : ℝ} (ha : 0 < a)
    (hdGen : IsMildlyWide dGen n) (hdDisc : IsMildlyWide dDisc (2 * n))
    {X : Fin n → EuclideanSpace ℝ (Fin (dDisc 0))} (hX : Function.Injective X)
    {Z : Fin n → EuclideanSpace ℝ (Fin (dGen 0))} (hZ : Function.Injective Z) :
    Dense (fullRankGenWeights Real.exp (dOut := dDisc 0) Z) ∧
    (∃ S : Finset (GenNetWeights dGen (dDisc 0)),
      S.card = n ^ n - Nat.factorial n ∧
      ∀ w ∈ S, w ∈ fullRankGenWeights Real.exp (dOut := dDisc 0) Z ∧
        ¬IsGlobalMinReachable
          (paramSepLoss lsRealScalarLoss lsFakeScalarLoss
            (evalGenNet Real.exp (d := dGen) (dOut := dDisc 0))
            (evalDiscNet Real.exp (d := dDisc)) X Z) w) ∧
    (∀ w ∈ fullRankGenWeights Real.exp (dOut := dDisc 0) Z,
      IsGlobalMinReachable
        (paramRpLoss (rpLsScalarLoss a)
          (evalGenNet Real.exp (d := dGen) (dOut := dDisc 0))
          (evalDiscNet Real.exp (d := dDisc)) X Z) w) :=
  prop_first_realization_dense_W hdGen hdDisc (isSmoothEnoughActivation_exp (2 * n)) hX hZ
    sepAssumption1_lsScalarLoss (sepAssumption2_lsScalarLoss n) (sepAssumption3_lsScalarLoss n)
    (rpAssumption1_rpLsScalarLoss ha) (rpAssumption2_rpLsScalarLoss a)

/-- Concrete multi-layer realization for JS-GAN vs Rp-Hinge-GAN (`a > 0`) with exponential
activation `\sigma = \mathrm{Real.exp}`. -/
theorem prop_first_realization_js_rpHinge_exp
    {LGen LDisc n : ℕ} {dGen : Fin (LGen + 2) → ℕ} {dDisc : Fin (LDisc + 2) → ℕ}
    {a : ℝ} (ha : 0 < a)
    (hdGen : IsMildlyWide dGen n) (hdDisc : IsMildlyWide dDisc (2 * n))
    {X : Fin n → EuclideanSpace ℝ (Fin (dDisc 0))} (hX : Function.Injective X)
    {Z : Fin n → EuclideanSpace ℝ (Fin (dGen 0))} (hZ : Function.Injective Z) :
    Dense (fullRankGenWeights Real.exp (dOut := dDisc 0) Z) ∧
    (∃ S : Finset (GenNetWeights dGen (dDisc 0)),
      S.card = n ^ n - Nat.factorial n ∧
      ∀ w ∈ S, w ∈ fullRankGenWeights Real.exp (dOut := dDisc 0) Z ∧
        ¬IsGlobalMinReachable
          (paramSepLoss jsScalarLoss jsScalarLoss
            (evalGenNet Real.exp (d := dGen) (dOut := dDisc 0))
            (evalDiscNet Real.exp (d := dDisc)) X Z) w) ∧
    (∀ w ∈ fullRankGenWeights Real.exp (dOut := dDisc 0) Z,
      IsGlobalMinReachable
        (paramRpLoss (rpHingeScalarLoss a)
          (evalGenNet Real.exp (d := dGen) (dOut := dDisc 0))
          (evalDiscNet Real.exp (d := dDisc)) X Z) w) :=
  prop_first_realization_dense_W hdGen hdDisc (isSmoothEnoughActivation_exp (2 * n)) hX hZ
    sepAssumption1_jsScalarLoss (sepAssumption2_jsScalarLoss n) (sepAssumption3_jsScalarLoss n)
    (rpAssumption1_rpHingeScalarLoss ha) (rpAssumption2_rpHingeScalarLoss a)

end Papers.arxiv_2011_04926

end
