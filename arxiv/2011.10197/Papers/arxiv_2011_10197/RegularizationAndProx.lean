module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodan Shao, Xiaoming Chen, Derrick Wing
   Kwan Ng, Caijun Zhong, Zhaoyang Zhang, "Cooperative Activity Detection: Sourced and Unsourced
   Massive Random Access Paradigms", arXiv:2011.10197 (v1), https://arxiv.org/abs/2011.10197v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_10197.SystemModel
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import TauCeti.Analysis.Convex.Subdifferential
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function

import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Cooperative Activity Detection: Regularization, Proximal Calculus, and Update Formulas

Formalizes Section III.A.2–III.C and Section V.B proximal primitives of
*Cooperative Activity Detection: Sourced and Unsourced Massive Random Access Paradigms*
(`arXiv:2011.10197v1`).

## Main declarations

- `Papers.arxiv_2011_10197.IsStandingCooperativeGraph`: cooperative AP graph hypotheses
  (self-membership, symmetry, exclusive neighborhoods, nonempty exclusive neighbors).
- `Papers.arxiv_2011_10197.localParamMatrix`, `Papers.arxiv_2011_10197.localRowVec`,
  `Papers.arxiv_2011_10197.sparsityPhi`, `Papers.arxiv_2011_10197.sparsityRowPenalty`,
  `Papers.arxiv_2011_10197.sparsityPenalty`: local parameter matrix $\mathbf{R}_b$, smoothed
  group-sparsity penalty $g(\boldsymbol{\gamma}_b)$, convexity, and exact Fréchet gradient.
- `Papers.arxiv_2011_10197.similarityAtom`, `Papers.arxiv_2011_10197.similarityPenalty`,
  `Papers.arxiv_2011_10197.adaptiveCombiner`: $\ell_1$ similarity regularizer $\Psi$,
  adaptive combiner $c_{lb}^t$, nonnegativity, unit-sum property, and distance antitonicity.
- `Papers.arxiv_2011_10197.localCost`, `Papers.arxiv_2011_10197.mlCost_ge_card_mul_log_sq`,
  `Papers.arxiv_2011_10197.exists_globalMin_localCost_nonneg`: regularized local objective
  $F(\boldsymbol{\gamma}_b)$, spectral lower bound on $f$, and existence of a nonnegative
  minimizer.
- `Papers.arxiv_2011_10197.proximalOp_subgradient_mem_subdiff`,
  `Papers.arxiv_2011_10197.proximalOp_firm_nonexpansive_ineq`,
  `Papers.arxiv_2011_10197.softThreshold`,
  `Papers.arxiv_2011_10197.proximalOp_similarityAtom`:
  proximal subgradient relation, firm nonexpansiveness inequality, and exact coordinatewise
  shifted soft-thresholding formula for $\Psi_l$ via `Real.softThreshold`.
- `Papers.arxiv_2011_10197.zbt_ne_proximalOp_sparsityPenalty`,
  `Papers.arxiv_2011_10197.pos1_ne_proximalOp_similarityAtom`: nondegenerate positive
  counterexamples refuting the closed-form update claims `(23)` and `(26)` in `Final.tex`.

## Source correspondence

- `IsStandingCooperativeGraph`: Section II (`Final.tex:61`) and /.
- `localParamMatrix`, `localRowVec`: Equation `(5)` (, `Final.tex:106-109`).
- `sparsityPhi`, `sparsityRowPenalty`, `sparsityPenalty`: Equation `(6)` (,
  `Final.tex:112-116`).
- `similarityAtom`, `similarityPenalty`: Equation `(7)` (, `Final.tex:123-126`).
- `adaptiveCombiner`, `sum_adaptiveCombiner_eq_one`: Equations `(8)` and `(28)` (,
  , `Final.tex:127-129, 252-258`).
- `localCost`: Equation `(9)` (, `Final.tex:132-135`).
- `proximalOp_subgradient_mem_subdiff`: Equation `(15)` (, `Final.tex:176-178`).
- `proximalOp_firm_nonexpansive_ineq`: Equation `(41)` (, `Final.tex:439-441`).
- `zbtStep`, `zbt_ne_proximalOp_sparsityPenalty`:
  Equation `(23)` (, `Final.tex:220-222`).
- `pos1Scalar`, `pos1Step`, `pos1_ne_proximalOp_similarityAtom`: Equation `(26)` (,
  `Final.tex:240-246`).

## Formalization notes

Equations `(23)` (, `Final.tex:220-222`) and `(26)` (,
`Final.tex:240-246`) do not compute the proximal operators claimed in `(12)` and `(14)`;
`zbt_ne_proximalOp_sparsityPenalty` and `pos1_ne_proximalOp_similarityAtom` refute both identities
on strictly positive parameters.
-/

public section

namespace Papers.arxiv_2011_10197

open Filter Topology
open scoped ComplexOrder NNReal InnerProductSpace Matrix MatrixOrder

section LocalParamAndSparsity

/-- Standing cooperative AP neighborhood graph conditions: self-membership, symmetry of the
one-hop graph, exclusive neighbor finsets, and nonemptiness of exclusive neighbors. -/
def IsStandingCooperativeGraph {ιB : Type*} [DecidableEq ιB]
    (neighbors neighborsExcl : ιB → Finset ιB) : Prop :=
  (∀ b, b ∈ neighbors b) ∧
    (∀ a b, a ∈ neighbors b ↔ b ∈ neighbors a) ∧
    (∀ b, neighborsExcl b = (neighbors b).erase b) ∧
    (∀ b, (neighborsExcl b).Nonempty)

theorem isStandingCooperativeGraph_def {ιB : Type*} [DecidableEq ιB]
    (neighbors neighborsExcl : ιB → Finset ιB) :
    IsStandingCooperativeGraph neighbors neighborsExcl =
      ((∀ b, b ∈ neighbors b) ∧
        (∀ a b, a ∈ neighbors b ↔ b ∈ neighbors a) ∧
        (∀ b, neighborsExcl b = (neighbors b).erase b) ∧
        (∀ b, (neighborsExcl b).Nonempty)) := by rfl

@[simp]
theorem isStandingCooperativeGraph_iff {ιB : Type*} [DecidableEq ιB]
    {neighbors neighborsExcl : ιB → Finset ιB} :
    IsStandingCooperativeGraph neighbors neighborsExcl ↔
      ((∀ b, b ∈ neighbors b) ∧
        (∀ a b, a ∈ neighbors b ↔ b ∈ neighbors a) ∧
        (∀ b, neighborsExcl b = (neighbors b).erase b) ∧
        (∀ b, (neighborsExcl b).Nonempty)) := Iff.rfl

/-- Local parameter matrix $\mathbf{R}_b \in \mathbb{C}^{N \times |\mathcal{N}_b|_c}$ collecting
the device state vectors of AP $b$ and its one-hop neighbors. -/
noncomputable def localParamMatrix {ιB ιN : Type*} (neighbors : ιB → Finset ιB)
    (γ : ιB → EuclideanSpace ℝ ιN) (b : ιB) : Matrix ιN (neighbors b) ℂ :=
  Matrix.of (fun n (l : neighbors b) ↦ (γ l.1 n : ℂ))

theorem localParamMatrix_def {ιB ιN : Type*} (neighbors : ιB → Finset ιB)
    (γ : ιB → EuclideanSpace ℝ ιN) (b : ιB) :
    localParamMatrix neighbors γ b =
      Matrix.of (fun n (l : neighbors b) ↦ (γ l.1 n : ℂ)) := by rfl

@[simp]
theorem localParamMatrix_apply {ιB ιN : Type*} (neighbors : ιB → Finset ιB)
    (γ : ιB → EuclideanSpace ℝ ιN) (b : ιB) (n : ιN) (l : neighbors b) :
    localParamMatrix neighbors γ b n l = (γ l.1 n : ℂ) := by rfl

/-- Real row vector $\mathbf{R}_b(n, :) \in \mathbb{R}^{|\mathcal{N}_b|_c}$ of device $n$ across
the neighborhood $\mathcal{N}_b$ of AP $b$. -/
noncomputable def localRowVec {ιB ιN : Type*} (neighbors : ιB → Finset ιB)
    (γ : ιB → EuclideanSpace ℝ ιN) (b : ιB) (n : ιN) : EuclideanSpace ℝ (neighbors b) :=
  WithLp.toLp 2 (fun l : neighbors b ↦ γ l.1 n)

theorem localRowVec_def {ιB ιN : Type*} (neighbors : ιB → Finset ιB)
    (γ : ιB → EuclideanSpace ℝ ιN) (b : ιB) (n : ιN) :
    localRowVec neighbors γ b n = WithLp.toLp 2 (fun l : neighbors b ↦ γ l.1 n) := by rfl

@[simp]
theorem localRowVec_apply {ιB ιN : Type*} (neighbors : ιB → Finset ιB)
    (γ : ιB → EuclideanSpace ℝ ιN) (b : ιB) (n : ιN) (l : neighbors b) :
    localRowVec neighbors γ b n l = γ l.1 n := by rfl

theorem norm_localRowVec_sq_eq_sum {ιB ιN : Type*} (neighbors : ιB → Finset ιB)
    (γ : ιB → EuclideanSpace ℝ ιN) (b : ιB) (n : ιN) :
    ‖localRowVec neighbors γ b n‖ ^ 2 = ∑ l ∈ neighbors b, γ l n ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [localRowVec_apply, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_coe_sort (neighbors b) (fun l ↦ γ l n ^ 2)

/-- Scalar smoothed sparsity penalty $\Phi(r) = r - \frac{1}{\theta} \ln(1 + \theta r)$. -/
noncomputable def sparsityPhi (θ r : ℝ) : ℝ :=
  r - Real.log (1 + θ * r) / θ

theorem sparsityPhi_def (θ : ℝ) :
    sparsityPhi θ = fun r ↦ r - Real.log (1 + θ * r) / θ := by rfl

@[simp]
theorem sparsityPhi_apply (θ r : ℝ) :
    sparsityPhi θ r = r - Real.log (1 + θ * r) / θ := by rfl

theorem sparsityPhi_zero (θ : ℝ) : sparsityPhi θ 0 = 0 := by
  simp [sparsityPhi_apply]

theorem sparsityPhi_nonneg {θ r : ℝ} (hθ : 0 < θ) (hr : 0 ≤ r) :
    0 ≤ sparsityPhi θ r := by
  rw [sparsityPhi_apply]
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + θ * r)
  have hdiv : Real.log (1 + θ * r) / θ ≤ r := (div_le_iff₀ hθ).mpr (by linarith)
  linarith

theorem hasDerivAt_sparsityPhi {θ r : ℝ} (hθ : 0 < θ) (hr : 0 ≤ r) :
    HasDerivAt (sparsityPhi θ) (θ * r / (1 + θ * r)) r := by
  rw [sparsityPhi_def]
  have hpos : 0 < 1 + θ * r := by positivity
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 + θ * x) (0 + θ * 1) r :=
    (hasDerivAt_const r 1).fun_add ((hasDerivAt_id r).const_mul θ)
  have hlog := (hlin.log hpos.ne').div_const θ
  refine ((hasDerivAt_id r).fun_sub hlog).congr_deriv ?_
  field_simp [hθ.ne', hpos.ne']
  ring

theorem strictMonoOn_sparsityPhi {θ : ℝ} (hθ : 0 < θ) :
    StrictMonoOn (sparsityPhi θ) (Set.Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  rw [sparsityPhi_apply, sparsityPhi_apply]
  have hr₁' : (0 : ℝ) ≤ r₁ := hr₁
  have hu₁ : 1 ≤ 1 + θ * r₁ := by linarith [mul_nonneg hθ.le hr₁']
  have hu₁_pos : 0 < 1 + θ * r₁ := by linarith
  have hu₂_pos : 0 < 1 + θ * r₂ := by linarith [mul_lt_mul_of_pos_left hlt hθ]
  have hratio_gt : 1 < (1 + θ * r₂) / (1 + θ * r₁) := by
    rw [one_lt_div hu₁_pos]; linarith [mul_lt_mul_of_pos_left hlt hθ]
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hu₂_pos hu₁_pos) hratio_gt.ne'
  rw [Real.log_div hu₂_pos.ne' hu₁_pos.ne'] at hlog
  have hbound : (1 + θ * r₂) / (1 + θ * r₁) - 1 ≤ θ * (r₂ - r₁) := by
    rw [div_sub_one hu₁_pos.ne', div_le_iff₀ hu₁_pos]
    nlinarith [mul_pos hθ (sub_pos.mpr hlt)]
  have hdiv : (Real.log (1 + θ * r₂) - Real.log (1 + θ * r₁)) / θ < r₂ - r₁ :=
    (div_lt_iff₀ hθ).mpr (by linarith [hlog.trans_le hbound])
  linarith [show Real.log (1 + θ * r₂) / θ - Real.log (1 + θ * r₁) / θ =
    (Real.log (1 + θ * r₂) - Real.log (1 + θ * r₁)) / θ by ring]

theorem convexOn_sparsityPhi {θ : ℝ} (hθ : 0 < θ) :
    ConvexOn ℝ (Set.Ici 0) (sparsityPhi θ) := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 0)
    (fun r hr ↦ (hasDerivAt_sparsityPhi hθ hr).continuousAt.continuousWithinAt)
    (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ hle ↦ ?_)
  · rw [interior_Ici] at hr
    exact (hasDerivAt_sparsityPhi hθ hr.le).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at hr₁ hr₂
    rw [(hasDerivAt_sparsityPhi hθ hr₁.le).deriv, (hasDerivAt_sparsityPhi hθ hr₂.le).deriv]
    have hp₁ : 0 < 1 + θ * r₁ := by linarith [mul_pos hθ hr₁]
    have hp₂ : 0 < 1 + θ * r₂ := by linarith [mul_pos hθ hr₂]
    rw [div_le_div_iff₀ hp₁ hp₂]
    nlinarith [hθ.le]

private lemma sparsityPhi_le_half_mul_sq {θ r : ℝ} (hθ : 0 < θ) (hr : 0 ≤ r) :
    sparsityPhi θ r ≤ (θ / 2) * r ^ 2 := by
  let f : ℝ → ℝ := fun x ↦ (θ / 2) * x ^ 2 - sparsityPhi θ x
  have hd (x : ℝ) (hx : 0 ≤ x) : HasDerivAt f (θ * x - θ * x / (1 + θ * x)) x :=
    (((hasDerivAt_id x).pow 2 |>.const_mul (θ / 2)).congr_deriv (by simp; ring)).fun_sub
      (hasDerivAt_sparsityPhi hθ hx)
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (interior_Ici (a := (0 : ℝ)) ▸ hx).le).differentiableAt
        |>.differentiableWithinAt)
      fun x hx ↦ by
        rw [interior_Ici] at hx
        rw [(hd x hx.le).deriv]
        have hp : 0 < 1 + θ * x := by linarith [mul_pos hθ hx]
        rw [show θ * x - θ * x / (1 + θ * x) = θ ^ 2 * x ^ 2 / (1 + θ * x) by
          field_simp [hp.ne']; ring]
        positivity
  have h0 : f 0 ≤ f r := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hr hr
  have hf0 : f 0 = 0 := by simp [f]
  dsimp only [f] at h0
  linarith

private lemma half_mul_sq_sub_third_cube_le_sparsityPhi {θ r : ℝ} (hθ : 0 < θ) (hr : 0 ≤ r) :
    (θ / 2) * r ^ 2 - (θ ^ 2 / 3) * r ^ 3 ≤ sparsityPhi θ r := by
  let f : ℝ → ℝ := fun x ↦ sparsityPhi θ x - ((θ / 2) * x ^ 2 - (θ ^ 2 / 3) * x ^ 3)
  have hd (x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt f (θ * x / (1 + θ * x) - (θ * x - θ ^ 2 * x ^ 2)) x :=
    (hasDerivAt_sparsityPhi hθ hx).fun_sub
      ((((hasDerivAt_id x).pow 2 |>.const_mul (θ / 2)).fun_sub
        ((hasDerivAt_id x).pow 3 |>.const_mul (θ ^ 2 / 3))).congr_deriv (by simp; ring))
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (interior_Ici (a := (0 : ℝ)) ▸ hx).le).differentiableAt
        |>.differentiableWithinAt)
      fun x hx ↦ by
        rw [interior_Ici] at hx
        rw [(hd x hx.le).deriv]
        have hp : 0 < 1 + θ * x := by linarith [mul_pos hθ hx]
        rw [show θ * x / (1 + θ * x) - (θ * x - θ ^ 2 * x ^ 2) =
            θ ^ 3 * x ^ 3 / (1 + θ * x) by field_simp [hp.ne']; ring]
        exact div_nonneg (mul_nonneg (pow_nonneg hθ.le 3) (pow_nonneg hx.le 3)) hp.le
  have h0 : f 0 ≤ f r := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hr hr
  have hf0 : f 0 = 0 := by simp [f]
  dsimp only [f] at h0
  linarith

theorem tendsto_sparsityPhi_zero_asymptotic {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun r ↦ sparsityPhi θ r / ((θ / 2) * r ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hlo : Tendsto (fun r : ℝ ↦ 1 - (2 * θ / 3) * r)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have ht : Tendsto (fun r : ℝ ↦ 1 - (2 * θ / 3) * r) (nhds 0)
        (nhds (1 - (2 * θ / 3) * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_id)
    simpa using ht.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hden : 0 < (θ / 2) * r ^ 2 := by have : 0 < r := hr; positivity
    rw [le_div_iff₀ hden]
    have h1 := half_mul_sq_sub_third_cube_le_sparsityPhi hθ (le_of_lt hr)
    nlinarith [show (1 - (2 * θ / 3) * r) * ((θ / 2) * r ^ 2) =
      (θ / 2) * r ^ 2 - (θ ^ 2 / 3) * r ^ 3 by ring]
  · filter_upwards [self_mem_nhdsWithin] with r hr
    have hden : 0 < (θ / 2) * r ^ 2 := by have : 0 < r := hr; positivity
    exact (div_le_one hden).mpr (sparsityPhi_le_half_mul_sq hθ (le_of_lt hr))

theorem tendsto_sparsityPhi_atTop_asymptotic {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun r ↦ sparsityPhi θ r / r) Filter.atTop (nhds 1) := by
  have harg : Tendsto (fun r : ℝ ↦ 1 + θ * r) Filter.atTop Filter.atTop :=
    tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop hθ)
  have hlog1 : Tendsto (fun r : ℝ ↦ Real.log (1 + θ * r) / (1 + θ * r))
      Filter.atTop (nhds 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto harg).tendsto_div_nhds_zero
  have hinv : Tendsto (fun r : ℝ ↦ (θ * r)⁻¹) Filter.atTop (nhds 0) :=
    (tendsto_id.const_mul_atTop hθ).inv_tendsto_atTop
  have hratio : Tendsto (fun r : ℝ ↦ (1 + θ * r) / (θ * r)) Filter.atTop (nhds 1) := by
    have h1 : Tendsto (fun r : ℝ ↦ (θ * r)⁻¹ + 1) Filter.atTop (nhds (0 + 1)) :=
      hinv.add tendsto_const_nhds
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hθr : θ * r ≠ 0 := (mul_pos hθ hr).ne'
    field_simp [hθr]
  have hlog_zero : Tendsto (fun r ↦ Real.log (1 + θ * r) / (θ * r))
      Filter.atTop (nhds 0) := by
    have hprod := hlog1.mul hratio
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hp : 1 + θ * r ≠ 0 := by positivity
    field_simp [hp]
  have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hlog_zero
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [sparsityPhi_apply]
  field_simp [hθ.ne', hr.ne']

/-- Group sparsity row penalty $\Phi(\mathbf{R}_b(n,:))$ on an arbitrary normed space. -/
noncomputable def sparsityRowPenalty {E : Type*} [NormedAddCommGroup E] (θ : ℝ) (u : E) : ℝ :=
  sparsityPhi θ ‖u‖

theorem sparsityRowPenalty_def {E : Type*} [NormedAddCommGroup E] (θ : ℝ) :
    sparsityRowPenalty (E := E) θ = fun u ↦ sparsityPhi θ ‖u‖ := by rfl

@[simp]
theorem sparsityRowPenalty_apply {E : Type*} [NormedAddCommGroup E] (θ : ℝ) (u : E) :
    sparsityRowPenalty θ u = sparsityPhi θ ‖u‖ := by rfl

theorem sparsityRowPenalty_nonneg {E : Type*} [NormedAddCommGroup E] {θ : ℝ} (hθ : 0 < θ)
    (u : E) : 0 ≤ sparsityRowPenalty θ u :=
  sparsityPhi_nonneg hθ (norm_nonneg u)

theorem convexOn_sparsityRowPenalty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {θ : ℝ} (hθ : 0 < θ) :
    ConvexOn ℝ Set.univ (sparsityRowPenalty (E := E) θ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [sparsityRowPenalty_apply, smul_eq_mul]
  have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hmono : sparsityPhi θ ‖a • x + b • y‖ ≤ sparsityPhi θ (a * ‖x‖ + b * ‖y‖) :=
    (strictMonoOn_sparsityPhi hθ).monotoneOn (norm_nonneg _)
      (add_nonneg (mul_nonneg ha (norm_nonneg _)) (mul_nonneg hb (norm_nonneg _))) htri
  exact hmono.trans ((convexOn_sparsityPhi hθ).2 (norm_nonneg x) (norm_nonneg y) ha hb hab)

theorem hasGradientAt_sparsityRowPenalty {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {θ : ℝ} (hθ : 0 < θ) (u : E) :
    HasGradientAt (sparsityRowPenalty θ) ((θ / (1 + θ * ‖u‖)) • u) u := by
  by_cases hu : u = 0
  · subst hu
    rw [norm_zero, mul_zero, add_zero, smul_zero, hasGradientAt_iff_isLittleO_nhds_zero]
    simp only [sparsityRowPenalty_apply, zero_add, norm_zero, sparsityPhi_zero, sub_zero,
      inner_zero_left]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : E) (by positivity : 0 < 2 * c / θ)] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    rw [Real.norm_of_nonneg (sparsityPhi_nonneg hθ (norm_nonneg h))]
    calc sparsityPhi θ ‖h‖ ≤ (θ / 2) * ‖h‖ ^ 2 := sparsityPhi_le_half_mul_sq hθ (norm_nonneg h)
      _ = ((θ / 2) * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := by
        gcongr
        have hh_le := (le_div_iff₀ hθ).mp hh.le
        linarith
  · have hnorm := TauCeti.hasFDerivAt_norm_of_ne hu
    have hphi := hasDerivAt_sparsityPhi hθ (norm_nonneg u)
    have hcomp : HasFDerivAt (fun y : E ↦ sparsityPhi θ ‖y‖)
        ((θ * ‖u‖ / (1 + θ * ‖u‖)) • (‖u‖⁻¹ • innerSL ℝ u)) u :=
      hphi.comp_hasFDerivAt u hnorm
    rw [sparsityRowPenalty_def, hasGradientAt_iff_hasFDerivAt]
    refine hcomp.congr_fderiv ?_
    ext v
    have hne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    have hp : 1 + θ * ‖u‖ ≠ 0 := by positivity
    simp only [smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left, smul_eq_mul]
    field_simp [hne, hp]

/-- Cooperative sparsity-promoting penalty $g(\boldsymbol{\gamma}_b)$ across all devices. -/
noncomputable def sparsityPenalty {ιB ιN : Type*} [Fintype ιN] (neighbors : ιB → Finset ιB)
    (θ : ℝ) (γ : ιB → EuclideanSpace ℝ ιN) (b : ιB) : ℝ :=
  ∑ n : ιN, sparsityRowPenalty θ (localRowVec neighbors γ b n)

theorem sparsityPenalty_def {ιB ιN : Type*} [Fintype ιN] (neighbors : ιB → Finset ιB)
    (θ : ℝ) :
    sparsityPenalty (ιN := ιN) neighbors θ =
      fun γ b ↦ ∑ n : ιN, sparsityRowPenalty θ (localRowVec neighbors γ b n) := by rfl

@[simp]
theorem sparsityPenalty_apply {ιB ιN : Type*} [Fintype ιN] (neighbors : ιB → Finset ιB)
    (θ : ℝ) (γ : ιB → EuclideanSpace ℝ ιN) (b : ιB) :
    sparsityPenalty neighbors θ γ b =
      ∑ n : ιN, sparsityRowPenalty θ (localRowVec neighbors γ b n) := by rfl

theorem sparsityPenalty_nonneg {ιB ιN : Type*} [Fintype ιN] (neighbors : ιB → Finset ιB)
    {θ : ℝ} (hθ : 0 < θ) (γ : ιB → EuclideanSpace ℝ ιN) (b : ιB) :
    0 ≤ sparsityPenalty neighbors θ γ b := by
  rw [sparsityPenalty_apply]
  exact Finset.sum_nonneg fun n _ ↦ sparsityRowPenalty_nonneg hθ _

private noncomputable def rowUpdateLinear {ιB ιN : Type*} [DecidableEq ιB] [Fintype ιN]
    (neighbors : ιB → Finset ιB) (b : ιB) (n : ιN) :
    EuclideanSpace ℝ ιN →L[ℝ] EuclideanSpace ℝ (neighbors b) :=
  let f : EuclideanSpace ℝ ιN →ₗ[ℝ] EuclideanSpace ℝ (neighbors b) :=
    { toFun := fun v ↦
        WithLp.toLp 2 (fun l : neighbors b ↦ if l.1 = b then v n else (0 : ℝ))
      map_add' := fun u v ↦ by ext l; by_cases h : l.1 = b <;> simp [h]
      map_smul' := fun r v ↦ by ext l; by_cases h : l.1 = b <;> simp [h] }
  let hbound : ∀ v : EuclideanSpace ℝ ιN, ‖f v‖ ≤ 1 * ‖v‖ := fun v ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, sq_abs]
    by_cases hb : b ∈ neighbors b
    · rw [Finset.sum_eq_single ⟨b, hb⟩]
      · simp only [↓reduceIte]
        exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (v k)) (Finset.mem_univ n)
      · intro l _ hl
        have hne : l.1 ≠ b := fun h ↦ hl (Subtype.ext h)
        simp [hne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · have hzero : ∀ l : neighbors b,
          ((WithLp.toLp 2 (fun l : neighbors b ↦ if l.1 = b then v n else (0 : ℝ)) :
            EuclideanSpace ℝ (neighbors b)) l) ^ 2 = 0 := fun l ↦ by
        have hne : l.1 ≠ b := fun h ↦ by
          have hmem := l.2
          rw [h] at hmem
          exact hb hmem
        simp [hne]
      simp only [hzero, Finset.sum_const_zero]
      exact Finset.sum_nonneg fun k _ ↦ sq_nonneg (v k)
  f.mkContinuous 1 hbound

private lemma rowUpdateLinear_apply {ιB ιN : Type*} [DecidableEq ιB] [Fintype ιN]
    (neighbors : ιB → Finset ιB) (b : ιB) (n : ιN)
    (v : EuclideanSpace ℝ ιN) (l : neighbors b) :
    rowUpdateLinear neighbors b n v l = if l.1 = b then v n else 0 := by
  simp only [rowUpdateLinear, LinearMap.mkContinuous_apply]
  rfl

private lemma localRowVec_update_eq_rowUpdateLinear {ιB ιN : Type*} [DecidableEq ιB] [Fintype ιN]
    (neighbors : ιB → Finset ιB) (γ : ιB → EuclideanSpace ℝ ιN) (b : ιB) (n : ιN)
    (v : EuclideanSpace ℝ ιN) :
    localRowVec neighbors (Function.update γ b v) b n =
      rowUpdateLinear neighbors b n v +
        WithLp.toLp 2 (fun l : neighbors b ↦ if l.1 = b then 0 else γ l.1 n) := by
  ext l
  by_cases hl : l.1 = b
  · simp [localRowVec_apply, rowUpdateLinear_apply, hl]
  · simp [localRowVec_apply, rowUpdateLinear_apply, hl]

theorem convexOn_sparsityPenalty_update {ιB ιN : Type*} [DecidableEq ιB] [Fintype ιN]
    (neighbors : ιB → Finset ιB) {θ : ℝ} (hθ : 0 < θ) (γ : ιB → EuclideanSpace ℝ ιN)
    (b : ιB) :
    ConvexOn ℝ Set.univ
      (fun u : EuclideanSpace ℝ ιN ↦ sparsityPenalty neighbors θ (Function.update γ b u) b) := by
  refine ⟨convex_univ, fun x _ y _ a b' ha hb' hab ↦ ?_⟩
  simp only [sparsityPenalty_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have haff : localRowVec neighbors (Function.update γ b (a • x + b' • y)) b n =
      a • localRowVec neighbors (Function.update γ b x) b n +
        b' • localRowVec neighbors (Function.update γ b y) b n := by
    rw [localRowVec_update_eq_rowUpdateLinear, localRowVec_update_eq_rowUpdateLinear,
      localRowVec_update_eq_rowUpdateLinear, map_add, map_smul, map_smul]
    set c : EuclideanSpace ℝ (neighbors b) :=
      WithLp.toLp 2 (fun l : neighbors b ↦ if l.1 = b then 0 else γ l.1 n)
    have hc : c = a • c + b' • c := by rw [← add_smul, hab, one_smul]
    conv_lhs => rw [hc]
    module
  rw [haff]
  exact (convexOn_sparsityRowPenalty hθ).2 (Set.mem_univ _) (Set.mem_univ _) ha hb' hab

theorem hasGradientAt_sparsityPenalty_update {ιB ιN : Type*} [DecidableEq ιB] [Fintype ιN]
    (neighbors : ιB → Finset ιB) {θ : ℝ} (hθ : 0 < θ) (γ : ιB → EuclideanSpace ℝ ιN)
    (b : ιB) (u : EuclideanSpace ℝ ιN) :
    HasGradientAt
      (fun v : EuclideanSpace ℝ ιN ↦ sparsityPenalty neighbors θ (Function.update γ b v) b)
      (WithLp.toLp 2 (fun n ↦ if b ∈ neighbors b then
        (θ / (1 + θ * ‖localRowVec neighbors (Function.update γ b u) b n‖)) * u n else 0)) u := by
  have hterm : ∀ n : ιN, HasFDerivAt
      (fun v : EuclideanSpace ℝ ιN ↦
        sparsityRowPenalty θ (localRowVec neighbors (Function.update γ b v) b n))
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (neighbors b))
        ((θ / (1 + θ * ‖localRowVec neighbors (Function.update γ b u) b n‖)) •
          localRowVec neighbors (Function.update γ b u) b n)).comp
        (rowUpdateLinear neighbors b n)) u := fun n ↦ by
    have hrow : HasFDerivAt
        (fun v ↦ localRowVec neighbors (Function.update γ b v) b n)
        (rowUpdateLinear neighbors b n) u :=
      ((rowUpdateLinear neighbors b n).hasFDerivAt.add_const _).congr_of_eventuallyEq
        (Eventually.of_forall (localRowVec_update_eq_rowUpdateLinear neighbors γ b n))
    exact (hasGradientAt_iff_hasFDerivAt.mp
      (hasGradientAt_sparsityRowPenalty hθ
        (localRowVec neighbors (Function.update γ b u) b n))).comp u hrow
  have hsum : HasFDerivAt
      (fun v ↦ sparsityPenalty neighbors θ (Function.update γ b v) b)
      (∑ n : ιN,
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (neighbors b))
          ((θ / (1 + θ * ‖localRowVec neighbors (Function.update γ b u) b n‖)) •
            localRowVec neighbors (Function.update γ b u) b n)).comp
          (rowUpdateLinear neighbors b n)) u :=
    (HasFDerivAt.sum fun n (_ : n ∈ Finset.univ) ↦ hterm n).congr_of_eventuallyEq
      (Eventually.of_forall fun v ↦ by simp [sparsityPenalty_apply])
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hsum.congr_fderiv ?_
  ext h
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    InnerProductSpace.toDual_apply_apply]
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  by_cases hb : b ∈ neighbors b
  · rw [Finset.sum_eq_single ⟨b, hb⟩]
    · simp only [hb, ↓reduceIte, rowUpdateLinear_apply, PiLp.smul_apply, smul_eq_mul,
        localRowVec_apply, Function.update_self]
    · intro l _ hl
      have hne : l.1 ≠ b := fun he ↦ hl (Subtype.ext he)
      simp [rowUpdateLinear_apply, hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · simp only [hb, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hne : l.1 ≠ b := fun he ↦ by
      have hmem := l.2
      rw [he] at hmem
      exact hb hmem
    simp [rowUpdateLinear_apply, hne]

end LocalParamAndSparsity

section SimilarityAndCombiner

/-- Pairwise $\ell_1$ similarity atom $\Psi_l(\mathbf{u} - \boldsymbol{\gamma}_l) =
\sum_{n=1}^N |u_n - \gamma_{l,n}|$. -/
noncomputable def similarityAtom {ιN : Type*} [Fintype ιN]
    (γl u : EuclideanSpace ℝ ιN) : ℝ :=
  ∑ n : ιN, |u n - γl n|

theorem similarityAtom_def {ιN : Type*} [Fintype ιN] (γl : EuclideanSpace ℝ ιN) :
    similarityAtom γl = fun u ↦ ∑ n : ιN, |u n - γl n| := by rfl

@[simp]
theorem similarityAtom_apply {ιN : Type*} [Fintype ιN] (γl u : EuclideanSpace ℝ ιN) :
    similarityAtom γl u = ∑ n : ιN, |u n - γl n| := by rfl

theorem similarityAtom_nonneg {ιN : Type*} [Fintype ιN] (γl u : EuclideanSpace ℝ ιN) :
    0 ≤ similarityAtom γl u := by
  rw [similarityAtom_apply]
  exact Finset.sum_nonneg fun n _ ↦ abs_nonneg _

theorem similarityAtom_self {ιN : Type*} [Fintype ιN] (γl : EuclideanSpace ℝ ιN) :
    similarityAtom γl γl = 0 := by
  simp [similarityAtom_apply]

theorem convexOn_similarityAtom {ιN : Type*} [Fintype ιN] (γl : EuclideanSpace ℝ ιN) :
    ConvexOn ℝ Set.univ (similarityAtom γl) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [similarityAtom_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have hsplit : (a • x + b • y) n - γl n = a * (x n - γl n) + b * (y n - γl n) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc a * x n + b * y n - γl n = a * x n + b * y n - (a + b) * γl n := by rw [hab, one_mul]
      _ = a * (x n - γl n) + b * (y n - γl n) := by ring
  rw [hsplit]
  calc |a * (x n - γl n) + b * (y n - γl n)| ≤ |a * (x n - γl n)| + |b * (y n - γl n)| :=
        abs_add_le _ _
    _ = a * |x n - γl n| + b * |y n - γl n| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

theorem continuous_similarityAtom {ιN : Type*} [Fintype ιN] (γl : EuclideanSpace ℝ ιN) :
    Continuous (similarityAtom γl) := by
  rw [similarityAtom_def]
  exact continuous_finsetSum Finset.univ fun n _ ↦
    continuous_abs.comp ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) n).sub continuous_const)

/-- Neighborhood similarity penalty $\Psi(\boldsymbol{\gamma}_b) =
\sum_{l \in \mathcal{N}_b} c_{lb} \Psi_l(\boldsymbol{\gamma}_b - \boldsymbol{\gamma}_l)$. -/
noncomputable def similarityPenalty {ιB ιN : Type*} [Fintype ιN]
    (neighbors : ιB → Finset ιB) (c : ιB → ιB → ℝ) (γ : ιB → EuclideanSpace ℝ ιN)
    (b : ιB) : ℝ :=
  ∑ l ∈ neighbors b, c l b * similarityAtom (γ l) (γ b)

theorem similarityPenalty_def {ιB ιN : Type*} [Fintype ιN]
    (neighbors : ιB → Finset ιB) (c : ιB → ιB → ℝ) :
    similarityPenalty (ιN := ιN) neighbors c =
      fun γ b ↦ ∑ l ∈ neighbors b, c l b * similarityAtom (γ l) (γ b) := by rfl

@[simp]
theorem similarityPenalty_apply {ιB ιN : Type*} [Fintype ιN]
    (neighbors : ιB → Finset ιB) (c : ιB → ιB → ℝ) (γ : ιB → EuclideanSpace ℝ ιN)
    (b : ιB) :
    similarityPenalty neighbors c γ b =
      ∑ l ∈ neighbors b, c l b * similarityAtom (γ l) (γ b) := by rfl

theorem similarityPenalty_nonneg {ιB ιN : Type*} [Fintype ιN]
    (neighbors : ιB → Finset ιB) (c : ιB → ιB → ℝ) (γ : ιB → EuclideanSpace ℝ ιN) (b : ιB)
    (hc : ∀ l ∈ neighbors b, 0 ≤ c l b) :
    0 ≤ similarityPenalty neighbors c γ b := by
  rw [similarityPenalty_apply]
  exact Finset.sum_nonneg fun l hl ↦ mul_nonneg (hc l hl) (similarityAtom_nonneg _ _)

theorem convexOn_similarityPenalty_update {ιB ιN : Type*} [DecidableEq ιB] [Fintype ιN]
    (neighbors : ιB → Finset ιB) (c : ιB → ιB → ℝ) (γ : ιB → EuclideanSpace ℝ ιN) (b : ιB)
    (hc : ∀ l ∈ neighbors b, 0 ≤ c l b) :
    ConvexOn ℝ Set.univ (fun u : EuclideanSpace ℝ ιN ↦
      similarityPenalty neighbors c (Function.update γ b u) b) := by
  refine ⟨convex_univ, fun x _ y _ a b' ha hb' hab ↦ ?_⟩
  simp only [similarityPenalty_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l hl ↦ ?_
  by_cases hlb : l = b
  · subst hlb; simp
  · simp only [Function.update_self, Function.update_of_ne hlb]
    have hconv := (convexOn_similarityAtom (γ l)).2 (Set.mem_univ x) (Set.mem_univ y) ha hb' hab
    simp only [smul_eq_mul] at hconv
    calc c l b * similarityAtom (γ l) (a • x + b' • y)
        ≤ c l b * (a * similarityAtom (γ l) x + b' * similarityAtom (γ l) y) :=
          mul_le_mul_of_nonneg_left hconv (hc l hl)
      _ = a * (c l b * similarityAtom (γ l) x) + b' * (c l b * similarityAtom (γ l) y) := by
          ring

/-- Adaptive distance-based combiner weights $c_{lb}^t$ from `(28)` (,
`Final.tex:252-258`). -/
noncomputable def adaptiveCombiner {ιB ιN : Type*} [DecidableEq ιB] [Fintype ιN]
    (neighborsExcl : ιB → Finset ιB) (ρ : ℝ)
    (γ : ιB → EuclideanSpace ℝ ιN) (l b : ιB) : ℝ :=
  if l ∈ neighborsExcl b then
    2 / ((neighborsExcl b).card : ℝ) * (1 + Real.exp (ρ * ‖γ b - γ l‖))⁻¹
  else if l = b then
    1 - ∑ k ∈ neighborsExcl b,
      2 / ((neighborsExcl b).card : ℝ) * (1 + Real.exp (ρ * ‖γ b - γ k‖))⁻¹
  else 0

theorem adaptiveCombiner_def {ιB ιN : Type*} [DecidableEq ιB] [Fintype ιN]
    (neighborsExcl : ιB → Finset ιB) (ρ : ℝ) (γ : ιB → EuclideanSpace ℝ ιN) :
    adaptiveCombiner neighborsExcl ρ γ = fun l b ↦
      if l ∈ neighborsExcl b then
        2 / ((neighborsExcl b).card : ℝ) * (1 + Real.exp (ρ * ‖γ b - γ l‖))⁻¹
      else if l = b then
        1 - ∑ k ∈ neighborsExcl b,
          2 / ((neighborsExcl b).card : ℝ) * (1 + Real.exp (ρ * ‖γ b - γ k‖))⁻¹
      else 0 := by rfl

@[simp]
theorem adaptiveCombiner_apply {ιB ιN : Type*} [DecidableEq ιB] [Fintype ιN]
    (neighborsExcl : ιB → Finset ιB) (ρ : ℝ) (γ : ιB → EuclideanSpace ℝ ιN)
    (l b : ιB) :
    adaptiveCombiner neighborsExcl ρ γ l b =
      if l ∈ neighborsExcl b then
        2 / ((neighborsExcl b).card : ℝ) * (1 + Real.exp (ρ * ‖γ b - γ l‖))⁻¹
      else if l = b then
        1 - ∑ k ∈ neighborsExcl b,
          2 / ((neighborsExcl b).card : ℝ) * (1 + Real.exp (ρ * ‖γ b - γ k‖))⁻¹
      else 0 := by rfl

theorem adaptiveCombiner_nonneg {ιB ιN : Type*} [DecidableEq ιB] [Fintype ιN]
    (neighborsExcl : ιB → Finset ιB) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (γ : ιB → EuclideanSpace ℝ ιN) (l b : ιB) :
    0 ≤ adaptiveCombiner neighborsExcl ρ γ l b := by
  rw [adaptiveCombiner_apply]
  split_ifs with hl hlb
  · positivity
  · by_cases hcard : (neighborsExcl b).card = 0
    · rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty, sub_zero]
      exact zero_le_one
    · have hm : (0 : ℝ) < (neighborsExcl b).card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
      have hterm : ∀ k ∈ neighborsExcl b,
          2 / ((neighborsExcl b).card : ℝ) * (1 + Real.exp (ρ * ‖γ b - γ k‖))⁻¹ ≤
            1 / ((neighborsExcl b).card : ℝ) := fun k _ ↦ by
        have hexp : 1 ≤ Real.exp (ρ * ‖γ b - γ k‖) :=
          Real.one_le_exp (mul_nonneg hρ (norm_nonneg _))
        have hinv : (1 + Real.exp (ρ * ‖γ b - γ k‖))⁻¹ ≤ 2⁻¹ :=
          inv_anti₀ zero_lt_two (by linarith)
        calc 2 / ((neighborsExcl b).card : ℝ) * (1 + Real.exp (ρ * ‖γ b - γ k‖))⁻¹
            ≤ 2 / ((neighborsExcl b).card : ℝ) * 2⁻¹ :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = 1 / ((neighborsExcl b).card : ℝ) := by field_simp [hm.ne']
      have hsum : ∑ k ∈ neighborsExcl b,
          2 / ((neighborsExcl b).card : ℝ) * (1 + Real.exp (ρ * ‖γ b - γ k‖))⁻¹ ≤ 1 :=
        (Finset.sum_le_sum hterm).trans_eq (by simp [hm.ne'])
      linarith
  · exact le_rfl

theorem sum_adaptiveCombiner_eq_one {ιB ιN : Type*} [DecidableEq ιB] [Fintype ιN]
    (neighborsExcl neighbors : ιB → Finset ιB) (ρ : ℝ) (γ : ιB → EuclideanSpace ℝ ιN)
    {b : ιB} (hb : b ∈ neighbors b) (hExcl : neighborsExcl b = (neighbors b).erase b) :
    ∑ l ∈ neighbors b, adaptiveCombiner neighborsExcl ρ γ l b = 1 := by
  rw [← Finset.add_sum_erase (neighbors b) _ hb, ← hExcl]
  have hb_not : b ∉ neighborsExcl b := by rw [hExcl]; exact Finset.notMem_erase b (neighbors b)
  rw [adaptiveCombiner_apply, ite_eq_right_iff.mpr fun h ↦ (hb_not h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  have hsum : ∑ l ∈ neighborsExcl b, adaptiveCombiner neighborsExcl ρ γ l b =
      ∑ k ∈ neighborsExcl b,
        2 / ((neighborsExcl b).card : ℝ) * (1 + Real.exp (ρ * ‖γ b - γ k‖))⁻¹ := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [adaptiveCombiner_apply, ite_eq_left_iff.mpr fun h ↦ (h hl).elim]
  rw [hsum]
  ring

theorem adaptiveCombiner_antitone_dist {ιB ιN : Type*} [DecidableEq ιB] [Fintype ιN]
    (neighborsExcl : ιB → Finset ιB) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {γ₁ γ₂ : ιB → EuclideanSpace ℝ ιN} {l b : ιB} (hl : l ∈ neighborsExcl b)
    (hdist : ‖γ₁ b - γ₁ l‖ ≤ ‖γ₂ b - γ₂ l‖) :
    adaptiveCombiner neighborsExcl ρ γ₂ l b ≤
      adaptiveCombiner neighborsExcl ρ γ₁ l b := by
  rw [adaptiveCombiner_apply, adaptiveCombiner_apply,
    ite_eq_left_iff.mpr fun h ↦ (h hl).elim, ite_eq_left_iff.mpr fun h ↦ (h hl).elim]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hexp : Real.exp (ρ * ‖γ₁ b - γ₁ l‖) ≤ Real.exp (ρ * ‖γ₂ b - γ₂ l‖) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hdist hρ)
  exact inv_anti₀ (by positivity : 0 < 1 + Real.exp (ρ * ‖γ₁ b - γ₁ l‖)) (by linarith)

theorem adaptiveCombiner_eq_zero_of_notMem {ιB ιN : Type*} [DecidableEq ιB] [Fintype ιN]
    (neighborsExcl neighbors : ιB → Finset ιB) (ρ : ℝ) (γ : ιB → EuclideanSpace ℝ ιN)
    {l b : ιB} (hb : b ∈ neighbors b) (hExcl : neighborsExcl b = (neighbors b).erase b)
    (hl : l ∉ neighbors b) :
    adaptiveCombiner neighborsExcl ρ γ l b = 0 := by
  have hl_ne : l ≠ b := fun h ↦ hl (h ▸ hb)
  have hl_excl : l ∉ neighborsExcl b := by
    rw [hExcl, Finset.mem_erase]
    exact fun h ↦ hl h.2
  simp [adaptiveCombiner_apply, hl_excl, hl_ne]

end SimilarityAndCombiner

section LocalCostAndMinimizer

/-- Regularized local cost function $F(\boldsymbol{\gamma}_b) = f(\boldsymbol{\gamma}_b) +
\beta g(\boldsymbol{\gamma}_b) + \tau \Psi(\boldsymbol{\gamma}_b)$ at AP $b$. -/
noncomputable def localCost {ιB ιL ιN : Type*} [Fintype ιL] [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) (σ : ℝ) (SigmaHat : Matrix ιL ιL ℂ)
    (neighbors : ιB → Finset ιB) (c : ιB → ιB → ℝ) (θ β τ : ℝ)
    (γ : ιB → EuclideanSpace ℝ ιN) (b : ιB) : ℝ :=
  mlCost S σ SigmaHat (γ b) + β * sparsityPenalty neighbors θ γ b +
    τ * similarityPenalty neighbors c γ b

theorem localCost_def {ιB ιL ιN : Type*} [Fintype ιL] [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) (σ : ℝ) (SigmaHat : Matrix ιL ιL ℂ)
    (neighbors : ιB → Finset ιB) (c : ιB → ιB → ℝ) (θ β τ : ℝ) :
    localCost S σ SigmaHat neighbors c θ β τ = fun γ b ↦
      mlCost S σ SigmaHat (γ b) + β * sparsityPenalty neighbors θ γ b +
        τ * similarityPenalty neighbors c γ b := by rfl

@[simp]
theorem localCost_apply {ιB ιL ιN : Type*} [Fintype ιL] [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) (σ : ℝ) (SigmaHat : Matrix ιL ιL ℂ)
    (neighbors : ιB → Finset ιB) (c : ιB → ιB → ℝ) (θ β τ : ℝ)
    (γ : ιB → EuclideanSpace ℝ ιN) (b : ιB) :
    localCost S σ SigmaHat neighbors c θ β τ γ b =
      mlCost S σ SigmaHat (γ b) + β * sparsityPenalty neighbors θ γ b +
        τ * similarityPenalty neighbors c γ b := by rfl

private lemma posSemidef_trace_re_nonneg {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) : 0 ≤ M.trace.re := by
  rw [Matrix.trace, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ ↦ (Complex.nonneg_iff.mp (hM.diag_nonneg (i := i))).1

private lemma eigenvalues_smul_one_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : ((c : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian) (i : ι) :
    hc.eigenvalues i = c := by
  have hv := hc.mulVec_eigenvectorBasis i
  rw [Matrix.smul_mulVec, Matrix.one_mulVec] at hv
  have hne : (hc.eigenvectorBasis i).ofLp ≠ 0 := fun h0 ↦ by
    have hnorm := hc.eigenvectorBasis.norm_eq_one i
    rw [show hc.eigenvectorBasis i = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have hvj := congr_fun hv j
  simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul] at hvj
  exact Complex.ofReal_inj.mp (mul_right_cancel₀ hj hvj).symm

theorem mlCost_ge_card_mul_log_sq {ιL ιN : Type*} [Fintype ιL] [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) {σ : ℝ} (hσ : σ ≠ 0) {SigmaHat : Matrix ιL ιL ℂ}
    (hHat : SigmaHat.PosSemidef) {u : EuclideanSpace ℝ ιN} (hγ : ∀ n, 0 ≤ u n) :
    (Fintype.card ιL : ℝ) * Real.log (σ ^ 2) ≤ mlCost S σ SigmaHat u := by
  rw [mlCost_def]
  rcases isEmpty_or_nonempty ιL with hEmpty | hNonempty
  · simp [Fintype.card_eq_zero, Matrix.det_isEmpty, Matrix.trace]
  · have hCov_pd := modelCov_posDef S hσ hγ
    have htr_nonneg : 0 ≤ ((modelCov S σ u)⁻¹ * SigmaHat).trace.re := by
      have hR_herm : (CFC.sqrt SigmaHat).IsHermitian :=
        (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg SigmaHat)).isHermitian
      have hM_psd : (CFC.sqrt SigmaHat * (modelCov S σ u)⁻¹ * CFC.sqrt SigmaHat).PosSemidef := by
        have h := hCov_pd.inv.posSemidef.mul_mul_conjTranspose_same (CFC.sqrt SigmaHat)
        rwa [hR_herm.eq] at h
      rw [← hHat.trace_sqrt_mul_mul_sqrt (modelCov S σ u)⁻¹]
      exact posSemidef_trace_re_nonneg hM_psd
    have hD_psd : (Matrix.diagonal (fun n ↦ (u n : ℂ))).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun n ↦ RCLike.ofReal_nonneg.mpr (hγ n)
    have hA_psd : (S * Matrix.diagonal (fun n ↦ (u n : ℂ)) * Sᴴ).PosSemidef :=
      hD_psd.mul_mul_conjTranspose_same S
    have hB_herm : (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix ιL ιL ℂ)).IsHermitian :=
      IsSelfAdjoint.smul (by rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal])
        Matrix.isHermitian_one
    have hB_min : hB_herm.minEigenvalue = σ ^ 2 := by
      obtain ⟨i, hi⟩ := hB_herm.isLeast_range_eigenvalues_minEigenvalue.1
      exact hi.symm.trans (eigenvalues_smul_one_eq hB_herm i)
    have hA_min : 0 ≤ hA_psd.isHermitian.minEigenvalue :=
      hA_psd.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hA_psd
    have hsum_herm := hA_psd.isHermitian.add hB_herm
    have hmin_ge : σ ^ 2 ≤ hCov_pd.isHermitian.minEigenvalue := by
      have h1 : σ ^ 2 ≤ hsum_herm.minEigenvalue := by
        linarith [hA_psd.isHermitian.le_minEigenvalue_add hB_herm]
      rwa [hsum_herm.minEigenvalue_congr (modelCov_def S σ u).symm hCov_pd.isHermitian] at h1
    have hdet_eq : (modelCov S σ u).det.re = ∏ i : ιL, hCov_pd.isHermitian.eigenvalues i := by
      rw [hCov_pd.isHermitian.det_eq_prod_eigenvalues]
      simp [← Complex.ofReal_prod]
    have hσ_pos : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
    have hprod_le : (σ ^ 2) ^ Fintype.card ιL ≤ (modelCov S σ u).det.re := by
      rw [hdet_eq, show (σ ^ 2) ^ Fintype.card ιL = ∏ _i : ιL, σ ^ 2 by simp]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ hσ_pos.le)
        fun i _ ↦ hmin_ge.trans (hCov_pd.isHermitian.minEigenvalue_le_eigenvalues i)
    have hlog_le : (Fintype.card ιL : ℝ) * Real.log (σ ^ 2) ≤
        Real.log (modelCov S σ u).det.re := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos hσ_pos _) hprod_le
    linarith

private lemma continuousOn_mlCost_nonneg {ιL ιN : Type*} [Fintype ιL] [Fintype ιN]
    [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) {σ : ℝ} (hσ : σ ≠ 0) (SigmaHat : Matrix ιL ιL ℂ) :
    ContinuousOn (mlCost S σ SigmaHat) {u : EuclideanSpace ℝ ιN | ∀ n, 0 ≤ u n} := by
  have hcov : Continuous (fun u : EuclideanSpace ℝ ιN ↦ modelCov S σ u) := by
    refine continuous_matrix fun i j ↦ ?_
    have heq : (fun u : EuclideanSpace ℝ ιN ↦ modelCov S σ u i j) =
        fun u ↦ (∑ n : ιN, S i n * (u n : ℂ) * star (S j n)) +
          if i = j then ((σ ^ 2 : ℝ) : ℂ) else 0 := by
      ext u
      rw [modelCov_def, Matrix.add_apply, Matrix.mul_apply]
      congr 1
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        simp [Matrix.mul_diagonal, Matrix.conjTranspose_apply, mul_assoc]
      · by_cases hij : i = j <;> simp [hij]
    rw [heq]
    exact (continuous_finsetSum Finset.univ fun n _ ↦
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) n))).mul continuous_const).add continuous_const
  have hdet : Continuous (fun u : EuclideanSpace ℝ ιN ↦ (modelCov S σ u).det) := hcov.matrix_det
  have hlog : ContinuousOn (fun u : EuclideanSpace ℝ ιN ↦ Real.log (modelCov S σ u).det.re)
      {u | ∀ n, 0 ≤ u n} := fun u hu ↦
    ((Complex.continuous_re.comp hdet).continuousAt.log
      (modelCov_det_re_pos S hσ hu).ne').continuousWithinAt
  have hinv : ContinuousOn (fun u : EuclideanSpace ℝ ιN ↦ (modelCov S σ u)⁻¹)
      {u | ∀ n, 0 ≤ u n} := fun u hu ↦ by
    have hdet_ne : (modelCov S σ u).det ≠ 0 := fun h0 ↦
      (modelCov_det_re_pos S hσ hu).ne' (by rw [h0, Complex.zero_re])
    have hrinv : ContinuousAt Ring.inverse (modelCov S σ u).det :=
      (continuousAt_inv₀ hdet_ne).congr
        (Eventually.of_forall fun z ↦ congr_fun Ring.inverse_eq_inv'.symm z)
    exact ((continuousAt_matrix_inv (modelCov S σ u) hrinv).comp
      hcov.continuousAt).continuousWithinAt
  have htr : ContinuousOn (fun u : EuclideanSpace ℝ ιN ↦ ((modelCov S σ u)⁻¹ * SigmaHat).trace.re)
      {u | ∀ n, 0 ≤ u n} := fun u hu ↦
    (Complex.continuous_re.comp
      continuous_id.matrix_trace).continuousAt.comp_continuousWithinAt
      ((hinv u hu).mul continuousWithinAt_const)
  refine (hlog.add htr).congr fun u _ ↦ ?_
  rw [mlCost_def]; rfl

theorem exists_globalMin_localCost_nonneg {ιB ιL ιN : Type*} [DecidableEq ιB]
    [Fintype ιL] [Fintype ιN] [DecidableEq ιL] [DecidableEq ιN]
    (S : Matrix ιL ιN ℂ) {σ : ℝ} (hσ : σ ≠ 0) {SigmaHat : Matrix ιL ιL ℂ}
    (hHat : SigmaHat.PosSemidef) (neighbors : ιB → Finset ιB) (c : ιB → ιB → ℝ)
    {θ β τ : ℝ} (hθ : 0 < θ) (hβ : 0 < β) (hτ : 0 ≤ τ)
    (γ : ιB → EuclideanSpace ℝ ιN) (b : ιB)
    (hb : b ∈ neighbors b) (hc : ∀ l ∈ neighbors b, 0 ≤ c l b) :
    ∃ uStar : EuclideanSpace ℝ ιN, (∀ n, 0 ≤ uStar n) ∧
      ∀ u : EuclideanSpace ℝ ιN, (∀ n, 0 ≤ u n) →
        localCost S σ SigmaHat neighbors c θ β τ (Function.update γ b uStar) b ≤
          localCost S σ SigmaHat neighbors c θ β τ (Function.update γ b u) b := by
  let D : Set (EuclideanSpace ℝ ιN) := {u | ∀ n, 0 ≤ u n}
  let J : EuclideanSpace ℝ ιN → ℝ :=
    fun u ↦ localCost S σ SigmaHat neighbors c θ β τ (Function.update γ b u) b
  have hJ_cont : ContinuousOn J D := by
    have h1 : ContinuousOn (mlCost S σ SigmaHat) D := continuousOn_mlCost_nonneg S hσ SigmaHat
    have h2 : Continuous (fun u : EuclideanSpace ℝ ιN ↦
        β * sparsityPenalty neighbors θ (Function.update γ b u) b) := by
      simp only [sparsityPenalty_apply]
      refine continuous_const.mul (continuous_finsetSum Finset.univ fun n _ ↦ ?_)
      have heq : (fun u : EuclideanSpace ℝ ιN ↦
          sparsityRowPenalty θ (localRowVec neighbors (Function.update γ b u) b n)) =
          fun u ↦ sparsityPhi θ ‖rowUpdateLinear neighbors b n u +
            WithLp.toLp 2 (fun l : neighbors b ↦ if l.1 = b then 0 else γ l.1 n)‖ := by
        ext u; rw [sparsityRowPenalty_apply, localRowVec_update_eq_rowUpdateLinear]
      rw [heq]
      let g : EuclideanSpace ℝ ιN → ℝ := fun u ↦
        ‖rowUpdateLinear neighbors b n u +
          WithLp.toLp 2 (fun l : neighbors b ↦ if l.1 = b then 0 else γ l.1 n)‖
      have hcont_norm : Continuous g :=
        continuous_norm.comp ((rowUpdateLinear neighbors b n).continuous.add continuous_const)
      have hphi_cont : ∀ r : ℝ, 0 ≤ r → ContinuousAt (sparsityPhi θ) r := fun r hr ↦
        (hasDerivAt_sparsityPhi hθ hr).continuousAt
      exact continuous_iff_continuousAt.mpr fun u ↦
        (hphi_cont (g u) (norm_nonneg _)).comp hcont_norm.continuousAt
    have h3 : Continuous (fun u : EuclideanSpace ℝ ιN ↦
        τ * similarityPenalty neighbors c (Function.update γ b u) b) := by
      simp only [similarityPenalty_apply]
      refine continuous_const.mul (continuous_finsetSum (neighbors b) fun l _ ↦ ?_)
      by_cases hlb : l = b
      · subst hlb
        simpa [Function.update_self, similarityAtom_self] using
          (continuous_const : Continuous fun _ : EuclideanSpace ℝ ιN ↦ (0 : ℝ))
      · simp only [Function.update_self, Function.update_of_ne hlb]
        exact continuous_const.mul (continuous_similarityAtom (γ l))
    refine ((h1.add h2.continuousOn).add h3.continuousOn).congr fun u _ ↦ ?_
    simp [J, localCost_apply]
  let C₀ : ℝ := (Fintype.card ιL : ℝ) * Real.log (σ ^ 2)
  let C₁ : ℝ := (Real.log 2 - 1 / 2) / θ
  let R : ℝ := max 1 (2 / β * (J 0 - C₀ + β * (Fintype.card ιN : ℝ) * C₁) + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let K : Set (EuclideanSpace ℝ ιN) := D ∩ Metric.closedBall 0 R
  have hD_closed : IsClosed D := by
    rw [show D = ⋂ n : ιN, {u : EuclideanSpace ℝ ιN | 0 ≤ u n} by ext u; simp [D]]
    exact isClosed_iInter fun n ↦
      isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) n)
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ ιN) R).inter_left hD_closed
  have h0_mem : (0 : EuclideanSpace ℝ ιN) ∈ K :=
    ⟨fun _ ↦ le_rfl, Metric.mem_closedBall_self hR_pos.le⟩
  obtain ⟨uStar, huStar_mem, huStar_min⟩ :=
    hK_compact.exists_isMinOn ⟨0, h0_mem⟩ (hJ_cont.mono Set.inter_subset_left)
  refine ⟨uStar, huStar_mem.1, fun u hu ↦ ?_⟩
  by_cases hu_ball : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ιN) R
  · exact huStar_min ⟨hu, hu_ball⟩
  · have hnorm_gt : R < ‖u‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hu_ball
    have hJ_uStar_le_0 : J uStar ≤ J 0 := huStar_min h0_mem
    have hml : C₀ ≤ mlCost S σ SigmaHat u := mlCost_ge_card_mul_log_sq S hσ hHat hu
    have hsim : 0 ≤ τ * similarityPenalty neighbors c (Function.update γ b u) b :=
      mul_nonneg hτ (similarityPenalty_nonneg neighbors c _ b hc)
    have hphi_lb : ∀ r : ℝ, 0 ≤ r → r / 2 - C₁ ≤ sparsityPhi θ r := fun r _ ↦ by
      rw [sparsityPhi_apply]
      have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 + θ * r) / 2)
      rw [Real.log_div (by positivity) two_ne_zero] at hlog
      have hmul : θ * C₁ = Real.log 2 - 1 / 2 := by dsimp only [C₁]; field_simp [hθ.ne']
      have hdiv : Real.log (1 + θ * r) / θ ≤ r / 2 + C₁ := (div_le_iff₀ hθ).mpr (by linarith)
      linarith
    have hnorm_le_sum : ‖u‖ ≤ ∑ n : ιN, u n := by
      have hsq : ‖u‖ ^ 2 ≤ (∑ n : ιN, u n) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun n _ ↦ hu n
      exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun n _ ↦ hu n)
    have hsp_lb : (1 / 2 : ℝ) * ‖u‖ - (Fintype.card ιN : ℝ) * C₁ ≤
        sparsityPenalty neighbors θ (Function.update γ b u) b := by
      rw [sparsityPenalty_apply]
      have hterm : ∀ n : ιN, u n / 2 - C₁ ≤
          sparsityRowPenalty θ (localRowVec neighbors (Function.update γ b u) b n) := fun n ↦ by
        rw [sparsityRowPenalty_apply]
        have hu_le_row : u n ≤ ‖localRowVec neighbors (Function.update γ b u) b n‖ := by
          simpa [localRowVec_apply, Function.update_self, Real.norm_eq_abs,
            abs_of_nonneg (hu n)] using
            PiLp.norm_apply_le (localRowVec neighbors (Function.update γ b u) b n) ⟨b, hb⟩
        exact (hphi_lb (u n) (hu n)).trans
          ((strictMonoOn_sparsityPhi hθ).monotoneOn (hu n) (norm_nonneg _) hu_le_row)
      have hsum_lb := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) ↦ hterm n
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.sum_div] at hsum_lb
      linarith
    have hJu_gt : J 0 < J u := by
      have hR_ge : 2 / β * (J 0 - C₀ + β * (Fintype.card ιN : ℝ) * C₁) + 1 ≤ R :=
        le_max_right _ _
      have hβ_pos : 0 < β / 2 := by positivity
      have hmul : (β / 2) * R < (β / 2) * ‖u‖ := mul_lt_mul_of_pos_left hnorm_gt hβ_pos
      have hcalc : (β / 2) * (2 / β * (J 0 - C₀ + β * (Fintype.card ιN : ℝ) * C₁) + 1) =
          J 0 - C₀ + β * (Fintype.card ιN : ℝ) * C₁ + β / 2 := by
        field_simp [hβ.ne']
      have hJ_eq : J u = mlCost S σ SigmaHat u +
          β * sparsityPenalty neighbors θ (Function.update γ b u) b +
          τ * similarityPenalty neighbors c (Function.update γ b u) b := by
        simp [J, localCost_apply]
      nlinarith [mul_le_mul_of_nonneg_left hR_ge hβ_pos.le]
    exact hJ_uStar_le_0.trans hJu_gt.le

end LocalCostAndMinimizer

section ProximalAndSoftThreshold

theorem proximalOp_eq_proximalMap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → EReal}
    (hφ : VariationalAnalysis.IsProperPotential φ)
    (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ)
    {α : ℝ≥0} (hα : 0 < α) (x : H) :
    VariationalAnalysis.proximalOp φ α x = TauCeti.proximalMap φ α x := by
  have h1 := VariationalAnalysis.proximalOp_mem_moreauYosidaResolvent hφ hconv hlsc hα x
  have hφ' : TauCeti.IsProper φ := TauCeti.isProper_iff.mpr ⟨hφ.ne_bot, hφ.exists_ne_top⟩
  have h2 := TauCeti.proximalMap_mem_moreauYosidaResolvent hφ' hconv hlsc hα x
  exact VariationalAnalysis.subsingleton_moreauYosidaResolvent hα hφ.ne_bot hconv
    hφ.exists_ne_top x h1 h2

theorem proximalOp_subgradient_mem_subdiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → EReal}
    (hφ : VariationalAnalysis.IsProperPotential φ)
    (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ)
    {α : ℝ≥0} (hα : 0 < α) (x : H) :
    (α : ℝ)⁻¹ • (x - VariationalAnalysis.proximalOp φ α x) ∈
      TauCeti.subdifferential (innerₗ H) φ (VariationalAnalysis.proximalOp φ α x) :=
  VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential hφ hconv hlsc hα x

theorem proximalOp_subgradient_shift_mem_subdiff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → EReal}
    (hφ : VariationalAnalysis.IsProperPotential φ)
    (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ)
    {α : ℝ≥0} (hα : 0 < α) (z v : H) :
    v + (α : ℝ)⁻¹ • (z - VariationalAnalysis.proximalOp φ α (z + (α : ℝ) • v)) ∈
      TauCeti.subdifferential (innerₗ H) φ
        (VariationalAnalysis.proximalOp φ α (z + (α : ℝ) • v)) := by
  have h := proximalOp_subgradient_mem_subdiff hφ hconv hlsc hα (z + (α : ℝ) • v)
  have hα_ne : (α : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hα).ne'
  have hid : (α : ℝ)⁻¹ • (z + (α : ℝ) • v -
        VariationalAnalysis.proximalOp φ α (z + (α : ℝ) • v)) =
      v + (α : ℝ)⁻¹ • (z - VariationalAnalysis.proximalOp φ α (z + (α : ℝ) • v)) := by
    rw [show z + (α : ℝ) • v - VariationalAnalysis.proximalOp φ α (z + (α : ℝ) • v) =
        (α : ℝ) • v + (z - VariationalAnalysis.proximalOp φ α (z + (α : ℝ) • v)) by abel,
      smul_add, smul_smul, inv_mul_cancel₀ hα_ne, one_smul]
  rwa [hid] at h

theorem proximalOp_firm_nonexpansive_ineq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {φ : H → EReal}
    (hφ : VariationalAnalysis.IsProperPotential φ)
    (hconv : Convex ℝ {q : H × ℝ | φ q.1 ≤ q.2}) (hlsc : LowerSemicontinuous φ)
    {α : ℝ≥0} (hα : 0 < α) (x y : H) :
    ‖VariationalAnalysis.proximalOp φ α x - VariationalAnalysis.proximalOp φ α y‖ ^ 2 +
      ‖(x - VariationalAnalysis.proximalOp φ α x) -
        (y - VariationalAnalysis.proximalOp φ α y)‖ ^ 2 ≤
      ‖x - y‖ ^ 2 := by
  have hφ' : TauCeti.IsProper φ := TauCeti.isProper_iff.mpr ⟨hφ.ne_bot, hφ.exists_ne_top⟩
  rw [proximalOp_eq_proximalMap hφ hconv hlsc hα x,
    proximalOp_eq_proximalMap hφ hconv hlsc hα y]
  exact TauCeti.norm_proximalMap_sub_sq_add_norm_sub_sq_le hφ' hconv hlsc hα x y

/-- Coordinatewise soft-thresholding operator centered at `c` with threshold `α`. -/
noncomputable def softThreshold (α c y : ℝ) : ℝ :=
  c + Real.softThreshold α (y - c)

theorem softThreshold_def (α c : ℝ) :
    softThreshold α c = fun y ↦ c + Real.softThreshold α (y - c) := by rfl

@[simp]
theorem softThreshold_apply (α c y : ℝ) :
    softThreshold α c y = c + Real.softThreshold α (y - c) := by rfl

private lemma isProperPotential_similarityAtom {ιN : Type*} [Fintype ιN]
    (γl : EuclideanSpace ℝ ιN) :
    VariationalAnalysis.IsProperPotential (fun u ↦ (similarityAtom γl u : EReal)) :=
  ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩

private lemma convex_epigraph_similarityAtom {ιN : Type*} [Fintype ιN]
    (γl : EuclideanSpace ℝ ιN) :
    Convex ℝ {q : EuclideanSpace ℝ ιN × ℝ | (similarityAtom γl q.1 : EReal) ≤ q.2} := by
  convert (convexOn_similarityAtom γl).convex_epigraph using 1
  ext ⟨u, r⟩
  simp [EReal.coe_le_coe_iff]

private lemma lowerSemicontinuous_similarityAtom {ιN : Type*} [Fintype ιN]
    (γl : EuclideanSpace ℝ ιN) :
    LowerSemicontinuous (fun u ↦ (similarityAtom γl u : EReal)) :=
  (continuous_coe_real_ereal.comp (continuous_similarityAtom γl)).lowerSemicontinuous

theorem proximalOp_similarityAtom {ιN : Type*} [Fintype ιN]
    (γl y : EuclideanSpace ℝ ιN) {α : ℝ≥0} (hα : 0 < α) :
    WithLp.toLp 2 (fun n ↦ softThreshold (α : ℝ) (γl n) (y n)) =
      VariationalAnalysis.proximalOp (fun u ↦ (similarityAtom γl u : EReal)) α y := by
  have hα_pos : (0 : ℝ) < α := NNReal.coe_pos.mpr hα
  let p : EuclideanSpace ℝ ιN := WithLp.toLp 2 (fun n ↦ softThreshold (α : ℝ) (γl n) (y n))
  rw [VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    (isProperPotential_similarityAtom γl) (convex_epigraph_similarityAtom γl)
    (lowerSemicontinuous_similarityAtom γl) hα, TauCeti.mem_subdifferential_coe_iff]
  intro z
  rw [innerₗ_apply_apply, real_inner_smul_right, PiLp.inner_apply, Finset.mul_sum]
  simp only [similarityAtom_apply, RCLike.inner_apply, conj_trivial]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  dsimp only [p, PiLp.sub_apply]
  rw [softThreshold_apply]
  rcases le_or_gt (α : ℝ) (y n - γl n) with h1 | h1
  · rw [Real.softThreshold_of_ge hα_pos.le h1]
    have hp_c : 0 ≤ (γl n + (y n - γl n - (α : ℝ))) - γl n := by linarith
    have hgrad : (α : ℝ)⁻¹ * ((y n - (γl n + (y n - γl n - (α : ℝ)))) *
        (z n - (γl n + (y n - γl n - (α : ℝ))))) = z n - (y n - (α : ℝ)) := by
      have heq : y n - (γl n + (y n - γl n - (α : ℝ))) = α := by ring
      rw [heq, ← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul]
      ring
    rw [abs_of_nonneg hp_c, hgrad]
    linarith [le_abs_self (z n - γl n)]
  · rcases le_or_gt (y n - γl n) (-(α : ℝ)) with h2 | h2
    · rw [Real.softThreshold_of_le_neg hα_pos.le h2]
      have hp_c : (γl n + (y n - γl n + (α : ℝ))) - γl n ≤ 0 := by linarith
      have hgrad : (α : ℝ)⁻¹ * ((y n - (γl n + (y n - γl n + (α : ℝ)))) *
          (z n - (γl n + (y n - γl n + (α : ℝ))))) = -(z n - (y n + (α : ℝ))) := by
        have heq : y n - (γl n + (y n - γl n + (α : ℝ))) = -(α : ℝ) := by ring
        rw [heq, neg_mul, mul_neg, ← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul]
        ring
      rw [abs_of_nonpos hp_c, hgrad]
      linarith [neg_le_abs (z n - γl n)]
    · have habs : |y n - γl n| ≤ α := abs_le.mpr ⟨h2.le, h1.le⟩
      rw [Real.softThreshold_of_abs_le habs, add_zero]
      have hmul : (α : ℝ)⁻¹ * ((y n - γl n) * (z n - γl n)) ≤ |z n - γl n| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hα_pos)]
        calc (α : ℝ)⁻¹ * (|y n - γl n| * |z n - γl n|)
            ≤ (α : ℝ)⁻¹ * ((α : ℝ) * |z n - γl n|) := by gcongr
          _ = |z n - γl n| := by rw [← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul]
      simpa [sub_self, abs_zero, zero_add] using hmul

end ProximalAndSoftThreshold

section UpdateRefutations

/-- Claimed intermediate update `\eqref{zbt}` (`Final.tex:221`). -/
noncomputable def zbtStep {ιB ιN : Type*} (neighbors : ιB → Finset ιB)
    (γ : ιB → EuclideanSpace ℝ ιN) (b : ιB) (η β : ℝ)
    (ς : EuclideanSpace ℝ ιN) : EuclideanSpace ℝ ιN :=
  WithLp.toLp 2 (fun n ↦ ς n - η * β * (ς n / ‖localRowVec neighbors γ b n‖))

theorem zbtStep_def {ιB ιN : Type*} (neighbors : ιB → Finset ιB)
    (γ : ιB → EuclideanSpace ℝ ιN) (b : ιB) (η β : ℝ) :
    zbtStep neighbors γ b η β = fun ς ↦
      WithLp.toLp 2 (fun n ↦ ς n - η * β * (ς n / ‖localRowVec neighbors γ b n‖)) := by rfl

@[simp]
theorem zbtStep_apply {ιB ιN : Type*} (neighbors : ιB → Finset ιB)
    (γ : ιB → EuclideanSpace ℝ ιN) (b : ιB) (η β : ℝ)
    (ς : EuclideanSpace ℝ ιN) (n : ιN) :
    zbtStep neighbors γ b η β ς n =
      ς n - η * β * (ς n / ‖localRowVec neighbors γ b n‖) := by rfl

theorem zbt_step_formula {ιB ιN : Type*} (neighbors : ιB → Finset ιB)
    (γ : ιB → EuclideanSpace ℝ ιN) (b : ιB) (η β : ℝ)
    (ς : EuclideanSpace ℝ ιN) (n : ιN) :
    zbtStep neighbors γ b η β ς n =
      ς n - η * β * (ς n / Real.sqrt (∑ l ∈ neighbors b, γ l n ^ 2)) := by
  rw [zbtStep_apply, ← norm_localRowVec_sq_eq_sum neighbors γ b n,
    Real.sqrt_sq (norm_nonneg _)]

theorem zbt_ne_proximalOp_sparsityPenalty :
    ∃ (ιB : Type) (_ : DecidableEq ιB) (_ : Nontrivial ιB)
      (neighbors neighborsExcl : ιB → Finset ιB)
      (γ : ιB → EuclideanSpace ℝ (Fin 1)) (b : ιB)
      (θ : ℝ) (β η : ℝ≥0) (ς : EuclideanSpace ℝ (Fin 1)),
      IsStandingCooperativeGraph neighbors neighborsExcl ∧
        (∀ l n, 0 < γ l n) ∧ 0 < θ ∧ 0 < β ∧ 0 < η ∧ (∀ n, 0 < ς n) ∧
        zbtStep neighbors γ b (η : ℝ) (β : ℝ) ς ≠
          VariationalAnalysis.proximalOp
            (fun u ↦ (sparsityPenalty neighbors θ (Function.update γ b u) b : EReal))
            (β * η) ς := by
  let neighbors : Fin 2 → Finset (Fin 2) := fun _ ↦ Finset.univ
  let neighborsExcl : Fin 2 → Finset (Fin 2) := fun k ↦ Finset.univ.erase k
  let γ : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let b : Fin 2 := 0
  let θ : ℝ := 1
  let β : ℝ≥0 := 1
  let η : ℝ≥0 := 2
  let ς : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hgraph : IsStandingCooperativeGraph neighbors neighborsExcl := by
    refine ⟨fun k ↦ Finset.mem_univ k,
      fun _ _ ↦ ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ Finset.mem_univ _⟩,
      fun _ ↦ rfl, fun k ↦ ?_⟩
    obtain ⟨a, ha⟩ := exists_ne k
    exact ⟨a, Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩⟩
  refine ⟨Fin 2, inferInstance, inferInstance, neighbors, neighborsExcl, γ, b, θ, β, η, ς,
    hgraph, fun _ _ ↦ zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_two,
    fun _ ↦ zero_lt_one, ?_⟩
  intro heq
  let φ : EuclideanSpace ℝ (Fin 1) → EReal :=
    fun u ↦ (sparsityPenalty neighbors θ (Function.update γ b u) b : EReal)
  have hφ_prop : VariationalAnalysis.IsProperPotential φ :=
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hφ_conv : Convex ℝ {q : EuclideanSpace ℝ (Fin 1) × ℝ | φ q.1 ≤ q.2} := by
    convert (convexOn_sparsityPenalty_update neighbors zero_lt_one γ b).convex_epigraph using 1
    ext ⟨u, r⟩
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, φ, θ, EReal.coe_le_coe_iff]
  have hφ_lsc : LowerSemicontinuous φ := by
    have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin 1) ↦
        sparsityPenalty neighbors θ (Function.update γ b u) b) :=
      continuous_iff_continuousAt.mpr fun u ↦
        (hasGradientAt_sparsityPenalty_update neighbors zero_lt_one γ b u).continuousAt
    exact (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
  have hα : 0 < β * η := mul_pos zero_lt_one zero_lt_two
  have hp_mem := (VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    hφ_prop hφ_conv hφ_lsc hα).mp heq
  rw [TauCeti.mem_subdifferential_coe_iff] at hp_mem
  have hineq := hp_mem 0
  let p : EuclideanSpace ℝ (Fin 1) := zbtStep neighbors γ b (η : ℝ) (β : ℝ) ς
  have hrow_γ : ‖localRowVec neighbors γ b 0‖ = Real.sqrt 2 := by
    have hsq : ‖localRowVec neighbors γ b 0‖ ^ 2 = 2 := by
      rw [norm_localRowVec_sq_eq_sum]
      simp only [neighbors, Fin.sum_univ_two]
      change (1 : ℝ) ^ 2 + (1 : ℝ) ^ 2 = 2
      norm_num
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsqrt2_gt1 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hp_val : p 0 = 1 - Real.sqrt 2 := by
    dsimp only [p]
    rw [zbtStep_apply, hrow_γ]
    change (1 : ℝ) - (2 : ℝ) * (1 : ℝ) * (1 / Real.sqrt 2) = 1 - Real.sqrt 2
    have h2 : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
      rw [div_eq_iff hsqrt2_ne, ← sq, Real.sq_sqrt zero_le_two]
    linarith [show (2 : ℝ) * 1 * (1 / Real.sqrt 2) = 2 / Real.sqrt 2 by ring]
  have hrow_z : ‖localRowVec neighbors (Function.update γ b 0) b 0‖ = 1 := by
    have hsq : ‖localRowVec neighbors (Function.update γ b 0) b 0‖ ^ 2 = 1 := by
      rw [norm_localRowVec_sq_eq_sum]
      simp [neighbors, b, γ]
    nlinarith [norm_nonneg (localRowVec neighbors (Function.update γ b 0) b 0)]
  have hrow_p_gt : 1 < ‖localRowVec neighbors (Function.update γ b p) b 0‖ := by
    have hsq : ‖localRowVec neighbors (Function.update γ b p) b 0‖ ^ 2 = (p 0) ^ 2 + 1 := by
      rw [norm_localRowVec_sq_eq_sum]
      simp [neighbors, b, γ, Fin.sum_univ_two]
    have hp0_ne : p 0 ≠ 0 := by linarith
    have hp0_sq : 0 < (p 0) ^ 2 := sq_pos_of_ne_zero hp0_ne
    nlinarith [norm_nonneg (localRowVec neighbors (Function.update γ b p) b 0)]
  have hpen_lt : sparsityPenalty neighbors θ (Function.update γ b 0) b <
      sparsityPenalty neighbors θ (Function.update γ b p) b := by
    simp only [sparsityPenalty_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, sparsityRowPenalty_apply, hrow_z, θ]
    exact (strictMonoOn_sparsityPhi zero_lt_one)
      (by norm_num : (1 : ℝ) ∈ Set.Ici 0) (norm_nonneg _) hrow_p_gt
  have hinner_pos : 0 < innerₗ (EuclideanSpace ℝ (Fin 1)) (0 - p)
      (((β * η : ℝ≥0) : ℝ)⁻¹ • (ς - p)) := by
    rw [innerₗ_apply_apply, PiLp.inner_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      RCLike.inner_apply, conj_trivial, PiLp.sub_apply, PiLp.zero_apply, PiLp.smul_apply,
      smul_eq_mul]
    have hβη : ((β * η : ℝ≥0) : ℝ) = 2 := by
      rw [NNReal.coe_mul]
      simp [β, η]
    rw [hβη, hp_val]
    have hς0 : ς 0 = 1 := rfl
    rw [hς0]
    have hpos1 : 0 < 0 - (1 - Real.sqrt 2) := by linarith
    have hpos2 : 0 < (2 : ℝ)⁻¹ * (1 - (1 - Real.sqrt 2)) := by
      have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
      nlinarith
    nlinarith [hpos1, hpos2]
  change sparsityPenalty neighbors θ (Function.update γ b p) b +
      innerₗ (EuclideanSpace ℝ (Fin 1)) (0 - p) (((β * η : ℝ≥0) : ℝ)⁻¹ • (ς - p)) ≤
    sparsityPenalty neighbors θ (Function.update γ b 0) b at hineq
  linarith

/-- Scalar claimed soft-thresholding step `\eqref{pos1}` (`Final.tex:241-246`). -/
noncomputable def pos1Scalar (α c y : ℝ) : ℝ :=
  if y ≠ 0 then min (α * ((y - c) / |y - c|)) y + y else 0

theorem pos1Scalar_def (α c : ℝ) :
    pos1Scalar α c = fun y ↦
      if y ≠ 0 then min (α * ((y - c) / |y - c|)) y + y else 0 := by rfl

@[simp]
theorem pos1Scalar_apply (α c y : ℝ) :
    pos1Scalar α c y =
      if y ≠ 0 then min (α * ((y - c) / |y - c|)) y + y else 0 := by rfl

/-- Vector claimed update `\eqref{pos1}` (`Final.tex:241-246`). -/
noncomputable def pos1Step {ιN : Type*} (α : ℝ) (γl y : EuclideanSpace ℝ ιN) :
    EuclideanSpace ℝ ιN :=
  WithLp.toLp 2 (fun n ↦ pos1Scalar α (γl n) (y n))

theorem pos1Step_def {ιN : Type*} (α : ℝ) (γl : EuclideanSpace ℝ ιN) :
    pos1Step α γl = fun y ↦ WithLp.toLp 2 (fun n ↦ pos1Scalar α (γl n) (y n)) := by rfl

@[simp]
theorem pos1Step_apply {ιN : Type*} (α : ℝ) (γl y : EuclideanSpace ℝ ιN) (n : ιN) :
    pos1Step α γl y n = pos1Scalar α (γl n) (y n) := by rfl

theorem pos1_step_formula {ιN : Type*} (α : ℝ) (γl y : EuclideanSpace ℝ ιN) (n : ιN) :
    pos1Step α γl y n =
      if y n ≠ 0 then min (α * ((y n - γl n) / |y n - γl n|)) (y n) + y n else 0 := by
  rw [pos1Step_apply, pos1Scalar_apply]

theorem pos1_ne_proximalOp_similarityAtom :
    ∃ (α : ℝ≥0) (γl y : EuclideanSpace ℝ (Fin 1)),
      0 < α ∧ (∀ n, 0 < γl n) ∧ (∀ n, 0 < y n) ∧ (∀ n, y n ≠ γl n) ∧
        pos1Step (α : ℝ) γl y ≠
          VariationalAnalysis.proximalOp (fun u ↦ (similarityAtom γl u : EReal)) α y := by
  let α : ℝ≥0 := 1
  let γl : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (3 : ℝ))
  refine ⟨α, γl, y, zero_lt_one, fun _ ↦ zero_lt_one, fun _ ↦ by norm_num,
    fun _ ↦ by dsimp [y, γl]; norm_num, ?_⟩
  intro heq
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
  rw [← proximalOp_similarityAtom γl y zero_lt_one] at hcoord
  have h1 : pos1Step (α : ℝ) γl y 0 = 4 := by
    simp [pos1Step_apply, pos1Scalar_apply, α, γl, y]
    norm_num
  have h2 : (WithLp.toLp 2 (fun n ↦ softThreshold (α : ℝ) (γl n) (y n)) :
      EuclideanSpace ℝ (Fin 1)) 0 = 2 := by
    change softThreshold (α : ℝ) (γl 0) (y 0) = 2
    rw [softThreshold_apply]
    change (1 : ℝ) + Real.softThreshold 1 (3 - 1) = 2
    rw [Real.softThreshold_of_ge zero_le_one (by norm_num)]
    norm_num
  linarith

end UpdateRefutations

end Papers.arxiv_2011_10197

end
