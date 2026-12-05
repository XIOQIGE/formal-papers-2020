module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chin-Wei Huang, Ricky T. Q. Chen, Christos
   Tsirigotis, Aaron Courville, "Convex Potential Flows: Universal Probability Distributions
   with Optimal Transport and Convex Optimization", arXiv:2012.05942 (v1),
   https://arxiv.org/abs/2012.05942. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.Optimization.InputConvexNetwork.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import TauCeti.MeasureTheory.OptimalTransport.Monge
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Core Definitions for Convex Potential Flows (`arXiv:2012.05942v1`)

Core mathematical definitions and foundational algebraic/analytic APIs for Convex Potential Flows
(CP-Flows), formalizing the shared carriers of `arXiv:2012.05942v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_05942.IsSoftplusType`: softplus-type scalar activation predicate (`s ≥ r`,
  convex on `ℝ`, and `|s x - r x| → 0` as `|x| → ∞` where `r = Real.relu`), together with
  continuity, monotonicity, uniform ReLU approximation `s (x * a) / a → r x`, and verification on
  the standard logistic softplus `Real.softplus`.
- `Papers.arxiv_2012_05942.ficnnPotential` and `Papers.arxiv_2012_05942.IsIcnnPotential`:
  Euclidean potential wrapper and existential predicate for scalar fully input-convex neural
  networks (`Optimization.Ficnn` on `EuclideanSpace ℝ (Fin d)`).
- `Papers.arxiv_2012_05942.AugIcnn`: input-augmented ICNN architecture (`F^{aug}`) concatenating
  recurrent hidden units with direct input-skip hidden units, plus convexity of its scalar output.
- `Papers.arxiv_2012_05942.cpPotential`, `Papers.arxiv_2012_05942.cpFlow`, and
  `Papers.arxiv_2012_05942.cpConjugateLoss`: quadratically regularized potential
  `F_α(x) = (α / 2) ‖x‖² + F(x)`, its gradient flow `f_α = ∇ F_α`, and convex-conjugate inversion
  objective `x ↦ F_α(x) - ⟪y, x⟫_ℝ`.
- `Papers.arxiv_2012_05942.quadraticCost` and `Papers.arxiv_2012_05942.halfQuadraticCost`:
  quadratic Monge transport cost `‖x - y‖²` and its `1/2`-scaled counterpart `‖x - y‖² / 2`, with
  exact cost scaling and `TauCeti.IsMongeMinimizer` equivalence.

## Source correspondence

- `appendix/softplus.tex` (Definition 1 & lines 13–16): `IsSoftplusType`,
  `IsSoftplusType.continuous`, `IsSoftplusType.monotone`,
  `IsSoftplusType.tendstoUniformly_div_relu`, `isSoftplusType_softplus`.
- `main.tex` §2 (`eq:monge`): `quadraticCost`, `halfQuadraticCost`, `mongeCost_quadraticCost_eq`,
  `isMongeMinimizer_quadraticCost_iff`.
- `main.tex` §3.1 (`sec:modeling`, `alg:invert`): `ficnnPotential`, `IsIcnnPotential`,
  `cpPotential`, `cpFlow`, `cpConjugateLoss`.
- `main.tex` §5 (lines 530–546): `AugIcnn`, `AugIcnn.evalHidden`, `AugIcnn.evalPotential`,
  `AugIcnn.convexOn_evalPotential`.

## Formalization Notes

None in this file.
-/

public section

namespace Papers.arxiv_2012_05942

open Filter Matrix MeasureTheory Set Topology
open scoped InnerProductSpace ENNReal

/-! ### 1. Softplus-Type Activation Functions -/

/-- A scalar function `s : ℝ → ℝ` is of the **softplus type** if it dominates `Real.relu`
pointwise, is convex on `ℝ`, and approaches `Real.relu` at both `-∞` and `+∞`
(`|s x - r x| → 0` as `|x| → ∞`). -/
def IsSoftplusType (s : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, Real.relu x ≤ s x) ∧
    ConvexOn ℝ Set.univ s ∧
    Tendsto (fun x : ℝ ↦ |s x - Real.relu x|) atBot (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦ |s x - Real.relu x|) atTop (𝓝 0)

theorem isSoftplusType_def (s : ℝ → ℝ) :
    IsSoftplusType s =
      ((∀ x : ℝ, Real.relu x ≤ s x) ∧
        ConvexOn ℝ Set.univ s ∧
        Tendsto (fun x : ℝ ↦ |s x - Real.relu x|) atBot (𝓝 0) ∧
        Tendsto (fun x : ℝ ↦ |s x - Real.relu x|) atTop (𝓝 0)) := by
  rfl

@[simp, grind =]
theorem isSoftplusType_iff (s : ℝ → ℝ) :
    IsSoftplusType s ↔
      (∀ x : ℝ, Real.relu x ≤ s x) ∧
        ConvexOn ℝ Set.univ s ∧
        Tendsto (fun x : ℝ ↦ |s x - Real.relu x|) atBot (𝓝 0) ∧
        Tendsto (fun x : ℝ ↦ |s x - Real.relu x|) atTop (𝓝 0) :=
  Iff.rfl

/-- Equivalent norm-cocompact formulation of `|s x - r x| → 0` as `|x| → ∞`. -/
theorem isSoftplusType_iff_norm_atTop (s : ℝ → ℝ) :
    IsSoftplusType s ↔
      (∀ x : ℝ, Real.relu x ≤ s x) ∧
        ConvexOn ℝ Set.univ s ∧
        Tendsto (fun x : ℝ ↦ |s x - Real.relu x|) (comap abs atTop) (𝓝 0) := by
  rw [isSoftplusType_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hbot, htop⟩
    rw [Metric.tendsto_nhds] at hbot htop ⊢
    intro ε hε
    have hb := Filter.eventually_atBot.mp (hbot ε hε)
    have ht := Filter.eventually_atTop.mp (htop ε hε)
    obtain ⟨A, hA⟩ := hb
    obtain ⟨B, hB⟩ := ht
    rw [Filter.eventually_comap, Filter.eventually_atTop]
    refine ⟨max (-A) B, fun r hr x hrx ↦ ?_⟩
    subst hrx
    rcases le_or_gt x 0 with hx0 | hx0
    · rw [abs_of_nonpos hx0] at hr
      exact hA x (by linarith [le_max_left (-A) B])
    · rw [abs_of_pos hx0] at hr
      exact hB x ((le_max_right (-A) B).trans hr)
  · intro h
    refine ⟨?_, ?_⟩
    · rw [Metric.tendsto_nhds] at h ⊢
      intro ε hε
      obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (Filter.eventually_comap.mp (h ε hε))
      rw [Filter.eventually_atBot]
      refine ⟨min (-R) 0, fun x hx ↦ hR |x| ?_ x rfl⟩
      rw [abs_of_nonpos (hx.trans (min_le_right (-R) 0))]
      linarith [min_le_left (-R) 0]
    · rw [Metric.tendsto_nhds] at h ⊢
      intro ε hε
      obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (Filter.eventually_comap.mp (h ε hε))
      rw [Filter.eventually_atTop]
      refine ⟨max R 0, fun x hx ↦ hR |x| ?_ x rfl⟩
      rw [abs_of_nonneg ((le_max_right R 0).trans hx)]
      exact (le_max_left R 0).trans hx

/-- Every softplus-type function is nonnegative everywhere on `ℝ`. -/
theorem IsSoftplusType.nonneg {s : ℝ → ℝ} (hs : IsSoftplusType s) (x : ℝ) : 0 ≤ s x :=
  (Real.relu_nonneg x).trans (hs.1 x)

/-- Every softplus-type function is continuous on `ℝ` (as a finite convex function on the open set
`Set.univ`). -/
theorem IsSoftplusType.continuous {s : ℝ → ℝ} (hs : IsSoftplusType s) : Continuous s :=
  continuousOn_univ.mp (hs.2.1.continuousOn isOpen_univ)

/-- A softplus-type function tends to `0` at `-∞`. -/
theorem IsSoftplusType.tendsto_atBot {s : ℝ → ℝ} (hs : IsSoftplusType s) :
    Tendsto s atBot (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ s x - Real.relu x) atBot (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hs.2.2.1
  refine h1.congr' ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
  rw [Real.relu_of_nonpos hx, sub_zero]

/-- Every softplus-type activation function is monotonically nondecreasing on `ℝ`. -/
theorem IsSoftplusType.monotone {s : ℝ → ℝ} (hs : IsSoftplusType s) : Monotone s := by
  intro x y hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  by_contra hgt
  push Not at hgt
  -- Pick `w < min x 0` small enough that `s w < s x` (since `0 ≤ s y < s x` and `s w → 0`).
  have hsx_pos : 0 < s x := (hs.nonneg y).trans_lt hgt
  have hlim : ∀ᶠ w in atBot, s w < s x := hs.tendsto_atBot.eventually (gt_mem_nhds hsx_pos)
  rw [Filter.eventually_atBot] at hlim
  obtain ⟨W, hW⟩ := hlim
  set w := min W (x - 1)
  have hwx : w < x := (min_le_right W (x - 1)).trans_lt (sub_one_lt x)
  have hsw : s w < s x := hW w (min_le_left W (x - 1))
  -- By secant monotonicity on `w < x < y`, `0 < (s x - s w) / (x - w) ≤ (s y - s x) / (y - x) < 0`.
  have hsec := hs.2.1.secant_mono (mem_univ x) (mem_univ w) (mem_univ y) hwx.ne hlt.ne'
    (hwx.le.trans hlt.le)
  have hpos : 0 < (s x - s w) / (x - w) := div_pos (sub_pos.mpr hsw) (sub_pos.mpr hwx)
  have hneg : (s y - s x) / (y - x) < 0 :=
    div_neg_of_neg_of_pos (sub_neg.mpr hgt) (sub_pos.mpr hlt)
  have hsec' : (s x - s w) / (x - w) ≤ (s y - s x) / (y - x) := by
    have hwx' : w - x = -(x - w) := by ring
    have hsw' : s w - s x = -(s x - s w) := by ring
    rwa [hsw', hwx', neg_div_neg_eq] at hsec
  linarith

/-- A softplus-type function has a globally bounded nonnegativity gap `0 ≤ s x - r x ≤ M`, hence
`s (x * a) / a → r x` uniformly for all `x ∈ ℝ` as `a → +∞`. -/
theorem IsSoftplusType.exists_bound_sub_relu {s : ℝ → ℝ} (hs : IsSoftplusType s) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |s x - Real.relu x| ≤ M := by
  have hbot : ∀ᶠ x in atBot, |s x - Real.relu x| < 1 :=
    hs.2.2.1.eventually (gt_mem_nhds zero_lt_one)
  have htop : ∀ᶠ x in atTop, |s x - Real.relu x| < 1 :=
    hs.2.2.2.eventually (gt_mem_nhds zero_lt_one)
  rw [Filter.eventually_atBot] at hbot
  rw [Filter.eventually_atTop] at htop
  obtain ⟨A, hA⟩ := hbot
  obtain ⟨B, hB⟩ := htop
  set lo := min A 0
  set hi := max B 0
  have hcont : Continuous fun x : ℝ ↦ |s x - Real.relu x| :=
    (hs.continuous.sub Real.continuous_relu).abs
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc lo hi) hcont.continuousOn
  refine ⟨max 1 C, by positivity, fun x ↦ ?_⟩
  by_cases hxA : x ≤ lo
  · exact (hA x (hxA.trans (min_le_left A 0))).le.trans (le_max_left 1 C)
  · by_cases hxB : hi ≤ x
    · exact (hB x ((le_max_left B 0).trans hxB)).le.trans (le_max_left 1 C)
    · push Not at hxA hxB
      have hmem : x ∈ Icc lo hi := ⟨hxA.le, hxB.le⟩
      have hCx := hC x hmem
      simp only [Real.norm_eq_abs, abs_abs] at hCx
      exact hCx.trans (le_max_right 1 C)

/-- Softplus-type functions uniformly approximate `Real.relu` under perspective rescaling:
`sup_x |s(x * a) / a - r(x)| → 0` as `a → +∞`. -/
theorem IsSoftplusType.tendstoUniformly_div_relu {s : ℝ → ℝ} (hs : IsSoftplusType s) :
    TendstoUniformly (fun (a : ℝ) (x : ℝ) ↦ s (x * a) / a) Real.relu atTop := by
  obtain ⟨M, _, hM⟩ := hs.exists_bound_sub_relu
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [eventually_gt_atTop (max 0 (M / ε))] with a ha x
  have ha0 : 0 < a := (le_max_left 0 (M / ε)).trans_lt ha
  have haM : M / ε < a := (le_max_right 0 (M / ε)).trans_lt ha
  have hscale : Real.relu x = Real.relu (x * a) / a := by
    have hr := Real.relu_smul_of_nonneg ha0.le x
    rw [mul_comm a x] at hr
    rw [hr, mul_div_cancel_left₀ _ ha0.ne']
  rw [Real.dist_eq, abs_sub_comm, hscale, ← sub_div, abs_div, abs_of_pos ha0]
  calc |s (x * a) - Real.relu (x * a)| / a
      ≤ M / a := div_le_div_of_nonneg_right (hM (x * a)) ha0.le
    _ < ε := by
        rw [div_lt_iff₀ ha0]
        rwa [div_lt_iff₀ hε, mul_comm] at haM

/-- The standard logistic softplus `Real.softplus x = log (1 + exp x)` is a softplus-type
activation function. -/
theorem isSoftplusType_softplus : IsSoftplusType Real.softplus := by
  refine ⟨fun x ↦ ?_, Real.convexOn_softplus, ?_, ?_⟩
  · rw [Real.relu_def]
    exact max_le (Real.softplus_nonneg x) (Real.lt_softplus x).le
  · have h1 : Tendsto (fun x : ℝ ↦ |Real.softplus x - 0|) atBot (𝓝 |0 - 0|) :=
      (Real.tendsto_softplus_atBot.sub tendsto_const_nhds).abs
    simp only [sub_zero, abs_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    rw [Real.relu_of_nonpos hx, sub_zero]
  · have hexp : Tendsto (fun x : ℝ ↦ Real.log (1 + Real.exp (-x))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ 1 + Real.exp (-x)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
      rw [add_zero] at h0
      have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp h0
      rwa [Real.log_one] at hlog
    have hnorm : Tendsto (fun x : ℝ ↦ |Real.log (1 + Real.exp (-x))|) atTop (𝓝 0) := by
      simpa using hexp.abs
    refine hnorm.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.relu_of_nonneg hx, Real.softplus_def]
    congr 1
    have hpos : 0 < Real.exp x := Real.exp_pos x
    have hpos' : 0 < 1 + Real.exp (-x) := by positivity
    have hid : 1 + Real.exp x = Real.exp x * (1 + Real.exp (-x)) := by
      rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
    rw [hid, Real.log_mul hpos.ne' hpos'.ne', Real.log_exp x, add_sub_cancel_left]

/-! ### 2. Input Convex Neural Networks on Euclidean Space -/

/-- Scalar potential on `EuclideanSpace ℝ (Fin d)` realized by an upstream `Optimization.Ficnn`
with scalar activation `s : ℝ → ℝ`. -/
def ficnnPotential {d k : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn d 1 width) (s : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  net.evalScalar s x.ofLp

theorem ficnnPotential_def {d k : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn d 1 width) (s : ℝ → ℝ) :
    ficnnPotential net s = fun x ↦ net.evalScalar s x.ofLp := by
  rfl

@[simp, grind =]
theorem ficnnPotential_apply {d k : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn d 1 width) (s : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ficnnPotential net s x = net.evalScalar s x.ofLp := by
  rfl

/-- Every `Optimization.Ficnn` with nonnegative inter-layer and output weights and a convex
nondecreasing activation `s` defines a globally convex potential on `EuclideanSpace ℝ (Fin d)`. -/
theorem convexOn_ficnnPotential {d k : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn d 1 width) {s : ℝ → ℝ}
    (hW : net.IsNonnegWeights) (hs_conv : ConvexOn ℝ Set.univ s) (hs_mono : Monotone s) :
    ConvexOn ℝ Set.univ (ficnnPotential net s) := by
  have hbase := net.convexOn_evalScalar hW hs_conv hs_mono
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simpa [ficnnPotential_apply] using hbase.2 (mem_univ x.ofLp) (mem_univ y.ofLp) ha hb hab

/-- Predicate stating that `F : EuclideanSpace ℝ (Fin d) → ℝ` is realized by a fully input-convex
neural network (`Optimization.Ficnn`) with nonnegative inter-layer and output weights under scalar
activation `s`. -/
def IsIcnnPotential {d : ℕ} (s : ℝ → ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ (k : ℕ) (width : Fin (k + 1) → ℕ) (net : Optimization.Ficnn d 1 width),
    net.IsNonnegWeights ∧ F = ficnnPotential net s

theorem isIcnnPotential_def {d : ℕ} (s : ℝ → ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsIcnnPotential s F =
      ∃ (k : ℕ) (width : Fin (k + 1) → ℕ) (net : Optimization.Ficnn d 1 width),
        net.IsNonnegWeights ∧ F = ficnnPotential net s := by
  rfl

@[simp, grind =]
theorem isIcnnPotential_iff {d : ℕ} (s : ℝ → ℝ) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsIcnnPotential s F ↔
      ∃ (k : ℕ) (width : Fin (k + 1) → ℕ) (net : Optimization.Ficnn d 1 width),
        net.IsNonnegWeights ∧ F = ficnnPotential net s :=
  Iff.rfl

/-- Every ICNN potential with convex nondecreasing activation `s` is convex on `ℝ^d`. -/
theorem IsIcnnPotential.convexOn {d : ℕ} {s : ℝ → ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IsIcnnPotential s F) (hs_conv : ConvexOn ℝ Set.univ s) (hs_mono : Monotone s) :
    ConvexOn ℝ Set.univ F := by
  obtain ⟨k, width, net, hW, rfl⟩ := hF
  exact convexOn_ficnnPotential net hW hs_conv hs_mono

/-- Input-augmented ICNN architecture (`F^{aug}`) with `k + 1` hidden layers, where each hidden
state concatenates `mainWidth l` recurrently connected units `h̃_l = s(L_l⁺ h_{l-1} + L_l x)` with
`augWidth l` direct input-skip units `h_l^{aug} = s(L_l^{aug} x)`. -/
@[ext]
structure AugIcnn {k : ℕ} (d : ℕ) (mainWidth augWidth : Fin (k + 1) → ℕ) where
  /-- Direct input matrix `L_1` for the first main hidden block. -/
  firstMainSkip : Matrix (Fin (mainWidth 0)) (Fin d) ℝ
  /-- Bias vector for the first main hidden block. -/
  firstMainBias : Fin (mainWidth 0) → ℝ
  /-- Direct input matrices `L_l^{aug}` for the augmented hidden blocks across all layers. -/
  augSkip : (l : Fin (k + 1)) → Matrix (Fin (augWidth l)) (Fin d) ℝ
  /-- Bias vectors for the augmented hidden blocks across all layers. -/
  augBias : (l : Fin (k + 1)) → Fin (augWidth l) → ℝ
  /-- Nonnegative recurrent weight matrices `L_{l+2}^+` from concatenated previous hidden state. -/
  interWeight : (l : Fin k) →
    Matrix (Fin (mainWidth l.succ)) (Fin (mainWidth l.castSucc + augWidth l.castSucc)) ℝ
  /-- Direct input matrices `L_{l+2}` for deeper main hidden blocks. -/
  interSkip : (l : Fin k) → Matrix (Fin (mainWidth l.succ)) (Fin d) ℝ
  /-- Bias vectors for deeper main hidden blocks. -/
  interBias : (l : Fin k) → Fin (mainWidth l.succ) → ℝ
  /-- Output nonnegative weight vector `L_{K+1}^+` on the final concatenated hidden layer. -/
  outWeight : Fin (mainWidth (Fin.last k) + augWidth (Fin.last k)) → ℝ
  /-- Output skip vector `L_{K+1}` on the input `x`. -/
  outSkip : Fin d → ℝ
  /-- Output scalar bias. -/
  outBias : ℝ

namespace AugIcnn

variable {k d : ℕ} {mainWidth augWidth : Fin (k + 1) → ℕ}

/-- Nonnegativity constraint on all recurrent inter-layer weights `L_l^+` and output weights
`L_{K+1}^+` of an input-augmented ICNN. -/
def IsNonnegWeights (net : AugIcnn d mainWidth augWidth) : Prop :=
  (∀ l i j, 0 ≤ net.interWeight l i j) ∧ ∀ j, 0 ≤ net.outWeight j

@[simp, grind =]
theorem isNonnegWeights_iff (net : AugIcnn d mainWidth augWidth) :
    net.IsNonnegWeights ↔
      (∀ l i j, 0 ≤ net.interWeight l i j) ∧ ∀ j, 0 ≤ net.outWeight j :=
  Iff.rfl

/-- Concatenated hidden state `h_l = concat([h̃_l, h_l^{aug}])` at layer `l : Fin (k + 1)` of an
`AugIcnn`. -/
def evalHidden (net : AugIcnn d mainWidth augWidth) (s : ℝ → ℝ) (x : Fin d → ℝ) :
    (l : Fin (k + 1)) → Fin (mainWidth l + augWidth l) → ℝ :=
  Fin.induction
    (Fin.append
      (fun i ↦ s ((net.firstMainSkip *ᵥ x + net.firstMainBias) i))
      (fun i ↦ s ((net.augSkip 0 *ᵥ x + net.augBias 0) i)))
    (fun l hPrev ↦
      Fin.append
        (fun i ↦ s ((net.interWeight l *ᵥ hPrev + net.interSkip l *ᵥ x + net.interBias l) i))
        (fun i ↦ s ((net.augSkip l.succ *ᵥ x + net.augBias l.succ) i)))

@[simp, grind =]
theorem evalHidden_zero (net : AugIcnn d mainWidth augWidth) (s : ℝ → ℝ) (x : Fin d → ℝ) :
    net.evalHidden s x 0 =
      Fin.append
        (fun i ↦ s ((net.firstMainSkip *ᵥ x + net.firstMainBias) i))
        (fun i ↦ s ((net.augSkip 0 *ᵥ x + net.augBias 0) i)) := by
  exact Fin.induction_zero ..

@[simp, grind =]
theorem evalHidden_succ (net : AugIcnn d mainWidth augWidth) (s : ℝ → ℝ) (x : Fin d → ℝ)
    (l : Fin k) :
    net.evalHidden s x l.succ =
      Fin.append
        (fun i ↦ s ((net.interWeight l *ᵥ net.evalHidden s x l.castSucc +
          net.interSkip l *ᵥ x + net.interBias l) i))
        (fun i ↦ s ((net.augSkip l.succ *ᵥ x + net.augBias l.succ) i)) := by
  exact Fin.induction_succ ..

/-- Scalar potential `F^{aug}(x) = L_{K+1}^+(h_K) + L_{K+1}(x)` evaluated on
`EuclideanSpace ℝ (Fin d)`. -/
def evalPotential (net : AugIcnn d mainWidth augWidth) (s : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  dotProduct net.outWeight (net.evalHidden s x.ofLp (Fin.last k)) +
    dotProduct net.outSkip x.ofLp + net.outBias

@[simp, grind =]
theorem evalPotential_apply (net : AugIcnn d mainWidth augWidth) (s : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    net.evalPotential s x =
      dotProduct net.outWeight (net.evalHidden s x.ofLp (Fin.last k)) +
        dotProduct net.outSkip x.ofLp + net.outBias := by
  rfl

/-- Canonical embedding of an input-augmented ICNN `AugIcnn` into a standard `Optimization.Ficnn`
of hidden widths `l ↦ mainWidth l + augWidth l` by zero-padding the recurrent block of the
augmented units. -/
def toFicnn (net : AugIcnn d mainWidth augWidth) :
    Optimization.Ficnn d 1 (fun l ↦ mainWidth l + augWidth l) where
  firstSkip := Matrix.of (Fin.append (fun i ↦ net.firstMainSkip i) (fun i ↦ net.augSkip 0 i))
  firstBias := Fin.append net.firstMainBias (net.augBias 0)
  interWeight l := Matrix.of (Fin.append (fun i ↦ net.interWeight l i) (fun _ _ ↦ 0))
  interSkip l := Matrix.of (Fin.append (fun i ↦ net.interSkip l i) (fun i ↦ net.augSkip l.succ i))
  interBias l := Fin.append (net.interBias l) (net.augBias l.succ)
  outWeight := Matrix.of fun _ j ↦ net.outWeight j
  outSkip := Matrix.of fun _ j ↦ net.outSkip j
  outBias := fun _ ↦ net.outBias

/-- The embedding `AugIcnn.toFicnn` preserves nonnegativity of recurrent and output weights. -/
theorem isNonnegWeights_toFicnn {net : AugIcnn d mainWidth augWidth}
    (hW : net.IsNonnegWeights) : net.toFicnn.IsNonnegWeights := by
  rw [Optimization.Ficnn.isNonnegWeights_iff]
  refine ⟨fun l i j ↦ ?_, fun _ j ↦ hW.2 j⟩
  dsimp [toFicnn]
  refine Fin.addCases (m := mainWidth l.succ) (n := augWidth l.succ)
    (motive := fun i ↦ 0 ≤ Fin.append (fun i ↦ net.interWeight l i) (fun _ _ ↦ 0) i j)
    (fun i₀ ↦ ?_) (fun i₁ ↦ ?_) i
  · rw [Fin.append_left]
    exact hW.1 l i₀ j
  · rw [Fin.append_right]

/-- Hidden-state equivalence between `AugIcnn.evalHidden` and `(net.toFicnn).evalHidden`. -/
theorem evalHidden_eq_toFicnn (net : AugIcnn d mainWidth augWidth) (s : ℝ → ℝ) (x : Fin d → ℝ)
    (l : Fin (k + 1)) :
    net.evalHidden s x l = net.toFicnn.evalHidden s x l := by
  induction l using Fin.induction with
  | zero =>
    ext idx
    rw [evalHidden_zero, Optimization.Ficnn.evalHidden_zero]
    refine Fin.addCases (m := mainWidth 0) (n := augWidth 0)
      (motive := fun idx ↦
        Fin.append (fun i ↦ s ((net.firstMainSkip *ᵥ x + net.firstMainBias) i))
          (fun i ↦ s ((net.augSkip 0 *ᵥ x + net.augBias 0) i)) idx =
        s ((net.toFicnn.firstSkip *ᵥ x + net.toFicnn.firstBias) idx))
      (fun i₀ ↦ ?_) (fun i₁ ↦ ?_) idx
    · simp [toFicnn, mulVec, dotProduct]
    · simp [toFicnn, mulVec, dotProduct]
  | succ l ih =>
    ext idx
    rw [evalHidden_succ, Optimization.Ficnn.evalHidden_succ, ← ih]
    refine Fin.addCases (m := mainWidth l.succ) (n := augWidth l.succ)
      (motive := fun idx ↦
        Fin.append
          (fun i ↦ s ((net.interWeight l *ᵥ net.evalHidden s x l.castSucc +
            net.interSkip l *ᵥ x + net.interBias l) i))
          (fun i ↦ s ((net.augSkip l.succ *ᵥ x + net.augBias l.succ) i)) idx =
        s ((net.toFicnn.interWeight l *ᵥ net.evalHidden s x l.castSucc +
          net.toFicnn.interSkip l *ᵥ x + net.toFicnn.interBias l) idx))
      (fun i₀ ↦ ?_) (fun i₁ ↦ ?_) idx
    · simp [toFicnn, mulVec, dotProduct]
    · simp [toFicnn, mulVec, dotProduct]

/-- Forward scalar evaluation of `AugIcnn` agrees identically with `ficnnPotential net.toFicnn`. -/
theorem evalPotential_eq_ficnnPotential (net : AugIcnn d mainWidth augWidth) (s : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    net.evalPotential s x = ficnnPotential net.toFicnn s x := by
  rw [evalPotential_apply, ficnnPotential_apply, Optimization.Ficnn.evalScalar_def,
    Optimization.Ficnn.eval_apply, ← evalHidden_eq_toFicnn]
  simp [toFicnn, mulVec, dotProduct]

/-- Every input-augmented ICNN with nonnegative recurrent/output weights and convex nondecreasing
activation `s` defines a globally convex potential on `EuclideanSpace ℝ (Fin d)`. -/
theorem convexOn_evalPotential (net : AugIcnn d mainWidth augWidth) {s : ℝ → ℝ}
    (hW : net.IsNonnegWeights) (hs_conv : ConvexOn ℝ Set.univ s) (hs_mono : Monotone s) :
    ConvexOn ℝ Set.univ (net.evalPotential s) := by
  have heq : net.evalPotential s = ficnnPotential net.toFicnn s :=
    funext (net.evalPotential_eq_ficnnPotential s)
  rw [heq]
  exact convexOn_ficnnPotential net.toFicnn (isNonnegWeights_toFicnn hW) hs_conv hs_mono

end AugIcnn

/-! ### 3. Strongly Convex CP-Flow Potential, Gradient Map, and Conjugate Objective -/

section CPFlowPotential

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Quadratically regularized CP-Flow potential `F_α(x) = (α / 2) * ‖x‖^2 + F(x)`. -/
noncomputable def cpPotential (α : ℝ) (F : E → ℝ) (x : E) : ℝ :=
  α / 2 * ‖x‖ ^ 2 + F x

theorem cpPotential_def (α : ℝ) (F : E → ℝ) :
    cpPotential α F = fun x ↦ α / 2 * ‖x‖ ^ 2 + F x := by
  rfl

@[simp, grind =]
theorem cpPotential_apply (α : ℝ) (F : E → ℝ) (x : E) :
    cpPotential α F x = α / 2 * ‖x‖ ^ 2 + F x := by
  rfl

@[simp, grind =]
theorem cpPotential_zero (F : E → ℝ) : cpPotential 0 F = F := by
  ext x
  simp [cpPotential_apply]

end CPFlowPotential

section CPFlowInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convex-conjugate inversion loss `l(x) = F_α(x) - ⟪y, x⟫_ℝ` for inverting `f_α`. -/
noncomputable def cpConjugateLoss (α : ℝ) (F : E → ℝ) (y x : E) : ℝ :=
  cpPotential α F x - ⟪y, x⟫_ℝ

theorem cpConjugateLoss_def (α : ℝ) (F : E → ℝ) (y : E) :
    cpConjugateLoss α F y = fun x ↦ cpPotential α F x - ⟪y, x⟫_ℝ := by
  rfl

@[simp, grind =]
theorem cpConjugateLoss_apply (α : ℝ) (F : E → ℝ) (y x : E) :
    cpConjugateLoss α F y x = cpPotential α F x - ⟪y, x⟫_ℝ := by
  rfl

/-- Convex potential flow map `f_α = ∇ F_α`. -/
noncomputable def cpFlow [CompleteSpace E] (α : ℝ) (F : E → ℝ) : E → E :=
  gradient (cpPotential α F)

theorem cpFlow_def [CompleteSpace E] (α : ℝ) (F : E → ℝ) :
    cpFlow α F = gradient (cpPotential α F) := by
  rfl

@[simp, grind =]
theorem cpFlow_apply [CompleteSpace E] (α : ℝ) (F : E → ℝ) (x : E) :
    cpFlow α F x = gradient (cpPotential α F) x := by
  rfl

/-- Adding `(α / 2) ‖x‖^2` to a convex potential `F` produces an `α`-strongly convex potential
`cpPotential α F` on `Set.univ`. -/
theorem strongConvexOn_cpPotential {α : ℝ} {F : E → ℝ} (hF : ConvexOn ℝ Set.univ F) :
    StrongConvexOn Set.univ α (cpPotential α F) := by
  rw [strongConvexOn_iff_convex]
  refine hF.congr fun x _ ↦ ?_
  simp [cpPotential_apply]

/-- Gradient decomposition `f_α(x) = α • x + ∇ F(x)` whenever `F` is differentiable at `x`. -/
theorem cpFlow_eq_smul_add_gradient [CompleteSpace E] (α : ℝ) {F : E → ℝ} {x : E}
    (hF : DifferentiableAt ℝ F x) :
    cpFlow α F x = α • x + gradient F x := by
  have hq : DifferentiableAt ℝ (fun z : E ↦ α / 2 * ‖z‖ ^ 2) x :=
    (TauCeti.hasGradientAt_mul_norm_sq_add α 0 x).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simp) |>.differentiableAt
  have hq_grad : gradient (fun z : E ↦ α / 2 * ‖z‖ ^ 2) x = α • x := by
    simpa using TauCeti.gradient_mul_norm_sq_add α 0 x
  have heq : cpPotential α F = (fun z : E ↦ α / 2 * ‖z‖ ^ 2) + F := by
    ext z
    simp [cpPotential_apply]
  rw [cpFlow_apply, heq, TauCeti.gradient_add hq hF, hq_grad]

end CPFlowInner

/-! ### 4. Quadratic Monge Cost Bridge to `TauCeti` -/

section QuadraticCost

/-- Quadratic transport cost `c(x, y) = ‖x - y‖^2` on a normed group `Y`. -/
noncomputable def quadraticCost {Y : Type*} [NormedAddCommGroup Y] (z : Y × Y) : ℝ≥0∞ :=
  ENNReal.ofReal (‖z.1 - z.2‖ ^ 2)

/-- Half-scaled quadratic transport cost `‖x - y‖^2 / 2` used in `TauCeti`'s Brenier API. -/
noncomputable def halfQuadraticCost {Y : Type*} [NormedAddCommGroup Y] (z : Y × Y) : ℝ≥0∞ :=
  ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2)

@[simp, grind =]
theorem quadraticCost_apply {Y : Type*} [NormedAddCommGroup Y] (z : Y × Y) :
    quadraticCost z = ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) := by
  rfl

@[simp, grind =]
theorem halfQuadraticCost_apply {Y : Type*} [NormedAddCommGroup Y] (z : Y × Y) :
    halfQuadraticCost z = ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) := by
  rfl

theorem quadraticCost_eq_two_mul_halfQuadraticCost {Y : Type*} [NormedAddCommGroup Y]
    (z : Y × Y) :
    quadraticCost z = 2 * halfQuadraticCost z := by
  rw [quadraticCost_apply, halfQuadraticCost_apply, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul zero_le_two]
  congr 1
  ring

/-- The Monge transport cost for `‖x - y‖^2` equals twice the Monge cost for `‖x - y‖^2 / 2`. -/
theorem transportMapCost_quadraticCost_eq {Y : Type*} [NormedAddCommGroup Y]
    [MeasurableSpace Y] (μ : Measure Y) (T : Y → Y) :
    TauCeti.transportMapCost quadraticCost μ T =
      2 * TauCeti.transportMapCost halfQuadraticCost μ T := by
  rw [TauCeti.transportMapCost_def, TauCeti.transportMapCost_def]
  simp_rw [quadraticCost_eq_two_mul_halfQuadraticCost]
  exact lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top

/-- Monge infimum scaling between `quadraticCost` (`‖x - y‖^2`) and `halfQuadraticCost`
(`‖x - y‖^2 / 2`). -/
theorem mongeCost_quadraticCost_eq {Y : Type*} [NormedAddCommGroup Y]
    [MeasurableSpace Y] (μ ν : Measure Y) :
    TauCeti.mongeCost quadraticCost μ ν = 2 * TauCeti.mongeCost halfQuadraticCost μ ν := by
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε hfin ↦ ?_
    have hlt : TauCeti.mongeCost halfQuadraticCost μ ν <
        TauCeti.mongeCost halfQuadraticCost μ ν + (ε : ℝ≥0∞) / 2 := by
      have htop : TauCeti.mongeCost halfQuadraticCost μ ν ≠ ⊤ := fun htop ↦ by
        rw [htop, ENNReal.mul_top two_ne_zero] at hfin
        exact lt_irrefl ⊤ hfin
      exact ENNReal.lt_add_right htop (ENNReal.div_pos (by positivity) ENNReal.ofNat_ne_top).ne'
    obtain ⟨T, hT, hcost⟩ := TauCeti.mongeCost_lt_iff.mp hlt
    calc TauCeti.mongeCost quadraticCost μ ν
        ≤ TauCeti.transportMapCost quadraticCost μ T :=
          TauCeti.mongeCost_le_transportMapCost hT quadraticCost
      _ = 2 * TauCeti.transportMapCost halfQuadraticCost μ T :=
          transportMapCost_quadraticCost_eq μ T
      _ ≤ 2 * (TauCeti.mongeCost halfQuadraticCost μ ν + (ε : ℝ≥0∞) / 2) :=
          mul_le_mul_of_nonneg_left hcost.le (by positivity)
      _ = 2 * TauCeti.mongeCost halfQuadraticCost μ ν + ε := by
          rw [mul_add, mul_comm 2 ((ε : ℝ≥0∞) / 2),
            ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  · refine TauCeti.le_mongeCost fun T hT ↦ ?_
    rw [transportMapCost_quadraticCost_eq]
    exact mul_le_mul_of_nonneg_left (TauCeti.mongeCost_le_transportMapCost hT halfQuadraticCost)
      (by positivity)

/-- A transport map minimizes the Monge problem for `‖x - y‖^2` if and only if it minimizes the
Monge problem for `‖x - y‖^2 / 2`. -/
theorem isMongeMinimizer_quadraticCost_iff {Y : Type*} [NormedAddCommGroup Y]
    [MeasurableSpace Y] {μ ν : Measure Y} {T : Y → Y} :
    TauCeti.IsMongeMinimizer quadraticCost μ ν T ↔
      TauCeti.IsMongeMinimizer halfQuadraticCost μ ν T := by
  rw [TauCeti.isMongeMinimizer_iff, TauCeti.isMongeMinimizer_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun S ↦ imp_congr_right fun _ ↦ ?_
  rw [transportMapCost_quadraticCost_eq, transportMapCost_quadraticCost_eq]
  exact ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top

end QuadraticCost

end Papers.arxiv_2012_05942
