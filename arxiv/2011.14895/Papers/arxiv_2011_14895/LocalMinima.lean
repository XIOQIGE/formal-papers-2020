module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Hinz, Sara van de Geer, "Deep ReLU
   Programming", arXiv:2011.14895, https://arxiv.org/abs/2011.14895. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.CriticalValues.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.NhdsWithin
public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2011_14895.FeasibleAxes

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.Finset.Max
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2011_14895.AdvanceMax

/-!
# One-Sided Directional Derivatives, Local Conic Expansion, and Local Minima

This module formalizes one-sided directional derivatives, the local conic expansion around a
regular vertex, the necessary and sufficient characterization of local minima at regular vertices,
the relationship between strict and non-strict local minima and vertices (including a concrete
counterexample to the unconditioned non-strict claim together with its sharp repair under vertex
existence), and the opposite-axes structure of one-hidden-layer networks versus deeper networks
from Peter Hinz and Sara van de Geer, *Deep ReLU Programming* (`arXiv:2011.14895`), proved under
standard Lean axioms.

## Main declarations

- `ReLUNetwork.rightDeriv`, `ReLUNetwork.rightDeriv_def`,
  `ReLUNetwork.exists_Icc_compatiblePatterns_and_eval_eq`,
  `ReLUNetwork.tendsto_rightDeriv`, `ReLUNetwork.hasDerivWithinAt_rightDeriv`,
  `ReLUNetwork.tendsto_right_slope_eval_eq_inner_gradient`,
  `ReLUNetwork.rightDeriv_eq_inner_gradient_of_mem_ball`,
  `ReLUNetwork.rightDeriv_eq_inner_gradient_of_mem_feasibleDirections`,
  `ReLUNetwork.rightDeriv_feasibleAxis`, `ReLUNetwork.rightDeriv_regionSeparatingAxis`:
  existence and exact inner-product formula for one-sided directional derivatives of `f.eval`.
- `ReLUNetwork.local_expansion_of_isRegularVertex`,
  `ReLUNetwork.local_expansion_fin_of_isRegularVertex`,
  `ReLUNetwork.exists_ball_local_expansion_fin`: local conic expansion of `f(x + v)` around a
  regular vertex in terms of region-separating axes and their one-sided directional derivatives.
- `ReLUNetwork.isLocalMin_iff_exists_ball_isLeast`,
  `ReLUNetwork.isLocalMin_iff_exists_ball_eq_sInf`,
  `ReLUNetwork.isLocalMin_iff_regionSeparatingAxes`,
  `ReLUNetwork.isLocalMin_iff_forall_critical_bit`,
  `ReLUNetwork.isLocalMin_iff_exists_critical_bit`,
  `ReLUNetwork.isLocalMin_iff_rightDeriv_nonneg`: equivalent optimality criteria at a regular
  vertex.
- `ReLUNetwork.isVertex_of_isStrictLocalMin`,
  `ReLUNetwork.exists_isVertex_eval_eq_of_isLocalMin`, `minimumVertexCounterexampleNet`,
  `minimumVertexCounterexamplePoint`, `minimumVertex_nonStrict_counterexample`: strict local minima
  are always vertices; every local minimum shares its objective value with a vertex whenever the
  network has at least one vertex; and a regular two-dimensional one-hidden-layer counterexample
  showing why vertex existence is necessary for non-strict local minima.
- `ReLUNetwork.one_hidden_layer_regionSeparatingAxis_true_eq_neg_false`,
  `ReLUNetwork.one_hidden_layer_exists_pos_regionSeparatingAxis_neg`,
  `exampleAxesNet_not_collinear_regionSeparatingAxis_01`: opposite-axis property for
  one-hidden-layer networks (Barrodale–Roberts geometry) contrasted with `exampleAxesNet`.
- `localMinWitnessNet`, `localMinWitnessPoint`, `localMinWitnessNet_isRegularVertex`,
  `localMinWitnessNet_isLocalMin`, `localMinWitnessNet_regionSeparatingAxes_nonneg`,
  `nonLocalMinWitnessNet`, `nonLocalMinWitnessNet_not_isLocalMin`: non-vacuous two-dimensional
  regular vertex witnesses for both branches of Proposition `prop:localMinimum`.

## Source correspondence

Formalizes `DRLProgramming.tex`:
- §2.8 (`prop:localMinimum`, `lem:minimumVertex`) and §A.5 (`app:regularVerticesLocalMinima`,
  `lem:oneSided`, `cor:localexpansion`, `eq:proofDirectionConvex`):
  `ReLUNetwork.rightDeriv`, `ReLUNetwork.tendsto_right_slope_eval_eq_inner_gradient`,
  `ReLUNetwork.local_expansion_fin_of_isRegularVertex`,
  `ReLUNetwork.isLocalMin_iff_regionSeparatingAxes`,
  `ReLUNetwork.isVertex_of_isStrictLocalMin`,
  `ReLUNetwork.exists_isVertex_eval_eq_of_isLocalMin`, `minimumVertex_nonStrict_counterexample`.
- §4.3.2 (Barrodale–Roberts opposite-axes remark for one-hidden-layer networks):
  `ReLUNetwork.one_hidden_layer_regionSeparatingAxis_true_eq_neg_false`,
  `ReLUNetwork.one_hidden_layer_exists_pos_regionSeparatingAxis_neg`,
  `exampleAxesNet_not_collinear_regionSeparatingAxis_01`.
-/

public section

open Filter Matrix Topology

namespace Papers.arxiv_2011_14895

/-! ### Private Metric, Regularity, and Analysis Helpers -/

/-- Every regular vertex is in particular a regular point. -/
private theorem isRegularPoint_of_isRegularVertex {L : ℕ} {n : Fin (L + 1) → ℕ}
    {f : ReLUNetwork n} {x : EuclideanSpace ℝ (Fin (n 0))} (hx : f.IsRegularVertex x) :
    f.IsRegularPoint x :=
  ((f.isRegularVertex_def x).mp hx).2

/-- For `δ > 0`, stepping from `x` along `v` by `δ / (‖v‖ + 1)` lands in `Metric.ball x δ`. -/
private theorem mem_ball_add_smul_div {m : ℕ} {x v : EuclideanSpace ℝ (Fin m)} {δ : ℝ}
    (hδ : 0 < δ) :
    x + (δ / (‖v‖ + 1)) • v ∈ Metric.ball x δ := by
  have hpos : 0 < δ / (‖v‖ + 1) := div_pos hδ (by positivity)
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hpos.le]
  have h1 : (δ / (‖v‖ + 1)) * ‖v‖ < (δ / (‖v‖ + 1)) * (‖v‖ + 1) :=
    mul_lt_mul_of_pos_left (lt_add_one ‖v‖) hpos
  have h2 : (δ / (‖v‖ + 1)) * (‖v‖ + 1) = δ := div_mul_cancel₀ δ (by positivity)
  linarith

/-- If a function `g : ℝ → ℝ` satisfies `g t = g0 + t * L` on `[0, tStar]` for `tStar > 0`, then
`t⁻¹ * (g t - g0)` tends to `L` as `t → 0⁺`. -/
private theorem tendsto_right_slope_of_eq_affine {g : ℝ → ℝ} {g0 tStar L : ℝ}
    (htStar : 0 < tStar) (haff : ∀ t ∈ Set.Icc 0 tStar, g t = g0 + t * L) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (g t - g0)) (𝓝[>] 0) (𝓝 L) := by
  refine tendsto_const_nhds.congr' ?_
  have hmem : Set.Ioo (0 : ℝ) tStar ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT htStar
  filter_upwards [hmem] with t ht
  have hgt : g t = g0 + t * L := haff t ⟨ht.1.le, ht.2.le⟩
  rw [hgt, add_sub_cancel_left, inv_mul_cancel_left₀ ht.1.ne']

/-- If a real-valued function has right-hand slope limit `L` at `0`, then it has right-hand
derivative `L` within `[0, ∞)` at `0`. -/
private theorem hasDerivWithinAt_Ici_zero_of_tendsto_right_slope {g : ℝ → ℝ} {L : ℝ}
    (htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (g t - g 0)) (𝓝[>] 0) (𝓝 L)) :
    HasDerivWithinAt g L (Set.Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hset : Set.Ici (0 : ℝ) \ {0} = Set.Ioi (0 : ℝ) := by
    ext t
    simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi]
    exact ⟨fun ⟨h0, hne⟩ ↦ lt_of_le_of_ne h0 (Ne.symm hne), fun h ↦ ⟨h.le, h.ne'⟩⟩
  rw [hset]
  refine htend.congr fun t ↦ ?_
  simp [slope, vsub_eq_sub, smul_eq_mul]

/-- The affine right-hand slope of `t ↦ a + t * L` tends to `L` as `t → 0⁺`. -/
private theorem tendsto_right_slope_affine (a L : ℝ) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * ((a + t * L) - a)) (𝓝[>] 0) (𝓝 L) :=
  tendsto_right_slope_of_eq_affine (g := fun t ↦ a + t * L) (g0 := a) zero_lt_one fun _ _ ↦ rfl

/-- Every vector `w ∈ ℝ^{n₀}` with `w ≠ 0` has nonzero inner product with some hidden neuron's
subjective normal vector, provided the network admits at least one vertex. -/
private theorem exists_inner_normalVec_ne_zero_of_exists_isVertex {L : ℕ} {n : Fin (L + 1) → ℕ}
    (f : ReLUNetwork n) (hvert : ∃ x₀, f.IsVertex x₀) (s : ActivationPattern n)
    {w : EuclideanSpace ℝ (Fin (n 0))} (hw : w ≠ 0) :
    ∃ c : NeuronIdx n, inner ℝ w (f.normalVec s c.1 c.2) ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := hvert
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have hn0 : n 0 = 0 := f.inputDim_eq_zero_of_isVertex_of_depth_zero rfl hx₀
    exfalso
    apply hw
    ext i
    exact Fin.elim0 (hn0 ▸ i)
  · have hker : LinearMap.ker (f.weight ⟨0, hL⟩).mulVecLin = ⊥ :=
      f.exists_isVertex_implies_firstWeight_injective hL hx₀
    let w' : Fin (n (⟨0, hL⟩ : Fin L).castSucc) → ℝ := w.ofLp
    have hmul_ne : f.weight ⟨0, hL⟩ *ᵥ w' ≠ 0 := by
      intro h0
      have hmem : w' ∈ LinearMap.ker (f.weight ⟨0, hL⟩).mulVecLin :=
        (LinearMap.mem_ker (f := (f.weight ⟨0, hL⟩).mulVecLin)).mpr h0
      rw [hker] at hmem
      have hw0 : w' = 0 := (Submodule.mem_bot ℝ).mp hmem
      exact hw (WithLp.ofLp_injective 2 hw0)
    obtain ⟨j, hj⟩ : ∃ j : Fin (n (⟨0, hL⟩ : Fin L).succ), (f.weight ⟨0, hL⟩ *ᵥ w') j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hmul_ne (funext hall)
    refine ⟨⟨⟨0, hL⟩, j⟩, ?_⟩
    have hinner : inner ℝ w (f.normalVec s ⟨0, hL⟩ j) =
        ((f.weight ⟨0, hL⟩ * f.subjLayerMatrix s (⟨0, hL⟩ : Fin L).castSucc) *ᵥ w.ofLp) j := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, ReLUNetwork.normalVec_apply, Matrix.mulVec]
    have hM1 : f.subjLayerMatrix s (⟨0, hL⟩ : Fin L).castSucc *ᵥ w.ofLp = w' :=
      (congrFun (congrArg Matrix.mulVec (f.subjLayerMatrix_zero s)) w.ofLp).trans
        (Matrix.one_mulVec w.ofLp)
    rw [hinner, ← Matrix.mulVec_mulVec, hM1]
    exact hj

namespace ReLUNetwork

variable {L : ℕ} {n : Fin (L + 1) → ℕ}

/-! ### §2.8 & §A.5: One-Sided Directional Derivatives (`lem:oneSided`) -/

/-- Compatibility on a whole ray segment `[0, t*]` from local non-critical constancy:
if `H(y)_c = H(x)_c` for all non-critical `c ∉ C(x)` on `B_{ε*}(x)`, `x + t* • v ∈ B_{ε*}(x)`,
and `s ∈ S^C(x + t* • v)`, then `s ∈ S^C(x + t • v)` and
`f(x + t • v) = f(x) + t * ⟨v, ∇_s⟩` for every `t ∈ [0, t*]`. -/
theorem Icc_mem_compatiblePatterns_of_mem_ball (f : ReLUNetwork n)
    {x v : EuclideanSpace ℝ (Fin (n 0))} {εStar tStar : ℝ} {s : ActivationPattern n}
    (hconst : ∀ c : NeuronIdx n, c ∉ f.criticalIndices x →
      ∀ y ∈ Metric.ball x εStar, f.hyperplanePattern y c.1 c.2 = f.hyperplanePattern x c.1 c.2)
    (htStar : 0 < tStar) (hball : x + tStar • v ∈ Metric.ball x εStar)
    (hs_end : s ∈ f.compatiblePatterns (x + tStar • v)) :
    s ∈ f.compatiblePatterns x ∧
      ∀ t ∈ Set.Icc 0 tStar,
        s ∈ f.compatiblePatterns (x + t • v) ∧
          f.eval (x + t • v) = f.subjEval s (x + t • v) ∧
          f.eval (x + t • v) = f.eval x + t * inner ℝ v (f.gradient s) := by
  have hs_x : s ∈ f.compatiblePatterns x := by
    rw [f.mem_compatiblePatterns_iff, isCompatible_iff] at hs_end ⊢
    intro l j
    by_cases hc : (⟨l, j⟩ : NeuronIdx n) ∈ f.criticalIndices x
    · rw [f.hyperplanePattern_eq_zero_of_mem_criticalIndices hc]
      simp
    · rw [← hconst ⟨l, j⟩ hc (x + tStar • v) hball]
      exact hs_end l j
  refine ⟨hs_x, fun t ht ↦ ?_⟩
  have hconv := f.convex_affineRegion s
  have hx_mem : x ∈ f.affineRegion s := (f.mem_affineRegion_iff s x).mpr hs_x
  have hend_mem : x + tStar • v ∈ f.affineRegion s :=
    (f.mem_affineRegion_iff s (x + tStar • v)).mpr hs_end
  have ha : 0 ≤ 1 - t / tStar := by
    have : t / tStar ≤ 1 := (div_le_one htStar).mpr ht.2
    linarith
  have hb : 0 ≤ t / tStar := div_nonneg ht.1 htStar.le
  have hab : (1 - t / tStar) + t / tStar = 1 := sub_add_cancel 1 (t / tStar)
  have hcombo : (1 - t / tStar) • x + (t / tStar) • (x + tStar • v) = x + t • v := by
    rw [smul_add, smul_smul, div_mul_cancel₀ t htStar.ne', ← add_assoc, ← add_smul, hab, one_smul]
  have hs_t : s ∈ f.compatiblePatterns (x + t • v) := by
    rw [← f.mem_affineRegion_iff, ← hcombo]
    exact hconv hx_mem hend_mem ha hb hab
  have heval_subj : f.eval (x + t • v) = f.subjEval s (x + t • v) :=
    (f.subjEval_eq_eval_of_mem hs_t).symm
  have heval_aff : f.eval (x + t • v) = f.eval x + t * inner ℝ v (f.gradient s) := by
    rw [heval_subj, f.subjEval_add_smul, f.subjEval_eq_eval_of_mem hs_x]
  exact ⟨hs_t, heval_subj, heval_aff⟩

/-- For every input `x` and direction `v`, there exist `t* > 0` and a compatible pattern
`s ∈ S^C(x)` that remains compatible along `[0, t*]` so `f(x + t • v)` is affine on `[0, t*]`. -/
theorem exists_Icc_compatiblePatterns_and_eval_eq (f : ReLUNetwork n)
    (x v : EuclideanSpace ℝ (Fin (n 0))) :
    ∃ tStar > 0, ∃ s ∈ f.compatiblePatterns x,
      ∀ t ∈ Set.Icc 0 tStar,
        s ∈ f.compatiblePatterns (x + t • v) ∧
          f.eval (x + t • v) = f.eval x + t * inner ℝ v (f.gradient s) := by
  obtain ⟨εStar, hεStar, hconst⟩ := f.exists_ball_noncritical_const x
  let tStar : ℝ := εStar / (‖v‖ + 1)
  have htStar : 0 < tStar := div_pos hεStar (by positivity)
  have hball : x + tStar • v ∈ Metric.ball x εStar := mem_ball_add_smul_div hεStar
  let s := f.activationPattern (x + tStar • v)
  have hs_end : s ∈ f.compatiblePatterns (x + tStar • v) :=
    f.activationPattern_mem_compatiblePatterns (x + tStar • v)
  obtain ⟨hs_x, hseg⟩ := f.Icc_mem_compatiblePatterns_of_mem_ball hconst htStar hball hs_end
  exact ⟨tStar, htStar, s, hs_x, fun t ht ↦ ⟨(hseg t ht).1, (hseg t ht).2.2⟩⟩

/-- The one-sided right directional derivative of `f.eval` at `x` in direction `v`, defined as
`derivWithin (fun t : ℝ ↦ f.eval (x + t • v)) (Set.Ici 0) 0`. -/
noncomputable def rightDeriv (f : ReLUNetwork n) (x v : EuclideanSpace ℝ (Fin (n 0))) : ℝ :=
  derivWithin (fun t : ℝ ↦ f.eval (x + t • v)) (Set.Ici 0) 0

/-- Definitional unfolding lemma for `ReLUNetwork.rightDeriv`. -/
theorem rightDeriv_def (f : ReLUNetwork n) (x v : EuclideanSpace ℝ (Fin (n 0))) :
    f.rightDeriv x v = derivWithin (fun t : ℝ ↦ f.eval (x + t • v)) (Set.Ici 0) 0 := by rfl

/-- First part of Lemma `lem:oneSided`: for every `x` and `v`, the one-sided difference quotient
`t⁻¹ * (f(x + t • v) - f(x))` converges as `t → 0⁺` to `f.rightDeriv x v`. -/
theorem tendsto_rightDeriv (f : ReLUNetwork n) (x v : EuclideanSpace ℝ (Fin (n 0))) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (f.eval (x + t • v) - f.eval x)) (𝓝[>] 0)
      (𝓝 (f.rightDeriv x v)) := by
  obtain ⟨tStar, htStar, s, _, hseg⟩ := f.exists_Icc_compatiblePatterns_and_eval_eq x v
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (f.eval (x + t • v) - f.eval x)) (𝓝[>] 0)
      (𝓝 (inner ℝ v (f.gradient s))) :=
    tendsto_right_slope_of_eq_affine (g := fun t : ℝ ↦ f.eval (x + t • v)) (g0 := f.eval x)
      htStar (fun t ht ↦ (hseg t ht).2)
  have hderiv : HasDerivWithinAt (fun t : ℝ ↦ f.eval (x + t • v)) (inner ℝ v (f.gradient s))
      (Set.Ici 0) 0 :=
    hasDerivWithinAt_Ici_zero_of_tendsto_right_slope (by simpa using htend)
  have hEq : f.rightDeriv x v = inner ℝ v (f.gradient s) := by
    rw [rightDeriv_def]
    exact hderiv.derivWithin (uniqueDiffWithinAt_Ici (0 : ℝ))
  rw [hEq]
  exact htend

/-- Existence of the right-hand difference-quotient limit of `f.eval` in every direction `v`
(including `v ≠ 0`, matching Lemma `lem:oneSided`). -/
theorem exists_tendsto_right_slope_eval (f : ReLUNetwork n)
    (x v : EuclideanSpace ℝ (Fin (n 0))) :
    ∃ L : ℝ, Tendsto (fun t : ℝ ↦ t⁻¹ * (f.eval (x + t • v) - f.eval x)) (𝓝[>] 0) (𝓝 L) :=
  ⟨f.rightDeriv x v, f.tendsto_rightDeriv x v⟩

/-- The ray function `t ↦ f.eval (x + t • v)` has right-hand derivative `f.rightDeriv x v`
within `[0, ∞)` at `0`. -/
theorem hasDerivWithinAt_rightDeriv (f : ReLUNetwork n) (x v : EuclideanSpace ℝ (Fin (n 0))) :
    HasDerivWithinAt (fun t : ℝ ↦ f.eval (x + t • v)) (f.rightDeriv x v) (Set.Ici 0) 0 :=
  hasDerivWithinAt_Ici_zero_of_tendsto_right_slope (by simpa using f.tendsto_rightDeriv x v)

/-- Uniqueness of the right-hand slope limit: if `t⁻¹ * (f(x + t • v) - f(x)) → L` as `t → 0⁺`,
then `f.rightDeriv x v = L`. -/
theorem rightDeriv_eq_of_tendsto (f : ReLUNetwork n) {x v : EuclideanSpace ℝ (Fin (n 0))} {L : ℝ}
    (hL : Tendsto (fun t : ℝ ↦ t⁻¹ * (f.eval (x + t • v) - f.eval x)) (𝓝[>] 0) (𝓝 L)) :
    f.rightDeriv x v = L :=
  tendsto_nhds_unique (f.tendsto_rightDeriv x v) hL

/-- Second part of Lemma `lem:oneSided`: under non-critical hyperplane-pattern constancy on
`B_{ε*}(x)`, for any `t* > 0` with `x + t* • v ∈ B_{ε*}(x)` and `s ∈ S^C(x + t* • v)`, both the
objective and subjective right-hand difference quotients converge to `⟨v, ∇_s⟩`, which equals
`f.rightDeriv x v`. -/
theorem tendsto_right_slope_eval_eq_inner_gradient (f : ReLUNetwork n)
    {x v : EuclideanSpace ℝ (Fin (n 0))} {εStar tStar : ℝ} {s : ActivationPattern n}
    (hconst : ∀ c : NeuronIdx n, c ∉ f.criticalIndices x →
      ∀ y ∈ Metric.ball x εStar, f.hyperplanePattern y c.1 c.2 = f.hyperplanePattern x c.1 c.2)
    (htStar : 0 < tStar) (hball : x + tStar • v ∈ Metric.ball x εStar)
    (hs_end : s ∈ f.compatiblePatterns (x + tStar • v)) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (f.eval (x + t • v) - f.eval x)) (𝓝[>] 0)
        (𝓝 (inner ℝ v (f.gradient s))) ∧
      Tendsto (fun t : ℝ ↦ t⁻¹ * (f.subjEval s (x + t • v) - f.subjEval s x)) (𝓝[>] 0)
        (𝓝 (inner ℝ v (f.gradient s))) ∧
      f.rightDeriv x v = inner ℝ v (f.gradient s) := by
  obtain ⟨_, hseg⟩ := f.Icc_mem_compatiblePatterns_of_mem_ball hconst htStar hball hs_end
  have hobj : Tendsto (fun t : ℝ ↦ t⁻¹ * (f.eval (x + t • v) - f.eval x)) (𝓝[>] 0)
      (𝓝 (inner ℝ v (f.gradient s))) :=
    tendsto_right_slope_of_eq_affine (g := fun t : ℝ ↦ f.eval (x + t • v)) (g0 := f.eval x)
      htStar (fun t ht ↦ (hseg t ht).2.2)
  have hsubj : Tendsto (fun t : ℝ ↦ t⁻¹ * (f.subjEval s (x + t • v) - f.subjEval s x)) (𝓝[>] 0)
      (𝓝 (inner ℝ v (f.gradient s))) := by
    simpa [f.subjEval_add_smul] using
      tendsto_right_slope_affine (f.subjEval s x) (inner ℝ v (f.gradient s))
  exact ⟨hobj, hsubj, f.rightDeriv_eq_of_tendsto hobj⟩

/-- Right-hand directional derivative formula under the ball-constancy hypotheses of
Lemma `lem:oneSided`. -/
theorem rightDeriv_eq_inner_gradient_of_mem_ball (f : ReLUNetwork n)
    {x v : EuclideanSpace ℝ (Fin (n 0))} {εStar tStar : ℝ} {s : ActivationPattern n}
    (hconst : ∀ c : NeuronIdx n, c ∉ f.criticalIndices x →
      ∀ y ∈ Metric.ball x εStar, f.hyperplanePattern y c.1 c.2 = f.hyperplanePattern x c.1 c.2)
    (htStar : 0 < tStar) (hball : x + tStar • v ∈ Metric.ball x εStar)
    (hs_end : s ∈ f.compatiblePatterns (x + tStar • v)) :
    f.rightDeriv x v = inner ℝ v (f.gradient s) :=
  (f.tendsto_right_slope_eval_eq_inner_gradient hconst htStar hball hs_end).2.2

/-- Along any feasible direction `v ∈ D̃_s(x)` for a compatible pattern `s ∈ S^C(x)`, the one-sided
directional derivative equals `⟨v, ∇_s⟩`. -/
theorem rightDeriv_eq_inner_gradient_of_mem_feasibleDirections (f : ReLUNetwork n)
    {x v : EuclideanSpace ℝ (Fin (n 0))} {s : ActivationPattern n}
    (hs : s ∈ f.compatiblePatterns x) (hv : v ∈ f.feasibleDirections s x) :
    f.rightDeriv x v = inner ℝ v (f.gradient s) := by
  obtain ⟨t₁, ht₁, hseg⟩ := f.exists_Icc_mem_compatiblePatterns_of_mem_feasibleDirections hs hv
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (f.eval (x + t • v) - f.eval x)) (𝓝[>] 0)
      (𝓝 (inner ℝ v (f.gradient s))) := by
    refine tendsto_right_slope_of_eq_affine (g := fun t : ℝ ↦ f.eval (x + t • v)) (g0 := f.eval x)
      ht₁ fun t ht ↦ ?_
    have hst : s ∈ f.compatiblePatterns (x + t • v) := hseg t ht
    rw [← f.subjEval_eq_eval_of_mem hst, f.subjEval_add_smul, f.subjEval_eq_eval_of_mem hs]
  exact f.rightDeriv_eq_of_tendsto htend

/-- At any regular point `x`, compatible `s ∈ S^C(x)`, and critical neuron `c ∈ C(x)`, the
one-sided directional derivative along the feasible axis `ã_{x,s,c}` equals `⟨ã_{x,s,c}, ∇_s⟩`. -/
theorem rightDeriv_feasibleAxis (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hreg : f.IsRegularPoint x)
    {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x)
    {c : NeuronIdx n} (hc : c ∈ f.criticalIndices x) :
    f.rightDeriv x (f.feasibleAxis x s c) = inner ℝ (f.feasibleAxis x s c) (f.gradient s) :=
  f.rightDeriv_eq_inner_gradient_of_mem_feasibleDirections hs
    (f.feasibleAxis_mem_feasibleDirections hreg hs hc)

/-- At any regular point `x`, compatible `s ∈ S^C(x)`, and critical neuron `c ∈ C(x)`, the
one-sided directional derivative along the region-separating axis `a_{x, s_c, c}` equals
`⟨ã_{x,s,c}, ∇_s⟩`. -/
theorem rightDeriv_regionSeparatingAxis (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hreg : f.IsRegularPoint x)
    {s : ActivationPattern n} (hs : s ∈ f.compatiblePatterns x)
    {c : NeuronIdx n} (hc : c ∈ f.criticalIndices x) :
    f.rightDeriv x (f.regionSeparatingAxis x (s c.1 c.2) c) =
      inner ℝ (f.feasibleAxis x s c) (f.gradient s) := by
  rw [f.regionSeparatingAxis_eq_feasibleAxis_of_isRegularPoint hreg hc hs]
  exact f.rightDeriv_feasibleAxis hreg hs hc

/-! ### §A.5: Local Conic Expansion Around a Regular Vertex (`cor:localexpansion`) -/

/-- Critical-index form of Corollary `cor:localexpansion` (matching `eq:proofDirectionConvex`):
around a regular vertex `x` on a non-critical constancy ball `B_{ε*}(x)`, for every
`v ∈ B_{ε*}(0)` and every `s ∈ S^C(x + v)`, `v` expands as a non-negative combination of the
region-separating axes `(a_{x, s_c, c})_{c ∈ C(x)}` and `f(x + v)` expands linearly in their
one-sided directional derivatives. -/
theorem local_expansion_of_isRegularVertex (f : ReLUNetwork n)
    {x v : EuclideanSpace ℝ (Fin (n 0))} {εStar : ℝ} {s : ActivationPattern n}
    (hx : f.IsRegularVertex x)
    (hconst : ∀ c : NeuronIdx n, c ∉ f.criticalIndices x →
      ∀ y ∈ Metric.ball x εStar, f.hyperplanePattern y c.1 c.2 = f.hyperplanePattern x c.1 c.2)
    (hv : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n 0))) εStar)
    (hs_v : s ∈ f.compatiblePatterns (x + v)) :
    s ∈ f.compatiblePatterns x ∧
      ∃ α : NeuronIdx n → ℝ,
        (∀ c ∈ f.criticalIndices x, 0 ≤ α c) ∧
        v = ∑ c ∈ f.criticalIndices x, α c • f.regionSeparatingAxis x (s c.1 c.2) c ∧
        f.eval (x + v) = f.eval x +
          ∑ c ∈ f.criticalIndices x,
            α c * f.rightDeriv x (f.regionSeparatingAxis x (s c.1 c.2) c) := by
  have hreg : f.IsRegularPoint x := isRegularPoint_of_isRegularVertex hx
  have hxv_ball : x + v ∈ Metric.ball x εStar := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    simpa [Metric.mem_ball, dist_eq_norm] using hv
  have hs_x : s ∈ f.compatiblePatterns x := by
    rw [f.mem_compatiblePatterns_iff, isCompatible_iff] at hs_v ⊢
    intro l j
    by_cases hc : (⟨l, j⟩ : NeuronIdx n) ∈ f.criticalIndices x
    · rw [f.hyperplanePattern_eq_zero_of_mem_criticalIndices hc]
      simp
    · rw [← hconst ⟨l, j⟩ hc (x + v) hxv_ball]
      exact hs_v l j
  have hv_feas : v ∈ f.feasibleDirections s x :=
    f.mem_feasibleDirections_of_mem_compatiblePatterns hs_x hs_v
  obtain ⟨α, hα_nonneg, hv_sum⟩ := (f.mem_feasibleDirections_iff_nonneg_sum hx hs_x v).mp hv_feas
  have hv_axes : v = ∑ c ∈ f.criticalIndices x, α c • f.regionSeparatingAxis x (s c.1 c.2) c := by
    rw [hv_sum]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [f.regionSeparatingAxis_eq_feasibleAxis hx hc hs_x]
  have heval : f.eval (x + v) = f.eval x +
      ∑ c ∈ f.criticalIndices x, α c * f.rightDeriv x (f.regionSeparatingAxis x (s c.1 c.2) c) := by
    rw [← f.subjEval_eq_eval_of_mem hs_v, hv_sum, f.subjEval_add, f.subjEval_eq_eval_of_mem hs_x,
      sum_inner]
    congr 1
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [real_inner_smul_left, f.rightDeriv_regionSeparatingAxis hreg hs_x hc]
  exact ⟨hs_x, α, hα_nonneg, hv_axes, heval⟩

/-- Verbatim `Fin (n 0)`-indexed form of Corollary `cor:localexpansion`: at a regular vertex `x` on
a non-critical constancy ball `B_{ε*}(x)`, every `v ∈ B_{ε*}(0)` admits non-negative coefficients
`α : Fin (n 0) → ℝ` and region-separating axes `a : Fin (n 0) → ℝ^{n₀}` in `A(x)` such that
`v = ∑ i, α i • a i` and `f(x + v) = f(x) + ∑ i, α i * f.rightDeriv x (a i)`. -/
theorem local_expansion_fin_of_isRegularVertex (f : ReLUNetwork n)
    {x v : EuclideanSpace ℝ (Fin (n 0))} {εStar : ℝ}
    (hx : f.IsRegularVertex x)
    (hconst : ∀ c : NeuronIdx n, c ∉ f.criticalIndices x →
      ∀ y ∈ Metric.ball x εStar, f.hyperplanePattern y c.1 c.2 = f.hyperplanePattern x c.1 c.2)
    (hv : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n 0))) εStar) :
    ∃ (α : Fin (n 0) → ℝ) (a : Fin (n 0) → EuclideanSpace ℝ (Fin (n 0))),
      (∀ i, 0 ≤ α i) ∧
      (∀ i, a i ∈ f.regionSeparatingAxes x) ∧
      v = ∑ i : Fin (n 0), α i • a i ∧
      f.eval (x + v) = f.eval x + ∑ i : Fin (n 0), α i * f.rightDeriv x (a i) := by
  let s := f.activationPattern (x + v)
  have hs_v : s ∈ f.compatiblePatterns (x + v) := f.activationPattern_mem_compatiblePatterns (x + v)
  obtain ⟨_, αC, hαC, hvC, hevalC⟩ :=
    f.local_expansion_of_isRegularVertex hx hconst hv hs_v
  have hcard : Fintype.card (f.criticalIndices x) = Fintype.card (Fin (n 0)) := by
    rw [Fintype.card_coe, Fintype.card_fin, hx.card_criticalIndices]
  let e : Fin (n 0) ≃ f.criticalIndices x := (Fintype.equivOfCardEq hcard).symm
  refine ⟨fun i ↦ αC (e i).1, fun i ↦ f.regionSeparatingAxis x (s (e i).1.1 (e i).1.2) (e i).1,
    fun i ↦ hαC (e i).1 (e i).2,
    fun i ↦ (f.mem_regionSeparatingAxes_iff x _).mpr ⟨s (e i).1.1 (e i).1.2, (e i).1, (e i).2, rfl⟩,
    ?_, ?_⟩
  · rw [hvC, ← Finset.sum_attach (s := f.criticalIndices x)]
    exact (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm
  · rw [hevalC, ← Finset.sum_attach (s := f.criticalIndices x)]
    congr 1
    exact (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm

/-- Ball-existence version of Corollary `cor:localexpansion` at any regular vertex `x`. -/
theorem exists_ball_local_expansion_fin (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hx : f.IsRegularVertex x) :
    ∃ εStar > 0, ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n 0))) εStar,
      ∃ (α : Fin (n 0) → ℝ) (a : Fin (n 0) → EuclideanSpace ℝ (Fin (n 0))),
        (∀ i, 0 ≤ α i) ∧
        (∀ i, a i ∈ f.regionSeparatingAxes x) ∧
        v = ∑ i : Fin (n 0), α i • a i ∧
        f.eval (x + v) = f.eval x + ∑ i : Fin (n 0), α i * f.rightDeriv x (a i) := by
  obtain ⟨εStar, hεStar, hconst⟩ := f.exists_ball_noncritical_const x
  exact ⟨εStar, hεStar, fun v hv ↦ f.local_expansion_fin_of_isRegularVertex hx hconst hv⟩

/-! ### §2.8: Necessary and Sufficient Optimality Condition at a Regular Vertex -/

/-- Canonical `IsLocalMin` is equivalent to the existence of an open ball on which `f.eval x` is
the least value. -/
theorem isLocalMin_iff_exists_ball_isLeast (f : ReLUNetwork n)
    (x : EuclideanSpace ℝ (Fin (n 0))) :
    IsLocalMin f.eval x ↔ ∃ ε > 0, IsLeast (f.eval '' Metric.ball x ε) (f.eval x) := by
  rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
  constructor
  · rintro ⟨ε, hε, hball⟩
    refine ⟨ε, hε, ⟨x, Metric.mem_ball_self hε, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hball hy
  · rintro ⟨ε, hε, _, hlb⟩
    refine ⟨ε, hε, fun y hy ↦ hlb ⟨y, hy, rfl⟩⟩

/-- Canonical `IsLocalMin` is equivalent to the paper's infimum condition
`∃ ε > 0, f(x) = inf {f(y) | y ∈ B_ε(x)}` from Proposition `prop:localMinimum`. -/
theorem isLocalMin_iff_exists_ball_eq_sInf (f : ReLUNetwork n)
    (x : EuclideanSpace ℝ (Fin (n 0))) :
    IsLocalMin f.eval x ↔ ∃ ε > 0, f.eval x = sInf (f.eval '' Metric.ball x ε) := by
  rw [f.isLocalMin_iff_exists_ball_isLeast x]
  constructor
  · rintro ⟨ε, hε, hleast⟩
    exact ⟨ε, hε, hleast.csInf_eq.symm⟩
  · rintro ⟨ε, hε, hEq⟩
    have hcomp : IsCompact (Metric.closedBall x ε) := isCompact_closedBall x ε
    have hbdd_closed : BddBelow (f.eval '' Metric.closedBall x ε) :=
      (hcomp.image f.continuous_eval).bddBelow
    have hbdd : BddBelow (f.eval '' Metric.ball x ε) :=
      hbdd_closed.mono (Set.image_mono Metric.ball_subset_closedBall)
    refine ⟨ε, hε, ⟨x, Metric.mem_ball_self hε, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [hEq]
    exact csInf_le hbdd ⟨y, hy, rfl⟩

/-- If `x` is a local minimum of `f.eval`, then every one-sided directional derivative at `x` is
non-negative. -/
theorem rightDeriv_nonneg_of_isLocalMin (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hmin : IsLocalMin f.eval x)
    (v : EuclideanSpace ℝ (Fin (n 0))) :
    0 ≤ f.rightDeriv x v := by
  rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hmin
  obtain ⟨ε, hε, hball⟩ := hmin
  have htend := f.tendsto_rightDeriv x v
  have hnonneg : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ t⁻¹ * (f.eval (x + t • v) - f.eval x) := by
    have hδ : 0 < ε / (‖v‖ + 1) := div_pos hε (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    have hmem : x + t • v ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1.le]
      have h1 : t * ‖v‖ ≤ (ε / (‖v‖ + 1)) * ‖v‖ :=
        mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg v)
      have h2 : (ε / (‖v‖ + 1)) * ‖v‖ < (ε / (‖v‖ + 1)) * (‖v‖ + 1) :=
        mul_lt_mul_of_pos_left (lt_add_one ‖v‖) hδ
      have h3 : (ε / (‖v‖ + 1)) * (‖v‖ + 1) = ε := div_mul_cancel₀ ε (by positivity)
      linarith
    exact mul_nonneg (inv_nonneg.mpr ht.1.le) (sub_nonneg.mpr (hball hmem))
  exact ge_of_tendsto htend hnonneg

/-- Right-derivative optimality characterization at a regular vertex: `x` is a local minimum iff
`f.rightDeriv x a ≥ 0` for every region-separating axis `a ∈ A(x)`. -/
theorem isLocalMin_iff_rightDeriv_nonneg (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hx : f.IsRegularVertex x) :
    IsLocalMin f.eval x ↔ ∀ a ∈ f.regionSeparatingAxes x, 0 ≤ f.rightDeriv x a := by
  constructor
  · intro hmin a _
    exact f.rightDeriv_nonneg_of_isLocalMin hmin a
  · intro hpos
    obtain ⟨εStar, hεStar, hexp⟩ := f.exists_ball_local_expansion_fin hx
    rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
    refine ⟨εStar, hεStar, fun y hy ↦ ?_⟩
    have hv : y - x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n 0))) εStar := by
      simpa [Metric.mem_ball, dist_eq_norm] using hy
    obtain ⟨α, a, hα, ha, _, heval⟩ := hexp (y - x) hv
    rw [add_sub_cancel] at heval
    rw [heval]
    have hsum : 0 ≤ ∑ i : Fin (n 0), α i * f.rightDeriv x (a i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hα i) (hpos (a i) (ha i))
    linarith

/-- Proposition `prop:localMinimum` (verbatim): at a regular vertex `x`, `x` is a local minimum of
`f` iff for every region-separating axis `a ∈ A(x)` there exist a compatible pattern `s ∈ S^C(x)`
and a subjective critical neuron `c ∈ C̃_s(x)` with `a = ã_{x,s,c}` and `⟨ã_{x,s,c}, ∇_s⟩ ≥ 0`. -/
theorem isLocalMin_iff_regionSeparatingAxes (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hx : f.IsRegularVertex x) :
    IsLocalMin f.eval x ↔
      ∀ a ∈ f.regionSeparatingAxes x,
        ∃ s ∈ f.compatiblePatterns x, ∃ c ∈ f.subjCriticalIndices s x,
          a = f.feasibleAxis x s c ∧ 0 ≤ inner ℝ (f.feasibleAxis x s c) (f.gradient s) := by
  have hreg : f.IsRegularPoint x := isRegularPoint_of_isRegularVertex hx
  rw [f.isLocalMin_iff_rightDeriv_nonneg hx]
  constructor
  · intro hpos a ha
    obtain ⟨r, c, hc, rfl⟩ := (f.mem_regionSeparatingAxes_iff x a).mp ha
    obtain ⟨s, hs, hbit⟩ := f.exists_compatiblePattern_at_criticalIndex x hc r
    have hax : f.regionSeparatingAxis x r c = f.feasibleAxis x s c := by
      rw [← hbit]
      exact f.regionSeparatingAxis_eq_feasibleAxis hx hc hs
    have hderiv : f.rightDeriv x (f.regionSeparatingAxis x r c) =
        inner ℝ (f.feasibleAxis x s c) (f.gradient s) := by
      rw [hax]
      exact f.rightDeriv_feasibleAxis hreg hs hc
    refine ⟨s, hs, c, by rwa [← hreg.criticalIndices_eq_subj hs], hax, ?_⟩
    rw [← hderiv]
    exact hpos _ ha
  · intro hcond a ha
    obtain ⟨s, hs, c, hc_subj, rfl, hinner⟩ := hcond a ha
    have hc : c ∈ f.criticalIndices x := by rwa [hreg.criticalIndices_eq_subj hs]
    rw [f.rightDeriv_feasibleAxis hreg hs hc]
    exact hinner

/-- Ball-infimum form of Proposition `prop:localMinimum` matching the exact displayed equivalence in
`DRLProgramming.tex`. -/
theorem exists_ball_eq_sInf_iff_regionSeparatingAxes (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hx : f.IsRegularVertex x) :
    (∃ ε > 0, f.eval x = sInf (f.eval '' Metric.ball x ε)) ↔
      ∀ a ∈ f.regionSeparatingAxes x,
        ∃ s ∈ f.compatiblePatterns x, ∃ c ∈ f.subjCriticalIndices s x,
          a = f.feasibleAxis x s c ∧ 0 ≤ inner ℝ (f.feasibleAxis x s c) (f.gradient s) :=
  (f.isLocalMin_iff_exists_ball_eq_sInf x).symm.trans
    (f.isLocalMin_iff_regionSeparatingAxes hx)

/-- The `2 n₀` universal-pattern optimality test at a regular vertex `x`: `x` is a local minimum
iff `⟨ã_{x,s,c}, ∇_s⟩ ≥ 0` for every bit `r : Bool`, critical neuron `c ∈ C(x)`, and compatible
pattern `s ∈ S^C(x)` with `s_c = r`. -/
theorem isLocalMin_iff_forall_critical_bit (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hx : f.IsRegularVertex x) :
    IsLocalMin f.eval x ↔
      ∀ (r : Bool) (c : NeuronIdx n), c ∈ f.criticalIndices x →
        ∀ s ∈ f.compatiblePatterns x, s c.1 c.2 = r →
          0 ≤ inner ℝ (f.feasibleAxis x s c) (f.gradient s) := by
  have hreg : f.IsRegularPoint x := isRegularPoint_of_isRegularVertex hx
  rw [f.isLocalMin_iff_rightDeriv_nonneg hx]
  constructor
  · intro hpos r c hc s hs hbit
    have hmem : f.regionSeparatingAxis x r c ∈ f.regionSeparatingAxes x :=
      (f.mem_regionSeparatingAxes_iff x _).mpr ⟨r, c, hc, rfl⟩
    have h0 := hpos _ hmem
    rw [← hbit, f.rightDeriv_regionSeparatingAxis hreg hs hc] at h0
    exact h0
  · intro hall a ha
    obtain ⟨r, c, hc, rfl⟩ := (f.mem_regionSeparatingAxes_iff x a).mp ha
    obtain ⟨s, hs, hbit⟩ := f.exists_compatiblePattern_at_criticalIndex x hc r
    rw [← hbit, f.rightDeriv_regionSeparatingAxis hreg hs hc]
    exact hall r c hc s hs hbit

/-- The `2 n₀` existential-pattern optimality test at a regular vertex `x`: for each of the `2 n₀`
pairs `(r, c) ∈ Bool × C(x)`, checking a single compatible pattern `s ∈ S^C(x)` with `s_c = r`
suffices to test local minimality. -/
theorem isLocalMin_iff_exists_critical_bit (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hx : f.IsRegularVertex x) :
    IsLocalMin f.eval x ↔
      ∀ (r : Bool) (c : NeuronIdx n), c ∈ f.criticalIndices x →
        ∃ s ∈ f.compatiblePatterns x, s c.1 c.2 = r ∧
          0 ≤ inner ℝ (f.feasibleAxis x s c) (f.gradient s) := by
  have hreg : f.IsRegularPoint x := isRegularPoint_of_isRegularVertex hx
  rw [f.isLocalMin_iff_rightDeriv_nonneg hx]
  constructor
  · intro hpos r c hc
    obtain ⟨s, hs, hbit⟩ := f.exists_compatiblePattern_at_criticalIndex x hc r
    refine ⟨s, hs, hbit, ?_⟩
    have h0 := hpos _ ((f.mem_regionSeparatingAxes_iff x _).mpr ⟨r, c, hc, rfl⟩)
    rw [← hbit, f.rightDeriv_regionSeparatingAxis hreg hs hc] at h0
    exact h0
  · intro hex a ha
    obtain ⟨r, c, hc, rfl⟩ := (f.mem_regionSeparatingAxes_iff x a).mp ha
    obtain ⟨s, hs, hbit, hinner⟩ := hex r c hc
    rw [← hbit, f.rightDeriv_regionSeparatingAxis hreg hs hc]
    exact hinner

/-! ### §2.8 & §A.5: Strict and Non-Strict Local Minima vs. Vertices (`lem:minimumVertex`) -/

/-- Along any vector `v ∈ Ker^C(x)` in the critical kernel, `f.eval (x + t • v)` is affine in `t`
on a symmetric open interval `(-δ, δ)` with slope `⟨v, ∇_s⟩` for `s = S(x)`. -/
private theorem exists_symm_interval_affine_of_mem_criticalKernel (f : ReLUNetwork n)
    {x v : EuclideanSpace ℝ (Fin (n 0))} (hv : v ∈ f.criticalKernel x) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      f.activationPattern x ∈ f.compatiblePatterns (x + t • v) ∧
        f.eval (x + t • v) = f.eval x + t * inner ℝ v (f.gradient (f.activationPattern x)) := by
  obtain ⟨ε, hε, hkern⟩ := f.exists_ball_hyperplanePattern_eq_inter_criticalKernel x
  let δ : ℝ := ε / (‖v‖ + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  let s := f.activationPattern x
  have hsx : s ∈ f.compatiblePatterns x := f.activationPattern_mem_compatiblePatterns x
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hball0 : t • v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n 0))) ε := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
    have h1 : |t| * ‖v‖ ≤ δ * ‖v‖ := mul_le_mul_of_nonneg_right ht.le (norm_nonneg v)
    have h2 : δ * ‖v‖ < δ * (‖v‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one ‖v‖) hδ
    have h3 : δ * (‖v‖ + 1) = ε := div_mul_cancel₀ ε (by positivity)
    linarith
  have hmem_rhs : t • v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n 0))) ε ∩
      (f.criticalKernel x : Set (EuclideanSpace ℝ (Fin (n 0)))) :=
    ⟨hball0, Submodule.smul_mem _ t hv⟩
  have hH_eq : f.hyperplanePattern (x + t • v) = f.hyperplanePattern x := by
    have hmem_lhs : t • v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n 0))) ε ∩
        {u | f.hyperplanePattern (x + u) = f.hyperplanePattern x} :=
      hkern ▸ hmem_rhs
    exact hmem_lhs.2
  have hs_t : s ∈ f.compatiblePatterns (x + t • v) := by
    rw [f.mem_compatiblePatterns_iff, hH_eq]
    exact (f.mem_compatiblePatterns_iff x s).mp hsx
  refine ⟨hs_t, ?_⟩
  rw [← f.subjEval_eq_eval_of_mem hs_t, f.subjEval_add_smul, f.subjEval_eq_eval_of_mem hsx]

/-- If `x` is a local minimum of `f.eval`, then the gradient `∇_{S(x)}` is orthogonal to the
critical kernel `Ker^C(x)`. -/
theorem inner_gradient_eq_zero_of_isLocalMin_of_mem_criticalKernel (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hmin : IsLocalMin f.eval x)
    {v : EuclideanSpace ℝ (Fin (n 0))} (hv : v ∈ f.criticalKernel x) :
    inner ℝ v (f.gradient (f.activationPattern x)) = 0 := by
  rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hmin
  obtain ⟨ε, hε, hball⟩ := hmin
  obtain ⟨δ, hδ, haff⟩ := f.exists_symm_interval_affine_of_mem_criticalKernel hv
  let t : ℝ := min (δ / 2) (ε / (2 * (‖v‖ + 1)))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have ht_lt_δ : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hball_pm : ∀ r : ℝ, |r| = t → x + r • v ∈ Metric.ball x ε := by
    intro r hr
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hr]
    have h1 : t * ‖v‖ ≤ (ε / (2 * (‖v‖ + 1))) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg v)
    have h2 : (ε / (2 * (‖v‖ + 1))) * ‖v‖ < (ε / (2 * (‖v‖ + 1))) * (‖v‖ + 1) :=
      mul_lt_mul_of_pos_left (lt_add_one ‖v‖) (by positivity)
    have h3 : (ε / (2 * (‖v‖ + 1))) * (‖v‖ + 1) = ε / 2 := by
      field_simp [show (‖v‖ + 1 : ℝ) ≠ 0 by positivity]
    linarith
  have hpos_eval := (haff t (by rw [abs_of_pos ht_pos]; exact ht_lt_δ)).2
  have hneg_eval := (haff (-t) (by rw [abs_neg, abs_of_pos ht_pos]; exact ht_lt_δ)).2
  have hge_pos : f.eval x ≤ f.eval (x + t • v) := hball (hball_pm t (abs_of_pos ht_pos))
  have hge_neg : f.eval x ≤ f.eval (x + (-t) • v) :=
    hball (hball_pm (-t) (by rw [abs_neg, abs_of_pos ht_pos]))
  rw [hpos_eval] at hge_pos
  rw [hneg_eval] at hge_neg
  have hmul_nonneg : 0 ≤ t * inner ℝ v (f.gradient (f.activationPattern x)) := by linarith
  have hmul_nonpos : t * inner ℝ v (f.gradient (f.activationPattern x)) ≤ 0 := by linarith
  have hmul_zero : t * inner ℝ v (f.gradient (f.activationPattern x)) = 0 :=
    le_antisymm hmul_nonpos hmul_nonneg
  exact (mul_eq_zero.mp hmul_zero).resolve_left ht_pos.ne'

/-- First part of Lemma `lem:minimumVertex` (unconditional): every strict local minimum of a ReLU
network is a vertex (`Ker^C(x) = ⊥`). -/
theorem isVertex_of_isStrictLocalMin (f : ReLUNetwork n)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hx : PaperLib.Filter.IsStrictLocalMin f.eval x) :
    f.IsVertex x := by
  rw [f.isVertex_iff_criticalKernel_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  by_contra hv_ne
  obtain ⟨ε, hε, hstrict⟩ :=
    (PaperLib.Filter.isStrictLocalMin_iff.trans Metric.eventually_nhds_iff).mp hx
  obtain ⟨δ, hδ, haff⟩ := f.exists_symm_interval_affine_of_mem_criticalKernel hv
  let t : ℝ := min (δ / 2) (ε / (2 * (‖v‖ + 1)))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have ht_lt_δ : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hball_pm : ∀ r : ℝ, |r| = t → x + r • v ∈ Metric.ball x ε := by
    intro r hr
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hr]
    have h1 : t * ‖v‖ ≤ (ε / (2 * (‖v‖ + 1))) * ‖v‖ :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg v)
    have h2 : (ε / (2 * (‖v‖ + 1))) * ‖v‖ < (ε / (2 * (‖v‖ + 1))) * (‖v‖ + 1) :=
      mul_lt_mul_of_pos_left (lt_add_one ‖v‖) (by positivity)
    have h3 : (ε / (2 * (‖v‖ + 1))) * (‖v‖ + 1) = ε / 2 := by
      field_simp [show (‖v‖ + 1 : ℝ) ≠ 0 by positivity]
    linarith
  have hne_pos : x + t • v ≠ x := fun h ↦
    hv_ne ((smul_eq_zero.mp (add_left_cancel (h.trans (add_zero x).symm))).resolve_left ht_pos.ne')
  have hne_neg : x + (-t) • v ≠ x := fun h ↦
    hv_ne ((smul_eq_zero.mp (add_left_cancel (h.trans (add_zero x).symm))).resolve_left
      (neg_ne_zero.mpr ht_pos.ne'))
  have hlt_pos : f.eval x < f.eval (x + t • v) :=
    hstrict (hball_pm t (abs_of_pos ht_pos)) hne_pos
  have hlt_neg : f.eval x < f.eval (x + (-t) • v) :=
    hstrict (hball_pm (-t) (by rw [abs_neg, abs_of_pos ht_pos])) hne_neg
  rw [(haff t (by rw [abs_of_pos ht_pos]; exact ht_lt_δ)).2] at hlt_pos
  rw [(haff (-t) (by rw [abs_neg, abs_of_pos ht_pos]; exact ht_lt_δ)).2] at hlt_neg
  linarith

/-- Sharp repaired second part of Lemma `lem:minimumVertex`: if the network admits at least one
vertex (`∃ x₀, f.IsVertex x₀`), then for every local minimum `x` (strict or non-strict), there
exists a vertex `x'` with `f.eval x' = f.eval x`. -/
theorem exists_isVertex_eval_eq_of_isLocalMin (f : ReLUNetwork n)
    (hvert : ∃ x₀, f.IsVertex x₀)
    {x : EuclideanSpace ℝ (Fin (n 0))} (hmin : IsLocalMin f.eval x) :
    ∃ x' : EuclideanSpace ℝ (Fin (n 0)), f.IsVertex x' ∧ f.eval x' = f.eval x := by
  classical
  let s := f.activationPattern x
  have hsx : s ∈ f.compatiblePatterns x := f.activationPattern_mem_compatiblePatterns x
  let K : Set (EuclideanSpace ℝ (Fin (n 0))) :=
    {y | s ∈ f.compatiblePatterns y ∧ y - x ∈ f.criticalKernel x}
  have hxK : x ∈ K := ⟨hsx, by simp⟩
  let N := Fintype.card (NeuronIdx n)
  let achieved : Finset ℕ := (Finset.range (N + 1)).filter fun k ↦
    ∃ y ∈ K, (f.subjCriticalIndices s y).card = k
  have hach_ne : achieved.Nonempty := by
    refine ⟨(f.subjCriticalIndices s x).card, Finset.mem_filter.mpr ⟨?_, x, hxK, rfl⟩⟩
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _))
  let kMax := achieved.max' hach_ne
  have hkMax_mem : kMax ∈ achieved := Finset.max'_mem achieved hach_ne
  obtain ⟨y, hyK, hyCard⟩ := (Finset.mem_filter.mp hkMax_mem).2
  have hy_eval : f.eval y = f.eval x := by
    have hgrad : inner ℝ (y - x) (f.gradient s) = 0 :=
      f.inner_gradient_eq_zero_of_isLocalMin_of_mem_criticalKernel hmin hyK.2
    rw [← f.subjEval_eq_eval_of_mem hyK.1,
      show y = x + (y - x) from (add_sub_cancel x y).symm,
      f.subjEval_add, f.subjEval_eq_eval_of_mem hsx, hgrad, add_zero]
  refine ⟨y, ?_, hy_eval⟩
  by_contra hnotv
  rw [f.isVertex_iff_criticalKernel_eq_bot, Submodule.eq_bot_iff] at hnotv
  push Not at hnotv
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := hnotv
  have hsub_crit : f.subjCriticalIndices s x ⊆ f.subjCriticalIndices s y := by
    intro c hc
    rw [f.mem_subjCriticalIndices_iff_eq_zero_and_ne_zero] at hc ⊢
    refine ⟨?_, hc.2⟩
    have hinner0 : inner ℝ (y - x) (f.normalVec s c.1 c.2) = 0 := by
      have hker := hyK.2
      rw [f.criticalKernel_eq_subjCriticalKernel hsx,
        f.mem_subjCriticalKernel_iff_forall_inner_eq_zero] at hker
      exact hker c ((f.mem_subjCriticalIndices_iff_eq_zero_and_ne_zero s x c).mpr hc)
    rw [show y = x + (y - x) from (add_sub_cancel x y).symm, f.subjReluArgs_add, hc.1, hinner0,
      add_zero]
  have hker_le : f.criticalKernel y ≤ f.criticalKernel x := by
    intro v hv
    rw [f.criticalKernel_eq_subjCriticalKernel hyK.1,
      f.mem_subjCriticalKernel_iff_forall_inner_eq_zero] at hv
    rw [f.criticalKernel_eq_subjCriticalKernel hsx,
      f.mem_subjCriticalKernel_iff_forall_inner_eq_zero]
    exact fun c hc ↦ hv c (hsub_crit hc)
  obtain ⟨c₀, hc₀_ne⟩ := exists_inner_normalVec_ne_zero_of_exists_isVertex f hvert s hw₀_ne
  have hsign_ne : 2 * (actVal (s c₀.1 c₀.2) - 1 / 2) ≠ 0 := by
    cases s c₀.1 c₀.2 <;> norm_num
  have hor_ne : inner ℝ w₀ (f.orientedNormalVec s c₀.1 c₀.2) ≠ 0 := by
    rw [f.inner_orientedNormalVec_eq]
    exact mul_ne_zero hsign_ne hc₀_ne
  obtain ⟨w, hw_mem, hw_neg⟩ :
      ∃ w ∈ f.criticalKernel y, inner ℝ w (f.orientedNormalVec s c₀.1 c₀.2) < 0 := by
    rcases lt_or_gt_of_ne hor_ne with hlt | hgt
    · exact ⟨w₀, hw₀_mem, hlt⟩
    · refine ⟨-w₀, Submodule.neg_mem _ hw₀_mem, ?_⟩
      rw [inner_neg_left]
      linarith
  have hw_subj : w ∈ f.subjCriticalKernel s y := by
    rwa [← f.criticalKernel_eq_subjCriticalKernel hyK.1]
  have hignore : ∀ c ∈ f.subjCriticalIndices s y,
      f.subjReluArgs s y c.1 c.2 = 0 ∧ inner ℝ w (f.normalVec s c.1 c.2) = 0 := by
    intro c hc
    exact ⟨f.subjReluArgs_eq_zero_of_mem_subjCriticalIndices hc,
      (f.mem_subjCriticalKernel_iff_forall_inner_eq_zero s y w).mp hw_subj c hc⟩
  have hzero : ∀ c : NeuronIdx n,
      f.subjReluArgs s y c.1 c.2 = 0 → 0 ≤ inner ℝ w (f.orientedNormalVec s c.1 c.2) := by
    intro c hc0
    by_cases hn0 : f.normalVec s c.1 c.2 = 0
    · rw [f.inner_orientedNormalVec_eq, hn0, inner_zero_right, mul_zero]
    · have hc_mem : c ∈ f.subjCriticalIndices s y :=
        (f.mem_subjCriticalIndices_iff_eq_zero_and_ne_zero s y c).mpr ⟨hc0, hn0⟩
      rw [f.inner_orientedNormalVec_eq, (hignore c hc_mem).2, mul_zero]
  have hc₀_not_ign : c₀ ∉ f.subjCriticalIndices s y := by
    intro hc₀_mem
    have h0 := (hignore c₀ hc₀_mem).2
    rw [f.inner_orientedNormalVec_eq, h0, mul_zero] at hw_neg
    exact lt_irrefl 0 hw_neg
  have hcand_ne : (f.advanceMaxCandidates w s (f.subjCriticalIndices s y)).Nonempty :=
    ⟨c₀, (f.mem_advanceMaxCandidates_iff w s (f.subjCriticalIndices s y) c₀).mpr
      ⟨hc₀_not_ign, hw_neg⟩⟩
  cases hres : f.advanceMaxResult y w s (f.subjCriticalIndices s y) with
  | none =>
    have hempty := (f.advanceMaxResult_eq_none_iff y w s (f.subjCriticalIndices s y)).mp hres
    exact hcand_ne.ne_empty hempty
  | some p =>
    rcases p with ⟨tStar, cStar⟩
    obtain ⟨htStar, hcStar_not, ⟨_, hcStar_norm⟩, hcStar_zero, hseg, hign_zero⟩ :=
      f.advanceMax_some_spec hyK.1 hignore hzero hres
    let y' := y + tStar • w
    have hy'_compat : s ∈ f.compatiblePatterns y' :=
      (hseg tStar ⟨htStar.le, le_rfl⟩).1
    have hy'_ker : y' - x ∈ f.criticalKernel x := by
      have hsub : y' - x = (y - x) + tStar • w := by
        dsimp only [y']; abel
      rw [hsub]
      exact Submodule.add_mem _ hyK.2 (Submodule.smul_mem _ tStar (hker_le hw_mem))
    have hy'K : y' ∈ K := ⟨hy'_compat, hy'_ker⟩
    have hcStar_in : cStar ∈ f.subjCriticalIndices s y' :=
      (f.mem_subjCriticalIndices_iff_eq_zero_and_ne_zero s y' cStar).mpr ⟨hcStar_zero, hcStar_norm⟩
    have hsub_y' : insert cStar (f.subjCriticalIndices s y) ⊆ f.subjCriticalIndices s y' := by
      intro c hc
      rw [Finset.mem_insert] at hc
      rcases hc with rfl | hc_old
      · exact hcStar_in
      · exact (f.mem_subjCriticalIndices_iff_eq_zero_and_ne_zero s y' c).mpr
          ⟨hign_zero c hc_old, f.normalVec_ne_zero_of_mem_subjCriticalIndices hc_old⟩
    have hcard_lt : kMax < (f.subjCriticalIndices s y').card := by
      have hle : (insert cStar (f.subjCriticalIndices s y)).card ≤
          (f.subjCriticalIndices s y').card := Finset.card_le_card hsub_y'
      rw [Finset.card_insert_of_notMem hcStar_not, hyCard] at hle
      exact Nat.lt_of_succ_le hle
    have hmem_ach : (f.subjCriticalIndices s y').card ∈ achieved := by
      refine Finset.mem_filter.mpr ⟨?_, y', hy'K, rfl⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _))
    exact not_lt_of_ge (Finset.le_max' achieved _ hmem_ach) hcard_lt

/-! ### §4.3.2: Opposite-Axes Structure in One-Hidden-Layer Networks -/

/-- Barrodale–Roberts opposite-axes identity for one-hidden-layer ReLU networks (`L = 1`): at any
regular point `x` and critical neuron `c ∈ C(x)`, the two region-separating axes along `c` are
exact negatives of one another: `a_{x, true, c} = -a_{x, false, c}`. -/
theorem one_hidden_layer_regionSeparatingAxis_true_eq_neg_false {n : Fin 2 → ℕ}
    (f : ReLUNetwork n) {x : EuclideanSpace ℝ (Fin (n 0))} (hreg : f.IsRegularPoint x)
    {c : NeuronIdx n} (hc : c ∈ f.criticalIndices x) :
    f.regionSeparatingAxis x true c = -f.regionSeparatingAxis x false c := by
  obtain ⟨s₁, hs₁, hbit₁⟩ := f.exists_compatiblePattern_at_criticalIndex x hc true
  let s₀ := flipPattern s₁ c
  have hs₀ : s₀ ∈ f.compatiblePatterns x :=
    f.flipPattern_mem_compatiblePatterns hs₁ (f.hyperplanePattern_eq_zero_of_mem_criticalIndices hc)
  have hbit₀ : s₀ c.1 c.2 = false := by
    rw [show s₀ = flipPattern s₁ c from rfl, flipPattern_self, hbit₁]
    rfl
  rw [← hbit₁, f.regionSeparatingAxis_eq_feasibleAxis_of_isRegularPoint hreg hc hs₁,
    ← hbit₀, f.regionSeparatingAxis_eq_feasibleAxis_of_isRegularPoint hreg hc hs₀]
  have hnorm_eq : ∀ c' : NeuronIdx n, f.normalVec s₀ c'.1 c'.2 = f.normalVec s₁ c'.1 c'.2 := by
    intro c'
    refine f.normalVec_congr_lt c'.2 fun k hk ↦ ?_
    have hk0 : c'.1 = 0 := Subsingleton.elim c'.1 0
    rw [hk0] at hk
    exact absurd hk (Nat.not_lt_zero k.val)
  have hor_other : ∀ c' : NeuronIdx n, c' ≠ c →
      f.orientedNormalVec s₀ c'.1 c'.2 = f.orientedNormalVec s₁ c'.1 c'.2 := by
    intro c' hne
    rw [f.orientedNormalVec_eq_smul, f.orientedNormalVec_eq_smul, hnorm_eq c']
    have hbit' : s₀ c'.1 c'.2 = s₁ c'.1 c'.2 := flipPattern_ne s₁ (l := c'.1) (j := c'.2) hne
    rw [hbit']
  have hspan_eq :
      Submodule.span ℝ
          ((fun c' : NeuronIdx n ↦ f.orientedNormalVec s₀ c'.1 c'.2) ''
            (f.criticalIndices x : Set (NeuronIdx n))) =
        Submodule.span ℝ
          ((fun c' : NeuronIdx n ↦ f.orientedNormalVec s₁ c'.1 c'.2) ''
            (f.criticalIndices x : Set (NeuronIdx n))) := by
    refine le_antisymm ?_ ?_ <;> rw [Submodule.span_le] <;> rintro _ ⟨c', hc', rfl⟩
    · by_cases hcc' : c' = c
      · subst hcc'
        change f.orientedNormalVec (flipPattern s₁ c') c'.1 c'.2 ∈ _
        rw [f.orientedNormalVec_flipPattern_self]
        exact Submodule.neg_mem _ (Submodule.subset_span ⟨c', hc', rfl⟩)
      · change f.orientedNormalVec s₀ c'.1 c'.2 ∈ _
        rw [hor_other c' hcc']
        exact Submodule.subset_span ⟨c', hc', rfl⟩
    · by_cases hcc' : c' = c
      · subst hcc'
        have hneg : f.orientedNormalVec s₁ c'.1 c'.2 = -f.orientedNormalVec s₀ c'.1 c'.2 := by
          rw [show s₀ = flipPattern s₁ c' from rfl, f.orientedNormalVec_flipPattern_self, neg_neg]
        change f.orientedNormalVec s₁ c'.1 c'.2 ∈ _
        rw [hneg]
        exact Submodule.neg_mem _ (Submodule.subset_span ⟨c', hc', rfl⟩)
      · change f.orientedNormalVec s₁ c'.1 c'.2 ∈ _
        rw [← hor_other c' hcc']
        exact Submodule.subset_span ⟨c', hc', rfl⟩
  have hmem_span : -f.feasibleAxis x s₀ c ∈
      Submodule.span ℝ
        ((fun c' : NeuronIdx n ↦ f.orientedNormalVec s₁ c'.1 c'.2) ''
          (f.criticalIndices x : Set (NeuronIdx n))) := by
    rw [← hspan_eq]
    exact Submodule.neg_mem _ (f.feasibleAxis_mem_span hreg hs₀ hc)
  refine (f.feasibleAxis_unique_of_mem_span hreg hs₁ hc hmem_span ?_).symm
  intro c' hc'
  rw [inner_neg_left]
  by_cases hcc' : c' = c
  · subst hcc'
    have hneg : f.orientedNormalVec s₁ c'.1 c'.2 = -f.orientedNormalVec s₀ c'.1 c'.2 := by
      rw [show s₀ = flipPattern s₁ c' from rfl, f.orientedNormalVec_flipPattern_self, neg_neg]
    rw [hneg, inner_neg_right, neg_neg, f.inner_feasibleAxis_orientedNormalVec hreg hs₀ hc' hc']
  · rw [← hor_other c' hcc', f.inner_feasibleAxis_orientedNormalVec hreg hs₀ hc hc']
    simp [Ne.symm hcc']

/-- Barrodale–Roberts positive-collinearity corollary for one-hidden-layer networks (`L = 1`): at
any regular vertex `x` and critical neuron `c ∈ C(x)`, there exists `α > 0` (namely `α = 1`)
such that `a_{x, true, c} = -α • a_{x, false, c}`. -/
theorem one_hidden_layer_exists_pos_regionSeparatingAxis_neg {n : Fin 2 → ℕ}
    (f : ReLUNetwork n) {x : EuclideanSpace ℝ (Fin (n 0))} (hx : f.IsRegularVertex x)
    {c : NeuronIdx n} (hc : c ∈ f.criticalIndices x) :
    ∃ α : ℝ, 0 < α ∧
      f.regionSeparatingAxis x true c = -(α • f.regionSeparatingAxis x false c) :=
  ⟨1, zero_lt_one, by
    rw [one_smul]
    exact f.one_hidden_layer_regionSeparatingAxis_true_eq_neg_false
      (isRegularPoint_of_isRegularVertex hx) hc⟩

end ReLUNetwork

/-! ### Contrast with Two-Hidden-Layer Networks (`exampleAxesNet`) -/

/-- Contrast with §4.3.2 for deeper networks: in the two-hidden-layer kink example
`exampleAxesNet` at `exampleAxesPoint = (1, 0)`, the two region-separating axes along critical
neuron `(0, 1)` are `(0, -1)` and `(1, 1)`, which are not collinear. -/
theorem exampleAxesNet_not_collinear_regionSeparatingAxis_01 :
    ¬ ∃ α : ℝ,
      exampleAxesNet.regionSeparatingAxis exampleAxesPoint true ⟨(0 : Fin 2), (1 : Fin 2)⟩ =
        -(α • exampleAxesNet.regionSeparatingAxis exampleAxesPoint false
          ⟨(0 : Fin 2), (1 : Fin 2)⟩) := by
  rintro ⟨α, hα⟩
  rw [exampleAxesNet_regionSeparatingAxis_true_01,
    exampleAxesNet_regionSeparatingAxis_false_01] at hα
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp (0 : Fin 2)) hα
  change (1 : ℝ) = -(α * 0) at h0
  norm_num at h0

/-! ### Source Erratum Counterexample for Unconditioned Non-Strict `lem:minimumVertex` -/

/-- Width tuple `(2, 1)` for `minimumVertexCounterexampleNet`. -/
private abbrev mvWidths : Fin 2 → ℕ := ![2, 1]

/-- Unique hidden neuron index `(0, 0)` of `minimumVertexCounterexampleNet`. -/
private abbrev mvIdx00 : NeuronIdx mvWidths := ⟨(0 : Fin 1), (0 : Fin 1)⟩

/-- Helper constructing a 2D Euclidean vector typed at `Fin (mvWidths 0)`. -/
private def mvVec2 (a b : ℝ) : EuclideanSpace ℝ (Fin (mvWidths 0)) :=
  WithLp.toLp 2 (![a, b] : Fin 2 → ℝ)

/-- One-hidden-layer regular network `f(x₁, x₂) = max(x₁, 0)` of architecture `(2, 1, 1)`
demonstrating that a regular ReLU network with positive depth and widths can admit a non-strict
local minimum while having no vertices at all. -/
def minimumVertexCounterexampleNet : ReLUNetwork ![2, 1] where
  weight
    | ⟨0, _⟩ => !![1, 0]
  bias
    | ⟨0, _⟩ => ![0]
  outWeight := ![1]
  outBias := 0

/-- The non-strict local minimum point `(-1, 0) ∈ ℝ²` of `minimumVertexCounterexampleNet`. -/
def minimumVertexCounterexamplePoint : EuclideanSpace ℝ (Fin (![2, 1] 0)) :=
  WithLp.toLp 2 ![-1, 0]

/-- Explicit ReLU argument of the unique hidden neuron of `minimumVertexCounterexampleNet`. -/
theorem minimumVertexCounterexampleNet_reluArgs (x : EuclideanSpace ℝ (Fin (![2, 1] 0))) :
    minimumVertexCounterexampleNet.reluArgs x (0 : Fin 1) (0 : Fin 1) = x.ofLp (0 : Fin 2) := by
  have hr0 : minimumVertexCounterexampleNet.reluArgs x 0 =
      !![(1 : ℝ), 0] *ᵥ x.ofLp + ![(0 : ℝ)] :=
    (minimumVertexCounterexampleNet.reluArgs_def x 0).trans
      (congrArg (fun v ↦ minimumVertexCounterexampleNet.weight 0 *ᵥ v +
        minimumVertexCounterexampleNet.bias 0)
        (minimumVertexCounterexampleNet.layerOut_zero x))
  exact (congrFun hr0 (0 : Fin 1)).trans (by simp [dotProduct, Fin.sum_univ_two])

/-- Closed-form evaluation `f(x₁, x₂) = max(x₁, 0)` of `minimumVertexCounterexampleNet`. -/
theorem minimumVertexCounterexampleNet_eval (x : EuclideanSpace ℝ (Fin (![2, 1] 0))) :
    minimumVertexCounterexampleNet.eval x = max (x.ofLp (0 : Fin 2)) 0 := by
  have hev := minimumVertexCounterexampleNet.eval_def x
  have h1 : minimumVertexCounterexampleNet.layerOut x (1 : Fin 2) (0 : Fin 1) =
      max (x.ofLp (0 : Fin 2)) 0 := by
    simpa [minimumVertexCounterexampleNet_reluArgs] using
      minimumVertexCounterexampleNet.layerOut_succ_eq_max_reluArgs x (0 : Fin 1) (0 : Fin 1)
  rw [hev]
  change dotProduct (![1] : Fin 1 → ℝ) (minimumVertexCounterexampleNet.layerOut x (1 : Fin 2)) + 0 =
    max (x.ofLp (0 : Fin 2)) 0
  simp only [dotProduct, Fin.sum_univ_one, Matrix.cons_val_zero, one_mul, add_zero]
  exact h1

/-- The unique hidden neuron of `minimumVertexCounterexampleNet` has constant normal vector
`(1, 0) ≠ 0`. -/
private theorem minimumVertexCounterexampleNet_normalVec (s : ActivationPattern ![2, 1]) :
    minimumVertexCounterexampleNet.normalVec s mvIdx00.1 mvIdx00.2 = mvVec2 1 0 := by
  ext r
  have ha := minimumVertexCounterexampleNet.normalVec_apply s mvIdx00.1 mvIdx00.2 r
  have hM' : minimumVertexCounterexampleNet.subjLayerMatrix s mvIdx00.1.castSucc =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := minimumVertexCounterexampleNet.subjLayerMatrix_zero s
  change (minimumVertexCounterexampleNet.normalVec s mvIdx00.1 mvIdx00.2).ofLp r =
    (mvVec2 1 0).ofLp r
  rw [ha, hM']
  change (!![(1 : ℝ), 0] * (1 : Matrix (Fin 2) (Fin 2) ℝ)) (0 : Fin 1) r =
    (![(1 : ℝ), 0] : Fin 2 → ℝ) r
  rw [Matrix.mul_one]; fin_cases r <;> rfl

/-- `minimumVertexCounterexampleNet` is a regular ReLU network everywhere on `ℝ²`. -/
theorem minimumVertexCounterexampleNet_isRegular :
    minimumVertexCounterexampleNet.IsRegular := by
  rw [ReLUNetwork.isRegular_def]; intro x; rw [ReLUNetwork.isRegularPoint_def]; intro s _
  have hall : ∀ c : NeuronIdx mvWidths, c = mvIdx00 := by
    rintro ⟨l, j⟩; have hl : l = 0 := Subsingleton.elim l 0; subst hl
    have hj : j = (0 : Fin 1) := Fin.ext (Nat.lt_one_iff.mp j.isLt); subst hj; rfl
  rw [Fintype.linearIndependent_iff]; intro g hg i
  have huniv :
      (Finset.univ : Finset (minimumVertexCounterexampleNet.subjCriticalIndices s x)) = {i} := by
    ext j; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subtype.ext ((hall j.1).trans (hall i.1).symm)
  rw [huniv, Finset.sum_singleton] at hg
  have hn : minimumVertexCounterexampleNet.normalVec s i.1.1 i.1.2 = mvVec2 1 0 := by
    rw [hall i.1]; exact minimumVertexCounterexampleNet_normalVec s
  rw [hn] at hg
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (mvWidths 0)) ↦ v.ofLp (0 : Fin 2)) hg
  change g i * 1 = 0 at h0; linarith

/-- Counterexample to the unconditioned non-strict claim of Lemma `lem:minimumVertex`:
`minimumVertexCounterexampleNet` is a regular one-hidden-layer network on `ℝ²` (`L = 1`, positive
widths `2, 1`), `minimumVertexCounterexamplePoint = (-1, 0)` is a non-strict local minimum of
`minimumVertexCounterexampleNet.eval`, yet the network has no vertices at all. -/
theorem minimumVertex_nonStrict_counterexample :
    minimumVertexCounterexampleNet.IsRegular ∧
      IsLocalMin minimumVertexCounterexampleNet.eval minimumVertexCounterexamplePoint ∧
      ¬ PaperLib.Filter.IsStrictLocalMin minimumVertexCounterexampleNet.eval
          minimumVertexCounterexamplePoint ∧
      ∀ x' : EuclideanSpace ℝ (Fin (![2, 1] 0)), ¬ minimumVertexCounterexampleNet.IsVertex x' := by
  refine ⟨minimumVertexCounterexampleNet_isRegular, ?_, ?_, ?_⟩
  · rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
    refine ⟨1, zero_lt_one, fun y _ ↦ ?_⟩
    rw [minimumVertexCounterexampleNet_eval, minimumVertexCounterexampleNet_eval]
    have hx0 : minimumVertexCounterexamplePoint.ofLp (0 : Fin 2) = -1 := rfl
    rw [hx0, max_eq_right (by norm_num : (-1 : ℝ) ≤ 0)]
    exact le_max_right _ _
  · rw [PaperLib.Filter.isStrictLocalMin_iff, Metric.eventually_nhds_iff]; push Not; intro ε hε
    let y : EuclideanSpace ℝ (Fin (mvWidths 0)) := mvVec2 (-1) (ε / 2)
    refine ⟨y, ?_, ?_, ?_⟩
    · rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have hsq : ∑ i : Fin (mvWidths 0), ‖(y - minimumVertexCounterexamplePoint).ofLp i‖ ^ 2 =
          (ε / 2) ^ 2 := by
        change ∑ i : Fin 2, ‖(y - minimumVertexCounterexamplePoint).ofLp i‖ ^ 2 = (ε / 2) ^ 2
        rw [Fin.sum_univ_two]
        have h0 : (y - minimumVertexCounterexamplePoint).ofLp (0 : Fin 2) = 0 := by
          change (-1 : ℝ) - (-1 : ℝ) = 0; ring
        have h1 : (y - minimumVertexCounterexamplePoint).ofLp (1 : Fin 2) = ε / 2 := by
          change ε / 2 - 0 = ε / 2; ring
        rw [h0, h1, norm_zero, zero_pow two_ne_zero, zero_add, Real.norm_of_nonneg (by positivity)]
      rw [hsq, Real.sqrt_sq (by positivity)]; linarith
    · intro hEq
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin (mvWidths 0)) ↦ v.ofLp (1 : Fin 2)) hEq
      change ε / 2 = 0 at h1; linarith
    · rw [minimumVertexCounterexampleNet_eval, minimumVertexCounterexampleNet_eval]
      have hx0 : minimumVertexCounterexamplePoint.ofLp (0 : Fin 2) = -1 := rfl
      have hy0 : y.ofLp (0 : Fin 2) = -1 := rfl
      rw [hx0, hy0]
  · intro x' hx'
    have hker : LinearMap.ker (minimumVertexCounterexampleNet.weight (0 : Fin 1)).mulVecLin = ⊥ :=
      minimumVertexCounterexampleNet.exists_isVertex_implies_firstWeight_injective zero_lt_one hx'
    let w : Fin (mvWidths (0 : Fin 1).castSucc) → ℝ := (![0, 1] : Fin 2 → ℝ)
    have hw_ker :
        w ∈ LinearMap.ker (minimumVertexCounterexampleNet.weight (0 : Fin 1)).mulVecLin := by
      rw [LinearMap.mem_ker]; ext j
      change (!![(1 : ℝ), 0] *ᵥ (![0, 1] : Fin 2 → ℝ)) j = 0
      fin_cases j; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hker] at hw_ker
    have hw0 : w = 0 := (Submodule.mem_bot ℝ).mp hw_ker
    have h1 := congrFun hw0 (1 : Fin 2); change (1 : ℝ) = 0 at h1; norm_num at h1

/-! ### Concrete Two-Dimensional Regular Vertex Local-Minimum Witnesses -/

/-- Width tuple `(2, 2)` for `localMinWitnessNet`. -/
private abbrev lmWidths : Fin 2 → ℕ := ![2, 2]

/-- Hidden neuron index `(0, 0)` of `localMinWitnessNet`. -/
private abbrev lmIdx00 : NeuronIdx lmWidths := ⟨(0 : Fin 1), (0 : Fin 2)⟩

/-- Hidden neuron index `(0, 1)` of `localMinWitnessNet`. -/
private abbrev lmIdx01 : NeuronIdx lmWidths := ⟨(0 : Fin 1), (1 : Fin 2)⟩

/-- Helper constructing a 2D Euclidean vector typed at `Fin (lmWidths 0)`. -/
private def lmVec2 (a b : ℝ) : EuclideanSpace ℝ (Fin (lmWidths 0)) :=
  WithLp.toLp 2 (![a, b] : Fin 2 → ℝ)

/-- Inner product of two `lmVec2` vectors. -/
private theorem inner_lmVec2 (a₁ b₁ a₂ b₂ : ℝ) :
    inner ℝ (lmVec2 a₁ b₁) (lmVec2 a₂ b₂) = a₂ * a₁ + b₂ * b₁ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change dotProduct (![a₂, b₂] : Fin 2 → ℝ) (![a₁, b₁] : Fin 2 → ℝ) = a₂ * a₁ + b₂ * b₁
  simp [dotProduct, Fin.sum_univ_two]

/-- One-hidden-layer regular network `f(x₁, x₂) = max(x₁, 0) + max(x₂, 0)` on `ℝ²` (`L = 1`,
widths `(2, 2, 1)`), serving as a non-vacuous regular-vertex local-minimum witness for
Proposition `prop:localMinimum`. -/
def localMinWitnessNet : ReLUNetwork ![2, 2] where
  weight
    | ⟨0, _⟩ => !![1, 0; 0, 1]
  bias
    | ⟨0, _⟩ => ![0, 0]
  outWeight := ![1, 1]
  outBias := 0

/-- Origin `(0, 0) ∈ ℝ²`, the unique regular vertex and global/local minimum of
`localMinWitnessNet`. -/
def localMinWitnessPoint : EuclideanSpace ℝ (Fin (![2, 2] 0)) :=
  WithLp.toLp 2 ![0, 0]

/-- Zero-th coordinate of `localMinWitnessPoint` is `0`. -/
theorem localMinWitnessPoint_coord0 : localMinWitnessPoint.ofLp (0 : Fin 2) = 0 := by rfl

/-- First coordinate of `localMinWitnessPoint` is `0`. -/
theorem localMinWitnessPoint_coord1 : localMinWitnessPoint.ofLp (1 : Fin 2) = 0 := by rfl

/-- Explicit ReLU arguments of `localMinWitnessNet`. -/
theorem localMinWitnessNet_reluArgs (x : EuclideanSpace ℝ (Fin (![2, 2] 0))) :
    localMinWitnessNet.reluArgs x (0 : Fin 1) (0 : Fin 2) = x.ofLp (0 : Fin 2) ∧
      localMinWitnessNet.reluArgs x (0 : Fin 1) (1 : Fin 2) = x.ofLp (1 : Fin 2) := by
  have hr0 : localMinWitnessNet.reluArgs x 0 =
      !![(1 : ℝ), 0; 0, 1] *ᵥ x.ofLp + ![(0 : ℝ), 0] :=
    (localMinWitnessNet.reluArgs_def x 0).trans
      (congrArg (fun v ↦ localMinWitnessNet.weight 0 *ᵥ v + localMinWitnessNet.bias 0)
        (localMinWitnessNet.layerOut_zero x))
  constructor
  · exact (congrFun hr0 (0 : Fin 2)).trans (by simp [dotProduct, Fin.sum_univ_two])
  · exact (congrFun hr0 (1 : Fin 2)).trans (by simp [dotProduct, Fin.sum_univ_two])

/-- Hidden weight matrix of `localMinWitnessNet` is the `2 × 2` identity matrix. -/
theorem localMinWitnessNet_weight_zero :
    localMinWitnessNet.weight (0 : Fin 1) = !![(1 : ℝ), 0; 0, 1] := by rfl

/-- Closed-form evaluation `f(x₁, x₂) = max(x₁, 0) + max(x₂, 0)` of `localMinWitnessNet`. -/
theorem localMinWitnessNet_eval (x : EuclideanSpace ℝ (Fin (![2, 2] 0))) :
    localMinWitnessNet.eval x = max (x.ofLp (0 : Fin 2)) 0 + max (x.ofLp (1 : Fin 2)) 0 := by
  have hev := localMinWitnessNet.eval_def x
  have hArgs := localMinWitnessNet_reluArgs x
  have h0 : localMinWitnessNet.layerOut x (1 : Fin 2) (0 : Fin 2) = max (x.ofLp (0 : Fin 2)) 0 := by
    simpa [hArgs.1] using localMinWitnessNet.layerOut_succ_eq_max_reluArgs x (0 : Fin 1) (0 : Fin 2)
  have h1 : localMinWitnessNet.layerOut x (1 : Fin 2) (1 : Fin 2) = max (x.ofLp (1 : Fin 2)) 0 := by
    simpa [hArgs.2] using localMinWitnessNet.layerOut_succ_eq_max_reluArgs x (0 : Fin 1) (1 : Fin 2)
  rw [hev]
  change dotProduct (![1, 1] : Fin 2 → ℝ) (localMinWitnessNet.layerOut x (1 : Fin 2)) + 0 =
    max (x.ofLp (0 : Fin 2)) 0 + max (x.ofLp (1 : Fin 2)) 0
  simp [dotProduct, Fin.sum_univ_two, h0, h1]

/-- The two hidden-layer normal vectors of `localMinWitnessNet` are the standard basis vectors
`(1, 0)` and `(0, 1)` for every activation pattern `s`. -/
private theorem localMinWitnessNet_normalVec (s : ActivationPattern ![2, 2]) :
    localMinWitnessNet.normalVec s lmIdx00.1 lmIdx00.2 = lmVec2 1 0 ∧
      localMinWitnessNet.normalVec s lmIdx01.1 lmIdx01.2 = lmVec2 0 1 := by
  have hM' : localMinWitnessNet.subjLayerMatrix s (0 : Fin 1).castSucc =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) := localMinWitnessNet.subjLayerMatrix_zero s
  constructor <;> ext r
  · rw [localMinWitnessNet.normalVec_apply s lmIdx00.1 lmIdx00.2 r, hM']
    change (!![(1 : ℝ), 0; 0, 1] * (1 : Matrix (Fin 2) (Fin 2) ℝ)) (0 : Fin 2) r =
      (![(1 : ℝ), 0] : Fin 2 → ℝ) r
    rw [Matrix.mul_one]; fin_cases r <;> rfl
  · rw [localMinWitnessNet.normalVec_apply s lmIdx01.1 lmIdx01.2 r, hM']
    change (!![(1 : ℝ), 0; 0, 1] * (1 : Matrix (Fin 2) (Fin 2) ℝ)) (1 : Fin 2) r =
      (![(0 : ℝ), 1] : Fin 2 → ℝ) r
    rw [Matrix.mul_one]; fin_cases r <;> rfl

/-- The origin `localMinWitnessPoint = (0, 0)` is a regular vertex of `localMinWitnessNet`. -/
theorem localMinWitnessNet_isRegularVertex :
    localMinWitnessNet.IsRegularVertex localMinWitnessPoint := by
  have hsubj : ∀ s ∈ localMinWitnessNet.compatiblePatterns localMinWitnessPoint,
      localMinWitnessNet.subjCriticalIndices s localMinWitnessPoint = {lmIdx00, lmIdx01} := by
    intro s hs
    obtain ⟨hn0, hn1⟩ := localMinWitnessNet_normalVec s
    have hEqA := localMinWitnessNet.reluArgs_eq_subjReluArgs_of_mem hs
    have hArgs := localMinWitnessNet_reluArgs localMinWitnessPoint
    ext ⟨l, j⟩
    rw [localMinWitnessNet.mem_subjCriticalIndices_iff_eq_zero_and_ne_zero,
      Finset.mem_insert, Finset.mem_singleton]
    have hl : l = 0 := Subsingleton.elim l 0
    subst hl
    change (localMinWitnessNet.subjReluArgs s localMinWitnessPoint 0 j = 0 ∧
        localMinWitnessNet.normalVec s 0 j ≠ 0) ↔
      (⟨(0 : Fin 1), j⟩ : NeuronIdx lmWidths) = lmIdx00 ∨
        (⟨(0 : Fin 1), j⟩ : NeuronIdx lmWidths) = lmIdx01
    fin_cases j
    · refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨?_, ?_⟩⟩
      · change localMinWitnessNet.subjReluArgs s localMinWitnessPoint lmIdx00.1 lmIdx00.2 = 0
        rw [← congrFun (congrFun hEqA lmIdx00.1) lmIdx00.2, hArgs.1]; rfl
      · change localMinWitnessNet.normalVec s lmIdx00.1 lmIdx00.2 ≠ 0
        rw [hn0]; intro h0
        have := congrArg (fun v : EuclideanSpace ℝ (Fin (lmWidths 0)) ↦ v.ofLp (0 : Fin 2)) h0
        change (1 : ℝ) = 0 at this; norm_num at this
    · refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨?_, ?_⟩⟩
      · change localMinWitnessNet.subjReluArgs s localMinWitnessPoint lmIdx01.1 lmIdx01.2 = 0
        rw [← congrFun (congrFun hEqA lmIdx01.1) lmIdx01.2, hArgs.2]; rfl
      · change localMinWitnessNet.normalVec s lmIdx01.1 lmIdx01.2 ≠ 0
        rw [hn1]; intro h0
        have := congrArg (fun v : EuclideanSpace ℝ (Fin (lmWidths 0)) ↦ v.ofLp (1 : Fin 2)) h0
        change (1 : ℝ) = 0 at this; norm_num at this
  have hreg : localMinWitnessNet.IsRegularPoint localMinWitnessPoint := by
    rw [ReLUNetwork.isRegularPoint_def]; intro s hs
    obtain ⟨hn0, hn1⟩ := localMinWitnessNet_normalVec s
    have hsub := hsubj s hs
    rw [Fintype.linearIndependent_iff]; intro g hg i
    let c0 : localMinWitnessNet.subjCriticalIndices s localMinWitnessPoint :=
      ⟨lmIdx00, by rw [hsub]; simp⟩
    let c1 : localMinWitnessNet.subjCriticalIndices s localMinWitnessPoint :=
      ⟨lmIdx01, by rw [hsub]; simp⟩
    have hne : c0 ≠ c1 := fun h ↦ by cases congrArg Subtype.val h
    have huniv :
        (Finset.univ : Finset (localMinWitnessNet.subjCriticalIndices s localMinWitnessPoint)) =
          {c0, c1} := by
      ext ⟨c, hc⟩; have hc' := hc
      rw [hsub, Finset.mem_insert, Finset.mem_singleton] at hc'
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases hc' with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
    rw [huniv, Finset.sum_pair hne] at hg
    have hv0 : localMinWitnessNet.normalVec s c0.1.1 c0.1.2 = lmVec2 1 0 := hn0
    have hv1 : localMinWitnessNet.normalVec s c1.1.1 c1.1.2 = lmVec2 0 1 := hn1
    rw [hv0, hv1] at hg
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin (lmWidths 0)) ↦ v.ofLp (0 : Fin 2)) hg
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin (lmWidths 0)) ↦ v.ofLp (1 : Fin 2)) hg
    change g c0 * 1 + g c1 * 0 = 0 at h0
    change g c0 * 0 + g c1 * 1 = 0 at h1
    have hi : i ∈ ({c0, c1} : Finset _) := by rw [← huniv]; exact Finset.mem_univ i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> linarith
  have hvtx : localMinWitnessNet.IsVertex localMinWitnessPoint := by
    rw [localMinWitnessNet.isVertex_iff_criticalKernel_eq_bot, Submodule.eq_bot_iff]
    let s := localMinWitnessNet.activationPattern localMinWitnessPoint
    have hs := localMinWitnessNet.activationPattern_mem_compatiblePatterns localMinWitnessPoint
    obtain ⟨hn0, hn1⟩ := localMinWitnessNet_normalVec s
    intro v hv
    rw [localMinWitnessNet.criticalKernel_eq_subjCriticalKernel hs,
      localMinWitnessNet.mem_subjCriticalKernel_iff_forall_inner_eq_zero, hsubj s hs] at hv
    have h0 := hv lmIdx00 (by simp)
    have h1 := hv lmIdx01 (by simp)
    have hv_eq : v = lmVec2 (v.ofLp (0 : Fin 2)) (v.ofLp (1 : Fin 2)) := by
      ext r; fin_cases r <;> rfl
    rw [hn0, hv_eq, inner_lmVec2] at h0
    rw [hn1, hv_eq, inner_lmVec2] at h1
    have hv0 : v.ofLp (0 : Fin 2) = 0 := by linarith
    have hv1 : v.ofLp (1 : Fin 2) = 0 := by linarith
    ext r; fin_cases r <;> [exact hv0; exact hv1]
  exact (localMinWitnessNet.isRegularVertex_def localMinWitnessPoint).mpr ⟨hvtx, hreg⟩

/-- The origin `(0, 0)` is a local minimum of `localMinWitnessNet` (witnessing the positive branch
of Proposition `prop:localMinimum` at a genuine two-dimensional regular vertex). -/
theorem localMinWitnessNet_isLocalMin :
    IsLocalMin localMinWitnessNet.eval localMinWitnessPoint := by
  rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
  refine ⟨1, zero_lt_one, fun y _ ↦ ?_⟩
  rw [localMinWitnessNet_eval, localMinWitnessNet_eval]
  have h0 : localMinWitnessPoint.ofLp (0 : Fin 2) = 0 := rfl
  have h1 : localMinWitnessPoint.ofLp (1 : Fin 2) = 0 := rfl
  rw [h0, h1, max_self, add_zero]
  exact add_nonneg (le_max_right _ _) (le_max_right _ _)

/-- All four region-separating directional optimality checks of Proposition `prop:localMinimum`
hold at `(0, 0)` for `localMinWitnessNet`. -/
theorem localMinWitnessNet_regionSeparatingAxes_nonneg :
    ∀ a ∈ localMinWitnessNet.regionSeparatingAxes localMinWitnessPoint,
      ∃ s ∈ localMinWitnessNet.compatiblePatterns localMinWitnessPoint,
        ∃ c ∈ localMinWitnessNet.subjCriticalIndices s localMinWitnessPoint,
          a = localMinWitnessNet.feasibleAxis localMinWitnessPoint s c ∧
            0 ≤ inner ℝ (localMinWitnessNet.feasibleAxis localMinWitnessPoint s c)
              (localMinWitnessNet.gradient s) :=
  (localMinWitnessNet.isLocalMin_iff_regionSeparatingAxes localMinWitnessNet_isRegularVertex).mp
    localMinWitnessNet_isLocalMin

/-- One-hidden-layer regular network `f(x₁, x₂) = max(x₁, 0) - max(x₂, 0)` on `ℝ²` (`L = 1`,
widths `(2, 2, 1)`), serving as a non-vacuous negative witness for Proposition `prop:localMinimum`
at the regular vertex `(0, 0)` (which is a saddle point rather than a local minimum). -/
def nonLocalMinWitnessNet : ReLUNetwork ![2, 2] where
  weight
    | ⟨0, _⟩ => !![1, 0; 0, 1]
  bias
    | ⟨0, _⟩ => ![0, 0]
  outWeight := ![1, -1]
  outBias := 0

/-- Hidden weight, bias, and output weight parameters of `nonLocalMinWitnessNet`. -/
theorem nonLocalMinWitnessNet_params :
    nonLocalMinWitnessNet.weight (0 : Fin 1) = !![(1 : ℝ), 0; 0, 1] ∧
      nonLocalMinWitnessNet.bias (0 : Fin 1) = ![0, 0] ∧
      nonLocalMinWitnessNet.outWeight = ![(1 : ℝ), -1] := by
  exact ⟨rfl, rfl, rfl⟩

/-- Explicit ReLU arguments of `nonLocalMinWitnessNet`. -/
theorem nonLocalMinWitnessNet_reluArgs (x : EuclideanSpace ℝ (Fin (![2, 2] 0))) :
    nonLocalMinWitnessNet.reluArgs x (0 : Fin 1) (0 : Fin 2) = x.ofLp (0 : Fin 2) ∧
      nonLocalMinWitnessNet.reluArgs x (0 : Fin 1) (1 : Fin 2) = x.ofLp (1 : Fin 2) := by
  have hr0 : nonLocalMinWitnessNet.reluArgs x 0 =
      !![(1 : ℝ), 0; 0, 1] *ᵥ x.ofLp + ![(0 : ℝ), 0] :=
    (nonLocalMinWitnessNet.reluArgs_def x 0).trans
      (congrArg (fun v ↦ nonLocalMinWitnessNet.weight 0 *ᵥ v + nonLocalMinWitnessNet.bias 0)
        (nonLocalMinWitnessNet.layerOut_zero x))
  exact ⟨(congrFun hr0 (0 : Fin 2)).trans (by simp [dotProduct, Fin.sum_univ_two]),
    (congrFun hr0 (1 : Fin 2)).trans (by simp [dotProduct, Fin.sum_univ_two])⟩

/-- Closed-form evaluation `f(x₁, x₂) = max(x₁, 0) - max(x₂, 0)` of `nonLocalMinWitnessNet`. -/
theorem nonLocalMinWitnessNet_eval (x : EuclideanSpace ℝ (Fin (![2, 2] 0))) :
    nonLocalMinWitnessNet.eval x = max (x.ofLp (0 : Fin 2)) 0 - max (x.ofLp (1 : Fin 2)) 0 := by
  have hArgs := nonLocalMinWitnessNet_reluArgs x
  have h0 : nonLocalMinWitnessNet.layerOut x (1 : Fin 2) (0 : Fin 2) =
      max (x.ofLp (0 : Fin 2)) 0 := by
    simpa [hArgs.1] using
      nonLocalMinWitnessNet.layerOut_succ_eq_max_reluArgs x (0 : Fin 1) (0 : Fin 2)
  have h1 : nonLocalMinWitnessNet.layerOut x (1 : Fin 2) (1 : Fin 2) =
      max (x.ofLp (1 : Fin 2)) 0 := by
    simpa [hArgs.2] using
      nonLocalMinWitnessNet.layerOut_succ_eq_max_reluArgs x (0 : Fin 1) (1 : Fin 2)
  rw [nonLocalMinWitnessNet.eval_def]
  change dotProduct (![1, -1] : Fin 2 → ℝ) (nonLocalMinWitnessNet.layerOut x (1 : Fin 2)) + 0 =
    max (x.ofLp (0 : Fin 2)) 0 - max (x.ofLp (1 : Fin 2)) 0
  simp [dotProduct, Fin.sum_univ_two, h0, h1, sub_eq_add_neg]

/-- The origin `(0, 0)` is a regular vertex of `nonLocalMinWitnessNet` that is not a local minimum
(witnessing the negative branch of Proposition `prop:localMinimum`, where moving in direction
`(0, 1)` strictly decreases `f`). -/
theorem nonLocalMinWitnessNet_not_isLocalMin :
    nonLocalMinWitnessNet.IsRegularVertex localMinWitnessPoint ∧
      ¬ IsLocalMin nonLocalMinWitnessNet.eval localMinWitnessPoint := by
  have hw_eq : nonLocalMinWitnessNet.weight = localMinWitnessNet.weight := by
    funext l; have hl : l = 0 := Subsingleton.elim l 0; subst hl; rfl
  have hb_eq : nonLocalMinWitnessNet.bias = localMinWitnessNet.bias := by
    funext l; have hl : l = 0 := Subsingleton.elim l 0; subst hl; rfl
  have hH : ∀ x,
      nonLocalMinWitnessNet.hyperplanePattern x = localMinWitnessNet.hyperplanePattern x := by
    intro x; funext l j; have hl : l = 0 := Subsingleton.elim l 0; subst hl
    rw [ReLUNetwork.hyperplanePattern_apply, ReLUNetwork.hyperplanePattern_apply]
    have h1 := (nonLocalMinWitnessNet.reluArgs_def x 0).trans
      (congrArg (fun v ↦ nonLocalMinWitnessNet.weight 0 *ᵥ v + nonLocalMinWitnessNet.bias 0)
        (nonLocalMinWitnessNet.layerOut_zero x))
    have h2 := (localMinWitnessNet.reluArgs_def x 0).trans
      (congrArg (fun v ↦ localMinWitnessNet.weight 0 *ᵥ v + localMinWitnessNet.bias 0)
        (localMinWitnessNet.layerOut_zero x))
    rw [congrFun h1 j, congrFun h2 j, hw_eq, hb_eq]
  have hcomp : ∀ x, nonLocalMinWitnessNet.compatiblePatterns x =
      localMinWitnessNet.compatiblePatterns x := by
    intro x; ext s
    rw [ReLUNetwork.mem_compatiblePatterns_iff, ReLUNetwork.mem_compatiblePatterns_iff, hH]
  have hsubjC : ∀ s x, nonLocalMinWitnessNet.subjCriticalIndices s x =
      localMinWitnessNet.subjCriticalIndices s x := by
    intro s x; ext c
    rw [ReLUNetwork.mem_subjCriticalIndices_iff_eq_zero_and_ne_zero,
      ReLUNetwork.mem_subjCriticalIndices_iff_eq_zero_and_ne_zero,
      ReLUNetwork.subjReluArgs_eq_inner_add, ReLUNetwork.subjReluArgs_eq_inner_add,
      ReLUNetwork.normalVec_congr_weight hw_eq, ReLUNetwork.normalBias_eq_lower_add_bias,
      ReLUNetwork.normalBias_eq_lower_add_bias, hw_eq, hb_eq,
      ReLUNetwork.subjLayerBias_congr_bias_lt hw_eq fun _ _ ↦ by rw [hb_eq]]
  have hregv : nonLocalMinWitnessNet.IsRegularVertex localMinWitnessPoint := by
    have hbase := (localMinWitnessNet.isRegularVertex_def localMinWitnessPoint).mp
      localMinWitnessNet_isRegularVertex
    refine (nonLocalMinWitnessNet.isRegularVertex_def localMinWitnessPoint).mpr ⟨?_, ?_⟩
    · rw [nonLocalMinWitnessNet.isVertex_iff_criticalKernel_eq_bot]
      have hker_eq : nonLocalMinWitnessNet.criticalKernel localMinWitnessPoint =
          localMinWitnessNet.criticalKernel localMinWitnessPoint := by
        let s := localMinWitnessNet.activationPattern localMinWitnessPoint
        have hs1 := localMinWitnessNet.activationPattern_mem_compatiblePatterns localMinWitnessPoint
        have hs2 : s ∈ nonLocalMinWitnessNet.compatiblePatterns localMinWitnessPoint := by
          rwa [hcomp]
        rw [nonLocalMinWitnessNet.criticalKernel_eq_subjCriticalKernel hs2,
          localMinWitnessNet.criticalKernel_eq_subjCriticalKernel hs1]
        ext v
        rw [ReLUNetwork.mem_subjCriticalKernel_iff_forall_inner_eq_zero,
          ReLUNetwork.mem_subjCriticalKernel_iff_forall_inner_eq_zero, hsubjC]
        exact forall_congr' fun c ↦ imp_congr_right fun _ ↦ by
          rw [ReLUNetwork.normalVec_congr_weight hw_eq]
      rw [hker_eq]
      exact (localMinWitnessNet.isVertex_iff_criticalKernel_eq_bot _).mp hbase.1
    · rw [ReLUNetwork.isRegularPoint_def]
      intro s hs
      have hli := (ReLUNetwork.isRegularPoint_def _ _).mp hbase.2 s (by rwa [← hcomp])
      have hset := hsubjC s localMinWitnessPoint
      let e : nonLocalMinWitnessNet.subjCriticalIndices s localMinWitnessPoint →
          localMinWitnessNet.subjCriticalIndices s localMinWitnessPoint :=
        fun c ↦ ⟨c.1, hset ▸ c.2⟩
      have he_inj : Function.Injective e := fun a b hab ↦
        Subtype.ext (congrArg (Subtype.val :
          localMinWitnessNet.subjCriticalIndices s localMinWitnessPoint → NeuronIdx ![2, 2]) hab)
      have hfun : (fun c : nonLocalMinWitnessNet.subjCriticalIndices s localMinWitnessPoint ↦
            nonLocalMinWitnessNet.normalVec s c.1.1 c.1.2) =
          (fun c : localMinWitnessNet.subjCriticalIndices s localMinWitnessPoint ↦
            localMinWitnessNet.normalVec s c.1.1 c.1.2) ∘ e :=
        funext fun c ↦ ReLUNetwork.normalVec_congr_weight hw_eq s c.1.1 c.1.2
      rw [hfun]
      exact hli.comp e he_inj
  refine ⟨hregv, fun hmin ↦ ?_⟩
  rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hmin
  obtain ⟨ε, hε, hball⟩ := hmin
  let y : EuclideanSpace ℝ (Fin (![2, 2] 0)) := lmVec2 0 (ε / 2)
  have hy_ball : y ∈ Metric.ball localMinWitnessPoint ε := by
    rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
    have hsq : ∑ i : Fin (![2, 2] 0), ‖(y - localMinWitnessPoint).ofLp i‖ ^ 2 = (ε / 2) ^ 2 := by
      change ∑ i : Fin 2, ‖(y - localMinWitnessPoint).ofLp i‖ ^ 2 = (ε / 2) ^ 2
      rw [Fin.sum_univ_two]
      have h0 : (y - localMinWitnessPoint).ofLp (0 : Fin 2) = 0 := by
        change (0 : ℝ) - 0 = 0; ring
      have h1 : (y - localMinWitnessPoint).ofLp (1 : Fin 2) = ε / 2 := by
        change ε / 2 - 0 = ε / 2; ring
      rw [h0, h1, norm_zero, zero_pow two_ne_zero, zero_add, Real.norm_of_nonneg (by positivity)]
    rw [hsq, Real.sqrt_sq (by positivity)]; linarith
  have hle := hball hy_ball
  rw [nonLocalMinWitnessNet_eval, nonLocalMinWitnessNet_eval] at hle
  have hx0 : localMinWitnessPoint.ofLp (0 : Fin 2) = 0 := rfl
  have hx1 : localMinWitnessPoint.ofLp (1 : Fin 2) = 0 := rfl
  have hy0 : y.ofLp (0 : Fin 2) = 0 := rfl
  have hy1 : y.ofLp (1 : Fin 2) = ε / 2 := rfl
  rw [hx0, hx1, hy0, hy1, max_self, max_eq_left (by positivity : (0 : ℝ) ≤ ε / 2)] at hle
  linarith

end Papers.arxiv_2011_14895
