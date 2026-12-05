/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter Ashwin and Claire M. Postlethwaite, "Excitable Networks for Finite State Computation with
Continuous Time Recurrent Neural Networks", arXiv:2012.04129v1, https://arxiv.org/abs/2012.04129.
Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2012_04129.MainTheorem

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Concrete 5-Node CTRNN Counterexample to Bidirectional Graph Realization (Appendix A)

This module constructs an explicit, sink-free admissible 5-vertex directed graph `diamondCycleGraph`
(`0 → 1`, `0 → 2`, `1 → 3`, `2 → 3`, `3 → 4`, `4 → 0`) and proves that at threshold `δ = 1 / 5`
under Theorem 1's canonical parameter vector `defaultParams (1 / 5) ∈ excitableParamOpen (1 / 5)`:

1. `diamondCycleGraph` satisfies `IsAdmissibleGraph` (loopless, oriented, no `Δ`-cliques) and
   `IsSinkFree`;
2. the piecewise-affine CTRNN flow `Φ` directionally realizes `diamondCycleGraph` via
   `excitableNetwork Φ (Set.range ξ) (1 / 5)` (`IsRealisingNetwork`);
3. `Φ` admits a genuine off-plane excitable connection
   `HasExcitableConnection Φ (ξ 0) (ξ 3) (1 / 5)` across the non-edge `(0, 3)`
   (`¬ diamondCycleGraph.Adj 0 3`), witnessed by the symmetric perturbation
   `ζ = ![1, 53/100, 53/100, 0, -3/5] ∈ B_{1/5}(ξ 0)`; and
4. consequently no set `S` can make `(Φ, S, ξ)` a bidirectional realization
   (`IsBidirectionalRealisingNetwork`) of `diamondCycleGraph` at amplitude `1 / 5`.

## Main declarations

- `Papers.«arxiv-2012.04129».diamondCycleGraph`,
  `Papers.«arxiv-2012.04129».instDecidableRelDiamondCycleGraphAdj`,
  `Papers.«arxiv-2012.04129».isAdmissibleGraph_diamondCycleGraph`,
  `Papers.«arxiv-2012.04129».isSinkFree_diamondCycleGraph`: 5-node sink-free admissible diamond
  cycle.
- `Papers.«arxiv-2012.04129».diamondPerturbedState`,
  `Papers.«arxiv-2012.04129».diamondCycleGraph_counterexample_bidirectional`: explicit CTRNN
  counterexample to `IsBidirectionalRealisingNetwork`.

## Source correspondence

Corresponds to `ctrnn_biocyb_resubmission.tex`, Section 2.1
(Theorem 1), Appendix A (line 841), and Appendix B.2 (line 1076).
-/

@[expose] public section

open Filter Matrix Metric Set Topology

namespace Papers.arxiv_2012_04129

section DiamondCounterexample

/-- Five-vertex directed diamond-cycle graph with edges `0 → 1`, `0 → 2`, `1 → 3`, `2 → 3`,
`3 → 4`, and `4 → 0`. -/
def diamondCycleGraph : Digraph (Fin 5) where
  Adj i j :=
    (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨
      (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 0)

/-- Decidability of adjacency in `diamondCycleGraph`. -/
instance instDecidableRelDiamondCycleGraphAdj : DecidableRel diamondCycleGraph.Adj := fun i j ↦ by
  unfold diamondCycleGraph
  infer_instance

/-- Explicit adjacency predicate of `diamondCycleGraph`. -/
@[simp]
lemma diamondCycleGraph_adj_iff (i j : Fin 5) :
    diamondCycleGraph.Adj i j ↔
      (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨
        (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 0) :=
  Iff.rfl

/-- `diamondCycleGraph` is loopless, oriented, and free of `Δ`-cliques. -/
lemma isAdmissibleGraph_diamondCycleGraph : IsAdmissibleGraph diamondCycleGraph := by
  rw [isAdmissibleGraph_iff, Digraph.isLoopless_iff, Digraph.isOriented_iff, hasNoDeltaCliques_iff]
  decide

/-- Every vertex of `diamondCycleGraph` has at least one outgoing edge. -/
lemma isSinkFree_diamondCycleGraph : IsSinkFree diamondCycleGraph := by
  rw [isSinkFree_iff]
  decide

/-- Vertices `0` and `3` are non-adjacent in `diamondCycleGraph`. -/
lemma not_adj_diamondCycleGraph_zero_three : ¬ diamondCycleGraph.Adj 0 3 := by
  decide

/-- Positivity of `(defaultParams (1 / 5)).eps = 1 / 40`. -/
lemma defaultParams_fifth_eps_pos : 0 < (defaultParams (1 / 5)).eps := by
  simp [defaultParams_def]

/-- Off-plane symmetric perturbation `ζ = ![1, 53/100, 53/100, 0, -3/5]` near `ξ 0` (`![1, 2/5, 2/5,
0, -3/5]`), lying inside `B_{1/5}(ξ 0)` and converging under the CTRNN flow to `ξ 3`. -/
noncomputable def diamondPerturbedState : EuclideanSpace ℝ (Fin 5) :=
  (WithLp.equiv 2 (Fin 5 → ℝ)).symm ![1, 53 / 100, 53 / 100, 0, -3 / 5]

/-- Coordinate evaluation of `diamondPerturbedState`. -/
@[simp]
lemma diamondPerturbedState_apply (i : Fin 5) :
    diamondPerturbedState i = (![1, 53 / 100, 53 / 100, 0, -3 / 5] : Fin 5 → ℝ) i :=
  rfl

private lemma isExcitableParam_diamond : IsExcitableParam (1 / 5) (defaultParams (1 / 5)) := by
  have h := defaultParams_mem_excitableParamOpen (by norm_num : (0 : ℝ) < 1 / 5)
    (by norm_num : (1 / 5 : ℝ) < 1 / 2)
  simpa only [excitableParamOpen_def, mem_ofPred_eq, vecToParams_paramsToVec] using h

private noncomputable def diamondPhi : ℝ → ℝ :=
  phiP (defaultParams (1 / 5)).eps (defaultParams (1 / 5)).theta

private noncomputable def diamondFlow : Flow ℝ (EuclideanSpace ℝ (Fin 5)) :=
  let p := defaultParams (1 / 5)
  ctrnnFlow (lipschitzWith_phiP defaultParams_fifth_eps_pos p.theta)
    (ctrnnWeight diamondCycleGraph p.ws p.wm p.wt p.wp) 0

private noncomputable def diamondOrbit (t : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  diamondFlow t diamondPerturbedState

private lemma continuous_diamondOrbit (i : Fin 5) : Continuous fun t : ℝ ↦ diamondOrbit t i :=
  (PiLp.continuous_apply 2 _ i).comp
    (diamondFlow.continuous continuous_id continuous_const)

private lemma diamondOrbit_zero (i : Fin 5) :
    diamondOrbit 0 i = (![1, 53 / 100, 53 / 100, 0, -3 / 5] : Fin 5 → ℝ) i := by
  simp [diamondOrbit]

private lemma diamondPhi_nonneg (x : ℝ) : 0 ≤ diamondPhi x :=
  phiP_nonneg defaultParams_fifth_eps_pos _ x

private lemma diamondPhi_le_one (x : ℝ) : diamondPhi x ≤ 1 :=
  phiP_le_one defaultParams_fifth_eps_pos _ x

private lemma diamondPhi_zero_of_le {x : ℝ} (hx : x ≤ 9 / 20) : diamondPhi x = 0 := by
  have h0 : diamondPhi (9 / 20) = 0 := by
    rw [diamondPhi, phiP_eq_linear] <;> norm_num [defaultParams_def]
  exact le_antisymm ((phiP_mono defaultParams_fifth_eps_pos _ hx).trans_eq h0) (diamondPhi_nonneg x)

private lemma diamondPhi_one_of_ge {x : ℝ} (hx : 11 / 20 ≤ x) : diamondPhi x = 1 := by
  have h1 : diamondPhi (11 / 20) = 1 := by
    rw [diamondPhi, phiP_eq_linear] <;> norm_num [defaultParams_def]
  exact le_antisymm (diamondPhi_le_one x) (h1.symm.trans_le
    (phiP_mono defaultParams_fifth_eps_pos _ hx))

private lemma diamondPhi_at_21_40 : diamondPhi (21 / 40) = 3 / 4 := by
  rw [diamondPhi, phiP_eq_linear] <;> norm_num [defaultParams_def]

private lemma diamondPhi_ge_linear_lower {x : ℝ} (hx : x ≤ 5 / 9) :
    9 * x - 81 / 20 ≤ diamondPhi x := by
  rcases lt_or_ge x (9 / 20) with hlt | hge
  · rw [diamondPhi_zero_of_le hlt.le]; linarith
  · rcases le_or_gt x (11 / 20) with hle | hgt
    · have hlin : diamondPhi x = 10 * x - 9 / 2 := by
        rw [diamondPhi, phiP_eq_linear]
        · norm_num [defaultParams_def]; ring
        · norm_num [defaultParams_def]; linarith
        · norm_num [defaultParams_def]; linarith
      rw [hlin]; linarith
    · rw [diamondPhi_one_of_ge hgt.le]; linarith

private lemma diamondPhi_lipschitz (x y : ℝ) : |diamondPhi x - diamondPhi y| ≤ 10 * |x - y| := by
  have h := (lipschitzWith_phiP defaultParams_fifth_eps_pos
    (defaultParams (1 / 5)).theta).dist_le_mul x y
  have hcoef : (((4 * (defaultParams (1 / 5)).eps)⁻¹.toNNReal : NNReal) : ℝ) = 10 := by
    rw [Real.coe_toNNReal _ (by norm_num [defaultParams_def])]
    norm_num [defaultParams_def]
  simpa only [diamondPhi, Real.dist_eq, hcoef] using h

private lemma hasDerivAt_diamondOrbit_coords (t : ℝ) :
    HasDerivAt (fun s ↦ diamondOrbit s 0)
      (-diamondOrbit t 0 + diamondPhi (diamondOrbit t 0) -
        (3 / 5) * diamondPhi (diamondOrbit t 1) - (3 / 5) * diamondPhi (diamondOrbit t 2) +
        (2 / 5) * diamondPhi (diamondOrbit t 4)) t ∧
    HasDerivAt (fun s ↦ diamondOrbit s 1)
      (-diamondOrbit t 1 + (2 / 5) * diamondPhi (diamondOrbit t 0) +
        diamondPhi (diamondOrbit t 1) - (3 / 5) * diamondPhi (diamondOrbit t 3)) t ∧
    HasDerivAt (fun s ↦ diamondOrbit s 2)
      (-diamondOrbit t 2 + (2 / 5) * diamondPhi (diamondOrbit t 0) +
        diamondPhi (diamondOrbit t 2) - (3 / 5) * diamondPhi (diamondOrbit t 3)) t ∧
    HasDerivAt (fun s ↦ diamondOrbit s 3)
      (-diamondOrbit t 3 + (2 / 5) * diamondPhi (diamondOrbit t 1) +
        (2 / 5) * diamondPhi (diamondOrbit t 2) + diamondPhi (diamondOrbit t 3) -
        (3 / 5) * diamondPhi (diamondOrbit t 4)) t ∧
    HasDerivAt (fun s ↦ diamondOrbit s 4)
      (-diamondOrbit t 4 - (3 / 5) * diamondPhi (diamondOrbit t 0) +
        (2 / 5) * diamondPhi (diamondOrbit t 3) + diamondPhi (diamondOrbit t 4)) t := by
  let p := defaultParams (1 / 5)
  let W := ctrnnWeight diamondCycleGraph p.ws p.wm p.wt p.wp
  have hd : ∀ i : Fin 5, HasDerivAt (fun s ↦ diamondOrbit s i)
      (-diamondOrbit t i + (W i 0 * diamondPhi (diamondOrbit t 0) +
        W i 1 * diamondPhi (diamondOrbit t 1) + W i 2 * diamondPhi (diamondOrbit t 2) +
        W i 3 * diamondPhi (diamondOrbit t 3) + W i 4 * diamondPhi (diamondOrbit t 4))) t := by
    intro i
    have h0 := hasDerivAt_ctrnnFlow_coord
      (lipschitzWith_phiP defaultParams_fifth_eps_pos p.theta) W 0 diamondPerturbedState i t
    refine h0.congr_deriv ?_
    change -diamondOrbit t i + ∑ j : Fin 5, W i j * diamondPhi (diamondOrbit t j) + 0 = _
    rw [add_zero, Fin.sum_univ_five]
  have hw : ∀ i j : Fin 5, W i j =
      (if i = j then (1 : ℝ) else 0) + (2 / 5) * diamondCycleGraph.adjMatrix ℝ j i +
        (-3 / 5) * diamondCycleGraph.adjMatrix ℝ i j := fun i j ↦ by
    simp only [W, p, defaultParams_def, ctrnnWeight_def]; ring
  refine ⟨(hd 0).congr_deriv ?_, (hd 1).congr_deriv ?_, (hd 2).congr_deriv ?_,
    (hd 3).congr_deriv ?_, (hd 4).congr_deriv ?_⟩ <;>
  · simp only [hw, Digraph.adjMatrix_apply, diamondCycleGraph_adj_iff]
    norm_num
    ring

private lemma exists_first_hit_Icc {a b B : ℝ} {g : ℝ → ℝ} (hcont : Continuous g)
    (ha : g a < B) (hex : ∃ s ∈ Icc a b, B ≤ g s) :
    ∃ ts ∈ Ioc a b, g ts = B ∧ ∀ r ∈ Ico a ts, g r < B := by
  let S : Set ℝ := {s ∈ Icc a b | B ≤ g s}
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_Ici.preimage hcont)
  have hS_bdd : BddBelow S := ⟨a, fun _ hs ↦ hs.1.1⟩
  let ts := sInf S
  have hts_mem : ts ∈ S := hS_closed.csInf_mem hex hS_bdd
  have ha_lt_ts : a < ts := lt_of_le_of_ne hts_mem.1.1 fun h0 ↦
    not_le_of_gt ha (h0 ▸ hts_mem.2)
  have hbefore : ∀ r ∈ Ico a ts, g r < B := fun r hr ↦ by
    by_contra hbad; push Not at hbad
    exact not_le_of_gt hr.2 (csInf_le hS_bdd ⟨⟨hr.1, hr.2.le.trans hts_mem.1.2⟩, hbad⟩)
  have hts_eq : g ts = B := by
    have hlim : Tendsto g (𝓝[<] ts) (𝓝 (g ts)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_antisymm (le_of_tendsto hlim ?_) hts_mem.2
    filter_upwards [Ioo_mem_nhdsLT ha_lt_ts] with r hr using (hbefore r ⟨hr.1.le, hr.2⟩).le
  exact ⟨ts, ⟨ha_lt_ts, hts_mem.1.2⟩, hts_eq, hbefore⟩

private lemma strict_upper_barrier {a b B : ℝ} {g g' : ℝ → ℝ}
    (hcont : Continuous g) (ha : g a < B)
    (hderiv : ∀ s ∈ Ioc a b, (∀ r ∈ Ico a s, g r < B) → g s = B →
      HasDerivAt g (g' s) s ∧ g' s < 0) :
    ∀ s ∈ Icc a b, g s < B := by
  intro t ht
  by_contra hnot; push Not at hnot
  obtain ⟨ts, hts, hts_eq, hbefore⟩ :=
    exists_first_hit_Icc hcont ha ⟨t, ⟨ht.1, le_rfl⟩, hnot⟩
  obtain ⟨hd, hneg⟩ := hderiv ts ⟨hts.1, hts.2.trans ht.2⟩ hbefore hts_eq
  have hge0 : 0 ≤ g' ts := by
    refine ge_of_tendsto hd.tendsto_slope_zero_left ?_
    filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr hts.1)] with u hu
    have hr_lt : g (ts + u) < B := hbefore (ts + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [smul_eq_mul, hts_eq]
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hu.2.le) (by linarith)
  linarith

private lemma strict_lower_barrier {a b B : ℝ} {g g' : ℝ → ℝ}
    (hcont : Continuous g) (ha : B < g a)
    (hderiv : ∀ s ∈ Ioc a b, (∀ r ∈ Ico a s, B < g r) → g s = B →
      HasDerivAt g (g' s) s ∧ 0 < g' s) :
    ∀ s ∈ Icc a b, B < g s := by
  have h := strict_upper_barrier (g := fun s ↦ -g s) (g' := fun s ↦ -g' s) (B := -B)
    hcont.neg (neg_lt_neg ha) fun s hs hb heq ↦ by
      obtain ⟨hd, hp⟩ := hderiv s hs (fun r hr ↦ neg_lt_neg_iff.mp (hb r hr)) (neg_inj.mp heq)
      exact ⟨hd.neg, neg_neg_of_pos hp⟩
  exact fun s hs ↦ neg_lt_neg_iff.mp (h s hs)

private lemma const_rate_lower {a b c : ℝ} {g g' : ℝ → ℝ} (hab : a ≤ b) (hcont : Continuous g)
    (hderiv : ∀ s ∈ Ioo a b, HasDerivAt g (g' s) s ∧ c ≤ g' s) :
    g a + c * (b - a) ≤ g b := by
  have hmono : MonotoneOn (fun s ↦ g s - c * s) (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun s ↦ g' s - c) (convex_Icc a b)
      (hcont.sub (continuous_const.mul continuous_id)).continuousOn (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      exact ((hderiv s hs).1.sub (((hasDerivAt_id s).const_mul c).congr_deriv
        (mul_one c))).hasDerivWithinAt
    · rw [interior_Icc] at hs; linarith [(hderiv s hs).2]
  have hle := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  dsimp only at hle; linarith

private lemma const_rate_upper {a b c : ℝ} {g g' : ℝ → ℝ} (hab : a ≤ b) (hcont : Continuous g)
    (hderiv : ∀ s ∈ Ioo a b, HasDerivAt g (g' s) s ∧ g' s ≤ c) :
    g b ≤ g a + c * (b - a) := by
  have h := const_rate_lower (g := fun s ↦ -g s) (g' := fun s ↦ -g' s) (c := -c) hab hcont.neg
    fun s hs ↦ ⟨(hderiv s hs).1.neg, by linarith [(hderiv s hs).2]⟩
  linarith

private lemma exp_growth_lower {a b μ : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hf : Continuous f)
    (hdf : ∀ s ∈ Ioo a b, ∃ d, HasDerivAt f d s ∧ μ * f s ≤ d) :
    f a * Real.exp (μ * (b - a)) ≤ f b := by
  let g : ℝ → ℝ := fun s ↦ f s * Real.exp (-μ * s)
  have hgd : ∀ s ∈ Ioo a b, ∃ dg, HasDerivAt g dg s ∧ 0 ≤ dg := fun s hs ↦ by
    obtain ⟨d, hd, hle⟩ := hdf s hs
    have hexp := (((hasDerivAt_id' s).const_mul (-μ)).congr_deriv (mul_one (-μ))).exp
    refine ⟨(d - μ * f s) * Real.exp (-μ * s), (hd.mul hexp).congr_deriv (by ring),
      mul_nonneg (by linarith) (Real.exp_pos _).le⟩
  have hmono : MonotoneOn g (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (hf.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      exact (hgd s hs).choose_spec.1.differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      rcases hgd s hs with ⟨dg, hdg, hnn⟩
      rwa [hdg.deriv]
  have hmul := mul_le_mul_of_nonneg_right (hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab)
    (Real.exp_pos (μ * b)).le
  calc
    f a * Real.exp (μ * (b - a))
      = f a * Real.exp (-μ * a) * Real.exp (μ * b) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ f b * Real.exp (-μ * b) * Real.exp (μ * b) := hmul
    _ = f b := by rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]

private lemma exp_decay_upper {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hf : Continuous f)
    (hdf : ∀ s ∈ Ioo a b, ∃ d, HasDerivAt f d s ∧ d + f s ≤ 0) :
    f b ≤ f a * Real.exp (-(b - a)) := by
  have h := exp_growth_lower (μ := -1) (f := fun s ↦ -f s) hab hf.neg fun s hs ↦ by
    obtain ⟨d, hd, hle⟩ := hdf s hs
    exact ⟨-d, hd.neg, by linarith⟩
  rw [neg_one_mul, neg_mul] at h; linarith

private lemma diamondOrbit_symm_one_two {t : ℝ} (ht : 0 ≤ t) :
    diamondOrbit t 1 = diamondOrbit t 2 := by
  let E : ℝ → ℝ := fun s ↦ (diamondOrbit s 1 - diamondOrbit s 2) ^ 2
  have hEd : ∀ s : ℝ, HasDerivAt E
      (2 * (diamondOrbit s 1 - diamondOrbit s 2) *
        (-(diamondOrbit s 1 - diamondOrbit s 2) +
          (diamondPhi (diamondOrbit s 1) - diamondPhi (diamondOrbit s 2)))) s := fun s ↦ by
    have hc := hasDerivAt_diamondOrbit_coords s
    refine ((hc.2.1.sub hc.2.2.1).pow 2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.sub_apply]; ring
  have hzero := TauCeti.eq_zero_on_interval_of_deriv_le_mul (a := 0) (b := t) (C := 22) (E := E)
    (((continuous_diamondOrbit 1).sub (continuous_diamondOrbit 2)).pow 2).continuousOn
    (fun s _ ↦ (hEd s).differentiableAt) (by simp [E, diamondOrbit_zero])
    (fun s _ ↦ sq_nonneg _) fun s _ ↦ by
      rw [(hEd s).deriv]
      set d := diamondOrbit s 1 - diamondOrbit s 2
      have hlip := diamondPhi_lipschitz (diamondOrbit s 1) (diamondOrbit s 2)
      have hprod : |2 * d * (-d + (diamondPhi (diamondOrbit s 1) - diamondPhi (diamondOrbit s 2)))|
          ≤ 2 * |d| * (|d| + 10 * |d|) := by
        rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]; gcongr
        exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add le_rfl hlip)
      have hsq : |d| ^ 2 = d ^ 2 := sq_abs d
      have hle_abs := le_abs_self
        (2 * d * (-d + (diamondPhi (diamondOrbit s 1) - diamondPhi (diamondOrbit s 2))))
      dsimp only [E]; nlinarith
  have hEt : E t = 0 := hzero ⟨ht, le_rfl⟩
  dsimp only [E] at hEt; linarith [sq_eq_zero_iff.mp hEt]

private lemma diamondOrbit_global_bounds {t : ℝ} (ht : 0 ≤ t) :
    diamondOrbit t 4 < 17 / 40 ∧
    diamondPhi (diamondOrbit t 4) = 0 ∧
    diamondOrbit t 0 < 101 / 100 ∧
    diamondOrbit t 1 < 29 / 20 ∧
    -1 / 10 < diamondOrbit t 3 := by
  have h4 : ∀ s ∈ Icc 0 t, diamondOrbit s 4 < 17 / 40 := by
    refine strict_upper_barrier (continuous_diamondOrbit 4)
      (by rw [diamondOrbit_zero]; norm_num) fun s _ _ heq ↦
      ⟨(hasDerivAt_diamondOrbit_coords s).2.2.2.2, ?_⟩
    rw [heq, diamondPhi_zero_of_le (x := 17 / 40) (by norm_num)]
    linarith [diamondPhi_nonneg (diamondOrbit s 0), diamondPhi_le_one (diamondOrbit s 3)]
  have h4_t : diamondOrbit t 4 < 17 / 40 := h4 t ⟨ht, le_rfl⟩
  have hphi4_t : diamondPhi (diamondOrbit t 4) = 0 := diamondPhi_zero_of_le (by linarith)
  have h0 : ∀ s ∈ Icc 0 t, diamondOrbit s 0 < 101 / 100 := by
    refine strict_upper_barrier (continuous_diamondOrbit 0)
      (by rw [diamondOrbit_zero]; norm_num) fun s hs _ heq ↦
      ⟨(hasDerivAt_diamondOrbit_coords s).1, ?_⟩
    rw [heq, diamondPhi_zero_of_le (x := diamondOrbit s 4) (by linarith [h4 s ⟨hs.1.le, hs.2⟩])]
    linarith [diamondPhi_le_one (101 / 100), diamondPhi_nonneg (diamondOrbit s 1),
      diamondPhi_nonneg (diamondOrbit s 2)]
  have h1 : ∀ s ∈ Icc 0 t, diamondOrbit s 1 < 29 / 20 := by
    refine strict_upper_barrier (continuous_diamondOrbit 1)
      (by rw [diamondOrbit_zero]; norm_num) fun s _ _ heq ↦
      ⟨(hasDerivAt_diamondOrbit_coords s).2.1, ?_⟩
    rw [heq]
    linarith [diamondPhi_le_one (diamondOrbit s 0), diamondPhi_le_one (29 / 20),
      diamondPhi_nonneg (diamondOrbit s 3)]
  have h3 : ∀ s ∈ Icc 0 t, -1 / 10 < diamondOrbit s 3 := by
    refine strict_lower_barrier (continuous_diamondOrbit 3)
      (by rw [diamondOrbit_zero]; norm_num) fun s hs _ heq ↦
      ⟨(hasDerivAt_diamondOrbit_coords s).2.2.2.1, ?_⟩
    rw [heq, diamondPhi_zero_of_le (x := diamondOrbit s 4) (by linarith [h4 s ⟨hs.1.le, hs.2⟩]),
      diamondPhi_zero_of_le (x := -1 / 10) (by norm_num)]
    linarith [diamondPhi_nonneg (diamondOrbit s 1), diamondPhi_nonneg (diamondOrbit s 2)]
  exact ⟨h4_t, hphi4_t, h0 t ⟨ht, le_rfl⟩, h1 t ⟨ht, le_rfl⟩, h3 t ⟨ht, le_rfl⟩⟩

private lemma diamondOrbit_stage1 :
    (∀ s ∈ Icc (0 : ℝ) (1 / 10), diamondOrbit s 3 < 9 / 20) ∧
    23 / 40 < diamondOrbit (1 / 10) 1 := by
  have h0_gt : ∀ s ∈ Icc (0 : ℝ) (1 / 10), 11 / 20 < diamondOrbit s 0 := fun s hs ↦ by
    have hlb := const_rate_lower (c := -23 / 10) hs.1 (continuous_diamondOrbit 0) fun r hr ↦ by
      refine ⟨(hasDerivAt_diamondOrbit_coords r).1, ?_⟩
      have hb := diamondOrbit_global_bounds hr.1.le
      rw [hb.2.1]
      linarith [hb.2.2.1, diamondPhi_nonneg (diamondOrbit r 0),
        diamondPhi_le_one (diamondOrbit r 1), diamondPhi_le_one (diamondOrbit r 2)]
    rw [diamondOrbit_zero] at hlb; norm_num at hlb; linarith [hs.2]
  have h3_lt : ∀ s ∈ Icc (0 : ℝ) (1 / 10), diamondOrbit s 3 < 9 / 20 := fun s hs ↦ by
    have hub := const_rate_upper (c := 19 / 10) hs.1 (continuous_diamondOrbit 3) fun r hr ↦ by
      refine ⟨(hasDerivAt_diamondOrbit_coords r).2.2.2.1, ?_⟩
      have hb := diamondOrbit_global_bounds hr.1.le
      rw [hb.2.1]
      linarith [hb.2.2.2.2, diamondPhi_le_one (diamondOrbit r 1),
        diamondPhi_le_one (diamondOrbit r 2), diamondPhi_le_one (diamondOrbit r 3)]
    rw [diamondOrbit_zero] at hub; norm_num at hub; linarith [hs.2]
  have h1_gt_21 : ∀ s ∈ Icc (0 : ℝ) (1 / 10), 21 / 40 < diamondOrbit s 1 := by
    refine strict_lower_barrier (continuous_diamondOrbit 1)
      (by rw [diamondOrbit_zero]; norm_num) fun s hs _ heq ↦
      ⟨(hasDerivAt_diamondOrbit_coords s).2.1, ?_⟩
    rw [heq, diamondPhi_one_of_ge (h0_gt s ⟨hs.1.le, hs.2⟩).le,
      diamondPhi_zero_of_le (h3_lt s ⟨hs.1.le, hs.2⟩).le, diamondPhi_at_21_40]
    norm_num
  refine ⟨h3_lt, ?_⟩
  by_cases hex : ∃ s₀ ∈ Icc (0 : ℝ) (1 / 10), 23 / 40 < diamondOrbit s₀ 1
  · rcases hex with ⟨s₀, hs₀, hgt⟩
    refine strict_lower_barrier (continuous_diamondOrbit 1) hgt
      (fun s hs _ heq ↦ ⟨(hasDerivAt_diamondOrbit_coords s).2.1, ?_⟩) (1 / 10) ⟨hs₀.2, le_rfl⟩
    have hs_mem : s ∈ Icc (0 : ℝ) (1 / 10) := ⟨hs₀.1.trans hs.1.le, hs.2⟩
    rw [heq, diamondPhi_one_of_ge (h0_gt s hs_mem).le, diamondPhi_zero_of_le (h3_lt s hs_mem).le,
      diamondPhi_one_of_ge (x := 23 / 40) (by norm_num)]
    norm_num
  · push Not at hex
    have hlb := const_rate_lower (a := 0) (b := 1 / 10) (c := 23 / 40) (by norm_num)
      (continuous_diamondOrbit 1) fun s hs ↦ by
        have hs_mem : s ∈ Icc (0 : ℝ) (1 / 10) := ⟨hs.1.le, hs.2.le⟩
        refine ⟨(hasDerivAt_diamondOrbit_coords s).2.1, ?_⟩
        rw [diamondPhi_one_of_ge (h0_gt s hs_mem).le, diamondPhi_zero_of_le (h3_lt s hs_mem).le]
        have hphi1 : 3 / 4 ≤ diamondPhi (diamondOrbit s 1) := by
          rw [← diamondPhi_at_21_40]
          exact phiP_mono defaultParams_fifth_eps_pos _ (h1_gt_21 s hs_mem).le
        linarith [hex s hs_mem]
    rw [diamondOrbit_zero] at hlb; norm_num at hlb
    linarith [hex (1 / 10) ⟨by norm_num, le_rfl⟩]

private lemma diamondOrbit_quench_zero {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (htt : t₀ ≤ t)
    (hy0 : diamondOrbit t₀ 0 < 11 / 25) :
    diamondOrbit t 0 < 11 / 25 := by
  refine strict_upper_barrier (continuous_diamondOrbit 0) hy0
    (fun s hs _ heq ↦ ⟨(hasDerivAt_diamondOrbit_coords s).1, ?_⟩) t ⟨htt, le_rfl⟩
  have hb := diamondOrbit_global_bounds (ht₀.trans hs.1.le)
  rw [heq, hb.2.1, diamondPhi_zero_of_le (x := 11 / 25) (by norm_num)]
  linarith [diamondPhi_nonneg (diamondOrbit s 1), diamondPhi_nonneg (diamondOrbit s 2)]

private lemma diamondOrbit_latch_three {t₀ t : ℝ} (ht₀ : 0 ≤ t₀) (htt : t₀ ≤ t)
    (hy3 : 5 / 9 < diamondOrbit t₀ 3) :
    5 / 9 < diamondOrbit t 3 := by
  refine strict_lower_barrier (continuous_diamondOrbit 3) hy3
    (fun s hs _ heq ↦ ⟨(hasDerivAt_diamondOrbit_coords s).2.2.2.1, ?_⟩) t ⟨htt, le_rfl⟩
  have hb := diamondOrbit_global_bounds (ht₀.trans hs.1.le)
  rw [heq, hb.2.1, diamondPhi_one_of_ge (x := 5 / 9) (by norm_num)]
  linarith [diamondPhi_nonneg (diamondOrbit s 1), diamondPhi_nonneg (diamondOrbit s 2)]

private lemma diamondOrbit_stage2 :
    ∃ t₂ ∈ Icc (1 / 10 : ℝ) 2,
      diamondOrbit t₂ 3 = 9 / 20 ∧
      diamondOrbit t₂ 0 < 11 / 25 ∧
      39 / 50 < diamondOrbit t₂ 1 := by
  obtain ⟨h3_s1, h1_s1⟩ := diamondOrbit_stage1
  have h1_while_3 : ∀ T : ℝ, (∀ s ∈ Icc (1 / 10) T, diamondOrbit s 3 ≤ 9 / 20) →
      ∀ s ∈ Icc (1 / 10) T, 23 / 40 < diamondOrbit s 1 := fun T h3le ↦ by
    refine strict_lower_barrier (continuous_diamondOrbit 1) h1_s1 fun s hs _ heq ↦
      ⟨(hasDerivAt_diamondOrbit_coords s).2.1, ?_⟩
    rw [heq, diamondPhi_one_of_ge (x := 23 / 40) (by norm_num),
      diamondPhi_zero_of_le (h3le s ⟨hs.1.le, hs.2⟩)]
    linarith [diamondPhi_nonneg (diamondOrbit s 0)]
  have hex_hit : ∃ s ∈ Icc (1 / 10 : ℝ) 2, 9 / 20 ≤ diamondOrbit s 3 := by
    by_contra hnot; push Not at hnot
    have h1_on := h1_while_3 2 fun s hs ↦ (hnot s hs).le
    have hlb := const_rate_lower (a := 1 / 10) (b := 2) (c := 7 / 20) (by norm_num)
      (continuous_diamondOrbit 3) fun s hs ↦ by
        have hs_mem : s ∈ Icc (1 / 10 : ℝ) 2 := ⟨hs.1.le, hs.2.le⟩
        have hs0 : 0 ≤ s := by linarith [hs.1]
        refine ⟨(hasDerivAt_diamondOrbit_coords s).2.2.2.1, ?_⟩
        have hb := diamondOrbit_global_bounds hs0
        have hp1 : diamondPhi (diamondOrbit s 1) = 1 :=
          diamondPhi_one_of_ge (by linarith [h1_on s hs_mem])
        have hp2 : diamondPhi (diamondOrbit s 2) = 1 := by
          rw [← diamondOrbit_symm_one_two hs0]; exact hp1
        rw [hb.2.1, hp1, hp2]
        linarith [hnot s hs_mem, diamondPhi_nonneg (diamondOrbit s 3)]
    linarith [(diamondOrbit_global_bounds (by norm_num : (0 : ℝ) ≤ 1 / 10)).2.2.2.2,
      hnot 2 ⟨by norm_num, le_rfl⟩]
  obtain ⟨t₂, ht₂_Ioc, ht₂_eq, h3_before⟩ := exists_first_hit_Icc (continuous_diamondOrbit 3)
    (h3_s1 (1 / 10) ⟨by norm_num, le_rfl⟩) hex_hit
  have ht₂_pos : 0 < t₂ := by linarith [ht₂_Ioc.1]
  have hexp_t₂ : Real.exp (-t₂) ≤ 7 / 16 := by
    have hle := exp_growth_lower (μ := -1) (f := fun s ↦ 4 / 5 - diamondOrbit s 3) ht₂_pos.le
      (continuous_const.sub (continuous_diamondOrbit 3)) fun s hs ↦ by
        have h3_lt : diamondOrbit s 3 < 9 / 20 := by
          rcases le_or_gt s (1 / 10) with hle | hgt
          · exact h3_s1 s ⟨hs.1.le, hle⟩
          · exact h3_before s ⟨hgt.le, hs.2⟩
        refine ⟨_, ((hasDerivAt_const s (4 / 5 : ℝ)).sub
          (hasDerivAt_diamondOrbit_coords s).2.2.2.1).congr_deriv (zero_sub _), ?_⟩
        have hb := diamondOrbit_global_bounds hs.1.le
        rw [hb.2.1, diamondPhi_zero_of_le h3_lt.le]
        linarith [diamondPhi_le_one (diamondOrbit s 1), diamondPhi_le_one (diamondOrbit s 2)]
    have hz3 : diamondOrbit 0 3 = 0 := by rw [diamondOrbit_zero]; rfl
    rw [hz3, sub_zero, sub_zero, neg_one_mul, ht₂_eq] at hle
    linarith
  have hexp_diff : Real.exp (-(t₂ - 1 / 10)) ≤ 35 / 72 := by
    rw [show -(t₂ - 1 / 10) = 1 / 10 + (-t₂) by ring, Real.exp_add]
    have he10 : Real.exp (1 / 10 : ℝ) ≤ 10 / 9 := by
      have hmul : (9 / 10 : ℝ) * Real.exp (1 / 10) ≤ 1 := calc
        (9 / 10 : ℝ) * Real.exp (1 / 10) ≤ Real.exp (-1 / 10) * Real.exp (1 / 10) :=
          mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-1 / 10 : ℝ)])
            (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; norm_num
      linarith
    exact (mul_le_mul he10 hexp_t₂ (Real.exp_pos _).le (by norm_num)).trans_eq (by norm_num)
  have h1_on_t₂ : ∀ s ∈ Icc (1 / 10) t₂, 23 / 40 < diamondOrbit s 1 :=
    h1_while_3 t₂ fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · exact ht₂_eq.le
      · exact (h3_before s ⟨hs.1, hlt⟩).le
  have hy0_t₂ : diamondOrbit t₂ 0 < 11 / 25 := by
    have hle := exp_decay_upper (f := fun s ↦ diamondOrbit s 0 + 1 / 5) ht₂_Ioc.1.le
      ((continuous_diamondOrbit 0).add continuous_const) fun s hs ↦ by
        have hs0 : 0 ≤ s := by linarith [hs.1]
        have hb := diamondOrbit_global_bounds hs0
        have hp1 : diamondPhi (diamondOrbit s 1) = 1 :=
          diamondPhi_one_of_ge (by linarith [h1_on_t₂ s ⟨hs.1.le, hs.2.le⟩])
        have hp2 : diamondPhi (diamondOrbit s 2) = 1 := by
          rw [← diamondOrbit_symm_one_two hs0]; exact hp1
        refine ⟨_, (hasDerivAt_diamondOrbit_coords s).1.add_const (1 / 5), ?_⟩
        rw [hb.2.1, hp1, hp2]; linarith [diamondPhi_le_one (diamondOrbit s 0)]
    have hb0 := (diamondOrbit_global_bounds (by norm_num : (0 : ℝ) ≤ 1 / 10)).2.2.1
    nlinarith [Real.exp_pos (-(t₂ - 1 / 10)), hb0, hexp_diff, hle]
  have hy1_t₂ : 39 / 50 < diamondOrbit t₂ 1 := by
    have hle := exp_decay_upper (f := fun s ↦ 1 - diamondOrbit s 1) ht₂_Ioc.1.le
      (continuous_const.sub (continuous_diamondOrbit 1)) fun s hs ↦ by
        have hp1 : diamondPhi (diamondOrbit s 1) = 1 :=
          diamondPhi_one_of_ge (by linarith [h1_on_t₂ s ⟨hs.1.le, hs.2.le⟩])
        have hp3 : diamondPhi (diamondOrbit s 3) = 0 :=
          diamondPhi_zero_of_le (h3_before s ⟨hs.1.le, hs.2⟩).le
        refine ⟨_, ((hasDerivAt_const s (1 : ℝ)).sub
          (hasDerivAt_diamondOrbit_coords s).2.1).congr_deriv (zero_sub _), ?_⟩
        rw [hp1, hp3]; linarith [diamondPhi_nonneg (diamondOrbit s 0)]
    have hpos_exp := Real.exp_pos (-(t₂ - 1 / 10))
    rcases le_or_gt (1 - diamondOrbit (1 / 10) 1) 0 with hnp | hp
    · linarith [mul_nonpos_of_nonpos_of_nonneg hnp hpos_exp.le]
    · nlinarith [h1_s1, hexp_diff, hpos_exp, hle]
  exact ⟨t₂, ⟨ht₂_Ioc.1.le, ht₂_Ioc.2⟩, ht₂_eq, hy0_t₂, hy1_t₂⟩

private lemma diamondOrbit_stage3 :
    ∃ t₃ : ℝ, 0 ≤ t₃ ∧
      (∀ t ≥ t₃, diamondOrbit t 0 < 11 / 25) ∧
      (∀ t ≥ t₃, 5 / 9 < diamondOrbit t 3) := by
  obtain ⟨t₂, ht₂_Icc, ht₂_3, ht₂_0, ht₂_1⟩ := diamondOrbit_stage2
  have ht₂_pos : 0 ≤ t₂ := by linarith [ht₂_Icc.1]
  have h1_stay : ∀ s ∈ Icc t₂ (t₂ + 1 / 5), 11 / 20 < diamondOrbit s 1 := by
    have hbar := strict_lower_barrier (a := t₂) (b := t₂ + 1 / 5) (B := 77 / 100)
      (g := fun s ↦ diamondOrbit s 1 + (21 / 20) * (s - t₂))
      ((continuous_diamondOrbit 1).add (continuous_const.mul (continuous_id.sub continuous_const)))
      (by simp only [sub_self, mul_zero, add_zero]; linarith) fun s hs _ heq ↦ by
        have hd_lin : HasDerivAt (fun r ↦ (21 / 20 : ℝ) * (r - t₂)) (21 / 20) s :=
          (((hasDerivAt_id s).sub_const t₂).const_mul (21 / 20)).congr_deriv (mul_one _)
        refine ⟨(hasDerivAt_diamondOrbit_coords s).2.1.add hd_lin, ?_⟩
        have hb := diamondOrbit_global_bounds (ht₂_pos.trans hs.1.le)
        rw [diamondPhi_one_of_ge (x := diamondOrbit s 1) (by linarith [hs.2, heq])]
        linarith [hb.2.2.2.1, diamondPhi_nonneg (diamondOrbit s 0),
          diamondPhi_le_one (diamondOrbit s 3)]
    exact fun s hs ↦ by linarith [hbar s hs, hs.2]
  have hex_t₃ : ∃ t₃ ∈ Icc t₂ (t₂ + 1 / 5), 5 / 9 < diamondOrbit t₃ 3 := by
    by_contra hnot; push Not at hnot
    have hle := exp_growth_lower (a := t₂) (b := t₂ + 1 / 5) (μ := 8)
      (f := fun s ↦ diamondOrbit s 3 - 13 / 32) (by linarith)
      ((continuous_diamondOrbit 3).sub continuous_const) fun s hs ↦ by
        have hs0 : 0 ≤ s := by linarith [hs.1]
        have hs_mem : s ∈ Icc t₂ (t₂ + 1 / 5) := ⟨hs.1.le, hs.2.le⟩
        have hb := diamondOrbit_global_bounds hs0
        have hp1 : diamondPhi (diamondOrbit s 1) = 1 := diamondPhi_one_of_ge (h1_stay s hs_mem).le
        have hp2 : diamondPhi (diamondOrbit s 2) = 1 := by
          rw [← diamondOrbit_symm_one_two hs0]; exact hp1
        refine ⟨_, (hasDerivAt_diamondOrbit_coords s).2.2.2.1.sub_const (13 / 32), ?_⟩
        rw [hb.2.1, hp1, hp2]
        linarith [diamondPhi_ge_linear_lower (hnot s hs_mem)]
    rw [ht₂_3, add_sub_cancel_left] at hle
    have hexp85 : (7 / 5 : ℝ) ^ 4 ≤ Real.exp (8 * (1 / 5 : ℝ)) := by
      have h2 : (7 / 5 : ℝ) ^ 4 ≤ Real.exp (2 / 5) ^ 4 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (2 / 5 : ℝ)]) 4
      rwa [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * (2 / 5) = 8 * (1 / 5 : ℝ) by norm_num] at h2
    nlinarith [hnot (t₂ + 1 / 5) ⟨by linarith, le_rfl⟩, hexp85, hle]
  rcases hex_t₃ with ⟨t₃, ht₃_Icc, ht₃_3⟩
  have ht₃_0 : 0 ≤ t₃ := ht₂_pos.trans ht₃_Icc.1
  refine ⟨t₃, ht₃_0, fun t ht ↦ diamondOrbit_quench_zero ht₂_pos (ht₃_Icc.1.trans ht) ht₂_0,
    fun t ht ↦ diamondOrbit_latch_three ht₃_0 ht ht₃_3⟩

private lemma diamondPerturbedState_mem_stableSet_three :
    diamondPerturbedState ∈
      diamondFlow.stableSet (equilibriumVec diamondCycleGraph (defaultParams (1 / 5)) 3) := by
  obtain ⟨t₃, ht₃_0, h0_after, h3_after⟩ := diamondOrbit_stage3
  have hex_T₅ : ∃ T₅ ∈ Icc t₃ (t₃ + 30), diamondOrbit T₅ 1 < 11 / 25 := by
    by_contra hnot
    push Not at hnot
    have hub := const_rate_upper (a := t₃) (b := t₃ + 30) (c := -1 / 25) (by linarith)
      (continuous_diamondOrbit 1) fun s hs ↦ by
        refine ⟨(hasDerivAt_diamondOrbit_coords s).2.1, ?_⟩
        have hp0 : diamondPhi (diamondOrbit s 0) = 0 :=
          diamondPhi_zero_of_le (by linarith [h0_after s hs.1.le])
        have hp3 : diamondPhi (diamondOrbit s 3) = 1 :=
          diamondPhi_one_of_ge (by linarith [h3_after s hs.1.le])
        rw [hp0, hp3]
        linarith [hnot s ⟨hs.1.le, hs.2.le⟩, diamondPhi_le_one (diamondOrbit s 1)]
    have hb1 := (diamondOrbit_global_bounds ht₃_0).2.2.2.1
    linarith [hnot (t₃ + 30) ⟨by linarith, le_rfl⟩]
  rcases hex_T₅ with ⟨T₅, hT₅_Icc, hT₅_1⟩
  have hT₅_0 : 0 ≤ T₅ := ht₃_0.trans hT₅_Icc.1
  let p := defaultParams (1 / 5)
  have hsink : diamondOrbit T₅ ∈ sinkRegion p.eps p.theta 3 := by
    have hb := diamondOrbit_global_bounds hT₅_0
    have h0 := h0_after T₅ hT₅_Icc.1
    have h3 := h3_after T₅ hT₅_Icc.1
    have h2 : diamondOrbit T₅ 2 < 11 / 25 := by
      rw [← diamondOrbit_symm_one_two hT₅_0]; exact hT₅_1
    have hp_lo : p.theta - 2 * p.eps = 9 / 20 := by norm_num [p, defaultParams_def]
    have hp_hi : p.theta + 2 * p.eps = 11 / 20 := by norm_num [p, defaultParams_def]
    refine ⟨by rw [hp_hi]; linarith, fun j hj ↦ ?_⟩
    rw [hp_lo]
    fin_cases j
    · exact lt_trans h0 (by norm_num)
    · exact lt_trans hT₅_1 (by norm_num)
    · exact lt_trans h2 (by norm_num)
    · exact absurd rfl hj
    · exact lt_trans hb.1 (by norm_num)
  have hadm := isAdmissibleGraph_diamondCycleGraph
  have hstab := (tendsto_equilibriumVec_of_mem_sinkRegion hadm.isLoopless hadm.isOriented
    isExcitableParam_diamond 3 hsink).2
  exact (Flow.apply_mem_stableSet_iff diamondFlow T₅).mp hstab

private lemma diamondPerturbedState_mem_ball_zero :
    diamondPerturbedState ∈
      ball (equilibriumVec diamondCycleGraph (defaultParams (1 / 5)) 0) (1 / 5) := by
  rw [mem_ball, dist_eq_norm]
  let ξ₀ := equilibriumVec diamondCycleGraph (defaultParams (1 / 5)) 0
  have hsq : ‖diamondPerturbedState - ξ₀‖ ^ 2 < (1 / 5 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_five]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, diamondPerturbedState_apply, ξ₀,
      equilibriumVec_apply, defaultParams_def, ctrnnWeight_def, Digraph.adjMatrix_apply,
      diamondCycleGraph_adj_iff]
    norm_num
  nlinarith [norm_nonneg (diamondPerturbedState - ξ₀)]

/-- **Concrete CTRNN Counterexample to Appendix A Bidirectional Realization**:
On the 5-vertex admissible sink-free directed graph `diamondCycleGraph` at threshold `δ = 1 / 5`
and Theorem 1's canonical parameter choice `p = defaultParams (1 / 5) ∈ excitableParamOpen (1 / 5)`:
1. `diamondCycleGraph` is admissible (`IsAdmissibleGraph`) and sink-free (`IsSinkFree`);
2. the piecewise-affine CTRNN flow `Φ` directionally realizes `diamondCycleGraph` via
   `excitableNetwork Φ (Set.range ξ) (1 / 5)` (`IsRealisingNetwork`);
3. `Φ` possesses a genuine off-plane excitable connection
   `HasExcitableConnection Φ (ξ 0) (ξ 3) (1 / 5)` across the non-edge `(0, 3)`
   (`¬ diamondCycleGraph.Adj 0 3`); and
4. consequently no set `S` can make `(Φ, S, ξ)` a bidirectional realization
   (`IsBidirectionalRealisingNetwork`) of `diamondCycleGraph` at amplitude `1 / 5`. -/
theorem diamondCycleGraph_counterexample_bidirectional :
    let p := defaultParams (1 / 5)
    let ξ := equilibriumVec diamondCycleGraph p
    let Φ := ctrnnFlow (lipschitzWith_phiP defaultParams_fifth_eps_pos p.theta)
      (ctrnnWeight diamondCycleGraph p.ws p.wm p.wt p.wp) 0
    (IsAdmissibleGraph diamondCycleGraph ∧ IsSinkFree diamondCycleGraph) ∧
    IsRealisingNetwork Φ (excitableNetwork Φ (Set.range ξ) (1 / 5)) diamondCycleGraph (1 / 5) ξ ∧
    HasExcitableConnection Φ (ξ 0) (ξ 3) (1 / 5) ∧
    ¬ diamondCycleGraph.Adj 0 3 ∧
    ∀ S : Set (EuclideanSpace ℝ (Fin 5)),
      ¬ IsBidirectionalRealisingNetwork Φ S diamondCycleGraph (1 / 5) ξ := by
  intro p ξ Φ
  have hadm := isAdmissibleGraph_diamondCycleGraph
  have hreal : IsRealisingNetwork Φ (excitableNetwork Φ (Set.range ξ) (1 / 5))
      diamondCycleGraph (1 / 5) ξ :=
    isRealisingNetwork_of_isExcitableParam hadm.isLoopless hadm.isOriented hadm.noDeltaCliques
      (by norm_num : (0 : ℝ) < 1 / 5) isExcitableParam_diamond
  have hconn : HasExcitableConnection Φ (ξ 0) (ξ 3) (1 / 5) :=
    ⟨diamondPerturbedState, diamondPerturbedState_mem_ball_zero,
      diamondPerturbedState_mem_stableSet_three⟩
  refine ⟨⟨hadm, isSinkFree_diamondCycleGraph⟩, hreal, hconn, not_adj_diamondCycleGraph_zero_three,
    fun S hbi ↦ not_adj_diamondCycleGraph_zero_three (hbi.noExtraConn 0 3 (by decide) hconn)⟩

end DiamondCounterexample

end Papers.arxiv_2012_04129
