module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Guigues, "Concerning Iterative
   Graph Normalization and Maximum Weight Independent Sets", arXiv:2012.07764 (v1),
   https://arxiv.org/abs/2012.07764. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2012_07764.Defs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Iterative Graph Normalization: Basic Properties and Activation Functions

Activation regularity & examples, normalizability/density equivalence, Basic Properties 1--8 of
graph normalization, connected component decoupling, Kako relative weighted degree (§6), and
Rayleigh quotient characterizations (§8.2) for `arXiv:2012.07764v1`.

## Main declarations
* `isActivationFun_powerActivation`, `isActivationFun_sigmoidActivation`: canonical activations.
* `isNormalizable_iff_subsetDensity_pos`: `IsNormalizable G x ↔ 0 < subsetDensity G (supp x)`.
* `IsNormalizable.graphNorm_mem_Icc`, `IsNormalizable.supp_graphNorm`, `graphNorm_smul`,
  `graphNorm_comp_symm`, `actGraphNorm_comp_symm`, `isNormalizable_indVec_iff_maximal_isIndepSet`,
  `graphNorm_induce_supp`, `IsNormalizable.isFixedPt_graphNorm_iff`: Basic Properties 1--8.
* `actGraphNorm_nonlinear_aut_counterexample`: refutes §3 Prop 5 on nonlinear `h` equivariance.
* `relWeightedDegree`, `inv_graphNorm_eq_one_add_relWeightedDegree`: Kako relative degree (§6).
* `isIndepSet_iff_rayleigh_eq_one`, `isIndepSet_iff_hadamardMul_adjMatrix_eq_zero`: (§8.2).

## Source correspondence
* §2 `\ref{def_act_fun}` (L419--443), L408; §3 L479--530; §6 L1145--1169; §8.2 L1659--1710.

## Formalization Notes
* §3 Prop 5 (L496--497): `actGraphNorm` commutes with every automorphism for all `h : ℝ → ℝ`
  (`actGraphNorm_comp_symm`), `K_2` counterexample `actGraphNorm_nonlinear_aut_counterexample`.
-/

namespace Papers.arxiv_2012_07764
public section
open SimpleGraph Matrix

section ActivationExamples

/-- Every activation function is monotone on `[0, 1]`. -/
theorem IsActivationFun.monoOn {h : ℝ → ℝ} (hh : IsActivationFun h) :
    MonotoneOn h (Set.Icc 0 1) := hh.strictMonoOn.monotoneOn

/-- A strictly convex function on `[0, 1]` is continuous on `(0, 1)`. -/
theorem IsActivationFun.continuousOn_of_strictConvexOn {h : ℝ → ℝ}
    (hconv : StrictConvexOn ℝ (Set.Icc 0 1) h) : ContinuousOn h (Set.Ioo 0 1) := by
  simpa only [interior_Icc] using hconv.convexOn.continuousOn_interior

/-- On `(0, 1/2)` and `(1/2, 1)`, an S-shaped activation function is continuous. -/
theorem IsActivationFun.continuousOn_Ioo_of_sigmoid {h : ℝ → ℝ}
    (hconv : StrictConvexOn ℝ (Set.Icc 0 (1 / 2)) h)
    (hconc : StrictConcaveOn ℝ (Set.Icc (1 / 2) 1) h) :
    ContinuousOn h (Set.Ioo 0 (1 / 2)) ∧ ContinuousOn h (Set.Ioo (1 / 2) 1) :=
  ⟨by simpa only [interior_Icc] using hconv.convexOn.continuousOn_interior,
   by simpa only [interior_Icc] using hconc.concaveOn.continuousOn_interior⟩

private theorem powerActivation_denom_pos {a t : ℝ} (ha : 1 < a) (ht : 0 ≤ t) :
    0 < (1 + t) ^ a - t ^ a :=
  sub_pos.mpr (Real.rpow_lt_rpow ht (by linarith) (lt_trans zero_lt_one ha))

/-- Power activation `p_{a,t}` is continuous on `[0, ∞)` when `a > 1` and `t ≥ 0`. -/
theorem continuousOn_powerActivation {a t : ℝ} (ha : 1 < a) (_ht : 0 ≤ t) :
    ContinuousOn (powerActivation a t) (Set.Ici 0) := by
  rw [powerActivation_def a t]
  refine ContinuousOn.div_const (ContinuousOn.sub ((continuousOn_id.add
    continuousOn_const).rpow_const fun _ _ ↦ Or.inr (lt_trans zero_lt_one ha).le)
    continuousOn_const) _

/-- Power activation `p_{a,t}` is left-continuous at `1`. -/
theorem continuousWithinAt_powerActivation_one {a t : ℝ} (ha : 1 < a) (ht : 0 ≤ t) :
    ContinuousWithinAt (powerActivation a t) (Set.Iic 1) 1 :=
  ((continuousOn_powerActivation ha ht).continuousAt (Ici_mem_nhds one_pos)).continuousWithinAt

/-- Derivative of `powerActivation a t` at any `x` when `a > 1`. -/
theorem hasDerivAt_powerActivation {a t x : ℝ} (ha : 1 < a) :
    HasDerivAt (powerActivation a t) (a * (x + t) ^ (a - 1) / ((1 + t) ^ a - t ^ a)) x := by
  rw [powerActivation_def a t]
  have hrpow : HasDerivAt (fun y : ℝ ↦ (y + t) ^ a) (1 * a * (x + t) ^ (a - 1)) x :=
    HasDerivAt.rpow_const ((hasDerivAt_id x).add_const t) (Or.inr ha.le)
  simpa [one_mul] using (hrpow.sub_const (t ^ a)).div_const ((1 + t) ^ a - t ^ a)

/-- Right-hand derivative of `powerActivation a t` at any `x ≥ 0` when `a > 1`. -/
theorem hasDerivWithinAt_powerActivation {a t x : ℝ} (ha : 1 < a) :
    HasDerivWithinAt (powerActivation a t)
      (a * (x + t) ^ (a - 1) / ((1 + t) ^ a - t ^ a)) (Set.Ici 0) x :=
  (hasDerivAt_powerActivation ha).hasDerivWithinAt

/-- At `x = 0` and `t = 0`, `powerActivation a 0` has right-hand derivative `0` for `a > 1`. -/
theorem hasDerivWithinAt_powerActivation_zero {a : ℝ} (ha : 1 < a) :
    HasDerivWithinAt (powerActivation a 0) 0 (Set.Ici 0) 0 := by
  simpa [Real.zero_rpow (sub_ne_zero.mpr ha.ne')] using
    hasDerivWithinAt_powerActivation (a := a) (t := 0) (x := 0) ha

/-- For `a > 1` and `t ≥ 0`, `powerActivation a t` is a valid activation function. -/
theorem isActivationFun_powerActivation {a t : ℝ} (ha : 1 < a) (ht : 0 ≤ t) :
    IsActivationFun (powerActivation a t) := by
  have hd : 0 < (1 + t) ^ a - t ^ a := powerActivation_denom_pos ha ht
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  refine ⟨fun x hx ↦ ?_, by simp [powerActivation_apply],
    by simp [powerActivation_apply, div_self hd.ne'], Or.inl ?_⟩
  · rw [powerActivation_apply]
    exact ⟨div_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow ht (by linarith [hx.1]) ha0.le)) hd.le,
      (div_le_one hd).mpr (sub_le_sub_right
        (Real.rpow_le_rpow (by linarith [hx.1]) (by linarith [hx.2]) ha0.le) _)⟩
  · refine strictConvexOn_of_deriv2_pos (convex_Icc 0 1)
      ((continuousOn_powerActivation ha ht).mono fun _ hx ↦ hx.1) fun x hx ↦ ?_
    rw [interior_Icc] at hx; have hxt : 0 < x + t := by linarith [hx.1, ht]
    have hnhd : ∀ᶠ y in nhds x,
        deriv (powerActivation a t) y = a * (y + t) ^ (a - 1) / ((1 + t) ^ a - t ^ a) := by
      filter_upwards with y; exact (hasDerivAt_powerActivation ha).deriv
    have hrpow : HasDerivAt (fun y : ℝ ↦ (y + t) ^ (a - 1))
        (1 * (a - 1) * (x + t) ^ (a - 1 - 1)) x :=
      HasDerivAt.rpow_const ((hasDerivAt_id x).add_const t) (Or.inl hxt.ne')
    rw [show a - 1 - 1 = a - 2 by ring] at hrpow
    have h2 : HasDerivAt (deriv (powerActivation a t))
        (a * (a - 1) * (x + t) ^ (a - 2) / ((1 + t) ^ a - t ^ a)) x := by
      convert ((hrpow.const_mul a).div_const ((1 + t) ^ a - t ^ a)).congr_of_eventuallyEq
        hnhd using 1; ring
    change 0 < deriv (deriv (powerActivation a t)) x; rw [h2.deriv]
    exact div_pos (mul_pos (mul_pos ha0 (sub_pos.mpr ha)) (Real.rpow_pos_of_pos hxt _)) hd

private theorem stdLogistic_neg (a u : ℝ) : stdLogistic a (-u) = 1 - stdLogistic a u := by
  rw [stdLogistic_apply, stdLogistic_apply]; have hexp : 0 < Real.exp (-a * u) := Real.exp_pos _
  rw [show -a * -u = -(-a * u) by ring, Real.exp_neg]; field_simp [hexp.ne']; ring

private theorem stdLogistic_half_gt_half {a : ℝ} (ha : 0 < a) :
    1 / 2 < stdLogistic a (1 / 2) := by
  rw [stdLogistic_apply, lt_div_iff₀ (by positivity)]
  linarith [Real.exp_lt_one_iff.mpr (by linarith : -a * (1 / 2) < 0)]

private theorem hasDerivAt_stdLogistic (a u : ℝ) :
    HasDerivAt (stdLogistic a) (a * Real.exp (-a * u) / (1 + Real.exp (-a * u)) ^ 2) u := by
  rw [show stdLogistic a = fun y ↦ (1 + Real.exp (-a * y))⁻¹ from by
    funext y; rw [stdLogistic_apply, one_div]]
  have hexp : HasDerivAt (fun y : ℝ ↦ 1 + Real.exp (-a * y)) (-a * Real.exp (-a * u)) u := by
    simpa [mul_comm] using (((hasDerivAt_id u).const_mul (-a)).exp).const_add 1
  convert hexp.inv (by positivity : 1 + Real.exp (-a * u) ≠ 0) using 1; ring

private theorem hasDerivAt_deriv_stdLogistic (a u : ℝ) :
    HasDerivAt (fun y ↦ a * Real.exp (-a * y) / (1 + Real.exp (-a * y)) ^ 2)
      (a ^ 2 * Real.exp (-a * u) * (Real.exp (-a * u) - 1) /
        (1 + Real.exp (-a * u)) ^ 3) u := by
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-a * y)) (-a * Real.exp (-a * u)) u := by
    simpa [mul_comm] using ((hasDerivAt_id u).const_mul (-a)).exp
  have hnum : HasDerivAt (fun y : ℝ ↦ a * Real.exp (-a * y)) (-a ^ 2 * Real.exp (-a * u)) u := by
    convert hexp.const_mul a using 1; ring
  convert hnum.div ((hexp.const_add 1).pow 2)
    (by positivity : (1 + Real.exp (-a * u)) ^ 2 ≠ 0) using 1
  dsimp only [Pi.pow_apply]; have hpos1 : 1 + Real.exp (-a * u) ≠ 0 := by positivity
  field_simp [hpos1]; ring

/-- `sigmoidActivation a` is continuous everywhere on `ℝ`. -/
theorem continuous_sigmoidActivation (a : ℝ) : Continuous (sigmoidActivation a) := by
  rw [show sigmoidActivation a = fun x ↦ (1 / 2) * ((1 / (1 + Real.exp (-a * (x - 1 / 2))) -
      1 / 2) / (stdLogistic a (1 / 2) - 1 / 2)) + 1 / 2 from by
    funext x; rw [sigmoidActivation_apply, stdLogistic_apply]]
  refine Continuous.add (Continuous.mul continuous_const (Continuous.div_const (Continuous.sub
    (Continuous.div continuous_const ?_ fun _ ↦ by positivity) continuous_const) _))
    continuous_const
  exact continuous_const.add (Real.continuous_exp.comp
    (continuous_const.mul (continuous_id.sub continuous_const)))

/-- `sigmoidActivation a` is continuous on every subset `s : Set ℝ`. -/
theorem continuousOn_sigmoidActivation (a : ℝ) (s : Set ℝ) :
    ContinuousOn (sigmoidActivation a) s :=
  (continuous_sigmoidActivation a).continuousOn

/-- `sigmoidActivation a` is left-continuous at `1`. -/
theorem continuousWithinAt_sigmoidActivation_one (a : ℝ) :
    ContinuousWithinAt (sigmoidActivation a) (Set.Iic 1) 1 :=
  (continuous_sigmoidActivation a).continuousAt.continuousWithinAt

/-- Derivative of `sigmoidActivation a` at any `x : ℝ`. -/
theorem hasDerivAt_sigmoidActivation (a x : ℝ) :
    HasDerivAt (sigmoidActivation a)
      ((1 / 2 / (stdLogistic a (1 / 2) - 1 / 2)) *
        (a * Real.exp (-a * (x - 1 / 2)) / (1 + Real.exp (-a * (x - 1 / 2))) ^ 2)) x := by
  rw [show sigmoidActivation a = fun y ↦ (1 / 2 / (stdLogistic a (1 / 2) - 1 / 2)) *
      (stdLogistic a (y - 1 / 2) - 1 / 2) + 1 / 2 from by
    funext y; rw [sigmoidActivation_apply]; ring]
  have hc := (hasDerivAt_stdLogistic a (x - 1 / 2)).comp x ((hasDerivAt_id x).sub_const (1 / 2))
  convert ((hc.sub_const (1 / 2)).const_mul
    (1 / 2 / (stdLogistic a (1 / 2) - 1 / 2))).add_const (1 / 2) using 1
  · ext y; dsimp
  · ring

private theorem deriv2_sigmoidActivation_eq (a x : ℝ) :
    deriv (deriv (sigmoidActivation a)) x =
      (1 / 2 / (stdLogistic a (1 / 2) - 1 / 2)) *
        (a ^ 2 * Real.exp (-a * (x - 1 / 2)) * (Real.exp (-a * (x - 1 / 2)) - 1) /
          (1 + Real.exp (-a * (x - 1 / 2))) ^ 3) := by
  have hderiv_eq : deriv (sigmoidActivation a) = fun y ↦
      (1 / 2 / (stdLogistic a (1 / 2) - 1 / 2)) *
        (a * Real.exp (-a * (y - 1 / 2)) / (1 + Real.exp (-a * (y - 1 / 2))) ^ 2) := by
    funext y; exact (hasDerivAt_sigmoidActivation a y).deriv
  have h2 := ((hasDerivAt_deriv_stdLogistic a (x - 1 / 2)).comp x
    ((hasDerivAt_id x).sub_const (1 / 2))).const_mul (1 / 2 / (stdLogistic a (1 / 2) - 1 / 2))
  have h2' : HasDerivAt (deriv (sigmoidActivation a))
      ((1 / 2 / (stdLogistic a (1 / 2) - 1 / 2)) *
        (a ^ 2 * Real.exp (-a * (x - 1 / 2)) * (Real.exp (-a * (x - 1 / 2)) - 1) /
          (1 + Real.exp (-a * (x - 1 / 2))) ^ 3)) x := by
    convert h2 using 1; · rw [hderiv_eq]; rfl
    · ring
  exact h2'.deriv

/-- For `a > 0`, `sigmoidActivation a` is a valid S-shaped activation function. -/
theorem isActivationFun_sigmoidActivation {a : ℝ} (ha : 0 < a) :
    IsActivationFun (sigmoidActivation a) := by
  have hd : 0 < stdLogistic a (1 / 2) - 1 / 2 := sub_pos.mpr (stdLogistic_half_gt_half ha)
  have hc : 0 < 1 / 2 / (stdLogistic a (1 / 2) - 1 / 2) := by positivity
  have h0 : sigmoidActivation a 0 = 0 := by
    rw [sigmoidActivation_apply, zero_sub, stdLogistic_neg,
      show (1 - stdLogistic a (1 / 2) - 1 / 2) / (stdLogistic a (1 / 2) - 1 / 2) = -1 from
        (div_eq_iff hd.ne').mpr (by ring)]; ring
  have h1 : sigmoidActivation a 1 = 1 := by
    rw [sigmoidActivation_apply, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, div_self hd.ne']; ring
  have hh : sigmoidActivation a (1 / 2) = 1 / 2 := by
    rw [sigmoidActivation_apply, sub_self, show stdLogistic a 0 = 1 / 2 by
      rw [stdLogistic_apply]; norm_num]; ring
  have hmaps : Set.MapsTo (sigmoidActivation a) (Set.Icc 0 1) (Set.Icc 0 1) := by
    intro x hx
    have hmono : StrictMono (stdLogistic a) := fun u v huv ↦ by
      rw [stdLogistic_apply, stdLogistic_apply, one_div, one_div,
        inv_lt_inv₀ (by positivity) (by positivity)]
      linarith [Real.exp_lt_exp.mpr (by nlinarith : -a * v < -a * u)]
    have hlo : 1 - stdLogistic a (1 / 2) ≤ stdLogistic a (x - 1 / 2) := by
      simpa [neg_div, stdLogistic_neg] using
        hmono.monotone (by linarith [hx.1] : -1 / 2 ≤ x - 1 / 2)
    have hhi : stdLogistic a (x - 1 / 2) ≤ stdLogistic a (1 / 2) :=
      hmono.monotone (by linarith [hx.2])
    rw [sigmoidActivation_apply]
    exact ⟨by linarith [(le_div_iff₀ hd).mpr (by linarith :
        -1 * (stdLogistic a (1 / 2) - 1 / 2) ≤ stdLogistic a (x - 1 / 2) - 1 / 2)],
      by linarith [(div_le_one hd).mpr (by linarith :
        stdLogistic a (x - 1 / 2) - 1 / 2 ≤ stdLogistic a (1 / 2) - 1 / 2)]⟩
  refine ⟨hmaps, h0, h1, Or.inr ⟨hh, ?_, ?_⟩⟩
  · refine strictConvexOn_of_deriv2_pos (convex_Icc 0 (1 / 2))
      (continuousOn_sigmoidActivation a _) fun x hx ↦ ?_
    rw [interior_Icc] at hx; change 0 < deriv (deriv (sigmoidActivation a)) x
    rw [deriv2_sigmoidActivation_eq]
    exact mul_pos hc (div_pos (mul_pos (mul_pos (sq_pos_of_pos ha) (Real.exp_pos _))
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by nlinarith [hx.2])))) (by positivity))
  · refine strictConcaveOn_of_deriv2_neg (convex_Icc (1 / 2) 1)
      (continuousOn_sigmoidActivation a _) fun x hx ↦ ?_
    rw [interior_Icc] at hx; change deriv (deriv (sigmoidActivation a)) x < 0
    rw [deriv2_sigmoidActivation_eq]
    exact mul_neg_of_pos_of_neg hc (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
      (mul_pos (sq_pos_of_pos ha) (Real.exp_pos _))
      (sub_neg.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hx.1])))) (by positivity))

end ActivationExamples

section Normalizability

variable {V : Type*}

/-- Every strictly positive weight vector is normalizable. -/
theorem IsNormalizable.of_pos {G : SimpleGraph V} {x : V → ℝ} (hx : ∀ i, 0 < x i) :
    IsNormalizable G x :=
  (isNormalizable_def G x).mpr ⟨fun i ↦ (hx i).le, fun i ↦ Or.inl (hx i)⟩

/-- A weight vector of full support `Set.univ` is normalizable. -/
theorem isNormalizable_of_supp_eq_univ {G : SimpleGraph V} {x : V → ℝ} (hx : supp x = Set.univ) :
    IsNormalizable G x :=
  IsNormalizable.of_pos fun i ↦ (mem_supp_iff x i).mp (hx ▸ Set.mem_univ i)

/-- Density characterization of normalizability: when `x ≥ 0` and `(supp x)ᶜ` is nonempty on a
finite graph, `(G, x)` is normalizable iff `subsetDensity G (supp x) > 0`. -/
theorem isNormalizable_iff_subsetDensity_pos [Finite V] {G : SimpleGraph V} {x : V → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hne : (supp x)ᶜ.Nonempty) :
    IsNormalizable G x ↔ 0 < subsetDensity G (supp x) := by
  rw [isNormalizable_def]; constructor
  · rintro ⟨_, hpos⟩; obtain ⟨i, hi, heq⟩ := exists_eq_subsetDensity G hne; rw [← heq]
    rcases hpos i with hxi | ⟨j, hij, hxj⟩
    · exact False.elim (hi ((mem_supp_iff x i).mpr hxi))
    · exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨j, hij, (mem_supp_iff x j).mpr hxj⟩
  · intro hdens; refine ⟨hx, fun i ↦ ?_⟩
    by_cases hxi : 0 < x i
    · exact Or.inl hxi
    · obtain ⟨j, hj⟩ := Set.nonempty_of_ncard_ne_zero (lt_of_lt_of_le hdens
        (subsetDensity_le_ncard G (by simpa [mem_supp_iff] using hxi))).ne'
      exact Or.inr ⟨j, hj.1, (mem_supp_iff x j).mp hj.2⟩

/-- Basic Property 6: `indVec S` is normalizable iff `S` is a maximal independent set. -/
theorem isNormalizable_indVec_iff_maximal_isIndepSet {G : SimpleGraph V} {S : Set V}
    (hS : G.IsIndepSet S) : IsNormalizable G (indVec S) ↔ Maximal G.IsIndepSet S := by
  rw [isNormalizable_def]; constructor
  · rintro ⟨_, hpos⟩; refine ⟨hS, fun T hT hST i hiT ↦ ?_⟩; by_contra hiS
    rcases hpos i with hpos_i | ⟨j, hij, hpos_j⟩
    · exact hiS (by rwa [← supp_indVec S, mem_supp_iff])
    · exact hT hiT (hST (by rwa [← supp_indVec S, mem_supp_iff])) (G.ne_of_adj hij) hij
  · intro hmax; refine ⟨indVec_nonneg S, fun i ↦ ?_⟩
    by_cases hi : i ∈ S
    · left; rw [indVec_apply_mem hi]; exact zero_lt_one
    · right
      have hnot : ¬ G.IsIndepSet (insert i S) := fun hinds ↦
        hi (hmax.2 hinds (Set.subset_insert i S) (Set.mem_insert i S))
      rw [SimpleGraph.isIndepSet_iff, Set.Pairwise] at hnot; push Not at hnot
      obtain ⟨u, hu, v, hv, huv_ne, hadj⟩ := hnot
      rcases Set.mem_insert_iff.mp hu with rfl | huS <;>
        rcases Set.mem_insert_iff.mp hv with rfl | hvS
      · exact False.elim (huv_ne rfl)
      · exact ⟨v, hadj, by rw [indVec_apply_mem hvS]; exact zero_lt_one⟩
      · exact ⟨u, hadj.symm, by rw [indVec_apply_mem huS]; exact zero_lt_one⟩
      · exact False.elim (hS huS hvS huv_ne hadj)

/-- A proper independent set has zero subset density iff it is not maximal. -/
theorem subsetDensity_eq_zero_iff_not_maximal [Finite V] {G : SimpleGraph V} {S : Set V}
    (hS : G.IsIndepSet S) (hne : (Sᶜ).Nonempty) :
    subsetDensity G S = 0 ↔ ¬ Maximal G.IsIndepSet S := by
  have heq := isNormalizable_iff_subsetDensity_pos (G := G) (indVec_nonneg S)
    (by simpa [supp_indVec] using hne)
  rw [supp_indVec, isNormalizable_indVec_iff_maximal_isIndepSet hS] at heq
  exact ⟨fun h0 hmax ↦ by have := heq.mp hmax; omega,
    fun hnmax ↦ by by_contra hnz; exact hnmax (heq.mpr (Nat.pos_of_ne_zero hnz))⟩

end Normalizability

section BasicProperties

variable {V : Type*}

private theorem IsNormalizable.denom_pos [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V → ℝ} (hx : IsNormalizable G x) (i : V) : 0 < x i + ∑ j ∈ G.neighborFinset i, x j :=
  ((isNormalizable_iff G x).mp hx).2 i

private theorem IsNormalizable.nonneg {G : SimpleGraph V} {x : V → ℝ}
    (hx : IsNormalizable G x) (i : V) : 0 ≤ x i :=
  ((isNormalizable_def G x).mp hx).1 i

/-- Basic Property 1a: `graphNorm G x i ≥ 0` for normalizable `(G, x)`. -/
theorem IsNormalizable.graphNorm_nonneg [Fintype V] {G : SimpleGraph V} {x : V → ℝ}
    (hx : IsNormalizable G x) (i : V) : 0 ≤ graphNorm G x i := by
  classical
  rw [graphNorm_apply]; exact div_nonneg (hx.nonneg i) (hx.denom_pos i).le

/-- Basic Property 1b: `graphNorm G x i ≤ 1` for normalizable `(G, x)`. -/
theorem IsNormalizable.graphNorm_le_one [Fintype V] {G : SimpleGraph V} {x : V → ℝ}
    (hx : IsNormalizable G x) (i : V) : graphNorm G x i ≤ 1 := by
  classical
  rw [graphNorm_apply]
  exact (div_le_one (hx.denom_pos i)).mpr
    (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hx.nonneg j))

/-- Basic Property 1: `graphNorm G x i ∈ [0, 1]` for normalizable `(G, x)`. -/
theorem IsNormalizable.graphNorm_mem_Icc [Fintype V] {G : SimpleGraph V} {x : V → ℝ}
    (hx : IsNormalizable G x) (i : V) : graphNorm G x i ∈ Set.Icc 0 1 :=
  ⟨hx.graphNorm_nonneg i, hx.graphNorm_le_one i⟩
/-- Basic Property 1 (activated): `actGraphNorm G h x i ∈ [0, 1]`. -/
theorem IsNormalizable.actGraphNorm_mem_Icc [Fintype V] {G : SimpleGraph V} {h : ℝ → ℝ}
    {x : V → ℝ} (hx : IsNormalizable G x) (hh : IsActivationFun h) (i : V) :
    actGraphNorm G h x i ∈ Set.Icc 0 1 := by
  rw [actGraphNorm_apply]; exact hh.mapsTo (hx.graphNorm_mem_Icc i)
/-- Basic Property 2a: `graphNorm G x i > 0 ↔ x i > 0` for normalizable `(G, x)`. -/
theorem IsNormalizable.graphNorm_pos_iff [Fintype V] {G : SimpleGraph V} {x : V → ℝ}
    (hx : IsNormalizable G x) (i : V) : 0 < graphNorm G x i ↔ 0 < x i := by
  classical
  rw [graphNorm_apply, div_pos_iff_of_pos_right (hx.denom_pos i)]
/-- Basic Property 2b: `supp (graphNorm G x) = supp x` for normalizable `(G, x)`. -/
theorem IsNormalizable.supp_graphNorm [Fintype V] {G : SimpleGraph V} {x : V → ℝ}
    (hx : IsNormalizable G x) : supp (graphNorm G x) = supp x := by
  ext i; simp only [mem_supp_iff, hx.graphNorm_pos_iff]
/-- Basic Property 2c: `graphNorm G x i = 0 ↔ x i = 0` for normalizable `(G, x)`. -/
theorem IsNormalizable.graphNorm_eq_zero_iff [Fintype V] {G : SimpleGraph V} {x : V → ℝ}
    (hx : IsNormalizable G x) (i : V) : graphNorm G x i = 0 ↔ x i = 0 := by
  classical
  rw [graphNorm_apply, div_eq_zero_iff]; exact or_iff_left (hx.denom_pos i).ne'

/-- Basic Property 2d: `actGraphNorm G h x i > 0 ↔ x i > 0`. -/
theorem IsNormalizable.actGraphNorm_pos_iff [Fintype V] {G : SimpleGraph V} {h : ℝ → ℝ}
    {x : V → ℝ} (hx : IsNormalizable G x) (hh : IsActivationFun h) (i : V) :
    0 < actGraphNorm G h x i ↔ 0 < x i := by
  rw [actGraphNorm_apply]
  refine ⟨fun hpos ↦ ?_, fun hxi ↦ hh.map_pos ((hx.graphNorm_pos_iff i).mpr hxi)
    (hx.graphNorm_le_one i)⟩
  by_contra hx0
  rw [(hx.graphNorm_eq_zero_iff i).mpr (le_antisymm (not_lt.mp hx0)
    (((isNormalizable_def G x).mp hx).1 i)), hh.map_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Basic Property 2e: `supp (actGraphNorm G h x) = supp x`. -/
theorem IsNormalizable.supp_actGraphNorm [Fintype V] {G : SimpleGraph V} {h : ℝ → ℝ}
    {x : V → ℝ} (hx : IsNormalizable G x) (hh : IsActivationFun h) :
    supp (actGraphNorm G h x) = supp x := by
  ext i; simp only [mem_supp_iff, hx.actGraphNorm_pos_iff hh]

/-- Basic Property 2f: `actGraphNorm G h x i = 0 ↔ x i = 0`. -/
theorem IsNormalizable.actGraphNorm_eq_zero_iff [Fintype V] {G : SimpleGraph V} {h : ℝ → ℝ}
    {x : V → ℝ} (hx : IsNormalizable G x) (hh : IsActivationFun h) (i : V) :
    actGraphNorm G h x i = 0 ↔ x i = 0 := by
  rw [actGraphNorm_apply, hh.map_eq_zero_iff (hx.graphNorm_mem_Icc i), hx.graphNorm_eq_zero_iff]

/-- Basic Property 8: a normalizable vector `x` is a fixed point of `graphNorm G` iff at every
vertex `i`, either `x i = 0` or `x i + ∑ j ∈ G.neighborFinset i, x j = 1`. -/
theorem IsNormalizable.isFixedPt_graphNorm_iff [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {x : V → ℝ} (hx : IsNormalizable G x) :
    graphNorm G x = x ↔ ∀ i, x i = 0 ∨ x i + ∑ j ∈ G.neighborFinset i, x j = 1 := by
  rw [funext_iff]; refine forall_congr' fun i ↦ ?_; rw [graphNorm_apply]; constructor
  · intro heq; have hmul := (div_eq_iff (hx.denom_pos i).ne').mp heq
    rcases mul_eq_zero.mp (by linarith : x i * (1 - (x i + ∑ j ∈ G.neighborFinset i, x j)) = 0)
      with hx0 | h1
    · exact Or.inl hx0
    · exact Or.inr (by linarith)
  · rintro (hx0 | hsum1) <;> simp [*]

/-- Matrix form of Basic Property 8 using `shiftedAdjMatrix G`. -/
theorem IsNormalizable.isFixedPt_graphNorm_iff_mulVec [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → ℝ} (hx : IsNormalizable G x) :
    graphNorm G x = x ↔ ∀ i, x i = 0 ∨ (shiftedAdjMatrix G *ᵥ x) i = 1 := by
  rw [hx.isFixedPt_graphNorm_iff]; simp only [shiftedAdjMatrix_mulVec_apply]

private theorem isNormalizable_graphNorm_aux [Fintype V] {G : SimpleGraph V} {x : V → ℝ}
    (hx : IsNormalizable G x) : IsNormalizable G (graphNorm G x) := by
  rw [isNormalizable_def]; refine ⟨hx.graphNorm_nonneg, fun i ↦ ?_⟩
  rcases ((isNormalizable_def G x).mp hx).2 i with hxi | ⟨j, hij, hxj⟩
  · exact Or.inl ((hx.graphNorm_pos_iff i).mpr hxi)
  · exact Or.inr ⟨j, hij, (hx.graphNorm_pos_iff j).mpr hxj⟩

private theorem isNormalizable_actGraphNorm_aux [Fintype V] {G : SimpleGraph V} {h : ℝ → ℝ}
    {x : V → ℝ} (hx : IsNormalizable G x) (hh : IsActivationFun h) :
    IsNormalizable G (actGraphNorm G h x) := by
  rw [isNormalizable_def]; refine ⟨fun i ↦ (hx.actGraphNorm_mem_Icc hh i).1, fun i ↦ ?_⟩
  rcases ((isNormalizable_def G x).mp hx).2 i with hxi | ⟨j, hij, hxj⟩
  · exact Or.inl ((hx.actGraphNorm_pos_iff hh i).mpr hxi)
  · exact Or.inr ⟨j, hij, (hx.actGraphNorm_pos_iff hh j).mpr hxj⟩

private theorem isNormalizable_graphNormIter_aux [Fintype V] {G : SimpleGraph V} {x : V → ℝ}
    (hx : IsNormalizable G x) (k : ℕ) : IsNormalizable G (graphNormIter G k x) := by
  induction k with
  | zero => simpa [graphNormIter_zero] using hx
  | succ _ ih => simpa [graphNormIter_succ] using isNormalizable_graphNorm_aux ih

private theorem isNormalizable_actGraphNormIter_aux [Fintype V] {G : SimpleGraph V} {h : ℝ → ℝ}
    {x : V → ℝ} (hx : IsNormalizable G x) (hh : IsActivationFun h) (k : ℕ) :
    IsNormalizable G (actGraphNormIter G h k x) := by
  induction k with
  | zero => simpa [actGraphNormIter_zero] using hx
  | succ _ ih => simpa [actGraphNormIter_succ] using isNormalizable_actGraphNorm_aux ih hh

/-- Support is invariant under all iterates of unactivated normalization. -/
theorem IsNormalizable.supp_graphNormIter [Fintype V] {G : SimpleGraph V} {x : V → ℝ}
    (hx : IsNormalizable G x) (k : ℕ) : supp (graphNormIter G k x) = supp x := by
  induction k with
  | zero => simp [graphNormIter_zero]
  | succ k ih =>
    rw [graphNormIter_succ, (isNormalizable_graphNormIter_aux hx k).supp_graphNorm, ih]

/-- Support is invariant under all iterates of activated normalization. -/
theorem IsNormalizable.supp_actGraphNormIter [Fintype V] {G : SimpleGraph V} {h : ℝ → ℝ}
    {x : V → ℝ} (hx : IsNormalizable G x) (hh : IsActivationFun h) (k : ℕ) :
    supp (actGraphNormIter G h k x) = supp x := by
  induction k with
  | zero => simp [actGraphNormIter_zero]
  | succ k ih =>
    rw [actGraphNormIter_succ, (isNormalizable_actGraphNormIter_aux hx hh k).supp_actGraphNorm hh,
      ih]

/-- For `k ≥ 1`, all components of `actGraphNormIter G h k x` lie in `[0, 1]`. -/
theorem IsNormalizable.actGraphNormIter_mem_Icc [Fintype V] {G : SimpleGraph V} {h : ℝ → ℝ}
    {x : V → ℝ} (hx : IsNormalizable G x) (hh : IsActivationFun h) {k : ℕ} (hk : 1 ≤ k)
    (i : V) : actGraphNormIter G h k x i ∈ Set.Icc 0 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  rw [actGraphNormIter_succ]
  exact (isNormalizable_actGraphNormIter_aux hx hh m).actGraphNorm_mem_Icc hh i

/-- Normalization preserves normalizability. -/
theorem IsNormalizable.graphNorm [Fintype V] {G : SimpleGraph V} {x : V → ℝ}
    (hx : IsNormalizable G x) :
    IsNormalizable G (_root_.Papers.arxiv_2012_07764.graphNorm G x) :=
  isNormalizable_graphNorm_aux hx
/-- Activated normalization preserves normalizability. -/
theorem IsNormalizable.actGraphNorm [Fintype V] {G : SimpleGraph V} {h : ℝ → ℝ} {x : V → ℝ}
    (hx : IsNormalizable G x) (hh : IsActivationFun h) :
    IsNormalizable G (_root_.Papers.arxiv_2012_07764.actGraphNorm G h x) :=
  isNormalizable_actGraphNorm_aux hx hh
/-- Every iterate of unactivated normalization preserves normalizability. -/
theorem IsNormalizable.graphNormIter [Fintype V] {G : SimpleGraph V} {x : V → ℝ}
    (hx : IsNormalizable G x) (k : ℕ) :
    IsNormalizable G (_root_.Papers.arxiv_2012_07764.graphNormIter G k x) :=
  isNormalizable_graphNormIter_aux hx k
/-- Every iterate of activated normalization preserves normalizability. -/
theorem IsNormalizable.actGraphNormIter [Fintype V] {G : SimpleGraph V} {h : ℝ → ℝ}
    {x : V → ℝ} (hx : IsNormalizable G x) (hh : IsActivationFun h) (k : ℕ) :
    IsNormalizable G (_root_.Papers.arxiv_2012_07764.actGraphNormIter G h k x) :=
  isNormalizable_actGraphNormIter_aux hx hh k
/-- Basic Property 3a: scale invariance of `graphNorm` under positive scalar multiplication. -/
theorem graphNorm_smul [Fintype V] (G : SimpleGraph V) {α : ℝ} (hα : 0 < α) (x : V → ℝ) :
    graphNorm G (α • x) = graphNorm G x := by
  classical
  ext i; simp only [graphNorm_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← mul_add]
  exact mul_div_mul_left _ _ hα.ne'
/-- Basic Property 3b: scale invariance of `actGraphNorm` under positive scalar multiplication. -/
theorem actGraphNorm_smul [Fintype V] (G : SimpleGraph V) (h : ℝ → ℝ) {α : ℝ} (hα : 0 < α)
    (x : V → ℝ) : actGraphNorm G h (α • x) = actGraphNorm G h x := by
  ext i; simp only [actGraphNorm_apply, graphNorm_smul G hα x]
/-- Basic Property 3c: scale invariance of `actGraphNormIter` for `k ≥ 1`. -/
theorem actGraphNormIter_smul [Fintype V] (G : SimpleGraph V) (h : ℝ → ℝ) {α : ℝ} (hα : 0 < α)
    {k : ℕ} (hk : 1 ≤ k) (x : V → ℝ) :
    actGraphNormIter G h k (α • x) = actGraphNormIter G h k x := by
  have aux : ∀ m : ℕ, actGraphNormIter G h (m + 1) (α • x) = actGraphNormIter G h (m + 1) x := by
    intro m; induction m with
    | zero => simp [actGraphNormIter_succ, actGraphNormIter_zero, actGraphNorm_smul G h hα x]
    | succ m ih => rw [actGraphNormIter_succ, ih, ← actGraphNormIter_succ]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk); exact aux m

/-- Basic Property 4a: neighbor-ratio formula for `graphNorm` at positive-weight vertices. -/
theorem graphNorm_apply_eq_one_div_add_sum_div [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : V → ℝ} {i : V} (hxi : 0 < x i) :
    graphNorm G x i = 1 / (1 + ∑ j ∈ G.neighborFinset i, x j / x i) := by
  rw [graphNorm_apply, ← Finset.sum_div]; field_simp [hxi.ne']

/-- Basic Property 4b: neighbor-ratio formula for `actGraphNorm` at positive-weight vertices. -/
theorem actGraphNorm_apply_eq_of_pos [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : ℝ → ℝ) {x : V → ℝ} {i : V} (hxi : 0 < x i) :
    actGraphNorm G h x i = h (1 / (1 + ∑ j ∈ G.neighborFinset i, x j / x i)) := by
  rw [actGraphNorm_apply, graphNorm_apply_eq_one_div_add_sum_div G hxi]

/-- Basic Property 5a: `graphNorm` commutes with every graph automorphism. -/
theorem graphNorm_comp_symm [Fintype V] (G : SimpleGraph V) (e : G ≃g G) (x : V → ℝ) :
    graphNorm G (x ∘ e.symm) = graphNorm G x ∘ e.symm := by
  classical
  ext i; simp only [graphNorm_apply, Function.comp_apply]; congr 1; congr 1
  refine Finset.sum_bij (fun j _ ↦ e.symm j) ?_ (fun _ _ _ _ hab ↦ e.symm.injective hab) ?_
    fun _ _ ↦ rfl
  · intro j hj; rw [SimpleGraph.mem_neighborFinset] at hj ⊢; exact e.symm.map_rel_iff.mpr hj
  · intro b hb; rw [SimpleGraph.mem_neighborFinset] at hb; refine ⟨e b, ?_, e.symm_apply_apply b⟩
    rw [SimpleGraph.mem_neighborFinset]; simpa [e.apply_symm_apply] using e.map_rel_iff.mpr hb

/-- Permutation-matrix form of Basic Property 5 for a graph automorphism `e : G ≃g G`. -/
theorem permMatrix_mulVec_graphNorm [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (e : G ≃g G) (x : V → ℝ) :
    Equiv.Perm.permMatrix ℝ e.toEquiv *ᵥ graphNorm G x =
      graphNorm G (Equiv.Perm.permMatrix ℝ e.toEquiv *ᵥ x) := by
  rw [Matrix.permMatrix_mulVec, Matrix.permMatrix_mulVec]
  simpa [Function.comp_def] using (graphNorm_comp_symm G e.symm x).symm

/-- Permutation-matrix form of Basic Property 5 matching the paper's `M A = A M` hypothesis. -/
theorem permMatrix_mulVec_graphNorm_of_comm [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {σ : Equiv.Perm V}
    (hcomm : σ.permMatrix ℝ * G.adjMatrix ℝ = G.adjMatrix ℝ * σ.permMatrix ℝ) (x : V → ℝ) :
    σ.permMatrix ℝ *ᵥ graphNorm G x = graphNorm G (σ.permMatrix ℝ *ᵥ x) := by
  have hadj : ∀ a b : V, G.Adj (σ a) (σ b) ↔ G.Adj a b := fun a b ↦ by
    have hentry := congr_arg (fun M : Matrix V V ℝ ↦ M a (σ b)) hcomm
    simp only [Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero] at hentry
    rw [show (∑ j : V, if σ a = j then G.adjMatrix ℝ j (σ b) else 0) =
        G.adjMatrix ℝ (σ a) (σ b) by simp,
      show (∑ j : V, if σ j = σ b then G.adjMatrix ℝ a j else 0) =
        G.adjMatrix ℝ a b by rw [Finset.sum_eq_single b] <;> simp_all [σ.injective.ne]] at hentry
    by_cases h1 : G.Adj (σ a) (σ b) <;> by_cases h2 : G.Adj a b <;>
      simp_all [SimpleGraph.adjMatrix_apply]
  exact permMatrix_mulVec_graphNorm G ⟨σ, @hadj⟩ x

/-- Activated graph normalization `actGraphNorm` commutes with every graph automorphism for
**every** activation function `h : ℝ → ℝ` (including nonlinear ones). -/
theorem actGraphNorm_comp_symm [Fintype V] (G : SimpleGraph V) (h : ℝ → ℝ) (e : G ≃g G)
    (x : V → ℝ) : actGraphNorm G h (x ∘ e.symm) = actGraphNorm G h x ∘ e.symm := by
  ext i; simp only [actGraphNorm_apply, Function.comp_apply]
  rw [congr_fun (graphNorm_comp_symm G e x) i]; rfl

/-- Permutation-matrix form of `actGraphNorm` automorphism equivariance for all `h : ℝ → ℝ`. -/
theorem permMatrix_mulVec_actGraphNorm_of_comm [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : ℝ → ℝ) {σ : Equiv.Perm V}
    (hcomm : σ.permMatrix ℝ * G.adjMatrix ℝ = G.adjMatrix ℝ * σ.permMatrix ℝ) (x : V → ℝ) :
    σ.permMatrix ℝ *ᵥ actGraphNorm G h x = actGraphNorm G h (σ.permMatrix ℝ *ᵥ x) := by
  ext i; have h1 := congr_fun (permMatrix_mulVec_graphNorm_of_comm G hcomm x) i
  simp only [Matrix.permMatrix_mulVec, Function.comp_apply, actGraphNorm_apply] at h1 ⊢; rw [h1]

/-- Explicit `K_2` counterexample showing that nonlinear activations still commute with graph
automorphisms: `G = K_2`, `h = powerActivation 2 0`, `σ = swap 0 1`, `x = ![2, 1]`. -/
theorem actGraphNorm_nonlinear_aut_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤; let h : ℝ → ℝ := powerActivation 2 0
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1; let x : Fin 2 → ℝ := ![2, 1]
    IsActivationFun h ∧ h (1 / 2) ≠ 1 / 2 ∧
      σ.permMatrix ℝ * G.adjMatrix ℝ = G.adjMatrix ℝ * σ.permMatrix ℝ ∧
      σ.permMatrix ℝ *ᵥ actGraphNorm G h x = actGraphNorm G h (σ.permMatrix ℝ *ᵥ x) := by
  intro G h σ x
  have hcomm : σ.permMatrix ℝ * G.adjMatrix ℝ = G.adjMatrix ℝ * σ.permMatrix ℝ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [G, σ, Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  refine ⟨isActivationFun_powerActivation one_lt_two le_rfl, ?_, hcomm,
    permMatrix_mulVec_actGraphNorm_of_comm G h hcomm x⟩
  norm_num [h, powerActivation_apply]

/-- Basic Property 7 (generalized): restricting `x` to a subset `S` outside which `x` vanishes
agrees with `graphNorm` on `G.induce S`. -/
theorem graphNorm_induce_of_eq_zero [Fintype V] {S : Set V} [Fintype S] (G : SimpleGraph V)
    {x : V → ℝ} (hzero : ∀ j ∉ S, x j = 0) (i : S) :
    graphNorm (G.induce S) (fun j : S ↦ x j.val) i = graphNorm G x i.val := by
  classical
  rw [graphNorm_apply, graphNorm_apply]; congr 1; congr 1
  have hsplit : ∑ j ∈ G.neighborFinset i.val, x j =
      ∑ j ∈ (G.neighborFinset i.val).filter (· ∈ S), x j :=
    (Finset.sum_filter_of_ne fun j _ hxj ↦ by by_contra hjS; exact hxj (hzero j hjS)).symm
  rw [hsplit]; refine Finset.sum_bij (fun j _ ↦ j.val) ?_
    (fun _ _ _ _ hab ↦ Subtype.ext hab) ?_ fun _ _ ↦ rfl
  · intro j hj; rw [SimpleGraph.mem_neighborFinset] at hj
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]; exact ⟨hj, j.property⟩
  · intro b hb; rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hb
    refine ⟨⟨b, hb.2⟩, ?_, rfl⟩; rw [SimpleGraph.mem_neighborFinset]; exact hb.1

/-- Basic Property 7a: on `supp x`, `graphNorm G x` equals `graphNorm (G.induce (supp x))`. -/
theorem graphNorm_induce_supp [Fintype V] {x : V → ℝ} {_inst : Fintype (supp x)}
    (G : SimpleGraph V) (hx : ∀ i, 0 ≤ x i) (i : supp x) :
    graphNorm (G.induce (supp x)) (fun j : supp x ↦ x j.val) i = graphNorm G x i.val :=
  graphNorm_induce_of_eq_zero G
    (fun j hj ↦ le_antisymm (not_lt.mp (by simpa [mem_supp_iff] using hj)) (hx j)) i

/-- Basic Property 7b: on `supp x`, `actGraphNorm G h x` agrees with `G.induce (supp x)`. -/
theorem actGraphNorm_induce_supp [Fintype V] {x : V → ℝ} {_inst : Fintype (supp x)}
    (G : SimpleGraph V) (h : ℝ → ℝ) (hx : ∀ i, 0 ≤ x i) (i : supp x) :
    actGraphNorm (G.induce (supp x)) h (fun j : supp x ↦ x j.val) i =
      actGraphNorm G h x i.val := by
  simp only [actGraphNorm_apply, graphNorm_induce_supp G hx i]

/-- Basic Property 7c: all iterates of `actGraphNorm` on `supp x` coincide with iterating on
`G.induce (supp x)`. -/
theorem actGraphNormIter_induce_supp [Fintype V] {x : V → ℝ} {_inst : Fintype (supp x)}
    (G : SimpleGraph V) (h : ℝ → ℝ) (hh : IsActivationFun h) (hx : IsNormalizable G x) (k : ℕ)
    (i : supp x) :
    actGraphNormIter (G.induce (supp x)) h k (fun j : supp x ↦ x j.val) i =
      actGraphNormIter G h k x i.val := by
  induction k generalizing i with
  | zero => simp [actGraphNormIter_zero]
  | succ k ih =>
    rw [actGraphNormIter_succ, actGraphNormIter_succ, actGraphNorm_apply, actGraphNorm_apply]
    congr 1
    have hzero : ∀ j ∉ supp x, actGraphNormIter G h k x j = 0 := fun j hj ↦ by
      have hj_k : j ∉ supp (actGraphNormIter G h k x) := by rwa [hx.supp_actGraphNormIter hh k]
      have hnn := ((isNormalizable_def G _).mp (hx.actGraphNormIter hh k)).1 j
      exact le_antisymm (not_lt.mp (by simpa [mem_supp_iff] using hj_k)) hnn
    rw [show (actGraphNormIter (G.induce (supp x)) h k fun j : supp x ↦ x j.val) =
      fun j : supp x ↦ actGraphNormIter G h k x j.val from funext ih]
    exact graphNorm_induce_of_eq_zero G hzero i

/-- Restriction of any vector `x` to `supp x` is strictly positive, hence normalizable. -/
theorem isNormalizable_induce_supp (G : SimpleGraph V) (x : V → ℝ) :
    IsNormalizable (G.induce (supp x)) (fun j : supp x ↦ x j.val) :=
  IsNormalizable.of_pos fun j ↦ (mem_supp_iff x j.val).mp j.property

/-- Connected component decoupling: `graphNorm` on a connected component `c` agrees with
`graphNorm G` on vertices in `c`. -/
theorem graphNorm_connectedComponent [Fintype V] {G : SimpleGraph V}
    (c : G.ConnectedComponent) [Fintype c] (x : V → ℝ) (i : c) :
    graphNorm c.toSimpleGraph (fun j : c ↦ x j.val) i = graphNorm G x i.val := by
  classical
  rw [graphNorm_apply, graphNorm_apply]; congr 1; congr 1
  refine Finset.sum_bij (fun j _ ↦ j.val) ?_ (fun _ _ _ _ hab ↦ Subtype.ext hab) ?_
    fun _ _ ↦ rfl
  · intro j hj; rw [SimpleGraph.mem_neighborFinset] at hj ⊢
    exact (c.toSimpleGraph_adj i.property j.property).mp hj
  · intro b hb; rw [SimpleGraph.mem_neighborFinset] at hb
    have hbc : b ∈ c := by
      have hi : G.connectedComponentMk i.val = c := i.property
      change G.connectedComponentMk b = c; rw [← hi, SimpleGraph.ConnectedComponent.eq]
      exact SimpleGraph.Adj.reachable hb.symm
    refine ⟨⟨b, hbc⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]; exact (c.toSimpleGraph_adj i.property hbc).mpr hb

/-- Connected component decoupling for `actGraphNorm`. -/
theorem actGraphNorm_connectedComponent [Fintype V] {G : SimpleGraph V}
    (c : G.ConnectedComponent) [Fintype c] (h : ℝ → ℝ) (x : V → ℝ) (i : c) :
    actGraphNorm c.toSimpleGraph h (fun j : c ↦ x j.val) i = actGraphNorm G h x i.val := by
  simp only [actGraphNorm_apply, graphNorm_connectedComponent]

/-- Connected component decoupling for `actGraphNormIter`. -/
theorem actGraphNormIter_connectedComponent [Fintype V] {G : SimpleGraph V}
    (c : G.ConnectedComponent) [Fintype c] (h : ℝ → ℝ) (k : ℕ) (x : V → ℝ) (i : c) :
    actGraphNormIter c.toSimpleGraph h k (fun j : c ↦ x j.val) i =
      actGraphNormIter G h k x i.val := by
  induction k generalizing i with
  | zero => simp [actGraphNormIter_zero]
  | succ k ih =>
    rw [actGraphNormIter_succ, actGraphNormIter_succ, actGraphNorm_apply, actGraphNorm_apply,
      show (actGraphNormIter c.toSimpleGraph h k fun j : c ↦ x j.val) =
        fun j : c ↦ actGraphNormIter G h k x j.val from funext ih, graphNorm_connectedComponent]

/-- Connected component decoupling for `graphNormIter`. -/
theorem graphNormIter_connectedComponent [Fintype V] {G : SimpleGraph V}
    (c : G.ConnectedComponent) [Fintype c] (k : ℕ) (x : V → ℝ) (i : c) :
    graphNormIter c.toSimpleGraph k (fun j : c ↦ x j.val) i = graphNormIter G k x i.val := by
  simpa only [actGraphNormIter_id] using actGraphNormIter_connectedComponent c id k x i

/-- Normalizability restricts to every connected component of `G`. -/
theorem IsNormalizable.connectedComponent {G : SimpleGraph V} {x : V → ℝ}
    (hx : IsNormalizable G x) (c : G.ConnectedComponent) :
    IsNormalizable c.toSimpleGraph (fun j : c ↦ x j.val) := by
  rw [isNormalizable_def] at hx ⊢; refine ⟨fun j ↦ hx.1 j.val, fun i ↦ ?_⟩
  rcases hx.2 i.val with hxi | ⟨j, hij, hxj⟩
  · exact Or.inl hxi
  · have hjc : j ∈ c := by
      have hi : G.connectedComponentMk i.val = c := i.property
      change G.connectedComponentMk j = c; rw [← hi, SimpleGraph.ConnectedComponent.eq]
      exact SimpleGraph.Adj.reachable hij.symm
    exact Or.inr ⟨⟨j, hjc⟩, (c.toSimpleGraph_adj i.property hjc).mpr hij, hxj⟩

end BasicProperties

section KakoRelativeDegree
variable {V : Type*} [Fintype V]

/-- Relative weighted degree `d_x(i) = (∑_{j ∈ N(i)} x_j) / x_i` of vertex `i` (§6). -/
noncomputable def relWeightedDegree (G : SimpleGraph V) (x : V → ℝ) (i : V) : ℝ :=
  by classical exact (∑ j ∈ G.neighborFinset i, x j) / x i

theorem relWeightedDegree_def (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    relWeightedDegree G x = fun i ↦ (∑ j ∈ G.neighborFinset i, x j) / x i := by
  funext i; unfold relWeightedDegree; congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext j; simp [SimpleGraph.mem_neighborFinset]

@[simp]
theorem relWeightedDegree_apply (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (i : V) :
    relWeightedDegree G x i = (∑ j ∈ G.neighborFinset i, x j) / x i := by
  rw [relWeightedDegree_def]

/-- Inverse of `graphNorm G x i` equals `1 + relWeightedDegree G x i` when `x i > 0`. -/
theorem inv_graphNorm_eq_one_add_relWeightedDegree (G : SimpleGraph V)
    {x : V → ℝ} (hx : IsNormalizable G x) {i : V} (hxi : 0 < x i) :
    (graphNorm G x i)⁻¹ = 1 + relWeightedDegree G x i := by
  classical
  have hpos : 0 < x i + ∑ j ∈ G.neighborFinset i, x j := ((isNormalizable_iff G x).mp hx).2 i
  rw [graphNorm_apply, relWeightedDegree_apply, inv_div]; field_simp [hxi.ne', hpos.ne']

/-- Vertex ranking equivalence (§6): `d_x(i) ≤ d_x(j) ↔ 𝒩_G(x)_j ≤ 𝒩_G(x)_i`. -/
theorem relWeightedDegree_le_iff_graphNorm_le (G : SimpleGraph V)
    {x : V → ℝ} (hx : IsNormalizable G x) {i j : V} (hxi : 0 < x i) (hxj : 0 < x j) :
    relWeightedDegree G x i ≤ relWeightedDegree G x j ↔ graphNorm G x j ≤ graphNorm G x i := by
  rw [← inv_le_inv₀ ((hx.graphNorm_pos_iff i).mpr hxi) ((hx.graphNorm_pos_iff j).mpr hxj),
    inv_graphNorm_eq_one_add_relWeightedDegree G hx hxi,
    inv_graphNorm_eq_one_add_relWeightedDegree G hx hxj]
  exact (add_le_add_iff_left 1).symm

/-- Strict vertex ranking equivalence: `d_x(i) < d_x(j) ↔ 𝒩_G(x)_j < 𝒩_G(x)_i`. -/
theorem relWeightedDegree_lt_iff_graphNorm_lt (G : SimpleGraph V)
    {x : V → ℝ} (hx : IsNormalizable G x) {i j : V} (hxi : 0 < x i) (hxj : 0 < x j) :
    relWeightedDegree G x i < relWeightedDegree G x j ↔ graphNorm G x j < graphNorm G x i := by
  rw [← inv_lt_inv₀ ((hx.graphNorm_pos_iff i).mpr hxi) ((hx.graphNorm_pos_iff j).mpr hxj),
    inv_graphNorm_eq_one_add_relWeightedDegree G hx hxi,
    inv_graphNorm_eq_one_add_relWeightedDegree G hx hxj]
  exact (add_lt_add_iff_left 1).symm

end KakoRelativeDegree

section RayleighQuotients

variable {V : Type*} [Fintype V]

omit [Fintype V] in
private theorem isBinaryVec_nonneg {x : V → ℝ} (hx : IsBinaryVec x) (i : V) : 0 ≤ x i := by
  rcases (isBinaryVec_iff x).mp hx i with h0 | h1 <;> linarith

private theorem hadamard_adj_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ}
    (hx : IsBinaryVec x) (i : V) : 0 ≤ x i * (G.adjMatrix ℝ *ᵥ x) i := by
  rw [SimpleGraph.adjMatrix_mulVec_apply]
  exact mul_nonneg (isBinaryVec_nonneg hx i) (Finset.sum_nonneg fun j _ ↦ isBinaryVec_nonneg hx j)

/-- Algebraic expansion `x ⬝ᵥ ((A + I) *ᵥ x) = x ⬝ᵥ (A *ᵥ x) + x ⬝ᵥ x`. -/
theorem dotProduct_shiftedAdjMatrix_mulVec [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) :
    x ⬝ᵥ (shiftedAdjMatrix G *ᵥ x) = x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) + x ⬝ᵥ x := by
  rw [shiftedAdjMatrix_def, add_mulVec, one_mulVec, dotProduct_add]

/-- For a binary vector `x ∈ {0, 1}^V`, `supp x` is an independent set iff `x^T A x = 0`. -/
theorem isIndepSet_iff_adjMatrix_quad_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    {x : V → ℝ} (hx : IsBinaryVec x) : G.IsIndepSet (supp x) ↔ x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = 0 := by
  have hx' := (isBinaryVec_iff x).mp hx; simp only [dotProduct]; constructor
  · intro hS; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases hx' i with hi0 | hi1
    · simp [hi0]
    · rw [SimpleGraph.adjMatrix_mulVec_apply, hi1, one_mul]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [SimpleGraph.mem_neighborFinset] at hj
      rcases hx' j with hj0 | hj1
      · exact hj0
      · exact False.elim (hS ((mem_supp_iff x i).mpr (by linarith))
          ((mem_supp_iff x j).mpr (by linarith)) (G.ne_of_adj hj) hj)
  · intro hsum
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hadamard_adj_nonneg G hx i)).mp hsum
    rw [SimpleGraph.isIndepSet_iff]; intro i hiS j hjS _ hij
    have hprod := hall i (Finset.mem_univ i)
    rw [SimpleGraph.adjMatrix_mulVec_apply, mul_eq_zero] at hprod
    rcases hprod with hi0 | hsum0
    · linarith [(mem_supp_iff x i).mp hiS]
    · have hxj0 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ isBinaryVec_nonneg hx k).mp
        hsum0 j ((G.mem_neighborFinset i j).mpr hij)
      linarith [(mem_supp_iff x j).mp hjS]

/-- For a binary vector `x`, `supp x` is an independent set iff `x^T (A + I) x = x^T x`. -/
theorem isIndepSet_iff_shifted_quad_eq_dot_self [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : V → ℝ} (hx : IsBinaryVec x) :
    G.IsIndepSet (supp x) ↔ x ⬝ᵥ (shiftedAdjMatrix G *ᵥ x) = x ⬝ᵥ x := by
  rw [dotProduct_shiftedAdjMatrix_mulVec, add_eq_right,
    isIndepSet_iff_adjMatrix_quad_eq_zero G hx]

private theorem dotProduct_self_pos_of_isBinaryVec {x : V → ℝ} (hx : IsBinaryVec x)
    (hne : x ≠ 0) : 0 < x ⬝ᵥ x := by
  rw [isBinaryVec_iff] at hx
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by by_contra h; push Not at h; exact hne (funext h)
  have hle := Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)
  simp only [dotProduct]; rw [(hx i).resolve_left hi, one_mul] at hle; linarith

/-- Rayleigh quotient characterization (§8.2): for a nonzero binary vector `x`, `supp x` is an
independent set iff `(x^T (A + I) x) / (x^T x) = 1`. -/
theorem isIndepSet_iff_rayleigh_eq_one [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : V → ℝ} (hx : IsBinaryVec x) (hne : x ≠ 0) :
    G.IsIndepSet (supp x) ↔ (x ⬝ᵥ (shiftedAdjMatrix G *ᵥ x)) / (x ⬝ᵥ x) = 1 := by
  rw [div_eq_one_iff_eq (dotProduct_self_pos_of_isBinaryVec hx hne).ne',
    isIndepSet_iff_shifted_quad_eq_dot_self G hx]

/-- Equivalence between `(x^T (A + I) x) / (x^T x)` and Mathlib's
`ContinuousLinearMap.rayleighQuotient` on `EuclideanSpace ℝ V`. -/
theorem rayleighQuotient_toEuclideanCLM_shiftedAdjMatrix [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V → ℝ) :
    ContinuousLinearMap.rayleighQuotient
        (Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) (shiftedAdjMatrix G)) (WithLp.toLp 2 x) =
      (x ⬝ᵥ (shiftedAdjMatrix G *ᵥ x)) / (x ⬝ᵥ x) := by
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply]
  have hnum : RCLike.re (inner ℝ ((Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ)
      (shiftedAdjMatrix G)) (WithLp.toLp 2 x)) (WithLp.toLp 2 x)) =
      x ⬝ᵥ (shiftedAdjMatrix G *ᵥ x) := by
    change RCLike.re (inner ℝ (Matrix.toEuclideanLin (shiftedAdjMatrix G) (WithLp.toLp 2 x))
      (WithLp.toLp 2 x)) = _
    rw [Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct]; simp
  have hden : ‖WithLp.toLp 2 x‖ ^ 2 = x ⬝ᵥ x := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]; simp
  rw [hnum, hden]

/-- Characterization via `ContinuousLinearMap.rayleighQuotient` on `EuclideanSpace ℝ V`. -/
theorem isIndepSet_iff_continuousLinearMap_rayleighQuotient_eq_one [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {x : V → ℝ} (hx : IsBinaryVec x) (hne : x ≠ 0) :
    G.IsIndepSet (supp x) ↔
      ContinuousLinearMap.rayleighQuotient
        (Matrix.toEuclideanCLM (n := V) (𝕜 := ℝ) (shiftedAdjMatrix G)) (WithLp.toLp 2 x) = 1 := by
  rw [rayleighQuotient_toEuclideanCLM_shiftedAdjMatrix, isIndepSet_iff_rayleigh_eq_one G hx hne]

/-- Hadamard quadratic characterization (§8.2): for binary `x`, `supp x` is independent iff
`x ⊙ (A x) = 0`. -/
theorem isIndepSet_iff_hadamardMul_adjMatrix_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    {x : V → ℝ} (hx : IsBinaryVec x) :
    G.IsIndepSet (supp x) ↔ hadamardMul x (G.adjMatrix ℝ *ᵥ x) = 0 := by
  rw [isIndepSet_iff_adjMatrix_quad_eq_zero G hx]; simp only [dotProduct]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hadamard_adj_nonneg G hx i), funext_iff]
  simp [hadamardMul_apply]

/-- Hadamard shifted characterization (§8.2): for binary `x`, `supp x` is independent iff
`x ⊙ ((A + I) x) = x`. -/
theorem isIndepSet_iff_hadamardMul_shiftedAdjMatrix_eq_self [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : V → ℝ} (hx : IsBinaryVec x) :
    G.IsIndepSet (supp x) ↔ hadamardMul x (shiftedAdjMatrix G *ᵥ x) = x := by
  rw [isIndepSet_iff_hadamardMul_adjMatrix_eq_zero G hx]
  have hx' := (isBinaryVec_iff x).mp hx
  have hbin_sq : ∀ i : V, x i * x i = x i := fun i ↦ by rcases hx' i with h0 | h0 <;> simp [h0]
  rw [show hadamardMul x (shiftedAdjMatrix G *ᵥ x) = hadamardMul x (G.adjMatrix ℝ *ᵥ x) + x from
    funext fun i ↦ by
      rw [hadamardMul_apply, shiftedAdjMatrix_mulVec_apply, Pi.add_apply, hadamardMul_apply,
        SimpleGraph.adjMatrix_mulVec_apply, mul_add, hbin_sq i, add_comm], add_eq_right]

/-- Scalar-multiple invariance (§8.2): `(c • indVec S) ⊙ (A (c • indVec S)) = 0` for any
independent set `S` and `c : ℝ`. -/
theorem hadamardMul_smul_indVec_adjMatrix_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Set V} (hS : G.IsIndepSet S) (c : ℝ) :
    hadamardMul (c • indVec S) (G.adjMatrix ℝ *ᵥ (c • indVec S)) = 0 := by
  have hzero : hadamardMul (indVec S) (G.adjMatrix ℝ *ᵥ indVec S) = 0 := by
    rw [← isIndepSet_iff_hadamardMul_adjMatrix_eq_zero G (isBinaryVec_indVec S), supp_indVec]
    exact hS
  ext i; have hi := congr_fun hzero i
  simp only [hadamardMul_apply, Pi.zero_apply, SimpleGraph.adjMatrix_mulVec_apply] at hi ⊢
  rw [Pi.smul_apply, smul_eq_mul, show ∑ j ∈ G.neighborFinset i, (c • indVec S) j =
      c * ∑ j ∈ G.neighborFinset i, indVec S j by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]]
  linear_combination (c * c) * hi

end RayleighQuotients

section MWISFormulations

/-- BLP feasibility coincides with being the indicator of an independent set (§2). -/
theorem isBLPFeasible_iff_isIndepSet {V : Type*} (G : SimpleGraph V) (x : V → ℝ) :
    IsBLPFeasible G x ↔ IsBinaryVec x ∧ G.IsIndepSet (supp x) := by
  rw [isBLPFeasible_iff]
  refine and_congr_right fun hx ↦ ?_
  have hx' := (isBinaryVec_iff x).mp hx
  constructor
  · intro hle i hi j hj _ hadj
    have hxi : x i = 1 := (hx' i).resolve_left ((mem_supp_iff x i).mp hi).ne'
    have hxj : x j = 1 := (hx' j).resolve_left ((mem_supp_iff x j).mp hj).ne'
    linarith [hle i j hadj]
  · intro hind i j hadj
    rcases hx' i with hi0 | hi1 <;> rcases hx' j with hj0 | hj1
    · linarith
    · linarith
    · linarith
    · exact False.elim (hind ((mem_supp_iff x i).mpr (by linarith))
        ((mem_supp_iff x j).mpr (by linarith)) (G.ne_of_adj hadj) hadj)

section FiniteMWIS

variable {V : Type*} [Fintype V]

/-- BQP feasibility coincides with being the indicator of an independent set (§2). -/
theorem isBQPFeasible_iff_isIndepSet (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    IsBQPFeasible G x ↔ IsBinaryVec x ∧ G.IsIndepSet (supp x) := by
  rw [isBQPFeasible_iff]
  exact and_congr_right fun hx ↦ (isIndepSet_iff_adjMatrix_quad_eq_zero G hx).symm

private theorem setWeight_coe_finset (w : V → ℝ) (S : Finset V) :
    setWeight w (S : Set V) = ∑ i ∈ S, w i := by
  classical
  rw [setWeight_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i; simp

private theorem mwisValue_eq_sSup_of_iff (G : SimpleGraph V) (w : V → ℝ)
    {P : (V → ℝ) → Prop} (hP : ∀ x, P x ↔ IsBinaryVec x ∧ G.IsIndepSet (supp x)) :
    mwisValue G w = sSup ((w ⬝ᵥ ·) '' {x : V → ℝ | P x}) := by
  classical
  obtain ⟨S, hS, hmwis⟩ := exists_isIndepSet_eq_mwisValue G w
  have hx0 : P (indVec (S : Set V)) :=
    (hP _).mpr ⟨isBinaryVec_indVec _, by rwa [supp_indVec]⟩
  have hval0 : w ⬝ᵥ indVec (S : Set V) = mwisValue G w := by
    rw [← setWeight_eq_dotProduct, setWeight_coe_finset, hmwis]
  have hne : ((w ⬝ᵥ ·) '' {x : V → ℝ | P x}).Nonempty := ⟨_, _, hx0, rfl⟩
  have hub : ∀ r ∈ (w ⬝ᵥ ·) '' {x : V → ℝ | P x}, r ≤ mwisValue G w := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hxbin, hxind⟩ := (hP x).mp hx
    let T : Finset V := Finset.univ.filter (· ∈ supp x)
    have hTset : (T : Set V) = supp x := by ext i; simp [T]
    have hTind : G.IsIndepSet (T : Set V) := by rwa [hTset]
    dsimp only
    rw [← indVec_supp_eq_of_isBinaryVec hxbin, ← setWeight_eq_dotProduct, ← hTset,
      setWeight_coe_finset]
    exact le_mwisValue_of_isIndepSet hTind
  exact (le_antisymm (csSup_le hne hub) (le_csSup ⟨mwisValue G w, hub⟩ ⟨_, hx0, hval0⟩)).symm

/-- `mwisValue G w` equals the supremum of `w ⬝ᵥ x` over BLP-feasible vectors (§2). -/
theorem mwisValue_eq_sup_BLP (G : SimpleGraph V) (w : V → ℝ) :
    mwisValue G w = sSup ((w ⬝ᵥ ·) '' {x : V → ℝ | IsBLPFeasible G x}) :=
  mwisValue_eq_sSup_of_iff G w (isBLPFeasible_iff_isIndepSet G)

/-- `mwisValue G w` equals the supremum of `w ⬝ᵥ x` over BQP-feasible vectors (§2). -/
theorem mwisValue_eq_sup_BQP (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) :
    mwisValue G w = sSup ((w ⬝ᵥ ·) '' {x : V → ℝ | IsBQPFeasible G x}) :=
  mwisValue_eq_sSup_of_iff G w (isBQPFeasible_iff_isIndepSet G)

end FiniteMWIS

end MWISFormulations

end
end Papers.arxiv_2012_07764
