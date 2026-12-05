module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Chen, Wing Fung Chong, Runhuan
   Feng, Linfeng Zhang, "Pandemic risk management: resources contingency planning and
   allocation", arXiv:2012.03200 (v1), https://arxiv.org/abs/2012.03200v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03200.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Filter.Extr
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv

/-!
# Durable Resource Stockpiling Optimality (`arXiv:2012.03200v1`)

This module formalizes the analytical solution and complete proof for centralized initial
stockpiling of durable pandemic resources (mechanical ventilators) from Chen, Chong, Feng, and
Zhang, *Pandemic Risk Management: Resources Contingency Planning and Allocation*
(`arXiv:2012.03200v1`), under standard Lean axioms.

## Main results

* `Papers.arxiv_2012_03200.durableStockpileObj_eq_imbalanceObj` and
  `Papers.arxiv_2012_03200.durableStockpileObj_eq_sorted_decomp`: order-statistic
  decomposition of the durable stockpiling objective.
* `Papers.arxiv_2012_03200.hasDerivAt_half_max_sq`,
  `Papers.arxiv_2012_03200.hasDerivAt_imbalanceCost`,
  `Papers.arxiv_2012_03200.hasDerivAt_durableImbalanceObj`,
  `Papers.arxiv_2012_03200.hasDerivAt_durableStockpileObj`,
  `Papers.arxiv_2012_03200.convexOn_durableImbalanceObj`,
  `Papers.arxiv_2012_03200.convexOn_durableStockpileObj`, and
  `Papers.arxiv_2012_03200.strictConvexOn_durableStockpileObj`: everywhere $C^1$
  differentiability, convexity, and strict convexity.
* `Papers.arxiv_2012_03200.hasDerivAt_durableImbalanceObj_zero`,
  `Papers.arxiv_2012_03200.hasDerivAt_durableImbalanceObj_last`,
  `Papers.arxiv_2012_03200.durableThresholdAt_prev_eq`,
  `Papers.arxiv_2012_03200.antitone_durableThresholdAt_diag`, and
  `Papers.arxiv_2012_03200.exists_isDurableThreshold`: endpoint derivatives, boundary
  matching, antitonicity, and existence of the threshold index $J$.
* `Papers.arxiv_2012_03200.isDurableThreshold_iff_mem_interval`,
  `Papers.arxiv_2012_03200.hasDerivAt_durableStockpileObj_unconstrained_eq_zero`, and
  `Papers.arxiv_2012_03200.durableDiscountedStockpile_eq_unconstrained`: stationary point
  characterization and identity with the possession-discounted formula.
* `Papers.arxiv_2012_03200.durableOptimalStockpile_isMinOn`,
  `Papers.arxiv_2012_03200.durableOptimalStockpile_tupleSort_isMinOn`, and
  `Papers.arxiv_2012_03200.eq_durableOptimalStockpile_of_isMinOn`: global optimality and
  uniqueness of $K_0^* = \max(K_0', 0)$ on $[0, \infty)$.

## Source correspondence

* Main text Pillar II (`jri-manuscript.tex:404-512`): model  (`L440`) and
  possession-discounted optimal stockpile (`L487-490`).
* Appendix A.1 (, `jri-manuscript.tex:2228-2277`): theorem (`L2234-2242`)
  and proof (`L2245-2277`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_03200

open scoped BigOperators

/-! ### Part 1: Objective decomposition under order-statistic sorting -/

/-- Daily imbalance cost in terms of unstocked shortage $Y_j = X_j - a j$ and $K_0$. -/
theorem imbalanceCost_durableDailySupply {m : ℕ} (X : Fin m → ℝ) (θPos θNeg a K₀ : ℝ)
    (j : Fin m) :
    imbalanceCost θPos θNeg (X j) (durableDailySupply K₀ a j) =
      imbalanceCost θPos θNeg (unstockedShortage X a j) K₀ := by
  simp only [imbalanceCost_apply, durableDailySupply_apply, unstockedShortage_apply]
  have h1 : X j - (K₀ + a * ((j : ℕ) + 1 : ℝ)) = X j - a * ((j : ℕ) + 1 : ℝ) - K₀ := by ring
  have h2 : K₀ + a * ((j : ℕ) + 1 : ℝ) - X j = K₀ - (X j - a * ((j : ℕ) + 1 : ℝ)) := by ring
  rw [h1, h2]

/-- Permutation invariance of the pure supply-demand imbalance objective $G(K_0)$. -/
theorem durableImbalanceObj_eq_sum_perm {m : ℕ} (σ : Equiv.Perm (Fin m))
    (Y ω θPos θNeg : Fin m → ℝ) (K₀ : ℝ) :
    durableImbalanceObj Y ω θPos θNeg K₀ =
      ∑ j : Fin m, ω (σ j) * imbalanceCost (θPos (σ j)) (θNeg (σ j)) (Y (σ j)) K₀ := by
  rw [durableImbalanceObj_apply]
  exact (Equiv.sum_comp σ fun j ↦ ω j * imbalanceCost (θPos j) (θNeg j) (Y j) K₀).symm

/-- Decomposition of $F(K_0)$ into the imbalance component $G(K_0)$, marginal stockpile cost
$S K_0$, and emergency daily production possession cost. -/
theorem durableStockpileObj_eq_imbalanceObj {m : ℕ} (X ω θPos θNeg c : Fin m → ℝ)
    (a c₀ K₀ : ℝ) :
    durableStockpileObj X ω θPos θNeg c a c₀ K₀ =
      durableImbalanceObj (unstockedShortage X a) ω θPos θNeg K₀ +
        totalMarginalStockpileCost ω c c₀ * K₀ +
        ∑ j : Fin m, ω j * c j * (a * ((j : ℕ) + 1 : ℝ)) := by
  rw [durableStockpileObj_apply, durableImbalanceObj_apply, totalMarginalStockpileCost_apply]
  have hterm : ∀ j : Fin m,
      ω j * (imbalanceCost (θPos j) (θNeg j) (X j) (durableDailySupply K₀ a j) +
          c j * durableDailySupply K₀ a j) =
        ω j * imbalanceCost (θPos j) (θNeg j) (unstockedShortage X a j) K₀ +
          (ω j * c j * K₀ + ω j * c j * (a * ((j : ℕ) + 1 : ℝ))) := fun j ↦ by
    rw [imbalanceCost_durableDailySupply, durableDailySupply_apply]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]; ring

/-- Sorted decomposition of the durable stockpiling objective along `σ : Equiv.Perm (Fin m)`. -/
theorem durableStockpileObj_eq_sorted_decomp {m : ℕ} (σ : Equiv.Perm (Fin m))
    (X ω θPos θNeg c : Fin m → ℝ) (a c₀ K₀ : ℝ) :
    durableStockpileObj X ω θPos θNeg c a c₀ K₀ =
      (∑ j : Fin m,
          ω (σ j) * imbalanceCost (θPos (σ j)) (θNeg (σ j)) (unstockedShortage X a (σ j)) K₀) +
        totalMarginalStockpileCost ω c c₀ * K₀ +
        ∑ j : Fin m, ω j * c j * (a * ((j : ℕ) + 1 : ℝ)) := by
  rw [durableStockpileObj_eq_imbalanceObj, durableImbalanceObj_eq_sum_perm σ]

/-! ### Part 2: Everywhere $C^1$ differentiability and convexity -/

/-- Differentiability of $u \mapsto \max(u, 0)^2 / 2$ on all of $\mathbb{R}$, including $0$. -/
theorem hasDerivAt_half_max_sq (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ max u 0 ^ 2 / 2) (max x 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (max x 0) x := by
      rw [max_eq_right hx.le]; exact hasDerivAt_const x 0
    refine h0.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with u hu using by simp [max_eq_right hu.le]
  · rw [max_self, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr
        (fun u hu ↦ by simp [max_eq_right hu]) (by simp)
    · have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).div_const 2
      exact hp.hasDerivWithinAt.congr (fun u hu ↦ by simp [max_eq_left hu]) (by simp)
  · have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) (max x 0) x := by
      rw [max_eq_left hx.le]; convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
    refine hp.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hx] with u hu using by simp [max_eq_left hu.le]

/-- First derivative of the asymmetric quadratic imbalance penalty with respect to supply. -/
theorem hasDerivAt_imbalanceCost (θPos θNeg y K₀ : ℝ) :
    HasDerivAt (fun x ↦ imbalanceCost θPos θNeg y x)
      (θNeg * max (K₀ - y) 0 - θPos * max (y - K₀) 0) K₀ := by
  have h1 := ((hasDerivAt_half_max_sq (y - K₀)).comp (h₂ := fun u : ℝ ↦ max u 0 ^ 2 / 2) K₀
    ((hasDerivAt_id' K₀).const_sub y)).const_mul θPos
  have h2 := ((hasDerivAt_half_max_sq (K₀ - y)).comp (h₂ := fun u : ℝ ↦ max u 0 ^ 2 / 2) K₀
    ((hasDerivAt_id' K₀).sub_const y)).const_mul θNeg
  have hsum : (fun x : ℝ ↦ imbalanceCost θPos θNeg y x) =
      fun x : ℝ ↦ θPos * ((fun u : ℝ ↦ max u 0 ^ 2 / 2) ∘ fun x ↦ y - x) x +
        θNeg * ((fun u : ℝ ↦ max u 0 ^ 2 / 2) ∘ fun x ↦ x - y) x := by
    ext x; rw [imbalanceCost_apply]; dsimp only [Function.comp_apply]; ring
  rw [hsum]; convert h1.add h2 using 1; ring

/-- First derivative of the pure supply-demand imbalance objective $G(K_0)$ on $\mathbb{R}$. -/
theorem hasDerivAt_durableImbalanceObj {m : ℕ} (Y ω θPos θNeg : Fin m → ℝ) (K₀ : ℝ) :
    HasDerivAt (durableImbalanceObj Y ω θPos θNeg)
      (∑ j : Fin m, ω j * (θNeg j * max (K₀ - Y j) 0 - θPos j * max (Y j - K₀) 0)) K₀ := by
  rw [durableImbalanceObj_def]
  exact HasDerivAt.fun_sum fun j _ ↦
    (hasDerivAt_imbalanceCost (θPos j) (θNeg j) (Y j) K₀).const_mul (ω j)

/-- First derivative of the durable stockpiling objective $F(K_0)$ on $\mathbb{R}$. -/
theorem hasDerivAt_durableStockpileObj {m : ℕ} (X ω θPos θNeg c : Fin m → ℝ) (a c₀ K₀ : ℝ) :
    HasDerivAt (durableStockpileObj X ω θPos θNeg c a c₀)
      ((∑ j : Fin m,
          ω j * (θNeg j * max (K₀ - unstockedShortage X a j) 0 -
            θPos j * max (unstockedShortage X a j - K₀) 0)) +
        totalMarginalStockpileCost ω c c₀) K₀ := by
  rw [funext (durableStockpileObj_eq_imbalanceObj X ω θPos θNeg c a c₀)]
  have hlin : HasDerivAt (fun x : ℝ ↦ totalMarginalStockpileCost ω c c₀ * x)
      (totalMarginalStockpileCost ω c c₀) K₀ := by
    simpa using (hasDerivAt_id' K₀).const_mul (totalMarginalStockpileCost ω c c₀)
  exact ((hasDerivAt_durableImbalanceObj (unstockedShortage X a) ω θPos θNeg K₀).add
    hlin).add_const (∑ j : Fin m, ω j * c j * (a * ((j : ℕ) + 1 : ℝ)))

private theorem monotone_imbalanceDeriv {θPos θNeg : ℝ} (hθPos : 0 ≤ θPos) (hθNeg : 0 ≤ θNeg)
    (y : ℝ) : Monotone (fun x : ℝ ↦ θNeg * max (x - y) 0 - θPos * max (y - x) 0) :=
  fun _ _ h ↦ by
    have h1 := mul_le_mul_of_nonneg_left (max_le_max_right 0 (sub_le_sub_right h y)) hθNeg
    have h2 := mul_le_mul_of_nonneg_left (max_le_max_right 0 (sub_le_sub_left h y)) hθPos
    linarith

private theorem strictMono_imbalanceDeriv {θPos θNeg : ℝ} (hθPos : 0 < θPos) (hθNeg : 0 < θNeg)
    (y : ℝ) : StrictMono (fun x : ℝ ↦ θNeg * max (x - y) 0 - θPos * max (y - x) 0) := by
  intro u v huv; dsimp only
  rcases le_or_gt v y with hvy | hyv
  · have hu : u ≤ y := huv.le.trans hvy
    rw [max_eq_right (sub_nonpos.mpr hu), max_eq_right (sub_nonpos.mpr hvy),
      max_eq_left (sub_nonneg.mpr hu), max_eq_left (sub_nonneg.mpr hvy)]; nlinarith
  · rcases le_or_gt y u with hyu | huy
    · rw [max_eq_left (sub_nonneg.mpr hyu), max_eq_left (sub_nonneg.mpr hyv.le),
        max_eq_right (sub_nonpos.mpr hyu), max_eq_right (sub_nonpos.mpr hyv.le)]; nlinarith
    · rw [max_eq_right (sub_nonpos.mpr huy.le), max_eq_left (sub_nonneg.mpr huy.le),
        max_eq_left (sub_nonneg.mpr hyv.le), max_eq_right (sub_nonpos.mpr hyv.le)]
      linarith [mul_pos hθPos (sub_pos.mpr huy), mul_pos hθNeg (sub_pos.mpr hyv)]

private theorem monotone_durableImbalanceDeriv {m : ℕ} (Y ω θPos θNeg : Fin m → ℝ)
    (hω : ∀ j, 0 ≤ ω j) (hθPos : ∀ j, 0 ≤ θPos j) (hθNeg : ∀ j, 0 ≤ θNeg j) :
    Monotone (fun x : ℝ ↦
      ∑ j : Fin m, ω j * (θNeg j * max (x - Y j) 0 - θPos j * max (Y j - x) 0)) :=
  fun _ _ huv ↦ Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (monotone_imbalanceDeriv (hθPos j) (hθNeg j) (Y j) huv) (hω j)

private theorem monotone_durableStockpileDeriv {m : ℕ} (X ω θPos θNeg c : Fin m → ℝ) (a c₀ : ℝ)
    (hω : ∀ j, 0 ≤ ω j) (hθPos : ∀ j, 0 ≤ θPos j) (hθNeg : ∀ j, 0 ≤ θNeg j) :
    Monotone (fun x : ℝ ↦
      (∑ j : Fin m, ω j * (θNeg j * max (x - unstockedShortage X a j) 0 -
        θPos j * max (unstockedShortage X a j - x) 0)) + totalMarginalStockpileCost ω c c₀) :=
  (monotone_durableImbalanceDeriv (unstockedShortage X a) ω θPos θNeg hω hθPos hθNeg).add_const
    _

private theorem convexOn_univ_of_hasDerivAt_monotone {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hmono : Monotone f') : ConvexOn ℝ Set.univ f := by
  have hdiff : Differentiable ℝ f := fun x ↦ (hf x).differentiableAt
  refine MonotoneOn.convexOn_of_deriv convex_univ hdiff.continuous.continuousOn
    hdiff.differentiableOn ?_
  rw [show deriv f = f' from funext fun x ↦ (hf x).deriv]; exact hmono.monotoneOn _

/-- Global convexity of the supply-demand imbalance objective $G(K_0)$ on $\mathbb{R}$. -/
theorem convexOn_durableImbalanceObj {m : ℕ} (Y ω θPos θNeg : Fin m → ℝ)
    (hω : ∀ j, 0 ≤ ω j) (hθPos : ∀ j, 0 ≤ θPos j) (hθNeg : ∀ j, 0 ≤ θNeg j) :
    ConvexOn ℝ Set.univ (durableImbalanceObj Y ω θPos θNeg) :=
  convexOn_univ_of_hasDerivAt_monotone (hasDerivAt_durableImbalanceObj Y ω θPos θNeg)
    (monotone_durableImbalanceDeriv Y ω θPos θNeg hω hθPos hθNeg)

/-- Global convexity of the durable stockpiling objective $F(K_0)$ on $\mathbb{R}$. -/
theorem convexOn_durableStockpileObj {m : ℕ} (X ω θPos θNeg c : Fin m → ℝ) (a c₀ : ℝ)
    (hω : ∀ j, 0 ≤ ω j) (hθPos : ∀ j, 0 ≤ θPos j) (hθNeg : ∀ j, 0 ≤ θNeg j) :
    ConvexOn ℝ Set.univ (durableStockpileObj X ω θPos θNeg c a c₀) :=
  convexOn_univ_of_hasDerivAt_monotone (hasDerivAt_durableStockpileObj X ω θPos θNeg c a c₀)
    (monotone_durableStockpileDeriv X ω θPos θNeg c a c₀ hω hθPos hθNeg)

/-- Global strict convexity of $F(K_0)$ on $\mathbb{R}$ when $m > 0$ and all weights and
shortage/oversupply penalty coefficients are strictly positive. -/
theorem strictConvexOn_durableStockpileObj {m : ℕ} [NeZero m] (X ω θPos θNeg c : Fin m → ℝ)
    (a c₀ : ℝ) (hω : ∀ j, 0 < ω j) (hθPos : ∀ j, 0 < θPos j) (hθNeg : ∀ j, 0 < θNeg j) :
    StrictConvexOn ℝ Set.univ (durableStockpileObj X ω θPos θNeg c a c₀) := by
  have hf := hasDerivAt_durableStockpileObj X ω θPos θNeg c a c₀
  have hdiff : Differentiable ℝ (durableStockpileObj X ω θPos θNeg c a c₀) :=
    fun x ↦ (hf x).differentiableAt
  have hsm0 : StrictMono (fun x : ℝ ↦
      ∑ j : Fin m, ω j * (θNeg j * max (x - unstockedShortage X a j) 0 -
        θPos j * max (unstockedShortage X a j - x) 0)) :=
    fun _ _ huv ↦ Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦
      mul_lt_mul_of_pos_left
        (strictMono_imbalanceDeriv (hθPos j) (hθNeg j) (unstockedShortage X a j) huv) (hω j)
  refine StrictMonoOn.strictConvexOn_of_deriv convex_univ hdiff.continuous.continuousOn ?_
  have hd : deriv (durableStockpileObj X ω θPos θNeg c a c₀) = _ := funext fun x ↦ (hf x).deriv
  rw [hd]; exact (hsm0.add_const _).strictMonoOn _

/-! ### Part 3: Endpoint derivatives and intermediate bracket existence -/

private theorem sum_lt_add_sum_ge {m : ℕ} (J : Fin m) (f : Fin m → ℝ) :
    (∑ j ∈ Finset.univ.filter (· < J), f j) +
      (∑ j ∈ Finset.univ.filter (J ≤ ·), f j) = ∑ j : Fin m, f j := by
  have h : Finset.univ.filter (J ≤ ·) = Finset.univ.filter (fun j : Fin m ↦ ¬ j < J) := by
    ext j; simp
  rw [h, Finset.sum_filter_add_sum_filter_not]

/-- Derivative of $G(K_0)$ on any adjacent order-statistic interval $[Y_{[J-1]}, Y_{[J]}]$. -/
theorem hasDerivAt_durableImbalanceObj_of_interval {m : ℕ} (σ : Equiv.Perm (Fin m))
    (Y ω θPos θNeg : Fin m → ℝ) (hY : Monotone (Y ∘ σ)) (J : Fin m) {K₀ : ℝ}
    (hlo : 0 < (J : ℕ) →
      Y (σ ⟨(J : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) J.2⟩) ≤ K₀)
    (hhi : K₀ ≤ Y (σ J)) :
    HasDerivAt (durableImbalanceObj Y ω θPos θNeg)
      (-durableThresholdAt σ Y ω θPos θNeg J K₀) K₀ := by
  have hperm : (∑ j : Fin m, ω j * (θNeg j * max (K₀ - Y j) 0 - θPos j * max (Y j - K₀) 0)) =
      -durableThresholdAt σ Y ω θPos θNeg J K₀ := by
    rw [← Equiv.sum_comp σ fun j ↦
        ω j * (θNeg j * max (K₀ - Y j) 0 - θPos j * max (Y j - K₀) 0),
      ← sum_lt_add_sum_ge J, durableThresholdAt_apply, neg_add, ← Finset.sum_neg_distrib,
      ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < J := (Finset.mem_filter.mp hj).2
      have hYj : Y (σ j) ≤ K₀ := (hY (Fin.le_def.mpr (Nat.le_sub_one_of_lt hjlt))).trans
        (hlo (Nat.lt_of_le_of_lt (Nat.zero_le _) hjlt))
      rw [max_eq_left (sub_nonneg.mpr hYj), max_eq_right (sub_nonpos.mpr hYj)]; ring
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hYj : K₀ ≤ Y (σ j) := hhi.trans (hY (Finset.mem_filter.mp hj).2)
      rw [max_eq_right (sub_nonpos.mpr hYj), max_eq_left (sub_nonneg.mpr hYj)]; ring
  rw [← hperm]; exact hasDerivAt_durableImbalanceObj Y ω θPos θNeg K₀

/-- Exact derivative of $G$ evaluated at any sorted order statistic $Y_{[J]}$. -/
theorem hasDerivAt_durableImbalanceObj_at_orderStat {m : ℕ} (σ : Equiv.Perm (Fin m))
    (Y ω θPos θNeg : Fin m → ℝ) (hY : Monotone (Y ∘ σ)) (J : Fin m) :
    HasDerivAt (durableImbalanceObj Y ω θPos θNeg)
      (-durableThresholdAt σ Y ω θPos θNeg J (Y (σ J))) (Y (σ J)) :=
  hasDerivAt_durableImbalanceObj_of_interval σ Y ω θPos θNeg hY J
    (fun _ ↦ hY (Fin.le_def.mpr (Nat.sub_le _ _))) le_rfl

/-- Evaluation of `durableThresholdAt` at the minimum order statistic $Y_{[1]}$. -/
theorem durableThresholdAt_zero {m : ℕ} [NeZero m] (σ : Equiv.Perm (Fin m))
    (Y ω θPos θNeg : Fin m → ℝ) :
    durableThresholdAt σ Y ω θPos θNeg 0 (Y (σ 0)) =
      ∑ j : Fin m, ω (σ j) * θPos (σ j) * (Y (σ j) - Y (σ 0)) := by
  rw [durableThresholdAt_apply]
  have hempty : Finset.univ.filter (· < (0 : Fin m)) = ∅ := by ext j; simp
  have huniv : Finset.univ.filter ((0 : Fin m) ≤ ·) = Finset.univ := by ext j; simp
  rw [hempty, huniv, Finset.sum_empty, zero_add]

/-- Endpoint derivative of $G$ at the smallest unstocked shortage $Y_{[1]}$ is non-positive. -/
theorem hasDerivAt_durableImbalanceObj_zero {m : ℕ} [NeZero m] (σ : Equiv.Perm (Fin m))
    (Y ω θPos θNeg : Fin m → ℝ) (hY : Monotone (Y ∘ σ))
    (hω : ∀ j, 0 ≤ ω j) (hθPos : ∀ j, 0 ≤ θPos j) :
    HasDerivAt (durableImbalanceObj Y ω θPos θNeg)
        (-durableThresholdAt σ Y ω θPos θNeg 0 (Y (σ 0))) (Y (σ 0)) ∧
      -durableThresholdAt σ Y ω θPos θNeg 0 (Y (σ 0)) ≤ 0 := by
  refine ⟨hasDerivAt_durableImbalanceObj_at_orderStat σ Y ω θPos θNeg hY 0, neg_nonpos.mpr ?_⟩
  rw [durableThresholdAt_zero]
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (hω (σ j)) (hθPos (σ j))) (sub_nonneg.mpr (hY (Fin.zero_le j)))

/-- Evaluation of `durableThresholdAt` at the maximum order statistic $Y_{[m]}$. -/
theorem durableThresholdAt_last {m : ℕ} [NeZero m] (σ : Equiv.Perm (Fin m))
    (Y ω θPos θNeg : Fin m → ℝ) :
    let last : Fin m := ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩
    durableThresholdAt σ Y ω θPos θNeg last (Y (σ last)) =
      ∑ j : Fin m, ω (σ j) * θNeg (σ j) * (Y (σ j) - Y (σ last)) := by
  intro last; rw [durableThresholdAt_apply]
  have hge_zero (f : Fin m → ℝ) :
      ∑ j ∈ Finset.univ.filter (last ≤ ·), f j * (Y (σ j) - Y (σ last)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hjge : m - 1 ≤ (j : ℕ) := Fin.le_def.mp (Finset.mem_filter.mp hj).2
      simp [show j = last from Fin.ext (Nat.le_antisymm (Nat.le_sub_one_of_lt j.2) hjge)]
  rw [hge_zero (fun j ↦ ω (σ j) * θPos (σ j)), add_zero,
    ← sum_lt_add_sum_ge last (fun j ↦ ω (σ j) * θNeg (σ j) * (Y (σ j) - Y (σ last))),
    hge_zero (fun j ↦ ω (σ j) * θNeg (σ j)), add_zero]

/-- Endpoint derivative of $G$ at the largest unstocked shortage $Y_{[m]}$ is non-negative. -/
theorem hasDerivAt_durableImbalanceObj_last {m : ℕ} [NeZero m] (σ : Equiv.Perm (Fin m))
    (Y ω θPos θNeg : Fin m → ℝ) (hY : Monotone (Y ∘ σ))
    (hω : ∀ j, 0 ≤ ω j) (hθNeg : ∀ j, 0 ≤ θNeg j) :
    let last : Fin m := ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩
    HasDerivAt (durableImbalanceObj Y ω θPos θNeg)
        (-durableThresholdAt σ Y ω θPos θNeg last (Y (σ last))) (Y (σ last)) ∧
      0 ≤ -durableThresholdAt σ Y ω θPos θNeg last (Y (σ last)) := by
  intro last
  refine ⟨hasDerivAt_durableImbalanceObj_at_orderStat σ Y ω θPos θNeg hY last,
    neg_nonneg.mpr ?_⟩
  rw [durableThresholdAt_last]
  exact Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (hω (σ j)) (hθNeg (σ j)))
    (sub_nonpos.mpr (hY (Fin.le_def.mpr (Nat.le_sub_one_of_lt j.2))))

/-- Adjacent-boundary matching of `durableThresholdAt` at $y = Y_{[J-1]}$. -/
theorem durableThresholdAt_prev_eq {m : ℕ} (σ : Equiv.Perm (Fin m))
    (Y ω θPos θNeg : Fin m → ℝ) (J : Fin m) :
    let prev : Fin m := ⟨(J : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) J.2⟩
    durableThresholdAt σ Y ω θPos θNeg J (Y (σ prev)) =
      durableThresholdAt σ Y ω θPos θNeg prev (Y (σ prev)) := by
  intro prev
  have hrewrite (K : Fin m) : durableThresholdAt σ Y ω θPos θNeg K (Y (σ prev)) =
      ∑ j : Fin m, if j < K then ω (σ j) * θNeg (σ j) * (Y (σ j) - Y (σ prev))
        else ω (σ j) * θPos (σ j) * (Y (σ j) - Y (σ prev)) := by
    rw [durableThresholdAt_apply, ← sum_lt_add_sum_ge K]; congr 1
    · exact Finset.sum_congr rfl fun j hj ↦
        (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hj).2 h).symm
    · exact Finset.sum_congr rfl fun j hj ↦
        (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (Finset.mem_filter.mp hj).2)).symm
  rw [hrewrite J, hrewrite prev]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjp : j = prev
  · subst hjp; simp
  · have hiff : j < J ↔ j < prev := by
      rw [Fin.lt_def, Fin.lt_def]
      exact ⟨fun hlt ↦ lt_of_le_of_ne (Nat.le_sub_one_of_lt hlt) fun heq ↦ hjp (Fin.ext heq),
        fun hlt ↦ lt_of_lt_of_le hlt (Nat.sub_le _ _)⟩
    by_cases hlt : j < prev
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hlt) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hlt,
        ite_eq_right_iff.mpr fun h ↦ absurd h hlt]

/-- Antitonicity of $J \mapsto \text{durableThresholdAt}(J, Y_{[J]})$. -/
theorem antitone_durableThresholdAt_diag {m : ℕ} (σ : Equiv.Perm (Fin m))
    (Y ω θPos θNeg : Fin m → ℝ) (hY : Monotone (Y ∘ σ))
    (hω : ∀ j, 0 ≤ ω j) (hθPos : ∀ j, 0 ≤ θPos j) (hθNeg : ∀ j, 0 ≤ θNeg j) :
    Antitone (fun J : Fin m ↦ durableThresholdAt σ Y ω θPos θNeg J (Y (σ J))) := by
  intro J₁ J₂ hJ
  have hd1 := (hasDerivAt_durableImbalanceObj_at_orderStat σ Y ω θPos θNeg hY J₁).unique
    (hasDerivAt_durableImbalanceObj Y ω θPos θNeg (Y (σ J₁)))
  have hd2 := (hasDerivAt_durableImbalanceObj_at_orderStat σ Y ω θPos θNeg hY J₂).unique
    (hasDerivAt_durableImbalanceObj Y ω θPos θNeg (Y (σ J₂)))
  have hmono := monotone_durableImbalanceDeriv Y ω θPos θNeg hω hθPos hθNeg (hY hJ)
  dsimp only [Function.comp_apply] at hmono ⊢; linarith

/-- Existence of a split index $J$ satisfying `IsDurableThreshold` whenever $S \ge 0$. -/
theorem exists_isDurableThreshold {m : ℕ} [NeZero m] (σ : Equiv.Perm (Fin m))
    (Y ω θPos θNeg : Fin m → ℝ) (hY : Monotone (Y ∘ σ))
    (hω : ∀ j, 0 ≤ ω j) (hθNeg : ∀ j, 0 ≤ θNeg j) {S : ℝ} (hS : 0 ≤ S) :
    ∃ J : Fin m, IsDurableThreshold σ Y ω θPos θNeg S J := by
  let last : Fin m := ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩
  let cand :=
    Finset.univ.filter fun J : Fin m ↦ durableThresholdAt σ Y ω θPos θNeg J (Y (σ J)) ≤ S
  have hlast_le :=
    neg_nonneg.mp (hasDerivAt_durableImbalanceObj_last σ Y ω θPos θNeg hY hω hθNeg).2
  have hlast : last ∈ cand := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast_le.trans hS⟩
  let J : Fin m := cand.min' ⟨last, hlast⟩
  refine ⟨J, (isDurableThreshold_iff σ Y ω θPos θNeg S J).mpr
    ⟨(Finset.mem_filter.mp (Finset.min'_mem cand ⟨last, hlast⟩)).2, fun hJ ↦ ?_⟩⟩
  let prev : Fin m := ⟨(J : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) J.2⟩
  rw [durableThresholdAt_prev_eq σ Y ω θPos θNeg J]
  by_contra hnot; push Not at hnot
  have hle : J ≤ prev :=
    Finset.min'_le cand prev (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot.le⟩)
  exact not_lt_of_ge hle (Fin.lt_def.mpr (Nat.sub_lt hJ Nat.one_pos))

/-- Existence of a threshold index $J$ for `Tuple.sort Y` whenever $S \ge 0$. -/
theorem exists_isDurableThreshold_tupleSort {m : ℕ} [NeZero m] (Y ω θPos θNeg : Fin m → ℝ)
    (hω : ∀ j, 0 ≤ ω j) (hθNeg : ∀ j, 0 ≤ θNeg j) {S : ℝ} (hS : 0 ≤ S) :
    ∃ J : Fin m, IsDurableThreshold (Tuple.sort Y) Y ω θPos θNeg S J :=
  exists_isDurableThreshold (Tuple.sort Y) Y ω θPos θNeg (Tuple.monotone_sort Y) hω hθNeg hS

/-- Non-negativity of `totalMarginalStockpileCost` under non-negative weights and unit costs. -/
theorem totalMarginalStockpileCost_nonneg {m : ℕ} (ω c : Fin m → ℝ) (c₀ : ℝ)
    (hω : ∀ j, 0 ≤ ω j) (hc : ∀ j, 0 ≤ c j) (hc₀ : 0 ≤ c₀) :
    0 ≤ totalMarginalStockpileCost ω c c₀ := by
  rw [totalMarginalStockpileCost_apply]
  exact add_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hω j) (hc j)) hc₀

/-! ### Part 4: Stationary point $K_0'$ and possession-discounted equivalence -/

/-- Positive denominator of `durableUnconstrainedStockpile` at every split index `J`. -/
theorem durableStockpileDenom_pos {m : ℕ} (σ : Equiv.Perm (Fin m)) (ω θPos θNeg : Fin m → ℝ)
    (hω : ∀ j, 0 < ω j) (hθPos : ∀ j, 0 < θPos j) (hθNeg : ∀ j, 0 ≤ θNeg j) (J : Fin m) :
    0 < (∑ j ∈ Finset.univ.filter (· < J), ω (σ j) * θNeg (σ j)) +
      ∑ j ∈ Finset.univ.filter (J ≤ ·), ω (σ j) * θPos (σ j) := by
  have h1 : 0 ≤ ∑ j ∈ Finset.univ.filter (· < J), ω (σ j) * θNeg (σ j) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hω (σ j)).le (hθNeg (σ j))
  have h2 : 0 < ∑ j ∈ Finset.univ.filter (J ≤ ·), ω (σ j) * θPos (σ j) :=
    Finset.sum_pos (fun j _ ↦ mul_pos (hω (σ j)) (hθPos (σ j)))
      ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  linarith

private theorem durableThresholdAt_eq_linear {m : ℕ} (σ : Equiv.Perm (Fin m))
    (Y ω θPos θNeg : Fin m → ℝ) (J : Fin m) (y : ℝ) :
    durableThresholdAt σ Y ω θPos θNeg J y =
      ((∑ j ∈ Finset.univ.filter (· < J), ω (σ j) * θNeg (σ j) * Y (σ j)) +
        ∑ j ∈ Finset.univ.filter (J ≤ ·), ω (σ j) * θPos (σ j) * Y (σ j)) -
      ((∑ j ∈ Finset.univ.filter (· < J), ω (σ j) * θNeg (σ j)) +
        ∑ j ∈ Finset.univ.filter (J ≤ ·), ω (σ j) * θPos (σ j)) * y := by
  rw [durableThresholdAt_apply]
  have hsub (a b : ℝ) : a * (b - y) = a * b - a * y := by ring
  simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring

/-- Equivalence of `IsDurableThreshold` with $K_0' \in [Y_{[J-1]}, Y_{[J]}]$. -/
theorem isDurableThreshold_iff_mem_interval {m : ℕ} (σ : Equiv.Perm (Fin m))
    (Y ω θPos θNeg : Fin m → ℝ) (hω : ∀ j, 0 < ω j) (hθPos : ∀ j, 0 < θPos j)
    (hθNeg : ∀ j, 0 ≤ θNeg j) (S : ℝ) (J : Fin m) :
    IsDurableThreshold σ Y ω θPos θNeg S J ↔
      durableUnconstrainedStockpile σ Y ω θPos θNeg S J ≤ Y (σ J) ∧
        (0 < (J : ℕ) → Y (σ ⟨(J : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) J.2⟩) ≤
          durableUnconstrainedStockpile σ Y ω θPos θNeg S J) := by
  have hD := durableStockpileDenom_pos σ ω θPos θNeg hω hθPos hθNeg J
  rw [isDurableThreshold_iff, durableUnconstrainedStockpile_apply]
  refine and_congr ?_ (forall_congr' fun _ ↦ ?_)
  · rw [durableThresholdAt_eq_linear, div_le_iff₀ hD]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [durableThresholdAt_eq_linear, le_div_iff₀ hD]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Evaluating `durableThresholdAt` at the stationary point $K_0'$ recovers $S$. -/
theorem durableThresholdAt_unconstrained_eq {m : ℕ} (σ : Equiv.Perm (Fin m))
    (Y ω θPos θNeg : Fin m → ℝ) (hω : ∀ j, 0 < ω j) (hθPos : ∀ j, 0 < θPos j)
    (hθNeg : ∀ j, 0 ≤ θNeg j) (S : ℝ) (J : Fin m) :
    durableThresholdAt σ Y ω θPos θNeg J
      (durableUnconstrainedStockpile σ Y ω θPos θNeg S J) = S := by
  have hD := ne_of_gt (durableStockpileDenom_pos σ ω θPos θNeg hω hθPos hθNeg J)
  rw [durableThresholdAt_eq_linear, durableUnconstrainedStockpile_apply, mul_div_cancel₀ _ hD]
  ring

/-- Existence of a stationary point $\tilde{K}_0 \in [Y_{[1]}, Y_{[m]}]$ of $G$. -/
theorem exists_stationary_durableImbalanceObj {m : ℕ} [NeZero m] (σ : Equiv.Perm (Fin m))
    (Y ω θPos θNeg : Fin m → ℝ) (hY : Monotone (Y ∘ σ))
    (hω : ∀ j, 0 < ω j) (hθPos : ∀ j, 0 < θPos j) (hθNeg : ∀ j, 0 ≤ θNeg j) :
    let last : Fin m := ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩
    ∃ K₀ ∈ Set.Icc (Y (σ 0)) (Y (σ last)),
      HasDerivAt (durableImbalanceObj Y ω θPos θNeg) 0 K₀ := by
  intro last
  obtain ⟨J, hJ⟩ := exists_isDurableThreshold σ Y ω θPos θNeg hY
    (fun j ↦ (hω j).le) hθNeg (le_refl (0 : ℝ))
  set K₀ := durableUnconstrainedStockpile σ Y ω θPos θNeg 0 J
  obtain ⟨hhi, hlo⟩ :=
    (isDurableThreshold_iff_mem_interval σ Y ω θPos θNeg hω hθPos hθNeg 0 J).mp hJ
  have hderiv := hasDerivAt_durableImbalanceObj_of_interval σ Y ω θPos θNeg hY J hlo hhi
  rw [durableThresholdAt_unconstrained_eq σ Y ω θPos θNeg hω hθPos hθNeg 0 J, neg_zero]
    at hderiv
  refine ⟨K₀, ⟨?_, hhi.trans (hY (Fin.le_def.mpr (Nat.le_sub_one_of_lt J.2)))⟩, hderiv⟩
  by_cases hJ0 : (J : ℕ) = 0
  · have hJeq : J = 0 := Fin.ext hJ0; subst hJeq
    have h0le := neg_nonpos.mp (hasDerivAt_durableImbalanceObj_zero σ Y ω θPos θNeg hY
      (fun j ↦ (hω j).le) (fun j ↦ (hθPos j).le)).2
    have heq0 := le_antisymm ((isDurableThreshold_iff σ Y ω θPos θNeg 0 0).mp hJ).1 h0le
    have hD := ne_of_gt (durableStockpileDenom_pos σ ω θPos θNeg hω hθPos hθNeg 0)
    rw [durableThresholdAt_eq_linear] at heq0
    suffices durableUnconstrainedStockpile σ Y ω θPos θNeg 0 0 = Y (σ 0) from this.ge
    rw [durableUnconstrainedStockpile_apply, sub_zero, div_eq_iff hD]; linarith
  · exact (hY (Fin.zero_le _)).trans (hlo (Nat.pos_of_ne_zero hJ0))

/-- Stationarity $F'(K_0') = 0$ at $K_0'$ whenever $J$ satisfies `IsDurableThreshold`. -/
theorem hasDerivAt_durableStockpileObj_unconstrained_eq_zero {m : ℕ} (σ : Equiv.Perm (Fin m))
    (X ω θPos θNeg c : Fin m → ℝ) (a c₀ : ℝ) (hY : Monotone (unstockedShortage X a ∘ σ))
    (hω : ∀ j, 0 < ω j) (hθPos : ∀ j, 0 < θPos j) (hθNeg : ∀ j, 0 ≤ θNeg j) {J : Fin m}
    (hJ : IsDurableThreshold σ (unstockedShortage X a) ω θPos θNeg
      (totalMarginalStockpileCost ω c c₀) J) :
    HasDerivAt (durableStockpileObj X ω θPos θNeg c a c₀) 0
      (durableUnconstrainedStockpile σ (unstockedShortage X a) ω θPos θNeg
        (totalMarginalStockpileCost ω c c₀) J) := by
  set Y := unstockedShortage X a; set S := totalMarginalStockpileCost ω c c₀
  set K₀' := durableUnconstrainedStockpile σ Y ω θPos θNeg S J
  obtain ⟨hhi, hlo⟩ :=
    (isDurableThreshold_iff_mem_interval σ Y ω θPos θNeg hω hθPos hθNeg S J).mp hJ
  have hG := hasDerivAt_durableImbalanceObj_of_interval σ Y ω θPos θNeg hY J hlo hhi
  rw [funext (durableStockpileObj_eq_imbalanceObj X ω θPos θNeg c a c₀)]
  have hlin : HasDerivAt (fun x : ℝ ↦ S * x) S K₀' := by
    simpa using (hasDerivAt_id' K₀').const_mul S
  have hsum := (hG.add hlin).add_const (∑ j : Fin m, ω j * c j * (a * ((j : ℕ) + 1 : ℝ)))
  have hval : -durableThresholdAt σ Y ω θPos θNeg J K₀' + S = 0 := by
    rw [durableThresholdAt_unconstrained_eq σ Y ω θPos θNeg hω hθPos hθNeg S J]; ring
  rw [hval] at hsum; exact hsum

/-- Identity between `durableDiscountedStockpile` and `durableUnconstrainedStockpile`. -/
theorem durableDiscountedStockpile_eq_unconstrained {m : ℕ} (σ : Equiv.Perm (Fin m))
    (Y ω θPos θNeg c : Fin m → ℝ) (c₀ : ℝ)
    (hθPos : ∀ j, 0 < θPos j) (hθNeg : ∀ j, 0 < θNeg j) (J : Fin m) :
    durableDiscountedStockpile σ Y ω θPos θNeg c c₀ J =
      durableUnconstrainedStockpile σ Y ω θPos θNeg (totalMarginalStockpileCost ω c c₀) J := by
  rw [durableDiscountedStockpile_apply, durableUnconstrainedStockpile_apply,
    totalMarginalStockpileCost_apply]; congr 1
  have hmul (w θ y q : ℝ) (h : θ ≠ 0) : w * θ * (y - q / θ) = w * θ * y - w * q := by
    rw [mul_assoc, mul_sub, mul_div_cancel₀ _ h, mul_sub, mul_assoc]
  simp_rw [fun j ↦ hmul (ω (σ j)) (θNeg (σ j)) (Y (σ j)) (c (σ j)) (ne_of_gt (hθNeg (σ j))),
    fun j ↦ hmul (ω (σ j)) (θPos (σ j)) (Y (σ j)) (c (σ j)) (ne_of_gt (hθPos (σ j))),
    Finset.sum_sub_distrib]
  have hc_sum : (∑ j ∈ Finset.univ.filter (· < J), ω (σ j) * c (σ j)) +
      (∑ j ∈ Finset.univ.filter (J ≤ ·), ω (σ j) * c (σ j)) = ∑ j : Fin m, ω j * c j := by
    rw [sum_lt_add_sum_ge J, Equiv.sum_comp σ fun j ↦ ω j * c j]
  linarith

/-! ### Part 5: Optimal initial stockpile $K_0^*$ and uniqueness -/

private theorem le_of_monotone_deriv_of_ge {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hmono : Monotone f') {a b : ℝ}
    (ha : 0 ≤ f' a) (hab : a ≤ b) : f a ≤ f b := by
  have hdiff : Differentiable ℝ f := fun x ↦ (hf x).differentiableAt
  exact monotoneOn_of_deriv_nonneg (convex_Ici a) hdiff.continuous.continuousOn
    hdiff.differentiableOn
    (fun x hx ↦ by rw [(hf x).deriv]; exact ha.trans (hmono (interior_subset hx)))
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hab) hab

private theorem le_of_monotone_deriv_of_le {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hmono : Monotone f') {a b : ℝ}
    (ha : f' a ≤ 0) (hba : b ≤ a) : f a ≤ f b := by
  have hdiff : Differentiable ℝ f := fun x ↦ (hf x).differentiableAt
  exact antitoneOn_of_deriv_nonpos (convex_Iic a) hdiff.continuous.continuousOn
    hdiff.differentiableOn
    (fun x hx ↦ by rw [(hf x).deriv]; exact (hmono (interior_subset hx)).trans ha)
    (Set.mem_Iic.mpr hba) (Set.mem_Iic.mpr le_rfl) hba

/-- Non-negativity of the closed-form optimal initial stockpile $K_0^*$. -/
theorem durableOptimalStockpile_nonneg {m : ℕ} (σ : Equiv.Perm (Fin m))
    (Y ω θPos θNeg : Fin m → ℝ) (S : ℝ) (J : Fin m) :
    0 ≤ durableOptimalStockpile σ Y ω θPos θNeg S J := by
  rw [durableOptimalStockpile_eq_max]; exact le_max_right _ _

/-- Unconstrained global optimality: $K_0'$ minimizes $F(K_0)$ over all $K_0 \in \mathbb{R}$. -/
theorem durableUnconstrainedStockpile_isMinOn_univ {m : ℕ} (σ : Equiv.Perm (Fin m))
    (X ω θPos θNeg c : Fin m → ℝ) (a c₀ : ℝ) (hY : Monotone (unstockedShortage X a ∘ σ))
    (hω : ∀ j, 0 < ω j) (hθPos : ∀ j, 0 < θPos j) (hθNeg : ∀ j, 0 ≤ θNeg j) {J : Fin m}
    (hJ : IsDurableThreshold σ (unstockedShortage X a) ω θPos θNeg
      (totalMarginalStockpileCost ω c c₀) J) :
    IsMinOn (durableStockpileObj X ω θPos θNeg c a c₀) Set.univ
      (durableUnconstrainedStockpile σ (unstockedShortage X a) ω θPos θNeg
        (totalMarginalStockpileCost ω c c₀) J) := by
  rw [isMinOn_iff]; intro K₀ _
  set K₀' := durableUnconstrainedStockpile σ (unstockedShortage X a) ω θPos θNeg
    (totalMarginalStockpileCost ω c c₀) J
  have hf := hasDerivAt_durableStockpileObj X ω θPos θNeg c a c₀
  have hmono := monotone_durableStockpileDeriv X ω θPos θNeg c a c₀
    (fun j ↦ (hω j).le) (fun j ↦ (hθPos j).le) hθNeg
  have hzero := (hasDerivAt_durableStockpileObj_unconstrained_eq_zero σ X ω θPos θNeg c a c₀
    hY hω hθPos hθNeg hJ).unique (hf K₀')
  rcases le_total K₀' K₀ with hle | hle
  · exact le_of_monotone_deriv_of_ge hf hmono hzero.le hle
  · exact le_of_monotone_deriv_of_le hf hmono hzero.ge hle

/-- Piecewise optimality when $K_0' < 0$: $K_0^* = 0$ minimizes $F(K_0)$ over $[0, \infty)$. -/
theorem isMinOn_zero_of_unconstrained_lt_zero {m : ℕ} (σ : Equiv.Perm (Fin m))
    (X ω θPos θNeg c : Fin m → ℝ) (a c₀ : ℝ) (hY : Monotone (unstockedShortage X a ∘ σ))
    (hω : ∀ j, 0 < ω j) (hθPos : ∀ j, 0 < θPos j) (hθNeg : ∀ j, 0 ≤ θNeg j) {J : Fin m}
    (hJ : IsDurableThreshold σ (unstockedShortage X a) ω θPos θNeg
      (totalMarginalStockpileCost ω c c₀) J)
    (hneg : durableUnconstrainedStockpile σ (unstockedShortage X a) ω θPos θNeg
      (totalMarginalStockpileCost ω c c₀) J < 0) :
    durableOptimalStockpile σ (unstockedShortage X a) ω θPos θNeg
        (totalMarginalStockpileCost ω c c₀) J = 0 ∧
      IsMinOn (durableStockpileObj X ω θPos θNeg c a c₀) (Set.Ici 0) 0 := by
  refine ⟨by rw [durableOptimalStockpile_eq_max]; exact max_eq_right hneg.le, ?_⟩
  rw [isMinOn_iff]; intro K₀ hK₀
  set K₀' := durableUnconstrainedStockpile σ (unstockedShortage X a) ω θPos θNeg
    (totalMarginalStockpileCost ω c c₀) J
  have hf := hasDerivAt_durableStockpileObj X ω θPos θNeg c a c₀
  have hmono := monotone_durableStockpileDeriv X ω θPos θNeg c a c₀
    (fun j ↦ (hω j).le) (fun j ↦ (hθPos j).le) hθNeg
  have hzero := (hasDerivAt_durableStockpileObj_unconstrained_eq_zero σ X ω θPos θNeg c a c₀
    hY hω hθPos hθNeg hJ).unique (hf K₀')
  have hle := hmono hneg.le; dsimp only at hle
  exact le_of_monotone_deriv_of_ge hf hmono (by linarith) hK₀

/-- Piecewise optimality when $K_0' \ge 0$: $K_0^* = K_0'$ and $K_0'$ minimizes $F(K_0)$ over
$[0, \infty)$. -/
theorem isMinOn_unconstrained_of_nonneg {m : ℕ} (σ : Equiv.Perm (Fin m))
    (X ω θPos θNeg c : Fin m → ℝ) (a c₀ : ℝ) (hY : Monotone (unstockedShortage X a ∘ σ))
    (hω : ∀ j, 0 < ω j) (hθPos : ∀ j, 0 < θPos j) (hθNeg : ∀ j, 0 ≤ θNeg j) {J : Fin m}
    (hJ : IsDurableThreshold σ (unstockedShortage X a) ω θPos θNeg
      (totalMarginalStockpileCost ω c c₀) J)
    (hnonneg : 0 ≤ durableUnconstrainedStockpile σ (unstockedShortage X a) ω θPos θNeg
      (totalMarginalStockpileCost ω c c₀) J) :
    durableOptimalStockpile σ (unstockedShortage X a) ω θPos θNeg
        (totalMarginalStockpileCost ω c c₀) J =
      durableUnconstrainedStockpile σ (unstockedShortage X a) ω θPos θNeg
        (totalMarginalStockpileCost ω c c₀) J ∧
      IsMinOn (durableStockpileObj X ω θPos θNeg c a c₀) (Set.Ici 0)
        (durableUnconstrainedStockpile σ (unstockedShortage X a) ω θPos θNeg
          (totalMarginalStockpileCost ω c c₀) J) :=
  ⟨by rw [durableOptimalStockpile_eq_max]; exact max_eq_left hnonneg,
    (durableUnconstrainedStockpile_isMinOn_univ σ X ω θPos θNeg c a c₀
      hY hω hθPos hθNeg hJ).of_subset (Set.subset_univ _)⟩

/-- Closed-form global optimality for durable resource stockpiling: $K_0^* = \max(K_0', 0)$ is
non-negative and minimizes $F(K_0)$ over $[0, \infty)$. -/
theorem durableOptimalStockpile_isMinOn {m : ℕ} (σ : Equiv.Perm (Fin m))
    (X ω θPos θNeg c : Fin m → ℝ) (a c₀ : ℝ) (hY : Monotone (unstockedShortage X a ∘ σ))
    (hω : ∀ j, 0 < ω j) (hθPos : ∀ j, 0 < θPos j) (hθNeg : ∀ j, 0 ≤ θNeg j) {J : Fin m}
    (hJ : IsDurableThreshold σ (unstockedShortage X a) ω θPos θNeg
      (totalMarginalStockpileCost ω c c₀) J) :
    0 ≤ durableOptimalStockpile σ (unstockedShortage X a) ω θPos θNeg
        (totalMarginalStockpileCost ω c c₀) J ∧
      IsMinOn (durableStockpileObj X ω θPos θNeg c a c₀) (Set.Ici 0)
        (durableOptimalStockpile σ (unstockedShortage X a) ω θPos θNeg
          (totalMarginalStockpileCost ω c c₀) J) := by
  refine ⟨durableOptimalStockpile_nonneg _ _ _ _ _ _ _, ?_⟩
  rcases lt_or_ge (durableUnconstrainedStockpile σ (unstockedShortage X a) ω θPos θNeg
      (totalMarginalStockpileCost ω c c₀) J) 0 with hneg | hnonneg
  · obtain ⟨heq, hmin⟩ :=
      isMinOn_zero_of_unconstrained_lt_zero σ X ω θPos θNeg c a c₀ hY hω hθPos hθNeg hJ hneg
    exact heq ▸ hmin
  · obtain ⟨heq, hmin⟩ :=
      isMinOn_unconstrained_of_nonneg σ X ω θPos θNeg c a c₀ hY hω hθPos hθNeg hJ hnonneg
    exact heq ▸ hmin

/-- Specialization of `durableOptimalStockpile_isMinOn` to `Tuple.sort`. -/
theorem durableOptimalStockpile_tupleSort_isMinOn {m : ℕ}
    (X ω θPos θNeg c : Fin m → ℝ) (a c₀ : ℝ)
    (hω : ∀ j, 0 < ω j) (hθPos : ∀ j, 0 < θPos j) (hθNeg : ∀ j, 0 ≤ θNeg j) {J : Fin m}
    (hJ : IsDurableThreshold (Tuple.sort (unstockedShortage X a)) (unstockedShortage X a)
      ω θPos θNeg (totalMarginalStockpileCost ω c c₀) J) :
    0 ≤ durableOptimalStockpile (Tuple.sort (unstockedShortage X a)) (unstockedShortage X a)
        ω θPos θNeg (totalMarginalStockpileCost ω c c₀) J ∧
      IsMinOn (durableStockpileObj X ω θPos θNeg c a c₀) (Set.Ici 0)
        (durableOptimalStockpile (Tuple.sort (unstockedShortage X a)) (unstockedShortage X a)
          ω θPos θNeg (totalMarginalStockpileCost ω c c₀) J) :=
  durableOptimalStockpile_isMinOn (Tuple.sort (unstockedShortage X a)) X ω θPos θNeg c a c₀
    (Tuple.monotone_sort _) hω hθPos hθNeg hJ

/-- Optimality of the possession-discounted stockpile formula over $[0, \infty)$. -/
theorem durableDiscountedStockpile_isMinOn {m : ℕ} (σ : Equiv.Perm (Fin m))
    (X ω θPos θNeg c : Fin m → ℝ) (a c₀ : ℝ) (hY : Monotone (unstockedShortage X a ∘ σ))
    (hω : ∀ j, 0 < ω j) (hθPos : ∀ j, 0 < θPos j) (hθNeg : ∀ j, 0 < θNeg j) {J : Fin m}
    (hJ : IsDurableThreshold σ (unstockedShortage X a) ω θPos θNeg
      (totalMarginalStockpileCost ω c c₀) J) :
    IsMinOn (durableStockpileObj X ω θPos θNeg c a c₀) (Set.Ici 0)
      (max (durableDiscountedStockpile σ (unstockedShortage X a) ω θPos θNeg c c₀ J) 0) := by
  rw [durableDiscountedStockpile_eq_unconstrained σ (unstockedShortage X a) ω θPos θNeg c c₀
    hθPos hθNeg J, ← durableOptimalStockpile_eq_max]
  exact (durableOptimalStockpile_isMinOn σ X ω θPos θNeg c a c₀ hY hω hθPos
    (fun j ↦ (hθNeg j).le) hJ).2

/-- Strict uniqueness of the optimal durable stockpile $K_0^*$ on $[0, \infty)$ under positive
daily weights and shortage/oversupply cost coefficients. -/
theorem eq_durableOptimalStockpile_of_isMinOn {m : ℕ} (σ : Equiv.Perm (Fin m))
    (X ω θPos θNeg c : Fin m → ℝ) (a c₀ : ℝ) (hY : Monotone (unstockedShortage X a ∘ σ))
    (hω : ∀ j, 0 < ω j) (hθPos : ∀ j, 0 < θPos j) (hθNeg : ∀ j, 0 < θNeg j) {J : Fin m}
    (hJ : IsDurableThreshold σ (unstockedShortage X a) ω θPos θNeg
      (totalMarginalStockpileCost ω c c₀) J)
    {K₀ : ℝ} (hK₀ : K₀ ∈ Set.Ici 0)
    (hmin : IsMinOn (durableStockpileObj X ω θPos θNeg c a c₀) (Set.Ici 0) K₀) :
    K₀ = durableOptimalStockpile σ (unstockedShortage X a) ω θPos θNeg
      (totalMarginalStockpileCost ω c c₀) J := by
  have hm : NeZero m := ⟨Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) J.2)⟩
  have hsc : StrictConvexOn ℝ (Set.Ici 0) (durableStockpileObj X ω θPos θNeg c a c₀) :=
    (strictConvexOn_durableStockpileObj X ω θPos θNeg c a c₀ hω hθPos hθNeg).subset
      (Set.subset_univ _) (convex_Ici 0)
  obtain ⟨hopt_nonneg, hopt_min⟩ :=
    durableOptimalStockpile_isMinOn σ X ω θPos θNeg c a c₀ hY hω hθPos (fun j ↦ (hθNeg j).le) hJ
  exact hsc.eq_of_isMinOn hmin hopt_min hK₀ hopt_nonneg

/-- Characterization of the unique minimizer of $F(K_0)$ on $[0, \infty)$. -/
theorem isMinOn_durableStockpileObj_iff {m : ℕ} (σ : Equiv.Perm (Fin m))
    (X ω θPos θNeg c : Fin m → ℝ) (a c₀ : ℝ) (hY : Monotone (unstockedShortage X a ∘ σ))
    (hω : ∀ j, 0 < ω j) (hθPos : ∀ j, 0 < θPos j) (hθNeg : ∀ j, 0 < θNeg j) {J : Fin m}
    (hJ : IsDurableThreshold σ (unstockedShortage X a) ω θPos θNeg
      (totalMarginalStockpileCost ω c c₀) J)
    {K₀ : ℝ} (hK₀ : K₀ ∈ Set.Ici 0) :
    IsMinOn (durableStockpileObj X ω θPos θNeg c a c₀) (Set.Ici 0) K₀ ↔
      K₀ = durableOptimalStockpile σ (unstockedShortage X a) ω θPos θNeg
        (totalMarginalStockpileCost ω c c₀) J :=
  ⟨eq_durableOptimalStockpile_of_isMinOn σ X ω θPos θNeg c a c₀ hY hω hθPos hθNeg hJ hK₀,
    fun h ↦ h ▸ (durableOptimalStockpile_isMinOn σ X ω θPos θNeg c a c₀ hY hω hθPos
      (fun j ↦ (hθNeg j).le) hJ).2⟩

/-- Well-definedness of $K_0^*$ across any two threshold indices and sorting permutations. -/
theorem durableOptimalStockpile_unique_of_isDurableThreshold {m : ℕ}
    (σ₁ σ₂ : Equiv.Perm (Fin m)) (X ω θPos θNeg c : Fin m → ℝ) (a c₀ : ℝ)
    (hY₁ : Monotone (unstockedShortage X a ∘ σ₁)) (hY₂ : Monotone (unstockedShortage X a ∘ σ₂))
    (hω : ∀ j, 0 < ω j) (hθPos : ∀ j, 0 < θPos j) (hθNeg : ∀ j, 0 < θNeg j) {J₁ J₂ : Fin m}
    (hJ₁ : IsDurableThreshold σ₁ (unstockedShortage X a) ω θPos θNeg
      (totalMarginalStockpileCost ω c c₀) J₁)
    (hJ₂ : IsDurableThreshold σ₂ (unstockedShortage X a) ω θPos θNeg
      (totalMarginalStockpileCost ω c c₀) J₂) :
    durableOptimalStockpile σ₁ (unstockedShortage X a) ω θPos θNeg
        (totalMarginalStockpileCost ω c c₀) J₁ =
      durableOptimalStockpile σ₂ (unstockedShortage X a) ω θPos θNeg
        (totalMarginalStockpileCost ω c c₀) J₂ := by
  obtain ⟨hnonneg₁, hmin₁⟩ :=
    durableOptimalStockpile_isMinOn σ₁ X ω θPos θNeg c a c₀ hY₁ hω hθPos
      (fun j ↦ (hθNeg j).le) hJ₁
  exact eq_durableOptimalStockpile_of_isMinOn σ₂ X ω θPos θNeg c a c₀ hY₂ hω hθPos hθNeg hJ₂
    hnonneg₁ hmin₁

end Papers.arxiv_2012_03200
