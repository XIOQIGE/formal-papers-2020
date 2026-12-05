/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Peng, Weiyu Li, Qing Ling,
   "Byzantine-Robust Decentralized Stochastic Optimization over Static and Time-Varying
   Networks", arXiv:2005.06276, https://arxiv.org/abs/2005.06276. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2005_06276.Defs

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Papers.arxiv_2005_06276.Consensus
import Papers.arxiv_2005_06276.Recurrence

/-!
# Convergence Analysis over Static Networks (Theorems 2 and 3)

Formalization of the static-network convergence guarantees of Peng, Li, and Ling
(`arXiv:2005.06276`), proved under standard Lean axioms.

## Main declarations

* `static_tv_subgrad_monotonicity`: monotonicity of the total-variation penalty subgradient
  (Eq. (B.14)) under edge-antisymmetric regular sign subgradients.
* `static_one_step_pointwise_bound`: pointwise one-step descent inequality combining
  Nesterov coercivity, sign bounds, Young's inequality, and TV subgradient monotonicity
  (Eqs. (B.1)–(B.15)).
* `theorem2_static_convergence`: Theorem 2 (Eqs. (10)–(11)) for general square-integrable random
  initializations and arbitrary equivocating Byzantine messages.
* `theorem2_static_convergence_det_init`: deterministic-initialization specialization of Theorem 2
  displaying `‖x₀ - xStar‖ ^ 2` directly.
* `theorem2_static_convergence_oddSign`: canonical `oddSignVec` specialization of Theorem 2
  automatically discharging sign validity and edge-antisymmetry.
* `theorem3_static_large_lambda`: Theorem 3 (Eq. (12)) for `lam ≥ staticLambda0`, combining
  Theorems 1 and 2 to bound distance to `stackModel _ xTildeStar`.
* `theorem3_static_small_lambda`: Theorem 3 (Eq. (13)) under an optimizer-gap bound
  `‖xStar - stackModel _ xTildeStar‖ ^ 2 ≤ delta3`.

## Source correspondence

From `desto-journal-submitted-revised-1013-black.tex` (`arXiv:2005.06276`, updated 2020-12-17):

* Section 2.1: Algorithm 1 and Eq. (5).
* Section 3.1: Theorem 2 and Theorem 3.
* Appendix B: Steps 1–3 (Eqs. (B.1)–(B.23)).
* Appendix C: Proof of Theorem 3.

## Formalization notes

Theorems 2 and 3 require edge-antisymmetric regular sign subgradients
(`sReg k ω j i = -sReg k ω i j` on regular edges, canonically satisfied by `oddSignVec`),
repairing the unconstrained `sign(0) ∈ [-1, 1]` choice in Section 2.1 which violates
Eq. (B.14) and refutes Eq. (11) and Eq. (12); see `README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2005_06276

/-! ### Private algebraic and threshold helpers -/

private lemma norm_add_sq_le_two_mul {p : ℕ} (a b : EuclideanSpace ℝ (Fin p)) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, b⟫ + ‖b‖ ^ 2 := norm_add_sq_real a b
  have h2 : 0 ≤ ‖a - b‖ ^ 2 := sq_nonneg _
  have h3 : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * ⟪a, b⟫ + ‖b‖ ^ 2 := norm_sub_sq_real a b
  linarith

private lemma neg_two_inner_le_eps {p : ℕ} {eps : ℝ} (heps : 0 < eps)
    (b v : EuclideanSpace ℝ (Fin p)) :
    -(2 * ⟪b, v⟫) ≤ eps * ‖v‖ ^ 2 + ‖b‖ ^ 2 / eps := by
  have hsq : 0 ≤ ‖eps • v + b‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg heps.le, mul_pow,
    real_inner_smul_left, real_inner_comm] at hsq
  have hdiv : 0 ≤ (eps ^ 2 * ‖v‖ ^ 2 + 2 * (eps * ⟪b, v⟫) + ‖b‖ ^ 2) / eps :=
    div_nonneg hsq heps.le
  have hid : (eps ^ 2 * ‖v‖ ^ 2 + 2 * (eps * ⟪b, v⟫) + ‖b‖ ^ 2) / eps =
      eps * ‖v‖ ^ 2 + 2 * ⟪b, v⟫ + ‖b‖ ^ 2 / eps := by
    field_simp [heps.ne']
  linarith

private lemma eq_of_thresholdK0 {a b : ℝ} {k₁ k₂ : ℕ}
    (h1 : b / ((k₁ : ℝ) + 1) ≤ a ∧ ∀ k < k₁, a < b / ((k : ℝ) + 1))
    (h2 : b / ((k₂ : ℝ) + 1) ≤ a ∧ ∀ k < k₂, a < b / ((k : ℝ) + 1)) : k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact not_lt_of_ge h1.1 (h2.2 k₁ hlt)
  · exact not_lt_of_ge h2.1 (h1.2 k₂ hgt)

private lemma staticDelta0_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) (p : ℕ) (lam : ℝ)
    (delta : {v : V // v ∈ R} → ℝ) : 0 ≤ staticDelta0 G R p lam delta := by
  rw [staticDelta0_def]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma staticDelta2_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) (p : ℕ) (lam : ℝ) {eps : ℝ}
    (heps : 0 < eps) : 0 ≤ staticDelta2 G R p lam eps := by
  rw [staticDelta2_def]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-! ### Part 1: TV subgradient monotonicity and pointwise one-step descent -/

section PointwiseDescent

/-- Monotonicity of the total-variation penalty subgradient (Eq. (B.14)): for `0 ≤ lam` and
edge-antisymmetric element-wise sign subgradients `s1`, `s2` at `x`, `y`, the inner product of
their TV subgradient difference with `x - y` is nonnegative. -/
theorem static_tv_subgrad_monotonicity {V : Type*} {p : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V)
    {lam : ℝ} (hlam : 0 ≤ lam)
    {x y : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    {s1 s2 : {v : V // v ∈ R} → {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p)}
    (hs1 : ∀ i j, G.Adj i.1 j.1 → IsSignVec (x i - x j) (s1 i j))
    (hs1_anti : ∀ i j, G.Adj i.1 j.1 → s1 j i = -s1 i j)
    (hs2 : ∀ i j, G.Adj i.1 j.1 → IsSignVec (y i - y j) (s2 i j))
    (hs2_anti : ∀ i j, G.Adj i.1 j.1 → s2 j i = -s2 i j) :
    0 ≤ ∑ i : {v : V // v ∈ R},
      ⟪lam • ∑ j ∈ regNeighbors G R i, s1 i j -
        lam • ∑ j ∈ regNeighbors G R i, s2 i j, x i - y i⟫ := by
  set S : ℝ := ∑ i : {v : V // v ∈ R},
    ⟪lam • ∑ j ∈ regNeighbors G R i, s1 i j -
      lam • ∑ j ∈ regNeighbors G R i, s2 i j, x i - y i⟫
  have hS1 : S = lam * ∑ i : {v : V // v ∈ R}, ∑ j : {v : V // v ∈ R},
      if G.Adj i.1 j.1 then ⟪s1 i j - s2 i j, x i - y i⟫ else 0 := by
    dsimp only [S]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_sub, ← Finset.sum_sub_distrib, real_inner_smul_left, sum_inner,
      regNeighbors_def, Finset.sum_filter]
  have hS2 : S = lam * ∑ i : {v : V // v ∈ R}, ∑ j : {v : V // v ∈ R},
      if G.Adj i.1 j.1 then -⟪s1 i j - s2 i j, x j - y j⟫ else 0 := by
    rw [hS1]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hadj : G.Adj i.1 j.1
    · have hadj' : G.Adj j.1 i.1 := hadj.symm
      rw [ite_eq_left_iff.mpr fun h ↦ (h hadj').elim,
        ite_eq_left_iff.mpr fun h ↦ (h hadj).elim,
        hs1_anti i j hadj, hs2_anti i j hadj,
        show (-s1 i j) - (-s2 i j) = -(s1 i j - s2 i j) by abel, inner_neg_left]
    · have hadj' : ¬ G.Adj j.1 i.1 := fun h ↦ hadj h.symm
      rw [ite_eq_right_iff.mpr fun h ↦ (hadj' h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hadj h).elim]
  have h2S : 2 * S = lam * ∑ i : {v : V // v ∈ R}, ∑ j : {v : V // v ∈ R},
      if G.Adj i.1 j.1 then ⟪s1 i j - s2 i j, (x i - x j) - (y i - y j)⟫ else 0 := by
    have hadd : 2 * S = S + S := by ring
    rw [hadd]
    nth_rw 1 [hS1]
    rw [hS2, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hadj
    · rw [← sub_eq_add_neg, ← inner_sub_right]
      congr 1
      abel
    · ring
  have hnonneg : 0 ≤ 2 * S := by
    rw [h2S]
    refine mul_nonneg hlam (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
    split_ifs with hadj
    · exact signVec_monotonicity (hs1 i j hadj) (hs2 i j hadj)
    · exact le_rfl
  linarith

/-- Pointwise one-step descent inequality (Appendix B Steps 1–2, Eqs. (B.1)–(B.15))
for Algorithm 1 under arbitrary equivocating Byzantine messages `z`. -/
theorem static_one_step_pointwise_bound
    {V Ξ : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ξ] {p : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) [Nonempty {v : V // v ∈ R}]
    {F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ} {D : {v : V // v ∈ R} → Measure Ξ}
    {f₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin p) → Ξ → EuclideanSpace ℝ (Fin p)}
    {meanGrad : {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {gradF0 : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {gradLocal : {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {u L : {v : V // v ∈ R} → ℝ}
    (hu : ∀ i, 0 < u i) (hL : ∀ i, 0 < L i)
    (hconv : ∀ i, StrongConvexOn Set.univ (u i) (localObj F (D i) f₀))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (localObj F (D i) f₀) (gradLocal i))
    {x xNext xStar : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    (hgrad_split : ∀ i, gradLocal i (x i) = meanGrad i (x i) + gradF0 (x i))
    {lam eps alpha : ℝ}
    (hlam : 0 ≤ lam) (heps : 0 < eps) (halpha_pos : 0 < alpha)
    (halpha_le : alpha ≤ stepAlphaUnder u L)
    {ξ : {v : V // v ∈ R} → Ξ}
    {z : {v : V // v ∈ R} → {v : V // v ∉ R} → EuclideanSpace ℝ (Fin p)}
    {sReg sStar : {v : V // v ∈ R} → {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p)}
    {sByz : {v : V // v ∈ R} → {v : V // v ∉ R} → EuclideanSpace ℝ (Fin p)}
    (hsReg : ∀ i j, G.Adj i.1 j.1 → IsSignVec (x i - x j) (sReg i j))
    (hsReg_anti : ∀ i j, G.Adj i.1 j.1 → sReg j i = -sReg i j)
    (hsStar : ∀ i j, G.Adj i.1 j.1 → IsSignVec (xStar i - xStar j) (sStar i j))
    (hsStar_anti : ∀ i j, G.Adj i.1 j.1 → sStar j i = -sStar i j)
    (hopt : ∀ i, gradLocal i (xStar i) + lam • ∑ j ∈ regNeighbors G R i, sStar i j = 0)
    (hsByz : ∀ i j, G.Adj i.1 j.1 → IsSignVec (x i - z i j) (sByz i j))
    (hstep : ∀ i,
      xNext i = x i - alpha •
        (gradF (x i) (ξ i) +
          lam • ∑ j ∈ regNeighbors G R i, sReg i j +
          lam • ∑ j ∈ byzNeighbors G R i, sByz i j +
          gradF0 (x i))) :
    ‖xNext - xStar‖ ^ 2 ≤
      (1 - stepEta u L eps * alpha) * ‖x - xStar‖ ^ 2 +
        alpha ^ 2 * ∑ i : {v : V // v ∈ R},
          (32 * lam ^ 2 * ((regNeighbors G R i).card : ℝ) ^ 2 * (p : ℝ) +
            4 * lam ^ 2 * ((byzNeighbors G R i).card : ℝ) ^ 2 * (p : ℝ) +
            2 * ‖gradF (x i) (ξ i) - meanGrad i (x i)‖ ^ 2) +
        alpha * staticDelta2 G R p lam eps -
        2 * alpha * ∑ i : {v : V // v ∈ R},
          ⟪gradF (x i) (ξ i) - meanGrad i (x i), x i - xStar i⟫ := by
  have hagent : ∀ i : {v : V // v ∈ R},
      ‖xNext i - xStar i‖ ^ 2 ≤
        (1 - stepEta u L eps * alpha) * ‖x i - xStar i‖ ^ 2 +
          alpha ^ 2 *
            (32 * lam ^ 2 * ((regNeighbors G R i).card : ℝ) ^ 2 * (p : ℝ) +
              4 * lam ^ 2 * ((byzNeighbors G R i).card : ℝ) ^ 2 * (p : ℝ) +
              2 * ‖gradF (x i) (ξ i) - meanGrad i (x i)‖ ^ 2) +
          alpha * (lam ^ 2 * ((byzNeighbors G R i).card : ℝ) ^ 2 * (p : ℝ) / eps) -
          2 * alpha * ⟪lam • ∑ j ∈ regNeighbors G R i, sReg i j -
            lam • ∑ j ∈ regNeighbors G R i, sStar i j, x i - xStar i⟫ -
          2 * alpha * ⟪gradF (x i) (ξ i) - meanGrad i (x i), x i - xStar i⟫ := by
    intro i
    set d : EuclideanSpace ℝ (Fin p) :=
      gradLocal i (x i) + lam • ∑ j ∈ regNeighbors G R i, sReg i j
    set b : EuclideanSpace ℝ (Fin p) := lam • ∑ j ∈ byzNeighbors G R i, sByz i j
    set noise : EuclideanSpace ℝ (Fin p) := gradF (x i) (ξ i) - meanGrad i (x i)
    set gDiff : EuclideanSpace ℝ (Fin p) := gradLocal i (x i) - gradLocal i (xStar i)
    set tvDiff : EuclideanSpace ℝ (Fin p) :=
      lam • ∑ j ∈ regNeighbors G R i, sReg i j - lam • ∑ j ∈ regNeighbors G R i, sStar i j
    have hstep' : xNext i - xStar i = (x i - xStar i) - alpha • (d + b + noise) := by
      rw [hstep i]
      have hsum_eq :
          gradF (x i) (ξ i) + lam • ∑ j ∈ regNeighbors G R i, sReg i j +
            lam • ∑ j ∈ byzNeighbors G R i, sByz i j + gradF0 (x i) =
            d + b + noise := by
        dsimp only [d, b, noise]
        rw [hgrad_split i]
        abel
      rw [hsum_eq, sub_right_comm]
    have hexpand :
        ‖xNext i - xStar i‖ ^ 2 =
          ‖x i - xStar i‖ ^ 2 + alpha ^ 2 * ‖d + b + noise‖ ^ 2 -
            2 * alpha * ⟪d, x i - xStar i⟫ -
            2 * alpha * ⟪b, x i - xStar i⟫ -
            2 * alpha * ⟪noise, x i - xStar i⟫ := by
      rw [hstep', norm_sub_sq_real, norm_smul, Real.norm_of_nonneg halpha_pos.le, mul_pow,
        real_inner_smul_right, real_inner_comm (d + b + noise) (x i - xStar i),
        inner_add_left, inner_add_left]
      ring
    have hd_eq : d = gDiff + tvDiff := by
      dsimp only [d, gDiff, tvDiff]
      have h0 := hopt i
      rw [← sub_zero (gradLocal i (x i) + lam • ∑ j ∈ regNeighbors G R i, sReg i j), ← h0]
      abel
    have hb_sq : ‖b‖ ^ 2 ≤ lam ^ 2 * ((byzNeighbors G R i).card : ℝ) ^ 2 * (p : ℝ) := by
      dsimp only [b]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hsum_byz := norm_sq_sum_le_card_sq_mul (byzNeighbors G R i) (sByz i) (M := 1)
        fun j hj ↦ (hsByz i j (mem_byzNeighbors.mp hj)).lInfNorm_le_one
      have hmul := mul_le_mul_of_nonneg_left hsum_byz (sq_nonneg lam)
      nlinarith
    have htv_sq : ‖tvDiff‖ ^ 2 ≤ 4 * lam ^ 2 * ((regNeighbors G R i).card : ℝ) ^ 2 * (p : ℝ) := by
      have htv_eq : tvDiff = lam • ∑ j ∈ regNeighbors G R i, (sReg i j - sStar i j) := by
        dsimp only [tvDiff]
        rw [← smul_sub, ← Finset.sum_sub_distrib]
      rw [htv_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hsum_reg := norm_sq_sum_le_card_sq_mul (regNeighbors G R i)
        (fun j ↦ sReg i j - sStar i j) (M := 2) fun j hj ↦ by
        have hadj : G.Adj i.1 j.1 := mem_regNeighbors.mp hj
        rw [lInfNorm_le_iff (by norm_num : (0 : ℝ) ≤ 2)]
        intro c
        calc |(sReg i j - sStar i j) c|
            = |sReg i j c - sStar i j c| := rfl
          _ ≤ |sReg i j c| + |sStar i j c| := abs_sub _ _
          _ ≤ lInfNorm (sReg i j) + lInfNorm (sStar i j) :=
              add_le_add (abs_apply_le_lInfNorm _ c) (abs_apply_le_lInfNorm _ c)
          _ ≤ 1 + 1 :=
              add_le_add (hsReg i j hadj).lInfNorm_le_one (hsStar i j hadj).lInfNorm_le_one
          _ = 2 := by norm_num
      have hmul := mul_le_mul_of_nonneg_left hsum_reg (sq_nonneg lam)
      nlinarith
    have hstep_sq :
        ‖d + b + noise‖ ^ 2 ≤
          8 * ‖gDiff‖ ^ 2 +
            32 * lam ^ 2 * ((regNeighbors G R i).card : ℝ) ^ 2 * (p : ℝ) +
            4 * lam ^ 2 * ((byzNeighbors G R i).card : ℝ) ^ 2 * (p : ℝ) +
            2 * ‖noise‖ ^ 2 := by
      have h1 := norm_add_sq_le_two_mul (d + b) noise
      have h2 := norm_add_sq_le_two_mul d b
      have h3 : ‖d‖ ^ 2 ≤ 2 * ‖gDiff‖ ^ 2 + 2 * ‖tvDiff‖ ^ 2 := by
        rw [hd_eq]; exact norm_add_sq_le_two_mul gDiff tvDiff
      linarith
    have hnest := TauCeti.nesterov_coercivity_of_strongConvexOn_of_hasLipschitzGrad
      (hu i) (hL i) (hconv i) (hsmooth i) (x i) (xStar i)
    have hd_inner :
        -(2 * alpha * ⟪d, x i - xStar i⟫) ≤
          -(alpha * (2 * u i * L i / (u i + L i)) * ‖x i - xStar i‖ ^ 2) -
            alpha * (2 / (u i + L i)) * ‖gDiff‖ ^ 2 -
            2 * alpha * ⟪tvDiff, x i - xStar i⟫ := by
      rw [hd_eq, inner_add_left]
      have hmul := mul_le_mul_of_nonneg_left hnest (by positivity : 0 ≤ 2 * alpha)
      have hid : 2 * alpha * (u i * L i / (u i + L i) * ‖x i - xStar i‖ ^ 2 +
            1 / (u i + L i) * ‖gDiff‖ ^ 2) =
          alpha * (2 * u i * L i / (u i + L i)) * ‖x i - xStar i‖ ^ 2 +
            alpha * (2 / (u i + L i)) * ‖gDiff‖ ^ 2 := by ring
      dsimp only [gDiff] at hid ⊢
      linarith
    have hb_inner :
        -(2 * alpha * ⟪b, x i - xStar i⟫) ≤
          alpha * eps * ‖x i - xStar i‖ ^ 2 +
            alpha * (lam ^ 2 * ((byzNeighbors G R i).card : ℝ) ^ 2 * (p : ℝ) / eps) := by
      have hy := neg_two_inner_le_eps heps b (x i - xStar i)
      have hdiv : ‖b‖ ^ 2 / eps ≤
          lam ^ 2 * ((byzNeighbors G R i).card : ℝ) ^ 2 * (p : ℝ) / eps :=
        div_le_div_of_nonneg_right hb_sq heps.le
      have hmul := mul_le_mul_of_nonneg_left (hy.trans (add_le_add le_rfl hdiv)) halpha_pos.le
      linarith
    have hdrop_grad :
        alpha ^ 2 * (8 * ‖gDiff‖ ^ 2) - alpha * (2 / (u i + L i)) * ‖gDiff‖ ^ 2 ≤ 0 := by
      have hsum_pos : 0 < u i + L i := add_pos (hu i) (hL i)
      have hα_ui : alpha ≤ 1 / (4 * (u i + L i)) := halpha_le.trans (stepAlphaUnder_le u L i)
      have h4α : 4 * alpha * (u i + L i) ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_right hα_ui (by positivity : 0 ≤ 4 * (u i + L i))
        rw [one_div_mul_cancel (by positivity : 4 * (u i + L i) ≠ 0)] at hmul
        linarith
      have hcoeff : 8 * alpha ^ 2 - alpha * (2 / (u i + L i)) ≤ 0 := by
        have hdiv : 4 * alpha ≤ 1 / (u i + L i) := (le_div_iff₀ hsum_pos).mpr h4α
        have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 2 * alpha)
        have hid : 2 * alpha * (1 / (u i + L i)) = alpha * (2 / (u i + L i)) := by ring
        linarith
      have hfac :
          alpha ^ 2 * (8 * ‖gDiff‖ ^ 2) - alpha * (2 / (u i + L i)) * ‖gDiff‖ ^ 2 =
            (8 * alpha ^ 2 - alpha * (2 / (u i + L i))) * ‖gDiff‖ ^ 2 := by ring
      rw [hfac]
      exact mul_nonpos_of_nonpos_of_nonneg hcoeff (sq_nonneg _)
    have heta_term :
        (1 - alpha * (2 * u i * L i / (u i + L i) - eps)) * ‖x i - xStar i‖ ^ 2 ≤
          (1 - stepEta u L eps * alpha) * ‖x i - xStar i‖ ^ 2 := by
      have hηi := stepEta_le u L eps i
      have hmul : stepEta u L eps * alpha ≤ alpha * (2 * u i * L i / (u i + L i) - eps) := by
        nlinarith [hηi, halpha_pos]
      exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have hstep_sq_mul := mul_le_mul_of_nonneg_left hstep_sq (sq_nonneg alpha)
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hagent i
  rw [← norm_sq_piLp_eq_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← norm_sq_piLp_eq_sum,
    ← staticDelta2_def] at hsum
  have htv_mono := static_tv_subgrad_monotonicity G R hlam hsReg hsReg_anti hsStar hsStar_anti
  have htv_mul :
      0 ≤ 2 * alpha * ∑ i : {v : V // v ∈ R},
        ⟪lam • ∑ j ∈ regNeighbors G R i, sReg i j -
          lam • ∑ j ∈ regNeighbors G R i, sStar i j, x i - xStar i⟫ :=
    mul_nonneg (by positivity) htv_mono
  linarith

end PointwiseDescent

/-! ### Part 2: L² integrability propagation and Theorem 2 -/

section StaticTheorem2

private theorem static_L2_integrable_and_recurrence
    {V Ω Ξ : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω] [MeasurableSpace Ξ] {p : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) [Nonempty {v : V // v ∈ R}]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : {v : V // v ∈ R} → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
    {F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ} {f₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin p) → Ξ → EuclideanSpace ℝ (Fin p)}
    {gradF0 : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {gradLocal : {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {u L delta : {v : V // v ∈ R} → ℝ}
    (hu : ∀ i, 0 < u i) (hL : ∀ i, 0 < L i)
    (hconv : ∀ i, StrongConvexOn Set.univ (u i) (localObj F (D i) f₀))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (localObj F (D i) f₀) (gradLocal i))
    (hgrad_local : ∀ i y, gradLocal i y = (∫ ξ, gradF y ξ ∂(D i)) + gradF0 y)
    (hmeas_gradF : StronglyMeasurable (Function.uncurry gradF))
    (hInt_gradF : ∀ i y, Integrable (fun ξ ↦ gradF y ξ) (D i))
    (hInt_var : ∀ i y,
      Integrable (fun ξ ↦ ‖gradF y ξ - ∫ ξ', gradF y ξ' ∂(D i)‖ ^ 2) (D i))
    (hvar : ∀ i y,
      ∫ ξ, ‖gradF y ξ - ∫ ξ', gradF y ξ' ∂(D i)‖ ^ 2 ∂(D i) ≤ (delta i) ^ 2)
    {lam eps alphaOver : ℝ}
    (hlam : 0 ≤ lam) (heps : 0 < eps) (halphaO_pos : 0 < alphaOver)
    {xStar : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    (hxStar : IsMinOn (staticPenalizedObj G R F D f₀ lam) Set.univ xStar)
    {x : ℕ → Ω → PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    {ξ : ℕ → Ω → {v : V // v ∈ R} → Ξ}
    {z : ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∉ R} → EuclideanSpace ℝ (Fin p)}
    {sReg : ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p)}
    {sByz : ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∉ R} → EuclideanSpace ℝ (Fin p)}
    (hmeas_x : ∀ k, AEMeasurable (x k) μ)
    (hmeas_ξ : ∀ k i, AEMeasurable (fun ω ↦ ξ k ω i) μ)
    (hdist : ∀ k i, μ.map (fun ω ↦ ξ k ω i) = D i)
    (hindep : ∀ k i, (fun ω ↦ x k ω i) ⟂ᵢ[μ] (fun ω ↦ ξ k ω i))
    (hx0_L2 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 2) μ)
    (hsReg : ∀ k ω i j, G.Adj i.1 j.1 → IsSignVec (x k ω i - x k ω j) (sReg k ω i j))
    (hsReg_anti : ∀ k ω i j, G.Adj i.1 j.1 → sReg k ω j i = -sReg k ω i j)
    (hsByz : ∀ k ω i j, G.Adj i.1 j.1 → IsSignVec (x k ω i - z k ω i j) (sByz k ω i j))
    (hstep : ∀ k ω i,
      x (k + 1) ω i = x k ω i - stepSize (stepAlphaUnder u L) alphaOver k •
        (gradF (x k ω i) (ξ k ω i) +
          lam • ∑ j ∈ regNeighbors G R i, sReg k ω i j +
          lam • ∑ j ∈ byzNeighbors G R i, sByz k ω i j +
          gradF0 (x k ω i))) :
    (∀ k, Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) μ) ∧
      ∀ k, ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
        (1 - stepEta u L eps * stepSize (stepAlphaUnder u L) alphaOver k) *
            (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ) +
          (stepSize (stepAlphaUnder u L) alphaOver k) ^ 2 * staticDelta0 G R p lam delta +
          stepSize (stepAlphaUnder u L) alphaOver k * staticDelta2 G R p lam eps := by
  obtain ⟨sStar, hsStar, hsStar_anti, hopt⟩ :=
    exists_antisymm_subgrad_optimality_static G R (fun i y ↦ (hsmooth i).hasFDerivAt y) hxStar
  let meanGrad : {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) :=
    fun i y ↦ ∫ ξ', gradF y ξ' ∂(D i)
  have hαU_pos : 0 < stepAlphaUnder u L := stepAlphaUnder_pos hu hL
  have hstep_integrable_and_rec : ∀ k,
      Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) μ →
      Integrable (fun ω ↦ ‖x (k + 1) ω - xStar‖ ^ 2) μ ∧
        ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
          (1 - stepEta u L eps * stepSize (stepAlphaUnder u L) alphaOver k) *
              (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ) +
            (stepSize (stepAlphaUnder u L) alphaOver k) ^ 2 * staticDelta0 G R p lam delta +
            stepSize (stepAlphaUnder u L) alphaOver k * staticDelta2 G R p lam eps := by
    intro k hk_L2
    set α : ℝ := stepSize (stepAlphaUnder u L) alphaOver k
    have hα_pos : 0 < α := stepSize_pos hαU_pos halphaO_pos k
    have hα_le : α ≤ stepAlphaUnder u L := stepSize_le_alphaUnder _ _ k
    have hmeas_xi : ∀ i : {v : V // v ∈ R}, AEMeasurable (fun ω ↦ x k ω i) μ := fun i ↦
      (PiLp.continuous_apply 2 _ i).measurable.comp_aemeasurable (hmeas_x k)
    have hxi_L2 : ∀ i : {v : V // v ∈ R}, Integrable (fun ω ↦ ‖x k ω i - xStar i‖ ^ 2) μ := by
      intro i
      refine hk_L2.mono'
        (((hmeas_xi i).aestronglyMeasurable.sub aestronglyMeasurable_const).norm.pow 2)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_sq_piLp_eq_sum]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (‖x k ω j - xStar j‖)) (Finset.mem_univ i)
    have hnoise : ∀ i : {v : V // v ∈ R},
        Integrable (fun ω ↦ ‖gradF (x k ω i) (ξ k ω i) - meanGrad i (x k ω i)‖ ^ 2) μ ∧
          ∫ ω, ‖gradF (x k ω i) (ξ k ω i) - meanGrad i (x k ω i)‖ ^ 2 ∂μ ≤ (delta i) ^ 2 :=
      fun i ↦ integrable_noise_norm_sq_and_le hmeas_gradF (fun _ ↦ rfl) (hInt_var i) (hvar i)
        (hmeas_xi i) (hmeas_ξ k i) (hdist k i) (hindep k i)
    have hinner : ∀ i : {v : V // v ∈ R},
        Integrable (fun ω ↦ ⟪gradF (x k ω i) (ξ k ω i) - meanGrad i (x k ω i),
          x k ω i - xStar i⟫) μ ∧
          ∫ ω, ⟪gradF (x k ω i) (ξ k ω i) - meanGrad i (x k ω i),
            x k ω i - xStar i⟫ ∂μ = 0 :=
      fun i ↦ integrable_inner_noise_and_eq_zero hmeas_gradF (fun _ ↦ rfl) (hInt_gradF i)
        (hInt_var i) (hvar i) (xStar i) (hmeas_xi i) (hmeas_ξ k i) (hdist k i) (hindep k i)
        (hxi_L2 i)
    let t1 : Ω → ℝ := fun ω ↦ (1 - stepEta u L eps * α) * ‖x k ω - xStar‖ ^ 2
    let t2 : Ω → ℝ := fun ω ↦ α ^ 2 * ∑ i : {v : V // v ∈ R},
      (32 * lam ^ 2 * ((regNeighbors G R i).card : ℝ) ^ 2 * (p : ℝ) +
        4 * lam ^ 2 * ((byzNeighbors G R i).card : ℝ) ^ 2 * (p : ℝ) +
        2 * ‖gradF (x k ω i) (ξ k ω i) - meanGrad i (x k ω i)‖ ^ 2)
    let t3 : Ω → ℝ := fun _ ↦ α * staticDelta2 G R p lam eps
    let t4 : Ω → ℝ := fun ω ↦ 2 * α * ∑ i : {v : V // v ∈ R},
      ⟪gradF (x k ω i) (ξ k ω i) - meanGrad i (x k ω i), x k ω i - xStar i⟫
    let rhs : Ω → ℝ := fun ω ↦ t1 ω + t2 ω + t3 ω - t4 ω
    have hpw : ∀ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ≤ rhs ω := fun ω ↦
      static_one_step_pointwise_bound G R hu hL hconv hsmooth (fun i ↦ hgrad_local i (x k ω i))
        hlam heps hα_pos hα_le (hsReg k ω) (hsReg_anti k ω) hsStar hsStar_anti hopt (hsByz k ω)
        (hstep k ω)
    have ht2_i : ∀ i : {v : V // v ∈ R},
        Integrable (fun ω ↦
          32 * lam ^ 2 * ((regNeighbors G R i).card : ℝ) ^ 2 * (p : ℝ) +
            4 * lam ^ 2 * ((byzNeighbors G R i).card : ℝ) ^ 2 * (p : ℝ) +
            2 * ‖gradF (x k ω i) (ξ k ω i) - meanGrad i (x k ω i)‖ ^ 2) μ := fun i ↦
      (integrable_const _).add ((hnoise i).1.const_mul 2)
    have hint_t1 : Integrable t1 μ := hk_L2.const_mul _
    have hint_t2 : Integrable t2 μ :=
      (integrable_finsetSum Finset.univ fun i _ ↦ ht2_i i).const_mul (α ^ 2)
    have hint_t3 : Integrable t3 μ := integrable_const _
    have hint_t4 : Integrable t4 μ :=
      (integrable_finsetSum Finset.univ fun i _ ↦ (hinner i).1).const_mul (2 * α)
    have hint_t12 : Integrable (fun ω ↦ t1 ω + t2 ω) μ := hint_t1.add hint_t2
    have hint_t123 : Integrable (fun ω ↦ t1 ω + t2 ω + t3 ω) μ := hint_t12.add hint_t3
    have hrhs_int : Integrable rhs μ := hint_t123.sub hint_t4
    have hmeas_next : AEStronglyMeasurable (fun ω ↦ ‖x (k + 1) ω - xStar‖ ^ 2) μ :=
      (((hmeas_x (k + 1)).aestronglyMeasurable.sub aestronglyMeasurable_const).norm).pow 2
    have hnext_L2 : Integrable (fun ω ↦ ‖x (k + 1) ω - xStar‖ ^ 2) μ :=
      hrhs_int.mono' hmeas_next (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hpw ω)
    refine ⟨hnext_L2, ?_⟩
    have hint_rhs : ∫ ω, rhs ω ∂μ ≤
        (1 - stepEta u L eps * α) * (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ) +
          α ^ 2 * staticDelta0 G R p lam delta + α * staticDelta2 G R p lam eps := by
      have hsplit : ∫ ω, rhs ω ∂μ =
          (∫ ω, t1 ω ∂μ) + (∫ ω, t2 ω ∂μ) + (∫ ω, t3 ω ∂μ) - (∫ ω, t4 ω ∂μ) := by
        dsimp only [rhs]
        rw [integral_sub hint_t123 hint_t4, integral_add hint_t12 hint_t3,
          integral_add hint_t1 hint_t2]
      have ht1_eq : ∫ ω, t1 ω ∂μ = (1 - stepEta u L eps * α) * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ := by
        dsimp only [t1]
        exact integral_const_mul _ _
      have ht3_eq : ∫ ω, t3 ω ∂μ = α * staticDelta2 G R p lam eps := by
        dsimp only [t3]
        rw [integral_const, probReal_univ, one_smul]
      have ht4_eq : ∫ ω, t4 ω ∂μ = 0 := by
        dsimp only [t4]
        rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ (hinner i).1]
        simp [Finset.sum_eq_zero fun i _ ↦ (hinner i).2]
      have ht2_le : ∫ ω, t2 ω ∂μ ≤ α ^ 2 * staticDelta0 G R p lam delta := by
        dsimp only [t2]
        rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg α)
        rw [integral_finsetSum Finset.univ fun i _ ↦ ht2_i i, staticDelta0_def]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [integral_add (integrable_const _) ((hnoise i).1.const_mul 2),
          integral_const, probReal_univ, one_smul, integral_const_mul]
        linarith [(hnoise i).2]
      linarith
    exact (integral_mono hnext_L2 hrhs_int hpw).trans hint_rhs
  have hall_L2 : ∀ k, Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) μ := by
    intro k
    induction k with
    | zero => exact hx0_L2
    | succ k ih => exact (hstep_integrable_and_rec k ih).1
  exact ⟨hall_L2, fun k ↦ (hstep_integrable_and_rec k (hall_L2 k)).2⟩

/-- **Theorem 2** (Eqs. (10)–(11)): under Assumptions 3–5, with step size
`α^k = min{stepAlphaUnder u L, alphaOver / (k + 1)}`, `alphaOver > 1 / η`, and edge-antisymmetric
regular sign subgradients, there exists a unique smallest threshold `k₀` such that the expected
squared error decays geometrically for `k < k₀` and sublinearly at rate `O(1 / (k + 1))` up to
the Byzantine neighborhood `alphaOver * staticDelta2` for `k ≥ k₀`. -/
theorem theorem2_static_convergence
    {V Ω Ξ : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω] [MeasurableSpace Ξ] {p : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) [Nonempty {v : V // v ∈ R}]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : {v : V // v ∈ R} → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
    {F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ} {f₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin p) → Ξ → EuclideanSpace ℝ (Fin p)}
    {gradF0 : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {gradLocal : {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {u L delta : {v : V // v ∈ R} → ℝ}
    (hu : ∀ i, 0 < u i) (hL : ∀ i, 0 < L i)
    (hconv : ∀ i, StrongConvexOn Set.univ (u i) (localObj F (D i) f₀))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (localObj F (D i) f₀) (gradLocal i))
    (hgrad_local : ∀ i y, gradLocal i y = (∫ ξ, gradF y ξ ∂(D i)) + gradF0 y)
    (hmeas_gradF : StronglyMeasurable (Function.uncurry gradF))
    (hInt_gradF : ∀ i y, Integrable (fun ξ ↦ gradF y ξ) (D i))
    (hInt_var : ∀ i y,
      Integrable (fun ξ ↦ ‖gradF y ξ - ∫ ξ', gradF y ξ' ∂(D i)‖ ^ 2) (D i))
    (hvar : ∀ i y,
      ∫ ξ, ‖gradF y ξ - ∫ ξ', gradF y ξ' ∂(D i)‖ ^ 2 ∂(D i) ≤ (delta i) ^ 2)
    {lam eps alphaOver : ℝ}
    (hlam : 0 ≤ lam) (heps : 0 < eps) (heta : 0 < stepEta u L eps)
    (halphaO : 1 / stepEta u L eps < alphaOver)
    {xStar : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    (hxStar : IsMinOn (staticPenalizedObj G R F D f₀ lam) Set.univ xStar)
    {x : ℕ → Ω → PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    {ξ : ℕ → Ω → {v : V // v ∈ R} → Ξ}
    {z : ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∉ R} → EuclideanSpace ℝ (Fin p)}
    {sReg : ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p)}
    {sByz : ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∉ R} → EuclideanSpace ℝ (Fin p)}
    (hmeas_x : ∀ k, AEMeasurable (x k) μ)
    (hmeas_ξ : ∀ k i, AEMeasurable (fun ω ↦ ξ k ω i) μ)
    (hdist : ∀ k i, μ.map (fun ω ↦ ξ k ω i) = D i)
    (hindep : ∀ k i, (fun ω ↦ x k ω i) ⟂ᵢ[μ] (fun ω ↦ ξ k ω i))
    (hx0_L2 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 2) μ)
    (hsReg : ∀ k ω i j, G.Adj i.1 j.1 → IsSignVec (x k ω i - x k ω j) (sReg k ω i j))
    (hsReg_anti : ∀ k ω i j, G.Adj i.1 j.1 → sReg k ω j i = -sReg k ω i j)
    (hsByz : ∀ k ω i j, G.Adj i.1 j.1 → IsSignVec (x k ω i - z k ω i j) (sByz k ω i j))
    (hstep : ∀ k ω i,
      x (k + 1) ω i = x k ω i - stepSize (stepAlphaUnder u L) alphaOver k •
        (gradF (x k ω i) (ξ k ω i) +
          lam • ∑ j ∈ regNeighbors G R i, sReg k ω i j +
          lam • ∑ j ∈ byzNeighbors G R i, sByz k ω i j +
          gradF0 (x k ω i))) :
    ∃! k₀ : ℕ,
      (alphaOver / ((k₀ : ℝ) + 1) ≤ stepAlphaUnder u L ∧
        ∀ k < k₀, stepAlphaUnder u L < alphaOver / ((k : ℝ) + 1)) ∧
      (∀ k < k₀,
        ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
          (1 - stepEta u L eps * stepAlphaUnder u L) ^ k * (∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ) +
            (1 / stepEta u L eps) *
              (stepAlphaUnder u L * staticDelta0 G R p lam delta +
                staticDelta2 G R p lam eps)) ∧
      (∀ k, k₀ ≤ k →
        ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
          convergenceDelta1 alphaOver (stepEta u L eps) (staticDelta0 G R p lam delta) k₀
            (∫ ω, ‖x k₀ ω - xStar‖ ^ 2 ∂μ) / ((k : ℝ) + 1) +
            alphaOver * staticDelta2 G R p lam eps) := by
  have hαU_pos : 0 < stepAlphaUnder u L := stepAlphaUnder_pos hu hL
  have hαO_pos : 0 < alphaOver := lt_trans (one_div_pos.mpr heta) halphaO
  have hprod : stepEta u L eps * stepAlphaUnder u L < 1 :=
    (stepEta_mul_stepAlphaUnder_lt_one hu hL heps.le heta).2.2
  have hD0 : 0 ≤ staticDelta0 G R p lam delta := staticDelta0_nonneg G R p lam delta
  have hD2 : 0 ≤ staticDelta2 G R p lam eps := staticDelta2_nonneg G R p lam heps
  have hrec := (static_L2_integrable_and_recurrence G R hu hL hconv hsmooth hgrad_local
    hmeas_gradF hInt_gradF hInt_var hvar hlam heps hαO_pos hxStar hmeas_x hmeas_ξ hdist hindep
    hx0_L2 hsReg hsReg_anti hsByz hstep).2
  obtain ⟨k₀, ⟨hk₀_le, hk₀_min⟩, hk₀_uniq⟩ := exists_min_thresholdK0 hαU_pos alphaOver
  have he_nonneg : ∀ k, 0 ≤ ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ :=
    fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨k₀, ⟨⟨hk₀_le, hk₀_min⟩, fun k hk ↦ ?_, fun k hk ↦ ?_⟩, fun k₁ h1 ↦ hk₀_uniq k₁ h1.1⟩
  · exact recurrence_geometric_phase (e := fun n ↦ ∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ)
      (he_nonneg 0) heta hαU_pos hprod hD0 hD2 hk₀_min hrec hk
  · exact recurrence_sublinear_phase (e := fun n ↦ ∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ)
      (he_nonneg k₀) heta hprod halphaO hD0 hD2 hk₀_le hrec hk

/-- Deterministic-initialization specialization of Theorem 2 (Eq. (10)), displaying
`‖x₀ - xStar‖ ^ 2` directly in the geometric phase bound. -/
theorem theorem2_static_convergence_det_init
    {V Ω Ξ : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω] [MeasurableSpace Ξ] {p : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) [Nonempty {v : V // v ∈ R}]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : {v : V // v ∈ R} → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
    {F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ} {f₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin p) → Ξ → EuclideanSpace ℝ (Fin p)}
    {gradF0 : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {gradLocal : {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {u L delta : {v : V // v ∈ R} → ℝ}
    (hu : ∀ i, 0 < u i) (hL : ∀ i, 0 < L i)
    (hconv : ∀ i, StrongConvexOn Set.univ (u i) (localObj F (D i) f₀))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (localObj F (D i) f₀) (gradLocal i))
    (hgrad_local : ∀ i y, gradLocal i y = (∫ ξ, gradF y ξ ∂(D i)) + gradF0 y)
    (hmeas_gradF : StronglyMeasurable (Function.uncurry gradF))
    (hInt_gradF : ∀ i y, Integrable (fun ξ ↦ gradF y ξ) (D i))
    (hInt_var : ∀ i y,
      Integrable (fun ξ ↦ ‖gradF y ξ - ∫ ξ', gradF y ξ' ∂(D i)‖ ^ 2) (D i))
    (hvar : ∀ i y,
      ∫ ξ, ‖gradF y ξ - ∫ ξ', gradF y ξ' ∂(D i)‖ ^ 2 ∂(D i) ≤ (delta i) ^ 2)
    {lam eps alphaOver : ℝ}
    (hlam : 0 ≤ lam) (heps : 0 < eps) (heta : 0 < stepEta u L eps)
    (halphaO : 1 / stepEta u L eps < alphaOver)
    {x₀ xStar : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    (hxStar : IsMinOn (staticPenalizedObj G R F D f₀ lam) Set.univ xStar)
    {x : ℕ → Ω → PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    (hx0 : x 0 = fun _ ↦ x₀)
    {ξ : ℕ → Ω → {v : V // v ∈ R} → Ξ}
    {z : ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∉ R} → EuclideanSpace ℝ (Fin p)}
    {sReg : ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p)}
    {sByz : ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∉ R} → EuclideanSpace ℝ (Fin p)}
    (hmeas_x : ∀ k, AEMeasurable (x k) μ)
    (hmeas_ξ : ∀ k i, AEMeasurable (fun ω ↦ ξ k ω i) μ)
    (hdist : ∀ k i, μ.map (fun ω ↦ ξ k ω i) = D i)
    (hindep : ∀ k i, (fun ω ↦ x k ω i) ⟂ᵢ[μ] (fun ω ↦ ξ k ω i))
    (hsReg : ∀ k ω i j, G.Adj i.1 j.1 → IsSignVec (x k ω i - x k ω j) (sReg k ω i j))
    (hsReg_anti : ∀ k ω i j, G.Adj i.1 j.1 → sReg k ω j i = -sReg k ω i j)
    (hsByz : ∀ k ω i j, G.Adj i.1 j.1 → IsSignVec (x k ω i - z k ω i j) (sByz k ω i j))
    (hstep : ∀ k ω i,
      x (k + 1) ω i = x k ω i - stepSize (stepAlphaUnder u L) alphaOver k •
        (gradF (x k ω i) (ξ k ω i) +
          lam • ∑ j ∈ regNeighbors G R i, sReg k ω i j +
          lam • ∑ j ∈ byzNeighbors G R i, sByz k ω i j +
          gradF0 (x k ω i))) :
    ∃! k₀ : ℕ,
      (alphaOver / ((k₀ : ℝ) + 1) ≤ stepAlphaUnder u L ∧
        ∀ k < k₀, stepAlphaUnder u L < alphaOver / ((k : ℝ) + 1)) ∧
      (∀ k < k₀,
        ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
          (1 - stepEta u L eps * stepAlphaUnder u L) ^ k * ‖x₀ - xStar‖ ^ 2 +
            (1 / stepEta u L eps) *
              (stepAlphaUnder u L * staticDelta0 G R p lam delta +
                staticDelta2 G R p lam eps)) ∧
      (∀ k, k₀ ≤ k →
        ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
          convergenceDelta1 alphaOver (stepEta u L eps) (staticDelta0 G R p lam delta) k₀
            (∫ ω, ‖x k₀ ω - xStar‖ ^ 2 ∂μ) / ((k : ℝ) + 1) +
            alphaOver * staticDelta2 G R p lam eps) := by
  have hx0_L2 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 2) μ := by
    rw [hx0]
    exact integrable_const _
  have hint0 : ∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ = ‖x₀ - xStar‖ ^ 2 := by
    rw [hx0, integral_const, probReal_univ, one_smul]
  obtain ⟨k₀, ⟨hk₀_prop, hgeom, hsub⟩, _⟩ := theorem2_static_convergence G R hu hL hconv hsmooth
    hgrad_local hmeas_gradF hInt_gradF hInt_var hvar hlam heps heta halphaO hxStar hmeas_x hmeas_ξ
    hdist hindep hx0_L2 hsReg hsReg_anti hsByz hstep
  rw [hint0] at hgeom
  exact ⟨k₀, ⟨hk₀_prop, hgeom, hsub⟩, fun k₁ h1 ↦ eq_of_thresholdK0 h1.1 hk₀_prop⟩

/-- Specialization of Theorem 2 using the canonical odd sign subgradient `oddSignVec`,
automatically discharging regular sign validity and edge-antisymmetry. -/
theorem theorem2_static_convergence_oddSign
    {V Ω Ξ : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω] [MeasurableSpace Ξ] {p : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) [Nonempty {v : V // v ∈ R}]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : {v : V // v ∈ R} → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
    {F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ} {f₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin p) → Ξ → EuclideanSpace ℝ (Fin p)}
    {gradF0 : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {gradLocal : {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {u L delta : {v : V // v ∈ R} → ℝ}
    (hu : ∀ i, 0 < u i) (hL : ∀ i, 0 < L i)
    (hconv : ∀ i, StrongConvexOn Set.univ (u i) (localObj F (D i) f₀))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (localObj F (D i) f₀) (gradLocal i))
    (hgrad_local : ∀ i y, gradLocal i y = (∫ ξ, gradF y ξ ∂(D i)) + gradF0 y)
    (hmeas_gradF : StronglyMeasurable (Function.uncurry gradF))
    (hInt_gradF : ∀ i y, Integrable (fun ξ ↦ gradF y ξ) (D i))
    (hInt_var : ∀ i y,
      Integrable (fun ξ ↦ ‖gradF y ξ - ∫ ξ', gradF y ξ' ∂(D i)‖ ^ 2) (D i))
    (hvar : ∀ i y,
      ∫ ξ, ‖gradF y ξ - ∫ ξ', gradF y ξ' ∂(D i)‖ ^ 2 ∂(D i) ≤ (delta i) ^ 2)
    {lam eps alphaOver : ℝ}
    (hlam : 0 ≤ lam) (heps : 0 < eps) (heta : 0 < stepEta u L eps)
    (halphaO : 1 / stepEta u L eps < alphaOver)
    {xStar : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    (hxStar : IsMinOn (staticPenalizedObj G R F D f₀ lam) Set.univ xStar)
    {x : ℕ → Ω → PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    {ξ : ℕ → Ω → {v : V // v ∈ R} → Ξ}
    {z : ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∉ R} → EuclideanSpace ℝ (Fin p)}
    {sByz : ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∉ R} → EuclideanSpace ℝ (Fin p)}
    (hmeas_x : ∀ k, AEMeasurable (x k) μ)
    (hmeas_ξ : ∀ k i, AEMeasurable (fun ω ↦ ξ k ω i) μ)
    (hdist : ∀ k i, μ.map (fun ω ↦ ξ k ω i) = D i)
    (hindep : ∀ k i, (fun ω ↦ x k ω i) ⟂ᵢ[μ] (fun ω ↦ ξ k ω i))
    (hx0_L2 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 2) μ)
    (hsByz : ∀ k ω i j, G.Adj i.1 j.1 → IsSignVec (x k ω i - z k ω i j) (sByz k ω i j))
    (hstep : ∀ k ω i,
      x (k + 1) ω i = x k ω i - stepSize (stepAlphaUnder u L) alphaOver k •
        (gradF (x k ω i) (ξ k ω i) +
          lam • ∑ j ∈ regNeighbors G R i, oddSignVec (x k ω i - x k ω j) +
          lam • ∑ j ∈ byzNeighbors G R i, sByz k ω i j +
          gradF0 (x k ω i))) :
    ∃! k₀ : ℕ,
      (alphaOver / ((k₀ : ℝ) + 1) ≤ stepAlphaUnder u L ∧
        ∀ k < k₀, stepAlphaUnder u L < alphaOver / ((k : ℝ) + 1)) ∧
      (∀ k < k₀,
        ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
          (1 - stepEta u L eps * stepAlphaUnder u L) ^ k * (∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂μ) +
            (1 / stepEta u L eps) *
              (stepAlphaUnder u L * staticDelta0 G R p lam delta +
                staticDelta2 G R p lam eps)) ∧
      (∀ k, k₀ ≤ k →
        ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
          convergenceDelta1 alphaOver (stepEta u L eps) (staticDelta0 G R p lam delta) k₀
            (∫ ω, ‖x k₀ ω - xStar‖ ^ 2 ∂μ) / ((k : ℝ) + 1) +
            alphaOver * staticDelta2 G R p lam eps) :=
  theorem2_static_convergence G R hu hL hconv hsmooth hgrad_local hmeas_gradF hInt_gradF hInt_var
    hvar hlam heps heta halphaO hxStar hmeas_x hmeas_ξ hdist hindep hx0_L2
    (fun k ω i j _ ↦ isSignVec_oddSignVec (x k ω i - x k ω j))
    (fun k ω i j _ ↦ by rw [← neg_sub (x k ω i) (x k ω j), oddSignVec_neg])
    hsByz hstep

end StaticTheorem2

/-! ### Part 3: Convergence to the Byzantine-free optimum (Theorem 3) -/

section StaticTheorem3

/-- **Theorem 3, large-penalty regime** (Eq. (12)): under the hypotheses of Theorem 2 together
with static regular connectivity, at least two regular agents, and `lam ≥ staticLambda0`, combining
Theorems 1 and 2 yields convergence to a neighborhood of the stacked Byzantine-free optimum
`stackModel _ xTildeStar` for all `k ≥ k₀`. -/
theorem theorem3_static_large_lambda
    {V Ω Ξ : Type*} [Fintype V] [LinearOrder V] [MeasurableSpace Ω] [MeasurableSpace Ξ] {p : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) [Nonempty {v : V // v ∈ R}]
    (hconn : (G.induce (R : Set V)).Connected) (hcard : 2 ≤ Fintype.card {v : V // v ∈ R})
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : {v : V // v ∈ R} → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
    {F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ} {f₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin p) → Ξ → EuclideanSpace ℝ (Fin p)}
    {gradF0 : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {gradLocal : {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {u L delta : {v : V // v ∈ R} → ℝ}
    (hu : ∀ i, 0 < u i) (hL : ∀ i, 0 < L i)
    (hconv : ∀ i, StrongConvexOn Set.univ (u i) (localObj F (D i) f₀))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (localObj F (D i) f₀) (gradLocal i))
    (hgrad_local : ∀ i y, gradLocal i y = (∫ ξ, gradF y ξ ∂(D i)) + gradF0 y)
    (hmeas_gradF : StronglyMeasurable (Function.uncurry gradF))
    (hInt_gradF : ∀ i y, Integrable (fun ξ ↦ gradF y ξ) (D i))
    (hInt_var : ∀ i y,
      Integrable (fun ξ ↦ ‖gradF y ξ - ∫ ξ', gradF y ξ' ∂(D i)‖ ^ 2) (D i))
    (hvar : ∀ i y,
      ∫ ξ, ‖gradF y ξ - ∫ ξ', gradF y ξ' ∂(D i)‖ ^ 2 ∂(D i) ≤ (delta i) ^ 2)
    {xTildeStar : EuclideanSpace ℝ (Fin p)}
    (hxTilde : IsMinOn (globalObj R F D f₀) Set.univ xTildeStar)
    {lam eps alphaOver : ℝ}
    (hlam_ge : staticLambda0 G R (fun i ↦ gradLocal i xTildeStar) ≤ lam)
    (heps : 0 < eps) (heta : 0 < stepEta u L eps)
    (halphaO : 1 / stepEta u L eps < alphaOver)
    {x : ℕ → Ω → PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    {ξ : ℕ → Ω → {v : V // v ∈ R} → Ξ}
    {z : ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∉ R} → EuclideanSpace ℝ (Fin p)}
    {sReg : ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p)}
    {sByz : ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∉ R} → EuclideanSpace ℝ (Fin p)}
    (hmeas_x : ∀ k, AEMeasurable (x k) μ)
    (hmeas_ξ : ∀ k i, AEMeasurable (fun ω ↦ ξ k ω i) μ)
    (hdist : ∀ k i, μ.map (fun ω ↦ ξ k ω i) = D i)
    (hindep : ∀ k i, (fun ω ↦ x k ω i) ⟂ᵢ[μ] (fun ω ↦ ξ k ω i))
    (hx0_L2 : Integrable (fun ω ↦ ‖x 0 ω - stackModel {v : V // v ∈ R} xTildeStar‖ ^ 2) μ)
    (hsReg : ∀ k ω i j, G.Adj i.1 j.1 → IsSignVec (x k ω i - x k ω j) (sReg k ω i j))
    (hsReg_anti : ∀ k ω i j, G.Adj i.1 j.1 → sReg k ω j i = -sReg k ω i j)
    (hsByz : ∀ k ω i j, G.Adj i.1 j.1 → IsSignVec (x k ω i - z k ω i j) (sByz k ω i j))
    (hstep : ∀ k ω i,
      x (k + 1) ω i = x k ω i - stepSize (stepAlphaUnder u L) alphaOver k •
        (gradF (x k ω i) (ξ k ω i) +
          lam • ∑ j ∈ regNeighbors G R i, sReg k ω i j +
          lam • ∑ j ∈ byzNeighbors G R i, sByz k ω i j +
          gradF0 (x k ω i))) :
    ∃! k₀ : ℕ,
      (alphaOver / ((k₀ : ℝ) + 1) ≤ stepAlphaUnder u L ∧
        ∀ k < k₀, stepAlphaUnder u L < alphaOver / ((k : ℝ) + 1)) ∧
      ∀ k, k₀ ≤ k →
        ∫ ω, ‖x (k + 1) ω - stackModel {v : V // v ∈ R} xTildeStar‖ ^ 2 ∂μ ≤
          convergenceDelta1 alphaOver (stepEta u L eps) (staticDelta0 G R p lam delta) k₀
            (∫ ω, ‖x k₀ ω - stackModel {v : V // v ∈ R} xTildeStar‖ ^ 2 ∂μ) / ((k : ℝ) + 1) +
            alphaOver * staticDelta2 G R p lam eps := by
  have hσ_pos := (weightedIncidenceMatrix_ker_transpose_and_range (G.induce (R : Set V))
    hconn hcard (fun _ ↦ 1) (fun _ ↦ zero_lt_one)).2.2.1
  have hlam0_nonneg : 0 ≤ staticLambda0 G R (fun i ↦ gradLocal i xTildeStar) := by
    rw [staticLambda0_def, weightedLambda0_def]
    exact mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hσ_pos.le) (maxLInfNorm_nonneg _)
  have hlam : 0 ≤ lam := hlam0_nonneg.trans hlam_ge
  have hR : R.Nonempty := by
    obtain ⟨⟨v, hv⟩⟩ := ‹Nonempty {v : V // v ∈ R}›
    exact ⟨v, hv⟩
  obtain ⟨xStar, hxStar, _⟩ := existsUnique_isMinOn_staticPenalizedObj G R hR F D f₀ hlam hu hconv
  have hxeq : xStar = stackModel {v : V // v ∈ R} xTildeStar :=
    theorem1_static_consensus G R hconn hcard hu hconv (fun i y ↦ (hsmooth i).hasFDerivAt y)
      hxTilde hlam_ge hxStar
  rw [hxeq] at hxStar
  obtain ⟨k₀, ⟨hk₀_prop, _, hsub⟩, _⟩ := theorem2_static_convergence G R hu hL hconv hsmooth
    hgrad_local hmeas_gradF hInt_gradF hInt_var hvar hlam heps heta halphaO hxStar hmeas_x hmeas_ξ
    hdist hindep hx0_L2 hsReg hsReg_anti hsByz hstep
  exact ⟨k₀, ⟨hk₀_prop, hsub⟩, fun k₁ h1 ↦ eq_of_thresholdK0 h1.1 hk₀_prop⟩

/-- **Theorem 3, small-penalty regime** (Eq. (13)): under the hypotheses of Theorem 2 and an
optimizer-gap bound `‖xStar - stackModel _ xTildeStar‖ ^ 2 ≤ delta3`, for all `k ≥ k₀` the
expected squared distance to `stackModel _ xTildeStar` is bounded by
`2 * Δ₁ / (k + 1) + 2 * alphaOver * Δ₂ + 2 * delta3`. -/
theorem theorem3_static_small_lambda
    {V Ω Ξ : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace Ω] [MeasurableSpace Ξ] {p : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset V) [Nonempty {v : V // v ∈ R}]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : {v : V // v ∈ R} → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
    {F : EuclideanSpace ℝ (Fin p) → Ξ → ℝ} {f₀ : EuclideanSpace ℝ (Fin p) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin p) → Ξ → EuclideanSpace ℝ (Fin p)}
    {gradF0 : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {gradLocal : {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {u L delta : {v : V // v ∈ R} → ℝ}
    (hu : ∀ i, 0 < u i) (hL : ∀ i, 0 < L i)
    (hconv : ∀ i, StrongConvexOn Set.univ (u i) (localObj F (D i) f₀))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (localObj F (D i) f₀) (gradLocal i))
    (hgrad_local : ∀ i y, gradLocal i y = (∫ ξ, gradF y ξ ∂(D i)) + gradF0 y)
    (hmeas_gradF : StronglyMeasurable (Function.uncurry gradF))
    (hInt_gradF : ∀ i y, Integrable (fun ξ ↦ gradF y ξ) (D i))
    (hInt_var : ∀ i y,
      Integrable (fun ξ ↦ ‖gradF y ξ - ∫ ξ', gradF y ξ' ∂(D i)‖ ^ 2) (D i))
    (hvar : ∀ i y,
      ∫ ξ, ‖gradF y ξ - ∫ ξ', gradF y ξ' ∂(D i)‖ ^ 2 ∂(D i) ≤ (delta i) ^ 2)
    {lam eps alphaOver delta3 : ℝ}
    (hlam : 0 ≤ lam) (heps : 0 < eps) (heta : 0 < stepEta u L eps)
    (halphaO : 1 / stepEta u L eps < alphaOver)
    {xStar : PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    {xTildeStar : EuclideanSpace ℝ (Fin p)}
    (hxStar : IsMinOn (staticPenalizedObj G R F D f₀ lam) Set.univ xStar)
    (hgap : ‖xStar - stackModel {v : V // v ∈ R} xTildeStar‖ ^ 2 ≤ delta3)
    {x : ℕ → Ω → PiLp 2 fun _ : {v : V // v ∈ R} ↦ EuclideanSpace ℝ (Fin p)}
    {ξ : ℕ → Ω → {v : V // v ∈ R} → Ξ}
    {z : ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∉ R} → EuclideanSpace ℝ (Fin p)}
    {sReg : ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∈ R} → EuclideanSpace ℝ (Fin p)}
    {sByz : ℕ → Ω → {v : V // v ∈ R} → {v : V // v ∉ R} → EuclideanSpace ℝ (Fin p)}
    (hmeas_x : ∀ k, AEMeasurable (x k) μ)
    (hmeas_ξ : ∀ k i, AEMeasurable (fun ω ↦ ξ k ω i) μ)
    (hdist : ∀ k i, μ.map (fun ω ↦ ξ k ω i) = D i)
    (hindep : ∀ k i, (fun ω ↦ x k ω i) ⟂ᵢ[μ] (fun ω ↦ ξ k ω i))
    (hx0_L2 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 2) μ)
    (hsReg : ∀ k ω i j, G.Adj i.1 j.1 → IsSignVec (x k ω i - x k ω j) (sReg k ω i j))
    (hsReg_anti : ∀ k ω i j, G.Adj i.1 j.1 → sReg k ω j i = -sReg k ω i j)
    (hsByz : ∀ k ω i j, G.Adj i.1 j.1 → IsSignVec (x k ω i - z k ω i j) (sByz k ω i j))
    (hstep : ∀ k ω i,
      x (k + 1) ω i = x k ω i - stepSize (stepAlphaUnder u L) alphaOver k •
        (gradF (x k ω i) (ξ k ω i) +
          lam • ∑ j ∈ regNeighbors G R i, sReg k ω i j +
          lam • ∑ j ∈ byzNeighbors G R i, sByz k ω i j +
          gradF0 (x k ω i))) :
    ∃! k₀ : ℕ,
      (alphaOver / ((k₀ : ℝ) + 1) ≤ stepAlphaUnder u L ∧
        ∀ k < k₀, stepAlphaUnder u L < alphaOver / ((k : ℝ) + 1)) ∧
      ∀ k, k₀ ≤ k →
        ∫ ω, ‖x (k + 1) ω - stackModel {v : V // v ∈ R} xTildeStar‖ ^ 2 ∂μ ≤
          2 * convergenceDelta1 alphaOver (stepEta u L eps) (staticDelta0 G R p lam delta) k₀
            (∫ ω, ‖x k₀ ω - xStar‖ ^ 2 ∂μ) / ((k : ℝ) + 1) +
            2 * alphaOver * staticDelta2 G R p lam eps + 2 * delta3 := by
  have hαO_pos : 0 < alphaOver := lt_trans (one_div_pos.mpr heta) halphaO
  have hall_L2 := (static_L2_integrable_and_recurrence G R hu hL hconv hsmooth hgrad_local
    hmeas_gradF hInt_gradF hInt_var hvar hlam heps hαO_pos hxStar hmeas_x hmeas_ξ hdist hindep
    hx0_L2 hsReg hsReg_anti hsByz hstep).1
  obtain ⟨k₀, ⟨hk₀_prop, _, hsub⟩, _⟩ := theorem2_static_convergence G R hu hL hconv hsmooth
    hgrad_local hmeas_gradF hInt_gradF hInt_var hvar hlam heps heta halphaO hxStar hmeas_x hmeas_ξ
    hdist hindep hx0_L2 hsReg hsReg_anti hsByz hstep
  refine ⟨k₀, ⟨hk₀_prop, fun k hk ↦ ?_⟩, fun k₁ h1 ↦ eq_of_thresholdK0 h1.1 hk₀_prop⟩
  have hsplit : (fun ω ↦ ‖x (k + 1) ω - stackModel {v : V // v ∈ R} xTildeStar‖ ^ 2) =
      fun ω ↦ ‖(x (k + 1) ω - xStar) + (xStar - stackModel {v : V // v ∈ R} xTildeStar)‖ ^ 2 := by
    ext ω
    rw [sub_add_sub_cancel]
  rw [hsplit]
  have hadd := (integrable_norm_sq_add_le
    (f := fun ω ↦ x (k + 1) ω - xStar)
    (g := fun _ ↦ xStar - stackModel {v : V // v ∈ R} xTildeStar)
    ((hmeas_x (k + 1)).aestronglyMeasurable.sub aestronglyMeasurable_const)
    aestronglyMeasurable_const (hall_L2 (k + 1)) (integrable_const _)).2
  rw [integral_const, probReal_univ, one_smul] at hadd
  have hsubk := hsub k hk
  have hmul_div :
      2 * (convergenceDelta1 alphaOver (stepEta u L eps) (staticDelta0 G R p lam delta) k₀
        (∫ ω, ‖x k₀ ω - xStar‖ ^ 2 ∂μ) / ((k : ℝ) + 1)) =
      2 * convergenceDelta1 alphaOver (stepEta u L eps) (staticDelta0 G R p lam delta) k₀
        (∫ ω, ‖x k₀ ω - xStar‖ ^ 2 ∂μ) / ((k : ℝ) + 1) := by ring
  linarith

end StaticTheorem3

end Papers.arxiv_2005_06276
