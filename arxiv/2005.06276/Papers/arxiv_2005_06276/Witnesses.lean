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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2005_06276.Defs

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2005_06276.Consensus
import Papers.arxiv_2005_06276.Recurrence
import Papers.arxiv_2005_06276.StaticConvergence
import Papers.arxiv_2005_06276.TimeVaryingConvergence
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Statement Discrepancy Counterexample and Joint Intended-Domain Witness

Formal verification of two concrete scenarios for Peng, Li, and Ling (`arXiv:2005.06276`) under
standard Lean axioms:

1. **Statement Discrepancy 1 Counterexample**: A 2-agent Byzantine-free deterministic quadratic
   instance showing that the unconstrained `sign(0) ∈ [-1, 1]` choice in Section 2.1 breaks Step 2
   TV subgradient monotonicity (Eq. (B.14) equals `-2 < 0`) and refutes both Theorem 2 (Eq. (11))
   and Theorem 3 (Eq. (12)) when `sign(0) = 1`.
2. **Joint Non-Vacuity Witness for Theorems 1–6**: A 3-agent (`2` regular, `1` Byzantine),
   2-dimensional, non-i.i.d., positive-variance stochastic optimization problem with a 2-periodic
   temporarily disconnected time-varying network and same-value Byzantine attack, jointly
   instantiating Theorems 1–6.

## Source correspondence

From `desto-journal-submitted-revised-1013-black.tex` (`arXiv:2005.06276`, updated 2020-12-17):

* Section 2.1 (`sign(0) ∈ [-1, 1]`), Appendix B (Eq. (B.14)), Theorems 2–3:
  `erratum1_step2_monotonicity_fails`, `erratum1_theorem2_and_theorem3_fail`.
* Sections 3.1–3.2 (Theorems 1–6) and Remark 1 (ii): `joint_intended_domain_witness_static`,
  `joint_intended_domain_witness_timeVarying`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2005_06276

/-! ### Part 1: Note 1 Counterexample (`sign(0) = 1` in Static Theorems 2 and 3) -/

section Erratum1Counterexample

/-- Complete 2-agent communication graph used for the Note 1 counterexample. -/
abbrev erratumG : SimpleGraph (Fin 2) := ⊤

/-- All-regular vertex subset `{0, 1}` of `Fin 2` for the Note 1 counterexample. -/
abbrev erratumR : Finset (Fin 2) := Finset.univ

/-- Nonemptiness of the regular agent set `erratumR`. -/
scoped instance instNonemptyErratumR : Nonempty {v : Fin 2 // v ∈ erratumR} :=
  ⟨⟨0, Finset.mem_univ _⟩⟩

/-- Degenerate local data distribution `δ_()` on `PUnit` for the Note 1 counterexample. -/
def erratumD : {v : Fin 2 // v ∈ erratumR} → Measure PUnit :=
  fun _ ↦ Measure.dirac ()

/-- Deterministic quadratic local empirical loss `F(x, ()) = (1/2)‖x‖^2` on `ℝ^1`. -/
def erratumF (x : EuclideanSpace ℝ (Fin 1)) (_ : PUnit) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

/-- Zero regularization term `f₀ ≡ 0` on `ℝ^1` for the Note 1 counterexample. -/
def erratumF0 (_ : EuclideanSpace ℝ (Fin 1)) : ℝ := 0

/-- Gradient `∇F(x, ()) = x` of `erratumF` on `ℝ^1`. -/
def erratumGradF (x : EuclideanSpace ℝ (Fin 1)) (_ : PUnit) :
    EuclideanSpace ℝ (Fin 1) := x

/-- Zero regularization gradient `∇f₀ ≡ 0` on `ℝ^1` for the Note 1 counterexample. -/
def erratumGradF0 (_ : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) := 0

/-- Local expected objective gradient `∇f_i(x) = x` for the Note 1 counterexample. -/
def erratumGradLocal (_ : {v : Fin 2 // v ∈ erratumR})
    (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) := x

/-- Constant consensus vector `(-1, -1)` in the stacked regular-agent model space. -/
def erratumXConst :
    PiLp 2 fun _ : {v : Fin 2 // v ∈ erratumR} ↦ EuclideanSpace ℝ (Fin 1) :=
  stackModel {v : Fin 2 // v ∈ erratumR} (WithLp.toLp 2 fun _ ↦ (-1 : ℝ))

/-- Unit vector `(1)` in `ℝ^1` representing the symmetric choice `sign(0) = 1`. -/
def erratumSOne : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ (1 : ℝ)

private lemma erratum_localObj_eq (i : {v : Fin 2 // v ∈ erratumR})
    (x : EuclideanSpace ℝ (Fin 1)) :
    localObj erratumF (erratumD i) erratumF0 x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
  rw [localObj_def, localExpectedLoss_def]
  simp [erratumF, erratumD, erratumF0]

private lemma erratum_strongConvexOn (i : {v : Fin 2 // v ∈ erratumR}) :
    StrongConvexOn Set.univ (1 : ℝ) (localObj erratumF (erratumD i) erratumF0) := by
  have heq : localObj erratumF (erratumD i) erratumF0 =
      fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) / 2 * ‖x‖ ^ 2 :=
    funext (erratum_localObj_eq i)
  rw [heq]
  exact TauCeti.strongConvexOn_half_mul_norm_sq 1

private lemma erratum_hasLipschitzGrad (i : {v : Fin 2 // v ∈ erratumR}) :
    TauCeti.HasLipschitzGrad (1 : ℝ) (localObj erratumF (erratumD i) erratumF0)
      (erratumGradLocal i) := by
  have heq : localObj erratumF (erratumD i) erratumF0 =
      fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 / 2 := by
    ext x
    rw [erratum_localObj_eq i x]
    ring
  rw [heq]
  simpa [erratumGradLocal] using
    (TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 1)))

private lemma erratum_standing_ok :
    ((erratumG.induce (erratumR : Set (Fin 2))).Connected) ∧
    (2 ≤ Fintype.card {v : Fin 2 // v ∈ erratumR}) ∧
    (∀ i, StrongConvexOn Set.univ (1 : ℝ) (localObj erratumF (erratumD i) erratumF0)) ∧
    (∀ i, TauCeti.HasLipschitzGrad (1 : ℝ) (localObj erratumF (erratumD i) erratumF0)
      (erratumGradLocal i)) ∧
    (IsMinOn (globalObj erratumR erratumF erratumD erratumF0) Set.univ
      (0 : EuclideanSpace ℝ (Fin 1))) ∧
    (staticLambda0 erratumG erratumR (fun i ↦ erratumGradLocal i 0) ≤ (1 : ℝ)) ∧
    (IsMinOn (staticPenalizedObj erratumG erratumR erratumF erratumD erratumF0 1) Set.univ
      (0 : PiLp 2 fun _ : {v : Fin 2 // v ∈ erratumR} ↦ EuclideanSpace ℝ (Fin 1))) := by
  refine ⟨?_, ?_, erratum_strongConvexOn, erratum_hasLipschitzGrad, ?_, ?_, ?_⟩
  · rw [SimpleGraph.connected_iff]
    refine ⟨fun u v ↦ ?_, ⟨⟨0, by simp [erratumR]⟩⟩⟩
    by_cases huv : u = v
    · subst huv; exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable fun hval ↦ huv (Subtype.ext hval)
  · simp [erratumR]
  · intro x _
    change globalObj erratumR erratumF erratumD erratumF0 0 ≤
      globalObj erratumR erratumF erratumD erratumF0 x
    rw [globalObj_def, globalObj_def]
    simp only [erratum_localObj_eq, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, Finset.sum_const_zero]
    exact Finset.sum_nonneg fun _ _ ↦ by positivity
  · rw [staticLambda0_def, weightedLambda0_def]
    have hmax : maxLInfNorm (fun i ↦ erratumGradLocal i (0 : EuclideanSpace ℝ (Fin 1))) = 0 := by
      rw [maxLInfNorm_def]
      simp [erratumGradLocal]
    rw [hmax, mul_zero]
    exact zero_le_one
  · intro x _
    change staticPenalizedObj erratumG erratumR erratumF erratumD erratumF0 1 0 ≤
      staticPenalizedObj erratumG erratumR erratumF erratumD erratumF0 1 x
    rw [staticPenalizedObj_def, staticPenalizedObj_def]
    simp only [PiLp.zero_apply, erratum_localObj_eq, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, sub_self, l1Norm_zero, Finset.sum_const_zero,
      add_zero]
    exact Finset.sum_nonneg fun i _ ↦
      add_nonneg (by positivity) (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun _ _ ↦ l1Norm_nonneg _))

/-- Disproof 1 (Statement Discrepancy 1): Under an unconstrained `sign(0) ∈ [-1, 1]` choice
(picking `sign(0) = 1` symmetrically on every edge) on a connected 2-regular-agent Byzantine-free
quadratic problem at consensus `x^k = (-1, -1)`, all standing hypotheses hold while Step 2's
subgradient monotonicity inner product (Eq. (B.14)) equals `-2 < 0`. -/
theorem erratum1_step2_monotonicity_fails :
    let x : ℕ → PUnit → PiLp 2 fun _ : {v : Fin 2 // v ∈ erratumR} ↦ EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ erratumXConst
    let sReg : ℕ → PUnit → {v : Fin 2 // v ∈ erratumR} → {v : Fin 2 // v ∈ erratumR} →
        EuclideanSpace ℝ (Fin 1) := fun _ _ _ _ ↦ erratumSOne
    let sStar : {v : Fin 2 // v ∈ erratumR} → {v : Fin 2 // v ∈ erratumR} →
        EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
    let xStar : PiLp 2 fun _ : {v : Fin 2 // v ∈ erratumR} ↦ EuclideanSpace ℝ (Fin 1) := 0
    (∀ k ω i j, erratumG.Adj i.1 j.1 → IsSignVec (x k ω i - x k ω j) (sReg k ω i j)) ∧
    (∀ i j, erratumG.Adj i.1 j.1 → IsSignVec (xStar i - xStar j) (sStar i j)) ∧
    (∀ i j, erratumG.Adj i.1 j.1 → sStar j i = -sStar i j) ∧
    (∀ i, erratumGradLocal i (xStar i) +
      (1 : ℝ) • ∑ j ∈ regNeighbors erratumG erratumR i, sStar i j = 0) ∧
    (∀ k ω i, x (k + 1) ω i = x k ω i -
      stepSize (stepAlphaUnder (fun _ : {v : Fin 2 // v ∈ erratumR} ↦ (1 : ℝ)) (fun _ ↦ 1)) 4
          k •
        (erratumGradF (x k ω i) () +
          (1 : ℝ) • ∑ j ∈ regNeighbors erratumG erratumR i, sReg k ω i j +
          (1 : ℝ) • ∑ _j ∈ byzNeighbors erratumG erratumR i, (0 : EuclideanSpace ℝ (Fin 1)) +
          erratumGradF0 (x k ω i))) ∧
    ((∑ i : {v : Fin 2 // v ∈ erratumR},
      ⟪(1 : ℝ) • ∑ j ∈ regNeighbors erratumG erratumR i, sReg 0 () i j -
        (1 : ℝ) • ∑ j ∈ regNeighbors erratumG erratumR i, sStar i j,
        x 0 () i - xStar i⟫) = -2 ∧
      (∑ i : {v : Fin 2 // v ∈ erratumR},
        ⟪(1 : ℝ) • ∑ j ∈ regNeighbors erratumG erratumR i, sReg 0 () i j -
          (1 : ℝ) • ∑ j ∈ regNeighbors erratumG erratumR i, sStar i j,
          x 0 () i - xStar i⟫) < 0) := by
  intro x sReg sStar xStar
  have hreg : ∀ i : {v : Fin 2 // v ∈ erratumR},
      (∑ j ∈ regNeighbors erratumG erratumR i, erratumSOne) = erratumSOne := by
    intro i
    have hset : regNeighbors erratumG erratumR i = Finset.univ.erase i := by
      ext j
      simp only [mem_regNeighbors, Finset.mem_erase, Finset.mem_univ, and_true, erratumG,
        SimpleGraph.top_adj, ne_eq, Subtype.ext_iff]
      exact ne_comm
    have hcard1 : (regNeighbors erratumG erratumR i).card = 1 := by
      rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_coe]
      simp [erratumR]
    have hconst : ∑ _j ∈ regNeighbors erratumG erratumR i, erratumSOne =
        (regNeighbors erratumG erratumR i).card • erratumSOne := Finset.sum_const _
    rw [hconst, hcard1, one_smul]
  have hbyz_empty : ∀ i : {v : Fin 2 // v ∈ erratumR},
      byzNeighbors erratumG erratumR i = ∅ := by
    intro i
    ext j
    exact False.elim (j.2 (Finset.mem_univ _))
  refine ⟨fun k ω i j _ ↦ ?_, fun i j _ ↦ ?_, fun _ _ _ ↦ by simp [sStar], fun i ↦ ?_,
    fun k ω i ↦ ?_, ?_⟩
  · have hdiff : x k ω i - x k ω j = 0 := by
      simp [x, erratumXConst, stackModel_apply]
    rw [hdiff, isSignVec_iff]
    intro c
    rw [isScalarSign_iff]
    refine ⟨fun h ↦ by simp at h, fun h ↦ by simp at h, ?_⟩
    simp [sReg, erratumSOne]
  · rw [show xStar i - xStar j = 0 by simp [xStar], isSignVec_iff]
    intro c
    rw [isScalarSign_iff]
    refine ⟨fun h ↦ by simp at h, fun h ↦ by simp at h, ?_⟩
    simp [sStar]
  · simp [xStar, sStar, erratumGradLocal]
  · have hzero : erratumGradF (x k ω i) () +
        (1 : ℝ) • ∑ j ∈ regNeighbors erratumG erratumR i, sReg k ω i j +
        (1 : ℝ) • ∑ j ∈ byzNeighbors erratumG erratumR i, (0 : EuclideanSpace ℝ (Fin 1)) +
        erratumGradF0 (x k ω i) = 0 := by
      have hs1 : (∑ j ∈ regNeighbors erratumG erratumR i, sReg k ω i j) = erratumSOne :=
        hreg i
      rw [hs1, hbyz_empty i, Finset.sum_empty, smul_zero, add_zero, one_smul]
      ext c
      simp [x, erratumXConst, erratumGradF, erratumSOne, erratumGradF0, stackModel_apply]
    rw [hzero, smul_zero, sub_zero]
  · have hsum : (∑ i : {v : Fin 2 // v ∈ erratumR},
        ⟪(1 : ℝ) • ∑ j ∈ regNeighbors erratumG erratumR i, sReg 0 () i j -
          (1 : ℝ) • ∑ j ∈ regNeighbors erratumG erratumR i, sStar i j,
          x 0 () i - xStar i⟫) = -2 := by
      have hterm : ∀ i : {v : Fin 2 // v ∈ erratumR},
          ⟪(1 : ℝ) • ∑ j ∈ regNeighbors erratumG erratumR i, sReg 0 () i j -
            (1 : ℝ) • ∑ j ∈ regNeighbors erratumG erratumR i, sStar i j,
            x 0 () i - xStar i⟫ = -1 := fun i ↦ by
        have hs1 : (∑ j ∈ regNeighbors erratumG erratumR i, sReg 0 () i j) = erratumSOne :=
          hreg i
        rw [hs1]
        simp only [sStar, Finset.sum_const_zero, smul_zero, sub_zero, one_smul]
        rw [PiLp.inner_apply]
        simp [x, erratumXConst, erratumSOne, xStar, stackModel_apply]
      simp_rw [hterm]
      simp [erratumR]
    exact ⟨hsum, by linarith⟩

/-- Disproof 2 (Statement Discrepancy 1): Under all standing assumptions of the static convergence
theorems with the symmetric zero-point choice `sign(0) = 1`, both the sublinear convergence bound
(Eq. (11)) and the large-penalty consensus-error bound (Eq. (12)) are false. -/
theorem erratum1_theorem2_and_theorem3_fail :
    let u : {v : Fin 2 // v ∈ erratumR} → ℝ := fun _ ↦ 1
    let L : {v : Fin 2 // v ∈ erratumR} → ℝ := fun _ ↦ 1
    let delta : {v : Fin 2 // v ∈ erratumR} → ℝ := fun _ ↦ 0
    let μ : Measure PUnit := Measure.dirac ()
    let xStar : PiLp 2 fun _ : {v : Fin 2 // v ∈ erratumR} ↦ EuclideanSpace ℝ (Fin 1) := 0
    let xTildeStar : EuclideanSpace ℝ (Fin 1) := 0
    let x : ℕ → PUnit → PiLp 2 fun _ : {v : Fin 2 // v ∈ erratumR} ↦ EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ erratumXConst
    let sReg : ℕ → PUnit → {v : Fin 2 // v ∈ erratumR} → {v : Fin 2 // v ∈ erratumR} →
        EuclideanSpace ℝ (Fin 1) := fun _ _ _ _ ↦ erratumSOne
    let sByz : ℕ → PUnit → {v : Fin 2 // v ∈ erratumR} → {v : Fin 2 // v ∉ erratumR} →
        EuclideanSpace ℝ (Fin 1) := fun _ _ _ _ ↦ 0
    let z : ℕ → PUnit → {v : Fin 2 // v ∈ erratumR} → {v : Fin 2 // v ∉ erratumR} →
        EuclideanSpace ℝ (Fin 1) := fun _ _ _ _ ↦ 0
    ((erratumG.induce (erratumR : Set (Fin 2))).Connected ∧
      2 ≤ Fintype.card {v : Fin 2 // v ∈ erratumR} ∧
      (∀ i, 0 < u i) ∧ (∀ i, 0 < L i) ∧
      (∀ i, StrongConvexOn Set.univ (u i) (localObj erratumF (erratumD i) erratumF0)) ∧
      (∀ i, TauCeti.HasLipschitzGrad (L i) (localObj erratumF (erratumD i) erratumF0)
        (erratumGradLocal i)) ∧
      (∀ i y, erratumGradLocal i y =
        (∫ ξ, erratumGradF y ξ ∂(erratumD i)) + erratumGradF0 y) ∧
      (∀ i y, ∫ ξ, ‖erratumGradF y ξ - ∫ ξ', erratumGradF y ξ' ∂(erratumD i)‖ ^ 2 ∂(erratumD i) ≤
        (delta i) ^ 2) ∧
      IsMinOn (globalObj erratumR erratumF erratumD erratumF0) Set.univ xTildeStar ∧
      staticLambda0 erratumG erratumR (fun i ↦ erratumGradLocal i xTildeStar) ≤ (1 : ℝ) ∧
      IsMinOn (staticPenalizedObj erratumG erratumR erratumF erratumD erratumF0 1) Set.univ xStar ∧
      0 < stepEta u L (1 / 2) ∧
      1 / stepEta u L (1 / 2) < (4 : ℝ) ∧
      (∀ k i, (fun ω ↦ x k ω i) ⟂ᵢ[μ] (fun _ : PUnit ↦ ())) ∧
      (∀ k ω i j, erratumG.Adj i.1 j.1 → IsSignVec (x k ω i - x k ω j) (sReg k ω i j)) ∧
      (∀ k ω i j, erratumG.Adj i.1 j.1 → IsSignVec (x k ω i - z k ω i j) (sByz k ω i j)) ∧
      (∀ k ω i, x (k + 1) ω i = x k ω i - stepSize (stepAlphaUnder u L) 4 k •
        (erratumGradF (x k ω i) () +
          (1 : ℝ) • ∑ j ∈ regNeighbors erratumG erratumR i, sReg k ω i j +
          (1 : ℝ) • ∑ j ∈ byzNeighbors erratumG erratumR i, sByz k ω i j +
          erratumGradF0 (x k ω i)))) ∧
    (¬ ∃ k₀ : ℕ,
      (4 / ((k₀ : ℝ) + 1) ≤ stepAlphaUnder u L ∧
        ∀ k < k₀, stepAlphaUnder u L < 4 / ((k : ℝ) + 1)) ∧
      ∀ k, k₀ ≤ k →
        ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
          convergenceDelta1 4 (stepEta u L (1 / 2)) (staticDelta0 erratumG erratumR 1 1 delta) k₀
            (∫ ω, ‖x k₀ ω - xStar‖ ^ 2 ∂μ) / ((k : ℝ) + 1) +
            4 * staticDelta2 erratumG erratumR 1 1 (1 / 2)) ∧
    (¬ ∃ k₀ : ℕ,
      (4 / ((k₀ : ℝ) + 1) ≤ stepAlphaUnder u L ∧
        ∀ k < k₀, stepAlphaUnder u L < 4 / ((k : ℝ) + 1)) ∧
      ∀ k, k₀ ≤ k →
        ∫ ω, ‖x (k + 1) ω - stackModel {v : Fin 2 // v ∈ erratumR} xTildeStar‖ ^ 2 ∂μ ≤
          convergenceDelta1 4 (stepEta u L (1 / 2)) (staticDelta0 erratumG erratumR 1 1 delta) k₀
            (∫ ω, ‖x k₀ ω - stackModel {v : Fin 2 // v ∈ erratumR} xTildeStar‖ ^ 2 ∂μ) /
              ((k : ℝ) + 1) +
            4 * staticDelta2 erratumG erratumR 1 1 (1 / 2)) := by
  intro u L delta μ xStar xTildeStar x sReg sByz z
  have hst := erratum_standing_ok
  have heta : stepEta u L (1 / 2) = 1 / 2 := by
    rw [stepEta_def]
    have hinf : (Finset.univ.inf' Finset.univ_nonempty fun i : {v : Fin 2 // v ∈ erratumR} ↦
        2 * u i * L i / (u i + L i)) = 1 := by
      have hconst : (fun i : {v : Fin 2 // v ∈ erratumR} ↦ 2 * u i * L i / (u i + L i)) =
          fun _ ↦ (1 : ℝ) := by
        ext i; dsimp [u, L]; norm_num
      rw [hconst, Finset.inf'_const]
    rw [hinf]
    norm_num
  have hmono := erratum1_step2_monotonicity_fails
  have hD2 : staticDelta2 erratumG erratumR 1 1 (1 / 2) = 0 := by
    rw [staticDelta2_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hempty : byzNeighbors erratumG erratumR i = ∅ := by
      ext j; exact False.elim (j.2 (Finset.mem_univ _))
    simp [hempty]
  have hnorm_x : ∫ ω, ‖erratumXConst - xStar‖ ^ 2 ∂μ = 2 := by
    rw [integral_const, probReal_univ, one_smul, norm_sq_piLp_eq_sum]
    have hterm : ∀ i : {v : Fin 2 // v ∈ erratumR},
        ‖erratumXConst i - xStar i‖ ^ 2 = 1 := fun i ↦ by
      simp only [xStar, PiLp.zero_apply, sub_zero, euclidean_norm_sq_eq_sum]
      simp [erratumXConst, stackModel_apply]
    simp_rw [hterm]
    simp [erratumR]
  have hstack0 : stackModel {v : Fin 2 // v ∈ erratumR} xTildeStar = xStar := by
    ext i c; simp [xTildeStar, xStar, stackModel_apply]
  have hneg : ¬ ∃ k₀ : ℕ,
      (4 / ((k₀ : ℝ) + 1) ≤ stepAlphaUnder u L ∧
        ∀ k < k₀, stepAlphaUnder u L < 4 / ((k : ℝ) + 1)) ∧
      ∀ k, k₀ ≤ k →
        ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
          convergenceDelta1 4 (stepEta u L (1 / 2)) (staticDelta0 erratumG erratumR 1 1 delta) k₀
            (∫ ω, ‖x k₀ ω - xStar‖ ^ 2 ∂μ) / ((k : ℝ) + 1) +
            4 * staticDelta2 erratumG erratumR 1 1 (1 / 2) := by
    rintro ⟨k₀, _, hbound⟩
    set C : ℝ := convergenceDelta1 4 (stepEta u L (1 / 2))
      (staticDelta0 erratumG erratumR 1 1 delta) k₀ (∫ ω, ‖x k₀ ω - xStar‖ ^ 2 ∂μ)
    let k : ℕ := max k₀ (Nat.ceil C)
    have hk := hbound k (le_max_left _ _)
    rw [hD2, mul_zero, add_zero] at hk
    have hCk : C ≤ (k : ℝ) := (Nat.le_ceil C).trans (by exact_mod_cast le_max_right k₀ (Nat.ceil C))
    have hdiv : C / ((k : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr (by linarith)
    have hlhs : ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ = 2 := hnorm_x
    linarith
  refine ⟨⟨hst.1, hst.2.1, fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, hst.2.2.1, hst.2.2.2.1,
    fun i y ↦ by simp [erratumD, erratumGradLocal, erratumGradF, erratumGradF0],
    fun i y ↦ by simp [erratumD, erratumGradF, delta],
    hst.2.2.2.2.1, hst.2.2.2.2.2.1, hst.2.2.2.2.2.2,
    by rw [heta]; norm_num, by rw [heta]; norm_num,
    fun k i ↦ indepFun_const_right _ (),
    hmono.1, fun k ω i j _ ↦ False.elim (j.2 (Finset.mem_univ _)),
    fun k ω i ↦ by
      have hs := hmono.2.2.2.2.1 k ω i
      have hbyz0 : (∑ j ∈ byzNeighbors erratumG erratumR i, sByz k ω i j) =
          ∑ j ∈ byzNeighbors erratumG erratumR i, (0 : EuclideanSpace ℝ (Fin 1)) :=
        Finset.sum_congr rfl fun j _ ↦ rfl
      simpa only [hbyz0] using hs⟩, hneg, ?_⟩
  simpa only [hstack0] using hneg

end Erratum1Counterexample

/-! ### Part 2: Joint Intended-Domain Non-Vacuity Witness (Theorems 1–6) -/

section JointIntendedDomainWitness

/-- Regular agent subset `{0, 1}` of `Fin 3` in the 3-agent witness system. -/
abbrev witnessR : Finset (Fin 3) := {0, 1}

/-- Regular agent `0` in `witnessR`. -/
abbrev reg0 : {v : Fin 3 // v ∈ witnessR} := ⟨0, by simp [witnessR]⟩

/-- Regular agent `1` in `witnessR`. -/
abbrev reg1 : {v : Fin 3 // v ∈ witnessR} := ⟨1, by simp [witnessR]⟩

/-- Byzantine agent `2` outside `witnessR`. -/
abbrev byz2 : {v : Fin 3 // v ∉ witnessR} := ⟨2, by simp [witnessR]⟩

/-- Nonemptiness of the regular agent set `witnessR`. -/
scoped instance instNonemptyWitnessR : Nonempty {v : Fin 3 // v ∈ witnessR} :=
  ⟨reg0⟩

/-- Infinite sample trajectory space `(k, i) ↦ ξ_i^k ∈ Fin 4` for the 3-agent witness. -/
abbrev witnessΩ : Type := ℕ → {v : Fin 3 // v ∈ witnessR} → Fin 4

private lemma card_witnessR : Fintype.card {v : Fin 3 // v ∈ witnessR} = 2 := by
  rw [Fintype.card_coe]; decide

private lemma reg_cases (i : {v : Fin 3 // v ∈ witnessR}) : i = reg0 ∨ i = reg1 := by
  rcases i with ⟨v, hv⟩
  fin_cases v
  · left; rfl
  · right; rfl
  · simp [witnessR] at hv

private lemma reg0_ne_reg1 : reg0 ≠ reg1 := by decide

private lemma walk_eq_of_adj_eq {α β : Type*} {H : SimpleGraph α} {x : α → β}
    (hx : ∀ i j, H.Adj i j → x i = x j) {i j : α} (p : H.Walk i j) : x i = x j := by
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hx _ _ hadj).trans ih

/-- Complete 3-agent graph used for static witnesses and even steps of `witnessGSeq`. -/
abbrev witnessGStatic : SimpleGraph (Fin 3) := ⊤

/-- Star graph centered at Byzantine node `2`, leaving the regular subgraph disconnected. -/
def witnessGOdd : SimpleGraph (Fin 3) where
  Adj u v := (u = 2 ∧ v ≠ 2) ∨ (v = 2 ∧ u ≠ 2)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h2 h1⟩

/-- Decidable adjacency instance for `witnessGOdd`. -/
@[instance_reducible]
scoped instance instDecWitnessGOddAdj : DecidableRel witnessGOdd.Adj :=
  fun u v ↦ decidable_of_iff ((u = 2 ∧ v ≠ 2) ∨ (v = 2 ∧ u ≠ 2)) (by rfl : _ ↔ witnessGOdd.Adj u v)

private lemma witnessGStatic_ne_GOdd : witnessGStatic ≠ witnessGOdd := by
  intro h
  have hadj : witnessGStatic.Adj 0 1 := by decide
  rw [h] at hadj
  change ((0 : Fin 3) = 2 ∧ (1 : Fin 3) ≠ 2) ∨ ((1 : Fin 3) = 2 ∧ (0 : Fin 3) ≠ 2) at hadj
  rcases hadj with ⟨h0, _⟩ | ⟨h1, _⟩
  · simp at h0
  · simp at h1

/-- Two-periodic graph sequence alternating between `witnessGStatic` (even) and `witnessGOdd`
(odd). -/
def witnessGSeq : ℕ → Unit → SimpleGraph (Fin 3) :=
  fun k _ ↦ if Even k then witnessGStatic else witnessGOdd

/-- Decidable adjacency instance for `witnessGSeq`. -/
@[instance_reducible]
scoped instance instDecWitnessGSeqAdj (k : ℕ) (ωG : Unit) :
    DecidableRel (witnessGSeq k ωG).Adj :=
  fun u v ↦ decidable_of_iff
    (if Even k then witnessGStatic.Adj u v else witnessGOdd.Adj u v)
    (by dsimp [witnessGSeq]; split_ifs <;> rfl)

/-- Limiting random graph map sending `true` to `witnessGStatic` and `false` to `witnessGOdd`. -/
def witnessGBar : Bool → SimpleGraph (Fin 3) :=
  fun b ↦ if b then witnessGStatic else witnessGOdd

/-- Decidable adjacency instance for `witnessGBar`. -/
@[instance_reducible]
scoped instance instDecWitnessGBarAdj (b : Bool) : DecidableRel (witnessGBar b).Adj :=
  fun u v ↦ decidable_of_iff
    (if b then witnessGStatic.Adj u v else witnessGOdd.Adj u v)
    (by dsimp [witnessGBar]; cases b <;> rfl)

/-- Four sample vectors `(±1, ±1)` in `ℝ^2` indexed by `Fin 4`. -/
def witnessBVec : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1, 1]
  | 1 => WithLp.toLp 2 ![1, -1]
  | 2 => WithLp.toLp 2 ![-1, 1]
  | 3 => WithLp.toLp 2 ![-1, -1]

/-- Agent-wise mean shift vector `(1, 0)` for `reg0` and `(-1, 0)` for `reg1`. -/
def witnessMeanB : {v : Fin 3 // v ∈ witnessR} → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ if i = reg0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![-1, 0]

/-- Non-i.i.d. uniform two-point local sample measures on `{0, 1}` (`reg0`) and `{2, 3}`
(`reg1`). -/
def witnessD : {v : Fin 3 // v ∈ witnessR} → Measure (Fin 4) :=
  fun i ↦
    if i = reg0 then (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
    else (1 / 2 : ℝ≥0∞) • Measure.dirac 2 + (1 / 2 : ℝ≥0∞) • Measure.dirac 3

/-- Probability-measure instance for each regular agent's sample distribution `witnessD i`. -/
scoped instance instIsProbWitnessD (i : {v : Fin 3 // v ∈ witnessR}) :
    IsProbabilityMeasure (witnessD i) := by
  constructor
  dsimp only [witnessD]
  split_ifs
  all_goals
    rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply, Measure.dirac_apply,
      smul_eq_mul, smul_eq_mul]
    simp only [Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, mul_one]
    simpa only [one_div] using ENNReal.inv_two_add_inv_two

private lemma witnessD_ne : witnessD reg0 ≠ witnessD reg1 := by
  intro h
  have heval := congrArg (fun ν : Measure (Fin 4) ↦ ν {0}) h
  simp only [witnessD, ↓reduceIte, add_apply, smul_apply,
    Measure.dirac_apply, smul_eq_mul, Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply]
    at heval
  have h1 : ((1 / 2 : ℝ≥0∞) * 1 + (1 / 2 : ℝ≥0∞) * 0) = 0 := by
    simp [Set.indicator] at heval
  norm_num at h1

/-- Stochastic local empirical loss `F(x, ξ) = (1/2)‖x‖^2 - ⟪b_ξ, x⟫` on `ℝ^2`. -/
def witnessF (x : EuclideanSpace ℝ (Fin 2)) (ξ : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2 - ⟪witnessBVec ξ, x⟫

/-- Quadratic regularization term `f₀(x) = (1/2)‖x‖^2` on `ℝ^2` for the witness system. -/
def witnessF0 (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

/-- Stochastic gradient `∇F(x, ξ) = x - b_ξ` on `ℝ^2`. -/
def witnessGradF (x : EuclideanSpace ℝ (Fin 2)) (ξ : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  x - witnessBVec ξ

/-- Gradient `∇f₀(x) = x` of the witness regularization term `witnessF0`. -/
def witnessGradF0 (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := x

/-- Expected local empirical loss gradient `x - witnessMeanB i` for regular agent `i`. -/
def witnessMeanGrad (i : {v : Fin 3 // v ∈ witnessR}) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  x - witnessMeanB i

/-- Full expected local objective gradient `2 • x - witnessMeanB i` for regular agent `i`. -/
def witnessGradLocal (i : {v : Fin 3 // v ∈ witnessR}) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (2 : ℝ) • x - witnessMeanB i

private lemma integral_witnessD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : Fin 4 → E) (i : {v : Fin 3 // v ∈ witnessR}) :
    (∫ ξ, g ξ ∂(witnessD i)) =
      if i = reg0 then (1 / 2 : ℝ) • g 0 + (1 / 2 : ℝ) • g 1
      else (1 / 2 : ℝ) • g 2 + (1 / 2 : ℝ) • g 3 := by
  have hf : ∀ a : Fin 4, Integrable g ((1 / 2 : ℝ≥0∞) • Measure.dirac a) := fun a ↦
    (integrable_dirac (a := a) (f := g) (by simp)).smul_measure (by norm_num)
  dsimp only [witnessD]
  split_ifs
  · rw [integral_add_measure (hf 0) (hf 1), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp
  · rw [integral_add_measure (hf 2) (hf 3), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp

private lemma witness_meanGrad_eq (i : {v : Fin 3 // v ∈ witnessR})
    (x : EuclideanSpace ℝ (Fin 2)) :
    witnessMeanGrad i x = ∫ ξ, witnessGradF x ξ ∂(witnessD i) := by
  rw [integral_witnessD]
  rcases reg_cases i with rfl | rfl
  · simp only [↓reduceIte, witnessMeanGrad, witnessMeanB, witnessGradF]
    ext c
    fin_cases c <;> simp [witnessBVec] <;> ring
  · simp only [reg0_ne_reg1.symm, ↓reduceIte, witnessMeanGrad, witnessMeanB, witnessGradF]
    ext c
    fin_cases c <;> simp [witnessBVec] <;> ring

private lemma witness_localObj_eq (i : {v : Fin 3 // v ∈ witnessR})
    (x : EuclideanSpace ℝ (Fin 2)) :
    localObj witnessF (witnessD i) witnessF0 x = ‖x‖ ^ 2 - ⟪witnessMeanB i, x⟫ := by
  rw [localObj_def, localExpectedLoss_def, integral_witnessD]
  rcases reg_cases i with rfl | rfl
  · simp only [↓reduceIte, witnessF, witnessF0, witnessMeanB]
    have hb : (1 / 2 : ℝ) * ⟪witnessBVec 0, x⟫ + (1 / 2 : ℝ) * ⟪witnessBVec 1, x⟫ =
        ⟪WithLp.toLp 2 ![1, 0], x⟫ := by
      rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp [witnessBVec]; ring
    rw [smul_eq_mul, smul_eq_mul]
    linarith
  · simp only [reg0_ne_reg1.symm, ↓reduceIte, witnessF, witnessF0, witnessMeanB]
    have hb : (1 / 2 : ℝ) * ⟪witnessBVec 2, x⟫ + (1 / 2 : ℝ) * ⟪witnessBVec 3, x⟫ =
        ⟪WithLp.toLp 2 ![-1, 0], x⟫ := by
      rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp [witnessBVec]; ring
    rw [smul_eq_mul, smul_eq_mul]
    linarith

private lemma witness_strongConvexOn (i : {v : Fin 3 // v ∈ witnessR}) :
    StrongConvexOn Set.univ (2 : ℝ) (localObj witnessF (witnessD i) witnessF0) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      localObj witnessF (witnessD i) witnessF0 x - (2 : ℝ) / 2 * ‖x‖ ^ 2) =
      fun x ↦ -⟪witnessMeanB i, x⟫ := by
    ext x
    rw [witness_localObj_eq i x]
    ring
  rw [heq]
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ le_of_eq ?_⟩
  dsimp only
  rw [inner_add_right, inner_smul_right, inner_smul_right, smul_eq_mul, smul_eq_mul]
  ring

private lemma witness_hasLipschitzGrad (i : {v : Fin 3 // v ∈ witnessR}) :
    TauCeti.HasLipschitzGrad (2 : ℝ) (localObj witnessF (witnessD i) witnessF0)
      (witnessGradLocal i) := by
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have heq : localObj witnessF (witnessD i) witnessF0 =
        fun z ↦ (2 : ℝ) * (‖z‖ ^ 2 / 2) - ⟪witnessMeanB i, z⟫ := by
      ext z; rw [witness_localObj_eq i z]; ring
    rw [heq]
    have hd1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2 / 2) (innerSL ℝ x) x :=
      (TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 2))).hasFDerivAt x
    have hd2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ⟪witnessMeanB i, z⟫)
        (innerSL ℝ (witnessMeanB i)) x :=
      (innerSL ℝ (witnessMeanB i)).hasFDerivAt
    have hd := (hd1.const_smul (2 : ℝ)).sub hd2
    have hmap : ((2 : ℝ) • innerSL ℝ x - innerSL ℝ (witnessMeanB i)) =
        innerSL ℝ (witnessGradLocal i x) := by
      ext v
      simp [witnessGradLocal, innerSL_apply_apply]
    rwa [hmap] at hd
  · have hsub : witnessGradLocal i x - witnessGradLocal i y = (2 : ℝ) • (x - y) := by
      simp only [witnessGradLocal]; module
    rw [hsub, norm_smul, Real.norm_of_nonneg zero_le_two]

private lemma witness_grad_var (i : {v : Fin 3 // v ∈ witnessR})
    (y : EuclideanSpace ℝ (Fin 2)) :
    (∫ ξ, ‖witnessGradF y ξ - witnessMeanGrad i y‖ ^ 2 ∂(witnessD i)) = 1 := by
  rw [integral_witnessD]
  have hnorm : ∀ a b : EuclideanSpace ℝ (Fin 2),
      ‖(y - a) - (y - b)‖ ^ 2 = ‖b - a‖ ^ 2 := fun a b ↦ by
    congr 1; abel_nf
  rcases reg_cases i with rfl | rfl
  · simp only [↓reduceIte, witnessGradF, witnessMeanGrad, witnessMeanB, smul_eq_mul]
    rw [hnorm, hnorm, euclidean_norm_sq_eq_sum, euclidean_norm_sq_eq_sum,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [witnessBVec]; norm_num
  · simp only [reg0_ne_reg1.symm, ↓reduceIte, witnessGradF, witnessMeanGrad, witnessMeanB,
      smul_eq_mul]
    rw [hnorm, hnorm, euclidean_norm_sq_eq_sum, euclidean_norm_sq_eq_sum,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp [witnessBVec]; norm_num

private lemma witness_globalObj_eq (x : EuclideanSpace ℝ (Fin 2)) :
    globalObj witnessR witnessF witnessD witnessF0 x = 2 * ‖x‖ ^ 2 := by
  rw [globalObj_def, show (Finset.univ : Finset {v : Fin 3 // v ∈ witnessR}) = {reg0, reg1} by
    ext i; rcases reg_cases i with rfl | rfl <;> simp]
  rw [Finset.sum_pair reg0_ne_reg1, witness_localObj_eq reg0 x, witness_localObj_eq reg1 x]
  have hcancel : ⟪witnessMeanB reg0, x⟫ + ⟪witnessMeanB reg1, x⟫ = 0 := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [witnessMeanB, reg0_ne_reg1.symm]
  linarith

private lemma witness_isMinOn_globalObj :
    IsMinOn (globalObj witnessR witnessF witnessD witnessF0) Set.univ
      (0 : EuclideanSpace ℝ (Fin 2)) := by
  intro x _
  change globalObj witnessR witnessF witnessD witnessF0 0 ≤
    globalObj witnessR witnessF witnessD witnessF0 x
  rw [witness_globalObj_eq, witness_globalObj_eq]
  simp

private lemma witness_minPosSingularValue_rank1
    (H : SimpleGraph {v : Fin 3 // v ∈ witnessR}) [DecidableRel H.Adj]
    (hconn : H.Connected) (w : OrientedEdge H → ℝ) (hw : ∀ e, 0 < w e)
    (e0 : OrientedEdge H) (hcard_e : Fintype.card (OrientedEdge H) = 1) :
    minPosSingularValue (weightedIncidenceMatrix H w) = w e0 * Real.sqrt 2 := by
  let A := weightedIncidenceMatrix H w
  have hrank : Module.finrank ℝ (LinearMap.range A.toEuclideanLin) = 1 := by
    have hspec := (weightedIncidenceMatrix_ker_transpose_and_range H hconn
      (by rw [card_witnessR]) w hw).2.1
    rw [card_witnessR] at hspec
    exact hspec
  have hm := (minPosSingularValue_pos_of_range_pos A (by omega)).2.1
  rw [hm, hrank, Nat.sub_self]
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (OrientedEdge H)) = 1 := by
    rw [finrank_euclideanSpace, hcard_e]
  let x1 : EuclideanSpace ℝ (OrientedEdge H) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hx1_norm : ‖x1‖ = 1 := by
    have hsq : ‖x1‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [x1, hcard_e]
    nlinarith [norm_nonneg x1]
  have hsv := LinearMap.singularValues_eq_single_of_finrank_eq_one A.toEuclideanLin hE hx1_norm
  rw [hsv, Finsupp.single_eq_same]
  have huniq : ∀ e : OrientedEdge H, e = e0 := by
    have hsub : Subsingleton (OrientedEdge H) := Fintype.card_le_one_iff_subsingleton.mp hcard_e.le
    exact fun e ↦ Subsingleton.elim e e0
  have hAx_sq : ‖A.toEuclideanLin x1‖ ^ 2 = 2 * (w e0) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hev : ∀ i : {v : Fin 3 // v ∈ witnessR},
        A.toEuclideanLin x1 i =
          if i = e0.1.1 then w e0 else if i = e0.1.2 then -w e0 else 0 := fun i ↦ by
      change (Matrix.mulVec (weightedIncidenceMatrix H w) (WithLp.ofLp x1)) i = _
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single e0 (fun e _ hne ↦ absurd (huniq e) hne)
        (fun hnot ↦ absurd (Finset.mem_univ e0) hnot)]
      simp only [weightedIncidenceMatrix_apply, x1, mul_one]
      by_cases h1 : i = e0.1.1
      · simp [h1]
      · by_cases h2 : i = e0.1.2 <;> simp [h1, h2]
    simp_rw [hev]
    have hsum : (∑ i : {v : Fin 3 // v ∈ witnessR},
        ‖if i = e0.1.1 then w e0 else if i = e0.1.2 then -w e0 else 0‖ ^ 2) =
        2 * (w e0) ^ 2 := by
      have huniv : ({e0.1.1, e0.1.2} : Finset {v : Fin 3 // v ∈ witnessR}) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Finset.card_pair (ne_of_lt e0.2.1), card_witnessR])
      rw [← huniv, Finset.sum_pair (ne_of_lt e0.2.1)]
      simp [ne_of_gt e0.2.1, Real.norm_eq_abs, sq_abs]
      ring
    simpa [Real.rpow_two] using hsum
  have hnorm_eq : ‖A.toEuclideanLin x1‖ = w e0 * Real.sqrt 2 := by
    have hsq : ‖A.toEuclideanLin x1‖ ^ 2 = (w e0 * Real.sqrt 2) ^ 2 := by
      rw [hAx_sq, mul_pow, Real.sq_sqrt zero_le_two]; ring
    have hrhs : 0 ≤ w e0 * Real.sqrt 2 := mul_nonneg (hw e0).le (Real.sqrt_nonneg _)
    nlinarith [norm_nonneg (A.toEuclideanLin x1)]
  exact hnorm_eq

private lemma minPosSingularValue_congr_inst {m n : Type*}
    {fm₁ fm₂ : Fintype m} {fn₁ fn₂ : Fintype n} {d₁ d₂ : DecidableEq n} (A : Matrix m n ℝ) :
    @minPosSingularValue m n fm₁ fn₁ d₁ A = @minPosSingularValue m n fm₂ fn₂ d₂ A := by
  have hm : fm₁ = fm₂ := Subsingleton.elim _ _
  have hn : fn₁ = fn₂ := Subsingleton.elim _ _
  have hd : d₁ = d₂ := funext fun a ↦ funext fun b ↦ Subsingleton.elim _ _
  subst hm hn hd; rfl

/-- Limiting regular-edge weights (`1/2` on distinct regular nodes) for `witnessGSeq`. -/
def witnessAvgWeights :
    {v : Fin 3 // v ∈ witnessR} → {v : Fin 3 // v ∈ witnessR} → ℝ :=
  fun i j ↦ if i = j then 0 else 1 / 2

/-- Decidable adjacency instance for the average graph `avgGraph witnessAvgWeights`. -/
@[instance_reducible]
scoped instance instDecWitnessAvgAdj : DecidableRel (avgGraph witnessAvgWeights).Adj :=
  fun i j ↦ decidable_of_iff
    (i ≠ j ∧ 0 < witnessAvgWeights i j ∧ 0 < witnessAvgWeights j i) avgGraph_adj.symm

/-- Fair Bernoulli probability measure on `Bool` governing the limiting graph `witnessGBar`. -/
def witnessMuGBar : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

/-- Probability-measure instance for the limiting graph law `witnessMuGBar`. -/
scoped instance instIsProbWitnessMuGBar : IsProbabilityMeasure witnessMuGBar := by
  constructor
  rw [witnessMuGBar, add_apply, smul_apply, smul_apply,
    Measure.dirac_apply, Measure.dirac_apply, smul_eq_mul, smul_eq_mul]
  simp only [Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, mul_one]
  simpa only [one_div] using ENNReal.inv_two_add_inv_two

private lemma witness_empirical_limit :
    IsEmpiricalGraphLimit (Measure.dirac () : Measure Unit) witnessMuGBar
      witnessGSeq witnessGBar := by
  rw [isEmpiricalGraphLimit_def]
  filter_upwards with _ω H
  have hzero : Filter.Tendsto (fun K : ℕ ↦ (1 : ℝ) / ((K : ℝ) + 1)) Filter.atTop (nhds 0) := by
    have hcomp := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
      (Filter.tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using hcomp
  by_cases hH1 : H = witnessGStatic
  · subst hH1
    have hmu : witnessMuGBar.real {b : Bool | witnessGBar b = witnessGStatic} = 1 / 2 := by
      have hset : {b : Bool | witnessGBar b = witnessGStatic} = {true} := by
        ext b; cases b <;> simp [witnessGBar, witnessGStatic_ne_GOdd.symm]
      rw [hset, measureReal_def, witnessMuGBar, add_apply, smul_apply,
        smul_apply, Measure.dirac_apply, Measure.dirac_apply]
      simp
    rw [hmu]
    have hbound : ∀ K : ℕ, ‖(∑ k ∈ Finset.range (K + 1),
        @ite ℝ (witnessGSeq k () = witnessGStatic) (Classical.propDecidable _) 1 0) /
          ((K : ℝ) + 1) - 1 / 2‖ ≤ 1 / ((K : ℝ) + 1) := by
      intro K
      have hind : ∀ n : ℕ, (∑ k ∈ Finset.range n,
          @ite ℝ (witnessGSeq k () = witnessGStatic) (Classical.propDecidable _) 1 0) =
          if Even n then (n : ℝ) / 2 else ((n : ℝ) + 1) / 2 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          by_cases hn : Even n
          · have hn1 : ¬ Even (n + 1) := Nat.not_even_iff_odd.mpr hn.add_one
            have hseq : witnessGSeq n () = witnessGStatic := by
              dsimp only [witnessGSeq]; simp [hn]
            simp only [hn, hn1, hseq, ↓reduceIte]
            push_cast; ring
          · have hn1 : Even (n + 1) :=
              Nat.even_add_one.mpr (by simpa [Nat.not_even_iff_odd] using hn)
            have hseq : witnessGSeq n () ≠ witnessGStatic := by
              dsimp only [witnessGSeq]; simp [hn, witnessGStatic_ne_GOdd.symm]
            simp only [hn, hn1, hseq, ↓reduceIte]
            push_cast; ring
      rw [hind (K + 1), Real.norm_eq_abs]
      have hpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      split_ifs
      · have hzero_eq : ((↑(K + 1) : ℝ) / 2) / ((K : ℝ) + 1) - 1 / 2 = 0 := by
          push_cast; field_simp [hpos.ne']; ring
        rw [hzero_eq, abs_zero]
        positivity
      · have hdiff : (((↑(K + 1) : ℝ) + 1) / 2) / ((K : ℝ) + 1) - 1 / 2 =
            (1 / 2) / ((K : ℝ) + 1) := by
          push_cast; field_simp [hpos.ne']; ring
        rw [hdiff, abs_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_right (by norm_num) hpos.le
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hbound hzero)
  · by_cases hH2 : H = witnessGOdd
    · subst hH2
      have hmu : witnessMuGBar.real {b : Bool | witnessGBar b = witnessGOdd} = 1 / 2 := by
        have hset : {b : Bool | witnessGBar b = witnessGOdd} = {false} := by
          ext b; cases b <;> simp [witnessGBar, witnessGStatic_ne_GOdd]
        rw [hset, measureReal_def, witnessMuGBar, add_apply, smul_apply,
          smul_apply, Measure.dirac_apply, Measure.dirac_apply]
        simp
      rw [hmu]
      have hbound : ∀ K : ℕ, ‖(∑ k ∈ Finset.range (K + 1),
          @ite ℝ (witnessGSeq k () = witnessGOdd) (Classical.propDecidable _) 1 0) /
            ((K : ℝ) + 1) - 1 / 2‖ ≤ 1 / ((K : ℝ) + 1) := by
        intro K
        have hind : ∀ n : ℕ, (∑ k ∈ Finset.range n,
            @ite ℝ (witnessGSeq k () = witnessGOdd) (Classical.propDecidable _) 1 0) =
            if Even n then (n : ℝ) / 2 else ((n : ℝ) - 1) / 2 := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ, ih]
            by_cases hn : Even n
            · have hn1 : ¬ Even (n + 1) := Nat.not_even_iff_odd.mpr hn.add_one
              have hseq : witnessGSeq n () ≠ witnessGOdd := by
                dsimp only [witnessGSeq]; simp [hn, witnessGStatic_ne_GOdd]
              simp only [hn, hn1, hseq, ↓reduceIte]
              push_cast; ring
            · have hn1 : Even (n + 1) :=
                Nat.even_add_one.mpr (by simpa [Nat.not_even_iff_odd] using hn)
              have hseq : witnessGSeq n () = witnessGOdd := by
                dsimp only [witnessGSeq]; simp [hn]
              simp only [hn, hn1, hseq, ↓reduceIte]
              push_cast; ring
        rw [hind (K + 1), Real.norm_eq_abs]
        have hpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
        split_ifs
        · have hzero_eq : ((↑(K + 1) : ℝ) / 2) / ((K : ℝ) + 1) - 1 / 2 = 0 := by
            push_cast; field_simp [hpos.ne']; ring
          rw [hzero_eq, abs_zero]
          positivity
        · have hdiff : (((↑(K + 1) : ℝ) - 1) / 2) / ((K : ℝ) + 1) - 1 / 2 =
              -(1 / 2) / ((K : ℝ) + 1) := by
            push_cast; field_simp [hpos.ne']; ring
          rw [hdiff, abs_div, abs_neg,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hpos]
          exact div_le_div_of_nonneg_right (by norm_num) hpos.le
      exact tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) hbound hzero)
    · have hmu : witnessMuGBar.real {b : Bool | witnessGBar b = H} = 0 := by
        have hset : {b : Bool | witnessGBar b = H} = ∅ := by
          ext b; cases b <;> simp [witnessGBar, Ne.symm hH1, Ne.symm hH2]
        simp [hset]
      have hzero_seq : ∀ K : ℕ, (∑ k ∈ Finset.range (K + 1),
          @ite ℝ (witnessGSeq k () = H) (Classical.propDecidable _) 1 0) / ((K : ℝ) + 1) = 0 := by
        intro K
        have hsum0 : (∑ k ∈ Finset.range (K + 1),
            @ite ℝ (witnessGSeq k () = H) (Classical.propDecidable _) 1 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hne : witnessGSeq k () ≠ H := by
            dsimp only [witnessGSeq]; split_ifs <;> exact Ne.symm ‹_›
          simp [hne]
        rw [hsum0, zero_div]
      simp_rw [hzero_seq, hmu]
      exact tendsto_const_nhds

private lemma measurable_oddSignVec {p : ℕ} :
    Measurable (oddSignVec (p := p)) := by
  rw [show (oddSignVec (p := p)) = fun v ↦ WithLp.toLp 2 fun c ↦ Real.sign (v c) from
    funext oddSignVec_def]
  have hpi : Measurable (fun (v : EuclideanSpace ℝ (Fin p)) (c : Fin p) ↦ Real.sign (v c)) := by
    rw [measurable_pi_iff]
    intro c
    have hc : Measurable (fun v : EuclideanSpace ℝ (Fin p) ↦ v c) :=
      (PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) c).measurable
    have hsign : Measurable Real.sign := by
      rw [show Real.sign = fun r : ℝ ↦ if 0 < r then (1 : ℝ) else if r < 0 then -1 else 0 from
        funext fun r ↦ by
          rcases lt_trichotomy r 0 with h | rfl | h
          · simp [h, h.not_gt, Real.sign_of_neg h]
          · simp
          · simp [h, Real.sign_of_pos h]]
      exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
        (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
          measurable_const)
    exact hsign.comp hc
  exact (WithLp.measurable_toLp 2 (Fin p → ℝ)).comp hpi

/-- Measurable trajectory map constructing iterates `x^k` from finite sample histories under
a deterministic graph sequence `Gseq` and constant same-value Byzantine attack `zByz`. -/
def witnessDetTraj (Gseq : ℕ → SimpleGraph (Fin 3)) [∀ k, DecidableRel (Gseq k).Adj]
    (αU αO lam : ℝ) (zByz : EuclideanSpace ℝ (Fin 2)) :
    ∀ k : ℕ, (Fin k → {v : Fin 3 // v ∈ witnessR} → Fin 4) →
      PiLp 2 fun _ : {v : Fin 3 // v ∈ witnessR} ↦ EuclideanSpace ℝ (Fin 2)
  | 0, _ => 0
  | k + 1, hist =>
    let prev := witnessDetTraj Gseq αU αO lam zByz k (fun t ↦ hist (Fin.castSucc t))
    WithLp.toLp 2 fun i ↦ prev i - stepSize αU αO k •
      (witnessGradF (prev i) (hist ⟨k, Nat.lt_succ_self k⟩ i) +
        lam • ∑ j ∈ regNeighbors (Gseq k) witnessR i, oddSignVec (prev i - prev j) +
        lam • ∑ _j ∈ byzNeighbors (Gseq k) witnessR i, oddSignVec (prev i - zByz) +
        witnessGradF0 (prev i))

private lemma measurable_witnessDetTraj (Gseq : ℕ → SimpleGraph (Fin 3))
    [∀ k, DecidableRel (Gseq k).Adj] (αU αO lam : ℝ) (zByz : EuclideanSpace ℝ (Fin 2)) :
    ∀ k : ℕ, Measurable (witnessDetTraj Gseq αU αO lam zByz k)
  | 0 => measurable_const
  | k + 1 => by
    have hprev : Measurable (fun hist : Fin (k + 1) → {v : Fin 3 // v ∈ witnessR} → Fin 4 ↦
        witnessDetTraj Gseq αU αO lam zByz k (fun t ↦ hist (Fin.castSucc t))) :=
      (measurable_witnessDetTraj Gseq αU αO lam zByz k).comp
        (measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (Fin.castSucc t))
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
    have hpi : Measurable (fun hist : Fin (k + 1) → {v : Fin 3 // v ∈ witnessR} → Fin 4 ↦
        witnessDetTraj Gseq αU αO lam zByz k (fun t ↦ hist (Fin.castSucc t)) i) :=
      (PiLp.continuous_apply 2 _ i).measurable.comp hprev
    have hhistk : Measurable (fun hist : Fin (k + 1) → {v : Fin 3 // v ∈ witnessR} → Fin 4 ↦
        hist ⟨k, Nat.lt_succ_self k⟩ i) :=
      (measurable_pi_apply i).comp (measurable_pi_apply (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)))
    have hgradF : Measurable (fun hist : Fin (k + 1) → {v : Fin 3 // v ∈ witnessR} → Fin 4 ↦
        witnessGradF
          (witnessDetTraj Gseq αU αO lam zByz k (fun t ↦ hist (Fin.castSucc t)) i)
          (hist ⟨k, Nat.lt_succ_self k⟩ i)) := by
      have hbvec : Measurable (fun ξ : Fin 4 ↦ witnessBVec ξ) := measurable_of_finite _
      exact hpi.sub (hbvec.comp hhistk)
    have hreg : Measurable (fun hist : Fin (k + 1) → {v : Fin 3 // v ∈ witnessR} → Fin 4 ↦
        ∑ j ∈ regNeighbors (Gseq k) witnessR i,
          oddSignVec (witnessDetTraj Gseq αU αO lam zByz k (fun t ↦ hist (Fin.castSucc t)) i -
            witnessDetTraj Gseq αU αO lam zByz k (fun t ↦ hist (Fin.castSucc t)) j)) := by
      refine Finset.measurable_fun_sum _ fun j _ ↦ measurable_oddSignVec.comp ?_
      exact hpi.sub ((PiLp.continuous_apply 2 _ j).measurable.comp hprev)
    have hbyz : Measurable (fun hist : Fin (k + 1) → {v : Fin 3 // v ∈ witnessR} → Fin 4 ↦
        ∑ _j ∈ byzNeighbors (Gseq k) witnessR i,
          oddSignVec (witnessDetTraj Gseq αU αO lam zByz k (fun t ↦ hist (Fin.castSucc t)) i -
            zByz)) :=
      Finset.measurable_fun_sum _ fun _ _ ↦ measurable_oddSignVec.comp (hpi.sub measurable_const)
    exact hpi.sub ((((hgradF.add (hreg.const_smul lam)).add (hbyz.const_smul lam)).add
      hpi).const_smul (stepSize αU αO k))

private lemma witness_prod_indep (Gseq : ℕ → SimpleGraph (Fin 3))
    [∀ k, DecidableRel (Gseq k).Adj] (αU αO lam : ℝ) (zByz : EuclideanSpace ℝ (Fin 2))
    (k : ℕ) (i : {v : Fin 3 // v ∈ witnessR}) :
    let μ : Measure witnessΩ := Measure.infinitePi fun _ ↦ Measure.infinitePi witnessD
    let x : ℕ → witnessΩ → PiLp 2 fun _ : {v : Fin 3 // v ∈ witnessR} ↦
        EuclideanSpace ℝ (Fin 2) :=
      fun n ω ↦ witnessDetTraj Gseq αU αO lam zByz n (fun (t : Fin n) ↦ ω (t : ℕ))
    AEMeasurable (x k) μ ∧
      (∀ t j, AEMeasurable (fun ω : witnessΩ ↦ ω t j) μ) ∧
      (∀ t j, μ.map (fun ω : witnessΩ ↦ ω t j) = witnessD j) ∧
      ((fun ω ↦ x k ω i) ⟂ᵢ[μ] (fun ω : witnessΩ ↦ ω k i)) := by
  intro μ x
  have hiIndep :
      iIndepFun (fun (p : ℕ × {v : Fin 3 // v ∈ witnessR}) (ω : witnessΩ) ↦ ω p.1 p.2) μ :=
    iIndepFun_uncurry_infinitePi' (fun _ j ↦ witnessD j) (fun _ _ ↦ measurable_id)
  let S : Finset (ℕ × {v : Fin 3 // v ∈ witnessR}) := (Finset.range k) ×ˢ Finset.univ
  let T : Finset (ℕ × {v : Fin 3 // v ∈ witnessR}) := {(k, i)}
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_singleton_right]
    simp [S]
  have hindST := hiIndep.indepFun_finset S T hdisj fun p ↦
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  let projFin : (S → Fin 4) → (Fin k → {v : Fin 3 // v ∈ witnessR} → Fin 4) :=
    fun f t j ↦ f ⟨(t.1, j), Finset.mem_product.mpr ⟨Finset.mem_range.mpr t.2, Finset.mem_univ j⟩⟩
  have hproj_meas : Measurable projFin :=
    measurable_pi_iff.mpr fun t ↦ measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _
  let gL : (S → Fin 4) → EuclideanSpace ℝ (Fin 2) :=
    fun f ↦ (witnessDetTraj Gseq αU αO lam zByz k (projFin f)) i
  have hgL_meas : Measurable gL :=
    (PiLp.continuous_apply 2 _ i).measurable.comp
      ((measurable_witnessDetTraj Gseq αU αO lam zByz k).comp hproj_meas)
  let gR : (T → Fin 4) → Fin 4 :=
    fun f ↦ f ⟨(k, i), Finset.mem_singleton_self _⟩
  have hgR_meas : Measurable gR := measurable_pi_apply _
  have hx_meas : Measurable (x k) :=
    (measurable_witnessDetTraj Gseq αU αO lam zByz k).comp
      (measurable_pi_iff.mpr fun (t : Fin k) ↦ measurable_pi_apply (t : ℕ))
  refine ⟨hx_meas.aemeasurable, fun t j ↦
    ((measurable_pi_apply j).comp (measurable_pi_apply t)).aemeasurable, fun t j ↦ ?_, ?_⟩
  · rw [show (fun ω : witnessΩ ↦ ω t j) = (fun v : {v : Fin 3 // v ∈ witnessR} → Fin 4 ↦ v j) ∘
        (fun ω : witnessΩ ↦ ω t) from rfl,
      ← Measure.map_map (measurable_pi_apply j) (measurable_pi_apply t),
      Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]
  · exact hindST.comp hgL_meas hgR_meas

/-- **Joint intended-domain non-vacuity witness (Static Theorems 1, 2, 3)**: on `V = Fin 3`,
`R = {0, 1}` with one Byzantine neighbor `2`, `p = 2`, non-i.i.d. positive-variance distributions
`witnessD`, `u ≡ 2`, `L ≡ 2`, `lam = 4 ≥ staticLambda0 = 1`, `eps = 1`, `alphaOver = 2`, and a
same-value Byzantine attack `z = (100, 100)`, all standing assumptions of Theorems 1, 2, and 3
hold jointly alongside the conclusions of `theorem1_static_consensus`,
`theorem2_static_convergence`, `theorem2_static_convergence_det_init`, and
`theorem3_static_large_lambda`. -/
theorem joint_intended_domain_witness_static :
    let u : {v : Fin 3 // v ∈ witnessR} → ℝ := fun _ ↦ 2
    let L : {v : Fin 3 // v ∈ witnessR} → ℝ := fun _ ↦ 2
    let delta : {v : Fin 3 // v ∈ witnessR} → ℝ := fun _ ↦ 1
    let μ : Measure witnessΩ := Measure.infinitePi fun _ ↦ Measure.infinitePi witnessD
    let zByz : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![100, 100]
    let x : ℕ → witnessΩ → PiLp 2 fun _ : {v : Fin 3 // v ∈ witnessR} ↦
        EuclideanSpace ℝ (Fin 2) :=
      fun k ω ↦ witnessDetTraj (fun _ ↦ witnessGStatic) (stepAlphaUnder u L) 2 4 zByz k
        (fun (t : Fin k) ↦ ω (t : ℕ))
    let xTildeStar : EuclideanSpace ℝ (Fin 2) := 0
    ∃ xStar : PiLp 2 fun _ : {v : Fin 3 // v ∈ witnessR} ↦ EuclideanSpace ℝ (Fin 2),
      witnessD reg0 ≠ witnessD reg1 ∧
      (∀ i, 0 < delta i) ∧
      (∀ i, 0 < (byzNeighbors witnessGStatic witnessR i).card) ∧
      0 < staticDelta2 witnessGStatic witnessR 2 4 1 ∧
      0 < staticLambda0 witnessGStatic witnessR (fun i ↦ witnessGradLocal i xTildeStar) ∧
      staticLambda0 witnessGStatic witnessR (fun i ↦ witnessGradLocal i xTildeStar) ≤ (4 : ℝ) ∧
      IsMinOn (staticPenalizedObj witnessGStatic witnessR witnessF witnessD witnessF0 4)
        Set.univ xStar ∧
      xStar = stackModel {v : Fin 3 // v ∈ witnessR} xTildeStar ∧
      ∃! k₀ : ℕ,
        (2 / ((k₀ : ℝ) + 1) ≤ stepAlphaUnder u L ∧
          ∀ k < k₀, stepAlphaUnder u L < 2 / ((k : ℝ) + 1)) ∧
        (∀ k < k₀,
          ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
            (1 - stepEta u L 1 * stepAlphaUnder u L) ^ k * ‖(0 : _) - xStar‖ ^ 2 +
              (1 / stepEta u L 1) *
                (stepAlphaUnder u L * staticDelta0 witnessGStatic witnessR 2 4 delta +
                  staticDelta2 witnessGStatic witnessR 2 4 1)) ∧
        (∀ k, k₀ ≤ k →
          ∫ ω, ‖x (k + 1) ω - stackModel {v : Fin 3 // v ∈ witnessR} xTildeStar‖ ^ 2 ∂μ ≤
            convergenceDelta1 2 (stepEta u L 1)
                (staticDelta0 witnessGStatic witnessR 2 4 delta) k₀
                (∫ ω, ‖x k₀ ω - stackModel {v : Fin 3 // v ∈ witnessR} xTildeStar‖ ^ 2 ∂μ) /
                ((k : ℝ) + 1) +
              2 * staticDelta2 witnessGStatic witnessR 2 4 1) := by
  intro u L delta μ zByz x xTildeStar
  have hconn : (witnessGStatic.induce (witnessR : Set (Fin 3))).Connected := by
    rw [SimpleGraph.connected_iff]
    refine ⟨fun i j ↦ ?_, inferInstance⟩
    rcases reg_cases i with rfl | rfl <;> rcases reg_cases j with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact SimpleGraph.Reachable.refl _
  have hcard : 2 ≤ Fintype.card {v : Fin 3 // v ∈ witnessR} := by rw [card_witnessR]
  have hσ : minPosSingularValue
      (weightedIncidenceMatrix (witnessGStatic.induce (witnessR : Set (Fin 3))) fun _ ↦ 1) =
      Real.sqrt 2 := by
    let H := witnessGStatic.induce (witnessR : Set (Fin 3))
    let e0 : OrientedEdge H := ⟨(reg0, reg1), by decide, by decide⟩
    have hcard_e : Fintype.card (OrientedEdge H) = 1 := by decide
    simpa [one_mul] using witness_minPosSingularValue_rank1 H hconn (fun _ ↦ 1)
      (fun _ ↦ zero_lt_one) e0 hcard_e
  have hmax : maxLInfNorm (fun i ↦ witnessGradLocal i xTildeStar) = 1 := by
    have hle1 : maxLInfNorm (fun i ↦ witnessGradLocal i xTildeStar) ≤ 1 := by
      rw [maxLInfNorm_def]
      norm_cast
      refine Finset.sup_le fun i _ ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, ← lInfNorm_def, NNReal.coe_one,
        lInfNorm_le_iff zero_le_one]
      intro c
      rcases reg_cases i with rfl | rfl <;> fin_cases c <;>
        simp [witnessGradLocal, witnessMeanB, xTildeStar, reg0_ne_reg1.symm]
    have hge1 : 1 ≤ maxLInfNorm (fun i ↦ witnessGradLocal i xTildeStar) := by
      have := (abs_apply_le_lInfNorm (witnessGradLocal reg0 xTildeStar) 0).trans
        (lInfNorm_le_maxLInfNorm (fun i ↦ witnessGradLocal i xTildeStar) reg0)
      simpa [witnessGradLocal, witnessMeanB, xTildeStar] using this
    exact le_antisymm hle1 hge1
  have hlam0_eq :
      staticLambda0 witnessGStatic witnessR (fun i ↦ witnessGradLocal i xTildeStar) = 1 := by
    rw [staticLambda0_def, weightedLambda0_def, hmax, mul_one]
    calc _ = Real.sqrt 2 / Real.sqrt 2 := by
          congr 1
          exact (minPosSingularValue_congr_inst _).trans hσ
      _ = 1 := div_self (Real.sqrt_ne_zero'.mpr zero_lt_two)
  have hlam_ge : staticLambda0 witnessGStatic witnessR (fun i ↦ witnessGradLocal i xTildeStar) ≤
      (4 : ℝ) := by
    rw [hlam0_eq]; norm_num
  have hR_ne : witnessR.Nonempty := ⟨0, by simp [witnessR]⟩
  obtain ⟨xStar, hxStar, _⟩ := existsUnique_isMinOn_staticPenalizedObj witnessGStatic witnessR
    hR_ne witnessF witnessD witnessF0 (by norm_num : (0 : ℝ) ≤ 4)
    (fun _ ↦ zero_lt_two) witness_strongConvexOn
  have hx_eq : xStar = stackModel {v : Fin 3 // v ∈ witnessR} xTildeStar :=
    theorem1_static_consensus witnessGStatic witnessR hconn hcard (fun _ ↦ zero_lt_two)
      witness_strongConvexOn (fun i y ↦ (witness_hasLipschitzGrad i).hasFDerivAt y)
      witness_isMinOn_globalObj hlam_ge hxStar
  have heta_eq : stepEta u L 1 = 1 := by
    rw [stepEta_def]
    have hconst : (fun i : {v : Fin 3 // v ∈ witnessR} ↦ 2 * u i * L i / (u i + L i)) =
        fun _ ↦ (2 : ℝ) := by ext i; dsimp [u, L]; norm_num
    rw [hconst, Finset.inf'_const]
    norm_num
  have heta_pos : 0 < stepEta u L 1 := by rw [heta_eq]; exact zero_lt_one
  have halphaO : 1 / stepEta u L 1 < (2 : ℝ) := by rw [heta_eq]; norm_num
  have hmeas_gradF : StronglyMeasurable (Function.uncurry witnessGradF) := by
    have hbvec : Continuous (witnessBVec : Fin 4 → EuclideanSpace ℝ (Fin 2)) :=
      continuous_of_discreteTopology
    exact (continuous_fst.sub (hbvec.comp continuous_snd)).stronglyMeasurable
  have hInt_gradF : ∀ i y, Integrable (fun ξ ↦ witnessGradF y ξ) (witnessD i) := fun i y ↦ by
    have hdisc : StronglyMeasurable (fun ξ : Fin 4 ↦ witnessGradF y ξ) :=
      (continuous_of_discreteTopology (α := Fin 4)).stronglyMeasurable
    refine (integrable_const (‖y‖ + 2)).mono' hdisc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    have hb : ‖witnessBVec ξ‖ ≤ 2 := by
      have hsq : ‖witnessBVec ξ‖ ^ 2 = 2 := by
        rw [euclidean_norm_sq_eq_sum, Fin.sum_univ_two]
        fin_cases ξ <;> simp [witnessBVec] <;> norm_num
      nlinarith [norm_nonneg (witnessBVec ξ)]
    exact (norm_sub_le y (witnessBVec ξ)).trans (by linarith)
  have hInt_var : ∀ i y,
      Integrable (fun ξ ↦ ‖witnessGradF y ξ - ∫ ξ', witnessGradF y ξ' ∂(witnessD i)‖ ^ 2)
        (witnessD i) := fun i y ↦ by
    have hdisc : StronglyMeasurable (fun ξ : Fin 4 ↦
        ‖witnessGradF y ξ - ∫ ξ', witnessGradF y ξ' ∂(witnessD i)‖ ^ 2) :=
      (continuous_of_discreteTopology (α := Fin 4)).stronglyMeasurable
    refine (integrable_const 10).mono' hdisc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← witness_meanGrad_eq i y]
    have hsub : witnessGradF y ξ - witnessMeanGrad i y = witnessMeanB i - witnessBVec ξ := by
      simp only [witnessGradF, witnessMeanGrad]; abel
    rw [hsub, euclidean_norm_sq_eq_sum, Fin.sum_univ_two]
    rcases reg_cases i with rfl | rfl
    · fin_cases ξ <;> simp [witnessMeanB, witnessBVec] <;> norm_num
    · fin_cases ξ <;> simp [witnessMeanB, witnessBVec, reg0_ne_reg1.symm] <;> norm_num
  have hvar : ∀ i y,
      ∫ ξ, ‖witnessGradF y ξ - ∫ ξ', witnessGradF y ξ' ∂(witnessD i)‖ ^ 2 ∂(witnessD i) ≤
        (delta i) ^ 2 := fun i y ↦ by
    have hfun : (fun ξ ↦ ‖witnessGradF y ξ - ∫ ξ', witnessGradF y ξ' ∂(witnessD i)‖ ^ 2) =
        fun ξ ↦ ‖witnessGradF y ξ - witnessMeanGrad i y‖ ^ 2 := by
      ext ξ; rw [witness_meanGrad_eq i y]
    rw [hfun, witness_grad_var i y]
    dsimp [delta]; norm_num
  have hmeas_x : ∀ k, AEMeasurable (x k) μ := fun k ↦
    (witness_prod_indep (fun _ ↦ witnessGStatic) (stepAlphaUnder u L) 2 4 zByz k reg0).1
  have hmeas_ξ : ∀ k i, AEMeasurable (fun ω : witnessΩ ↦ ω k i) μ := fun k i ↦
    (witness_prod_indep (fun _ ↦ witnessGStatic) (stepAlphaUnder u L) 2 4 zByz k i).2.1 k i
  have hdist : ∀ k i, μ.map (fun ω : witnessΩ ↦ ω k i) = witnessD i := fun k i ↦
    (witness_prod_indep (fun _ ↦ witnessGStatic) (stepAlphaUnder u L) 2 4 zByz k i).2.2.1 k i
  have hindep : ∀ k i, (fun ω ↦ x k ω i) ⟂ᵢ[μ] (fun ω : witnessΩ ↦ ω k i) := fun k i ↦
    (witness_prod_indep (fun _ ↦ witnessGStatic) (stepAlphaUnder u L) 2 4 zByz k i).2.2.2
  have hx0 : x 0 = fun _ ↦ (0 : PiLp 2 fun _ : {v : Fin 3 // v ∈ witnessR} ↦
      EuclideanSpace ℝ (Fin 2)) := rfl
  have hupd : ∀ k ω i, x (k + 1) ω i = x k ω i - stepSize (stepAlphaUnder u L) 2 k •
      (witnessGradF (x k ω i) (ω k i) +
        (4 : ℝ) • ∑ j ∈ regNeighbors witnessGStatic witnessR i,
          oddSignVec (x k ω i - x k ω j) +
        (4 : ℝ) • ∑ _j ∈ byzNeighbors witnessGStatic witnessR i,
          oddSignVec (x k ω i - zByz) +
        witnessGradF0 (x k ω i)) := fun k ω i ↦ rfl
  have hth2 := theorem2_static_convergence_det_init (gradF0 := witnessGradF0)
    witnessGStatic witnessR
    (fun _ ↦ zero_lt_two) (fun _ ↦ zero_lt_two) witness_strongConvexOn
    witness_hasLipschitzGrad (fun i y ↦ by rw [← witness_meanGrad_eq i y]; simp [witnessGradLocal,
      witnessMeanGrad, witnessGradF0, two_smul]; abel)
    hmeas_gradF hInt_gradF hInt_var hvar (by norm_num) zero_lt_one heta_pos halphaO hxStar hx0
    hmeas_x hmeas_ξ hdist hindep
    (fun k ω i j _ ↦ isSignVec_oddSignVec _)
    (fun k ω i j _ ↦ by rw [← neg_sub (x k ω i) (x k ω j), oddSignVec_neg])
    (fun k ω i j _ ↦ isSignVec_oddSignVec _) hupd
  have hx0_L2 : Integrable (fun ω ↦ ‖x 0 ω - stackModel {v : Fin 3 // v ∈ witnessR}
      xTildeStar‖ ^ 2) μ := by
    rw [hx0]; exact integrable_const _
  have hth3 := theorem3_static_large_lambda (gradF0 := witnessGradF0)
    witnessGStatic witnessR hconn hcard
    (fun _ ↦ zero_lt_two) (fun _ ↦ zero_lt_two) witness_strongConvexOn
    witness_hasLipschitzGrad (fun i y ↦ by rw [← witness_meanGrad_eq i y]; simp [witnessGradLocal,
      witnessMeanGrad, witnessGradF0, two_smul]; abel)
    hmeas_gradF hInt_gradF hInt_var hvar witness_isMinOn_globalObj hlam_ge zero_lt_one heta_pos
    halphaO hmeas_x hmeas_ξ hdist hindep hx0_L2
    (fun k ω i j _ ↦ isSignVec_oddSignVec _)
    (fun k ω i j _ ↦ by rw [← neg_sub (x k ω i) (x k ω j), oddSignVec_neg])
    (fun k ω i j _ ↦ isSignVec_oddSignVec _) hupd
  have hbyz_pos : ∀ i : {v : Fin 3 // v ∈ witnessR},
      0 < (byzNeighbors witnessGStatic witnessR i).card := fun i ↦
    Finset.card_pos.mpr ⟨byz2, mem_byzNeighbors.mpr (by
      rcases reg_cases i with rfl | rfl <;> simp [witnessGStatic])⟩
  have hD2_pos : 0 < staticDelta2 witnessGStatic witnessR 2 4 1 := by
    rw [staticDelta2_def]
    refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
    have hpos_i : (0 : ℝ) < ((byzNeighbors witnessGStatic witnessR i).card : ℝ) := by
      exact_mod_cast hbyz_pos i
    positivity
  obtain ⟨k₀, ⟨hk₀_prop, hgeom, _⟩, hk₀_uniq⟩ := hth2
  obtain ⟨k₁, ⟨hk₁_prop, hsub⟩, _⟩ := hth3
  have hk_eq : k₁ = k₀ := by
    have hαU_pos :=
      stepAlphaUnder_pos (u := u) (L := L) (fun _ ↦ zero_lt_two) (fun _ ↦ zero_lt_two)
    obtain ⟨k₂, _, hk₂_uniq⟩ := exists_min_thresholdK0 hαU_pos 2
    exact (hk₂_uniq k₁ hk₁_prop).trans (hk₂_uniq k₀ hk₀_prop).symm
  rw [hk_eq] at hsub
  exact ⟨xStar, witnessD_ne, fun _ ↦ zero_lt_one, hbyz_pos, hD2_pos,
    by rw [hlam0_eq]; exact zero_lt_one, hlam_ge, hxStar, hx_eq,
    ⟨k₀, ⟨hk₀_prop, hgeom, hsub⟩, fun k₂ hk₂ ↦ hk₀_uniq k₂ ⟨hk₂.1, hk₂.2.1, fun k hk ↦
      by simpa only [hx_eq] using hk₂.2.2 k hk⟩⟩⟩

/-- **Joint intended-domain non-vacuity witness (Time-Varying Theorems 4, 5, 6)**: on the same
3-agent (`2` regular, `1` Byzantine), `p = 2`, non-i.i.d. positive-variance optimization system
under a 2-periodic temporarily disconnected graph sequence `witnessGSeq` (disconnected at odd times,
connected in the average graph with edge weight `1/2`, `weightedLambda0 = 2 ≤ 4 = lam`), all
standing assumptions of Theorems 4, 5, and 6 hold jointly alongside the almost-sure conclusions of
`theorem4_timeVarying_consensus_ae`, `theorem5_timeVarying_convergence_ae`, and
`theorem6_timeVarying_large_lambda_ae`. -/
theorem joint_intended_domain_witness_timeVarying :
    let u : {v : Fin 3 // v ∈ witnessR} → ℝ := fun _ ↦ 2
    let L : {v : Fin 3 // v ∈ witnessR} → ℝ := fun _ ↦ 2
    let delta : {v : Fin 3 // v ∈ witnessR} → ℝ := fun _ ↦ 1
    let Rall : {v : Fin 3 // v ∈ witnessR} → Finset {v : Fin 3 // v ∈ witnessR} :=
      fun i ↦ Finset.univ.erase i
    let Ball : {v : Fin 3 // v ∈ witnessR} → Finset {v : Fin 3 // v ∉ witnessR} :=
      fun _ ↦ Finset.univ
    let μ : Measure witnessΩ := Measure.infinitePi fun _ ↦ Measure.infinitePi witnessD
    let zByz : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![100, 100]
    let x : Unit → ℕ → witnessΩ → PiLp 2 fun _ : {v : Fin 3 // v ∈ witnessR} ↦
        EuclideanSpace ℝ (Fin 2) :=
      fun ωG k ω ↦ witnessDetTraj (fun n ↦ witnessGSeq n ωG) (stepAlphaUnder u L) 2 4 zByz k
        (fun (t : Fin k) ↦ ω (t : ℕ))
    let xTildeStar : EuclideanSpace ℝ (Fin 2) := 0
    ∃ xStar : PiLp 2 fun _ : {v : Fin 3 // v ∈ witnessR} ↦ EuclideanSpace ℝ (Fin 2),
      (∃ k ωG, ¬ ((witnessGSeq k ωG).induce (witnessR : Set (Fin 3))).Connected) ∧
      (avgGraph witnessAvgWeights).Connected ∧
      0 < weightedLambda0 (avgGraph witnessAvgWeights)
        (fun e ↦ witnessAvgWeights e.1.1 e.1.2) (fun i ↦ witnessGradLocal i xTildeStar) ∧
      weightedLambda0 (avgGraph witnessAvgWeights)
        (fun e ↦ witnessAvgWeights e.1.1 e.1.2) (fun i ↦ witnessGradLocal i xTildeStar) ≤
        (4 : ℝ) ∧
      IsMinOn (weightedPenalizedObj witnessR witnessAvgWeights witnessF witnessD witnessF0 4)
        Set.univ xStar ∧
      xStar = stackModel {v : Fin 3 // v ∈ witnessR} xTildeStar ∧
      ∃! k₀ : ℕ,
        (2 / ((k₀ : ℝ) + 1) ≤ stepAlphaUnder u L ∧
          ∀ k < k₀, stepAlphaUnder u L < 2 / ((k : ℝ) + 1)) ∧
        ∀ᵐ ωG ∂(Measure.dirac () : Measure Unit),
          (∀ i j : {v : Fin 3 // v ∈ witnessR},
            liminfEdgeFreq (fun k ↦ witnessGSeq k ωG) i.1 j.1 = witnessAvgWeights i j) ∧
          (∀ k < k₀,
            ∫ ω, ‖x ωG (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
              (1 - stepEta u L 1 * stepAlphaUnder u L) ^ k * (∫ ω, ‖x ωG 0 ω - xStar‖ ^ 2 ∂μ) +
                (1 / stepEta u L 1) *
                  (stepAlphaUnder u L * timeVaryingDelta4 witnessR Rall Ball 2 4 delta +
                    timeVaryingDelta6 witnessR Rall Ball 2 4 1)) ∧
          (∀ k, k₀ ≤ k →
            ∫ ω, ‖x ωG (k + 1) ω - stackModel {v : Fin 3 // v ∈ witnessR} xTildeStar‖ ^ 2 ∂μ ≤
              convergenceDelta1 2 (stepEta u L 1)
                  (timeVaryingDelta4 witnessR Rall Ball 2 4 delta) k₀
                  (∫ ω, ‖x ωG k₀ ω - stackModel {v : Fin 3 // v ∈ witnessR} xTildeStar‖ ^ 2 ∂μ) /
                  ((k : ℝ) + 1) +
                2 * timeVaryingDelta6 witnessR Rall Ball 2 4 1) := by
  intro u L delta Rall Ball μ zByz x xTildeStar
  have hdisc : ¬ ((witnessGSeq 1 ()).induce (witnessR : Set (Fin 3))).Connected := by
    intro h
    obtain ⟨w⟩ := h reg0 reg1
    have hnot : ∀ a b : {v : Fin 3 // v ∈ witnessR},
        ¬ ((witnessGSeq 1 ()).induce (witnessR : Set (Fin 3))).Adj a b := by
      intro a b hab
      change (witnessGSeq 1 ()).Adj a.1 b.1 at hab
      dsimp only [witnessGSeq] at hab
      simp only [Nat.not_even_one, ↓reduceIte] at hab
      change (a.1 = 2 ∧ b.1 ≠ 2) ∨ (b.1 = 2 ∧ a.1 ≠ 2) at hab
      rcases reg_cases a with rfl | rfl <;> rcases reg_cases b with rfl | rfl <;> simp at hab
    exact reg0_ne_reg1 (walk_eq_of_adj_eq (x := id) (fun a b hab ↦ False.elim (hnot a b hab)) w)
  have hconn : (avgGraph witnessAvgWeights).Connected := by
    rw [SimpleGraph.connected_iff]
    refine ⟨fun i j ↦ ?_, inferInstance⟩
    rcases reg_cases i with rfl | rfl <;> rcases reg_cases j with rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by simp [avgGraph_adj, witnessAvgWeights])
    · exact SimpleGraph.Adj.reachable (by
        simp [avgGraph_adj, witnessAvgWeights, reg0_ne_reg1.symm])
    · exact SimpleGraph.Reachable.refl _
  have hcard : 2 ≤ Fintype.card {v : Fin 3 // v ∈ witnessR} := by rw [card_witnessR]
  have hw_pos : ∀ e : OrientedEdge (avgGraph witnessAvgWeights),
      0 < witnessAvgWeights e.1.1 e.1.2 := fun e ↦ by
    have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2.1
    simp [witnessAvgWeights, hne]
  have hσ : minPosSingularValue
      (weightedIncidenceMatrix (avgGraph witnessAvgWeights)
        (fun e ↦ witnessAvgWeights e.1.1 e.1.2)) = (1 / 2 : ℝ) * Real.sqrt 2 := by
    let H := avgGraph witnessAvgWeights
    let e0 : OrientedEdge H := ⟨(reg0, reg1), by decide, by
      simp [H, avgGraph_adj, witnessAvgWeights]⟩
    have hcard_e : Fintype.card (OrientedEdge H) = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨e0, fun e ↦ Subtype.ext ?_⟩
      have hlt := e.2.1
      rcases reg_cases e.1.1 with h1 | h1 <;> rcases reg_cases e.1.2 with h2 | h2
      · exact absurd hlt (by simp [h1, h2])
      · exact Prod.ext h1 h2
      · exact absurd hlt (by simp [h1, h2])
      · exact absurd hlt (by simp [h1, h2])
    have hm := witness_minPosSingularValue_rank1 H hconn
      (fun e ↦ witnessAvgWeights e.1.1 e.1.2) hw_pos e0 hcard_e
    have hw0 : witnessAvgWeights e0.1.1 e0.1.2 = 1 / 2 := by
      simp [e0, witnessAvgWeights]
    rwa [hw0] at hm
  have hmax : maxLInfNorm (fun i ↦ witnessGradLocal i xTildeStar) = 1 := by
    have hle1 : maxLInfNorm (fun i ↦ witnessGradLocal i xTildeStar) ≤ 1 := by
      rw [maxLInfNorm_def]
      norm_cast
      refine Finset.sup_le fun i _ ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm, ← lInfNorm_def, NNReal.coe_one,
        lInfNorm_le_iff zero_le_one]
      intro c
      rcases reg_cases i with rfl | rfl <;> fin_cases c <;>
        simp [witnessGradLocal, witnessMeanB, xTildeStar, reg0_ne_reg1.symm]
    have hge1 : 1 ≤ maxLInfNorm (fun i ↦ witnessGradLocal i xTildeStar) := by
      have := (abs_apply_le_lInfNorm (witnessGradLocal reg0 xTildeStar) 0).trans
        (lInfNorm_le_maxLInfNorm (fun i ↦ witnessGradLocal i xTildeStar) reg0)
      simpa [witnessGradLocal, witnessMeanB, xTildeStar] using this
    exact le_antisymm hle1 hge1
  have hlam0_eq : weightedLambda0 (avgGraph witnessAvgWeights)
      (fun e ↦ witnessAvgWeights e.1.1 e.1.2) (fun i ↦ witnessGradLocal i xTildeStar) = 2 := by
    rw [weightedLambda0_def, card_witnessR, hmax, mul_one]
    calc _ = Real.sqrt 2 / ((1 / 2 : ℝ) * Real.sqrt 2) := by
          congr 1
          exact (minPosSingularValue_congr_inst _).trans hσ
      _ = 2 := by
          have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
          field_simp [hs2]
  have hlam_ge : weightedLambda0 (avgGraph witnessAvgWeights)
      (fun e ↦ witnessAvgWeights e.1.1 e.1.2) (fun i ↦ witnessGradLocal i xTildeStar) ≤
      (4 : ℝ) := by
    rw [hlam0_eq]; norm_num
  have ha_int : ∀ i j : {v : Fin 3 // v ∈ witnessR},
      witnessAvgWeights i j =
        ∫ ω', (if (witnessGBar ω').Adj i.1 j.1 then (1 : ℝ) else 0) ∂witnessMuGBar := by
    intro i j
    have hint : ∀ b : Bool, Integrable (fun ω' : Bool ↦
        if (witnessGBar ω').Adj i.1 j.1 then (1 : ℝ) else 0)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := fun b ↦
      (integrable_dirac (a := b) (by simp)).smul_measure (by norm_num)
    rw [witnessMuGBar, integral_add_measure (hint false) (hint true),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]
    rcases reg_cases i with rfl | rfl <;> rcases reg_cases j with rfl | rfl
    · simp [witnessAvgWeights, witnessGBar, witnessGStatic, witnessGOdd]
    · simp [witnessAvgWeights, witnessGBar, witnessGStatic, witnessGOdd]
    · simp [witnessAvgWeights, witnessGBar, witnessGStatic, witnessGOdd, reg0_ne_reg1.symm]
    · simp [witnessAvgWeights, witnessGBar, witnessGStatic, witnessGOdd]
  have hR_ne : witnessR.Nonempty := ⟨0, by simp [witnessR]⟩
  obtain ⟨xStar, hxStar, _⟩ := existsUnique_isMinOn_weightedPenalizedObj witnessR hR_ne
    witnessAvgWeights witnessF witnessD witnessF0 (by norm_num : (0 : ℝ) ≤ 4)
    (fun _ ↦ zero_lt_two) witness_strongConvexOn
  have hx_eq : xStar = stackModel {v : Fin 3 // v ∈ witnessR} xTildeStar :=
    theorem4_timeVarying_consensus witnessR witnessAvgWeights hconn hcard (fun _ ↦ zero_lt_two)
      witness_strongConvexOn (fun i y ↦ (witness_hasLipschitzGrad i).hasFDerivAt y)
      witness_isMinOn_globalObj hlam_ge hxStar
  have heta_eq : stepEta u L 1 = 1 := by
    rw [stepEta_def]
    have hconst : (fun i : {v : Fin 3 // v ∈ witnessR} ↦ 2 * u i * L i / (u i + L i)) =
        fun _ ↦ (2 : ℝ) := by ext i; dsimp [u, L]; norm_num
    rw [hconst, Finset.inf'_const]
    norm_num
  have heta_pos : 0 < stepEta u L 1 := by rw [heta_eq]; exact zero_lt_one
  have halphaO : 1 / stepEta u L 1 < (2 : ℝ) := by rw [heta_eq]; norm_num
  have hmeas_gradF : StronglyMeasurable (Function.uncurry witnessGradF) := by
    have hbvec : Continuous (witnessBVec : Fin 4 → EuclideanSpace ℝ (Fin 2)) :=
      continuous_of_discreteTopology
    exact (continuous_fst.sub (hbvec.comp continuous_snd)).stronglyMeasurable
  have hInt_gradF : ∀ i y, Integrable (fun ξ ↦ witnessGradF y ξ) (witnessD i) := fun i y ↦ by
    have hdisc : StronglyMeasurable (fun ξ : Fin 4 ↦ witnessGradF y ξ) :=
      (continuous_of_discreteTopology (α := Fin 4)).stronglyMeasurable
    refine (integrable_const (‖y‖ + 2)).mono' hdisc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    have hb : ‖witnessBVec ξ‖ ≤ 2 := by
      have hsq : ‖witnessBVec ξ‖ ^ 2 = 2 := by
        rw [euclidean_norm_sq_eq_sum, Fin.sum_univ_two]
        fin_cases ξ <;> simp [witnessBVec] <;> norm_num
      nlinarith [norm_nonneg (witnessBVec ξ)]
    exact (norm_sub_le y (witnessBVec ξ)).trans (by linarith)
  have hInt_var : ∀ i y,
      Integrable (fun ξ ↦ ‖witnessGradF y ξ - witnessMeanGrad i y‖ ^ 2) (witnessD i) :=
    fun i y ↦ by
      have hdisc : StronglyMeasurable (fun ξ : Fin 4 ↦
          ‖witnessGradF y ξ - witnessMeanGrad i y‖ ^ 2) :=
        (continuous_of_discreteTopology (α := Fin 4)).stronglyMeasurable
      refine (integrable_const 10).mono' hdisc.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hsub : witnessGradF y ξ - witnessMeanGrad i y = witnessMeanB i - witnessBVec ξ := by
        simp only [witnessGradF, witnessMeanGrad]; abel
      rw [hsub, euclidean_norm_sq_eq_sum, Fin.sum_univ_two]
      rcases reg_cases i with rfl | rfl
      · fin_cases ξ <;> simp [witnessMeanB, witnessBVec] <;> norm_num
      · fin_cases ξ <;> simp [witnessMeanB, witnessBVec, reg0_ne_reg1.symm] <;> norm_num
  have hvar : ∀ i y,
      ∫ ξ, ‖witnessGradF y ξ - witnessMeanGrad i y‖ ^ 2 ∂(witnessD i) ≤ (delta i) ^ 2 :=
    fun i y ↦ by rw [witness_grad_var i y]; dsimp [delta]; norm_num
  have hRall_seq : ∀ k ωG i, regNeighbors (witnessGSeq k ωG) witnessR i ⊆ Rall i :=
    fun k ωG i j hj ↦ by
      rw [mem_regNeighbors] at hj
      exact Finset.mem_erase.mpr ⟨fun heq ↦ (witnessGSeq k ωG).ne_of_adj hj (congrArg Subtype.val
        heq.symm), Finset.mem_univ _⟩
  have hRall_bar : ∀ ω' i, regNeighbors (witnessGBar ω') witnessR i ⊆ Rall i :=
    fun ω' i j hj ↦ by
      rw [mem_regNeighbors] at hj
      exact Finset.mem_erase.mpr ⟨fun heq ↦ (witnessGBar ω').ne_of_adj hj (congrArg Subtype.val
        heq.symm), Finset.mem_univ _⟩
  have hBall_seq : ∀ k ωG i, byzNeighbors (witnessGSeq k ωG) witnessR i ⊆ Ball i :=
    fun _ _ _ j _ ↦ Finset.mem_univ j
  have hmeas_x : ∀ ωG k, AEMeasurable (x ωG k) μ := fun ωG k ↦
    (witness_prod_indep (fun n ↦ witnessGSeq n ωG) (stepAlphaUnder u L) 2 4 zByz k reg0).1
  have hmeas_ξ : ∀ k i, AEMeasurable (fun ω : witnessΩ ↦ ω k i) μ := fun k i ↦
    (witness_prod_indep (fun n ↦ witnessGSeq n ()) (stepAlphaUnder u L) 2 4 zByz k i).2.1 k i
  have hmap_ξ : ∀ k i, μ.map (fun ω : witnessΩ ↦ ω k i) = witnessD i := fun k i ↦
    (witness_prod_indep (fun n ↦ witnessGSeq n ()) (stepAlphaUnder u L) 2 4 zByz k i).2.2.1 k i
  have hindep : ∀ ωG k i, (fun ω ↦ x ωG k ω i) ⟂ᵢ[μ] (fun ω : witnessΩ ↦ ω k i) :=
    fun ωG k i ↦
      (witness_prod_indep (fun n ↦ witnessGSeq n ωG) (stepAlphaUnder u L) 2 4 zByz k i).2.2.2
  have hx0_L2 : ∀ ωG, Integrable (fun ω ↦ ‖x ωG 0 ω - xStar‖ ^ 2) μ := fun _ ↦ by
    dsimp only [x, witnessDetTraj]; exact integrable_const _
  have hx0_L2_tilde : ∀ ωG, Integrable (fun ω ↦
      ‖x ωG 0 ω - stackModel {v : Fin 3 // v ∈ witnessR} xTildeStar‖ ^ 2) μ := fun _ ↦ by
    dsimp only [x, witnessDetTraj]; exact integrable_const _
  have hth4 := theorem4_timeVarying_consensus_ae witnessR (Measure.dirac ()) witnessMuGBar
    witnessGSeq witnessGBar (fun H ↦ MeasurableSet.of_discrete) witness_empirical_limit
    witnessAvgWeights ha_int hconn hcard (fun _ ↦ zero_lt_two) witness_strongConvexOn
    (fun i y ↦ (witness_hasLipschitzGrad i).hasFDerivAt y) witness_isMinOn_globalObj hlam_ge hxStar
  have hth5 := theorem5_timeVarying_convergence_ae (gradf0 := witnessGradF0)
    witnessR (Measure.dirac ()) witnessMuGBar
    witnessGSeq witnessGBar (fun H ↦ MeasurableSet.of_discrete) witness_empirical_limit
    witnessAvgWeights ha_int Rall Ball hRall_seq hRall_bar hBall_seq
    (fun _ ↦ zero_lt_two) (fun _ ↦ zero_lt_two) witness_strongConvexOn witness_hasLipschitzGrad
    (fun i y ↦ by simp [witnessGradLocal, witnessMeanGrad, witnessGradF0, two_smul]; abel)
    hmeas_gradF witness_meanGrad_eq hInt_gradF hInt_var hvar zero_lt_one heta_pos halphaO hxStar
    hmeas_x hmeas_ξ hmap_ξ hindep hx0_L2
    (fun _ _ _ _ _ _ ↦ isSignVec_oddSignVec _)
    (fun _ _ _ _ _ _ ↦ isSignVec_oddSignVec _)
    (fun _ _ _ _ ↦ rfl)
  have hth6 := theorem6_timeVarying_large_lambda_ae (gradf0 := witnessGradF0)
    witnessR (Measure.dirac ()) witnessMuGBar
    witnessGSeq witnessGBar (fun H ↦ MeasurableSet.of_discrete) witness_empirical_limit
    witnessAvgWeights ha_int hconn hcard Rall Ball hRall_seq hRall_bar hBall_seq
    (fun _ ↦ zero_lt_two) (fun _ ↦ zero_lt_two) witness_strongConvexOn witness_hasLipschitzGrad
    (fun i y ↦ by simp [witnessGradLocal, witnessMeanGrad, witnessGradF0, two_smul]; abel)
    hmeas_gradF witness_meanGrad_eq hInt_gradF hInt_var hvar witness_isMinOn_globalObj hlam_ge
    zero_lt_one heta_pos halphaO hmeas_x hmeas_ξ hmap_ξ hindep hx0_L2_tilde
    (fun _ _ _ _ _ _ ↦ isSignVec_oddSignVec _)
    (fun _ _ _ _ _ _ ↦ isSignVec_oddSignVec _)
    (fun _ _ _ _ ↦ rfl)
  obtain ⟨k₀, ⟨hk₀_prop, hae5⟩, hk₀_uniq⟩ := hth5
  obtain ⟨k₁, ⟨hk₁_prop, hae6⟩, _⟩ := hth6
  have hk_same : k₁ = k₀ := by
    have hαU_pos :=
      stepAlphaUnder_pos (u := u) (L := L) (fun _ ↦ zero_lt_two) (fun _ ↦ zero_lt_two)
    obtain ⟨k₂, _, hk₂_uniq⟩ := exists_min_thresholdK0 hαU_pos 2
    exact (hk₂_uniq k₁ hk₁_prop).trans (hk₂_uniq k₀ hk₀_prop).symm
  rw [hk_same] at hae6
  refine ⟨xStar, ⟨1, (), hdisc⟩, hconn, by rw [hlam0_eq]; exact zero_lt_two, hlam_ge, hxStar,
    hx_eq, ⟨k₀, ⟨hk₀_prop, ?_⟩, fun k₂ hk₂ ↦ hk₀_uniq k₂ ⟨hk₂.1, ?_⟩⟩⟩
  · filter_upwards [hth4, hae5, hae6] with ωG h4 h5 h6
    exact ⟨h4.1, h5.2.1, h6.2⟩
  · filter_upwards [hk₂.2] with ωG hω
    exact ⟨hω.1, hω.2.1, fun k hk ↦ by simpa only [hx_eq] using hω.2.2 k hk⟩

end JointIntendedDomainWitness

end Papers.arxiv_2005_06276

end
