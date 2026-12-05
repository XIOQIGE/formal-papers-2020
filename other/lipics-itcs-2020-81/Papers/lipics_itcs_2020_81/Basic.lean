module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marshall Ball, Elette Boyle, Akshay Degwekar,
   Apoorvaa Deshpande, Alon Rosen, Vinod Vaikuntanathan, and Prashant Nalini Vasudevan,
   "Cryptography from information loss", lipics-itcs-2020-81, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2020.81. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Problems.StatisticalDifference.PolyTime
public import CslibFrontier.Computability.Probabilistic.PPT.Composition
public import CslibFrontier.Crypto.Computational.Nonuniform.Advice
public import CslibFrontier.Crypto.Negligible.Basic
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Probability.BitString
public import CslibFrontier.Probability.MutualInformation
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for "Cryptography from Information Loss"

This module defines the non-uniform computational model and the core definitions from
Marshall Ball, Elette Boyle, Akshay Degwekar, Apoorvaa Deshpande, Alon Rosen,
Vinod Vaikuntanathan, and Prashant Nalini Vasudevan, *Cryptography from Information Loss*
(LIPIcs ITCS 2020, 81, `doi:10.4230/LIPIcs.ITCS.2020.81`).

## Main definitions

* Non-uniform polynomial-time algorithms, PPT algorithms, and samplers (uniform multi-tape
  machines paired with polynomially bounded advice families, matching `CslibFrontier`).
* Total variation distance `tvDist` and support-agnostic mutual information `pmfMutualInfo`
  for discrete distributions on arbitrary types (agreeing with `Cslib.Probability.PMF.dist`
  and `Cslib.Probability.PMF.mutualInfo` on finite types).
* Cryptographic primitives in the non-uniform setting: `NonuniformOWF`, `NonuniformWeakOWF`,
  `NonuniformDistOWF`, `NonuniformAuxInputOWF`, and `NonuniformCRHF` (Definition 30).
* Hardness notions for promise problems: `WorstCaseHard` (Definition 1), `AverageCaseHard`
  (Definition 2), `TwoSidedAverageCaseHard` (Definition 3), and `OneSidedAverageCaseHard`
  plus its strong, weak, and perfect-sampling variants (Definition 5).
* Reductions: `KarpReduction`, `PerfectKarpReduction` (Definition 7),
  `TwoSidedAverageCaseKarpReduction` (Definition 8), `OneSidedAverageCaseKarpReduction`
  plus strong/weak/perfect variants (Definition 10).
* Complexity classes: `InSZK` (Definition 12) and `InSRE` (Section 3).
* Lossy and compressing reductions: `IsLossyAlg` (Definition 19), `IsLossyReduction`
  (Definition 20), `IsLossyFReduction` (Definition 21), `IsCompressingAlg`,
  `IsCompressingReduction` (Definition 31), and composed promise problems `composeProblem`,
  `orFamily`, `majFamily`, `andFamily`.
-/

public section

namespace Papers.lipics_itcs_2020_81

open Cslib Cslib.Complexity Cslib.Crypto Cslib.Probability Cslib.BitString
open Turing.MultiTapeTM Filter
open scoped NNReal ENNReal Cslib.Probability.PMF

/-! ### Total variation distance and mutual information on arbitrary types -/

/-- Total variation distance `Δ(μ; ν) = ∑' a, (μ a - ν a)` as a real number in `[0, 1]`,
valid for `PMF`s on arbitrary (possibly infinite) types such as `List Bool`. -/
@[expose] noncomputable def tvDist {α : Type*} (μ ν : PMF α) : ℝ :=
  (∑' a, (μ a - ν a)).toReal

/-- Total variation distance is bounded above by `1` in `ℝ≥0∞`. -/
theorem tsum_tsub_le_one {α : Type*} (μ ν : PMF α) : (∑' a, (μ a - ν a)) ≤ 1 := by
  calc ∑' a, (μ a - ν a) ≤ ∑' a, μ a := tsum_le_tsum (fun _ => tsub_le_self)
    _ = 1 := μ.tsum_coe

/-- Total variation distance is finite in `ℝ≥0∞`. -/
theorem tsum_tsub_ne_top {α : Type*} (μ ν : PMF α) : (∑' a, (μ a - ν a)) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (tsum_tsub_le_one μ ν)

/-- Total variation distance is nonnegative. -/
theorem tvDist_nonneg {α : Type*} (μ ν : PMF α) : 0 ≤ tvDist μ ν :=
  ENNReal.toReal_nonneg

/-- Total variation distance is at most `1`. -/
theorem tvDist_le_one {α : Type*} (μ ν : PMF α) : tvDist μ ν ≤ 1 := by
  simpa [tvDist] using ENNReal.toReal_mono ENNReal.one_ne_top (tsum_tsub_le_one μ ν)

/-- Total variation distance is reflexive (`Δ(μ; μ) = 0`). -/
@[simp] theorem tvDist_self {α : Type*} (μ : PMF α) : tvDist μ μ = 0 := by
  simp [tvDist]

/-- Total variation distance is symmetric. -/
theorem tvDist_comm {α : Type*} (μ ν : PMF α) : tvDist μ ν = tvDist ν μ := by
  simp only [tvDist, PMF.tsum_tsub_comm]

/-- Total variation distance `tvDist μ ν` expressed as `(∑' a, (μ a - ν a)).toReal`. -/
theorem tvDist_eq_tsum {α : Type*} (μ ν : PMF α) :
    tvDist μ ν = (∑' a, (μ a - ν a)).toReal := rfl

/-- `tvDist μ ν ≤ ε` is equivalent to `CloseTo μ ν (ENNReal.ofReal ε)` for `0 ≤ ε`. -/
theorem tvDist_le_iff_closeTo {α : Type*} {μ ν : PMF α} {ε : ℝ} (hε : 0 ≤ ε) :
    tvDist μ ν ≤ ε ↔ CloseTo μ ν (ENNReal.ofReal ε) := by
  rw [closeTo_iff_tsum_tsub_le, tvDist]
  exact ⟨fun h => by
      rw [← ENNReal.ofReal_toReal (tsum_tsub_ne_top μ ν)]
      exact ENNReal.ofReal_le_ofReal h,
    fun h => ENNReal.toReal_le_of_le_ofReal hε h⟩

/-- `CloseTo μ ν (ENNReal.ofReal (tvDist μ ν))` always holds. -/
theorem closeTo_tvDist {α : Type*} (μ ν : PMF α) :
    CloseTo μ ν (ENNReal.ofReal (tvDist μ ν)) :=
  (tvDist_le_iff_closeTo (tvDist_nonneg μ ν)).mp le_rfl

/-- On finite types, `tvDist` agrees with `dist` (`Cslib.Probability.PMF.instMetricSpace`). -/
theorem tvDist_eq_dist {α : Type*} [Fintype α] (μ ν : PMF α) :
    tvDist μ ν = dist μ ν := by
  rw [tvDist, ← PMF.ofReal_dist, ENNReal.toReal_ofReal dist_nonneg]

/-- Triangle inequality for `tvDist`. -/
theorem tvDist_triangle {α : Type*} (μ ν ρ : PMF α) :
    tvDist μ ρ ≤ tvDist μ ν + tvDist ν ρ := by
  have h1 := closeTo_tvDist μ ν
  have h2 := closeTo_tvDist ν ρ
  have h3 := h1.trans h2
  rw [← ENNReal.ofReal_add (tvDist_nonneg μ ν) (tvDist_nonneg ν ρ)] at h3
  exact (tvDist_le_iff_closeTo (add_nonneg (tvDist_nonneg μ ν) (tvDist_nonneg ν ρ))).mpr h3

/-- Data processing inequality for `PMF.map` under `tvDist`. -/
theorem tvDist_map_le {α β : Type*} (μ ν : PMF α) (f : α → β) :
    tvDist (μ.map f) (ν.map f) ≤ tvDist μ ν :=
  (tvDist_le_iff_closeTo (tvDist_nonneg μ ν)).mpr ((closeTo_tvDist μ ν).map f)

/-- Data processing inequality for `PMF.bind` under `tvDist`. -/
theorem tvDist_bind_left_le {α β : Type*} (μ ν : PMF α) (k : α → PMF β) :
    tvDist (μ.bind k) (ν.bind k) ≤ tvDist μ ν :=
  (tvDist_le_iff_closeTo (tvDist_nonneg μ ν)).mpr ((closeTo_tvDist μ ν).bind_left k)

/-- Bound on the difference of event probabilities in terms of `tvDist`. -/
theorem abs_toOuterMeasure_sub_le_tvDist {α : Type*} (μ ν : PMF α) (E : Set α) :
    |(μ.toOuterMeasure E).toReal - (ν.toOuterMeasure E).toReal| ≤ tvDist μ ν :=
  (closeTo_tvDist μ ν).abs_toReal_sub_le (tvDist_nonneg μ ν) E

/-- Pointwise bound on probabilities of a single element in terms of `tvDist`. -/
theorem abs_toReal_sub_le_tvDist {α : Type*} (μ ν : PMF α) (a : α) :
    |(μ a).toReal - (ν a).toReal| ≤ tvDist μ ν := by
  have h := abs_toOuterMeasure_sub_le_tvDist μ ν {a}
  simpa [PMF.toOuterMeasure_apply_singleton] using h

/-- For a Boolean distribution `p`, `|p true - q true| = tvDist p q`. -/
theorem tvDist_bool {p q : PMF Bool} : tvDist p q = |(p true).toReal - (q true).toReal| := by
  rw [tvDist_eq_dist, PMF.dist_eq, Fintype.sum_bool]
  have sum_bool : ∀ r : PMF Bool, (r true).toReal + (r false).toReal = 1 := fun r => by
    have h := congrArg ENNReal.toReal r.tsum_coe
    rw [tsum_fintype, Fintype.sum_bool, ENNReal.toReal_add (r.apply_ne_top _) (r.apply_ne_top _),
      ENNReal.toReal_one] at h
    exact h
  have hp := sum_bool p
  have hq := sum_bool q
  have hsub : (p false).toReal - (q false).toReal = -((p true).toReal - (q true).toReal) := by
    linarith
  rw [hsub, abs_neg]
  ring

/-- Mutual information `I(X; Y)` in bits of a joint distribution `joint : PMF (α × β)` on
arbitrary types, defined via the `tsum` of log-likelihood ratios (matching
`Cslib.Probability.PMF.mutualInfo` on finite types). -/
@[expose] noncomputable def pmfMutualInfo {α β : Type*} (joint : PMF (α × β)) : ℝ :=
  ∑' p : α × β,
    (joint p).toReal *
      Real.logb 2
        ((joint p).toReal /
          ((joint.map Prod.fst p.1).toReal * (joint.map Prod.snd p.2).toReal))

/-- `pmfMutualInfo joint` expressed as the `tsum` of log-likelihood ratios in bits. -/
theorem pmfMutualInfo_eq_tsum {α β : Type*} (joint : PMF (α × β)) :
    pmfMutualInfo joint =
      ∑' p : α × β,
        (joint p).toReal *
          Real.logb 2
            ((joint p).toReal /
              ((joint.map Prod.fst p.1).toReal * (joint.map Prod.snd p.2).toReal)) := rfl

/-- Mutual information of a joint law agrees with `Cslib.Probability.PMF.mutualInfo` on finite
types. -/
theorem pmfMutualInfo_eq_mutualInfo {α β : Type*} [Finite α] [Finite β]
    (joint : PMF (α × β)) :
    pmfMutualInfo joint = PMF.mutualInfo joint := by
  classical
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  have hsum : pmfMutualInfo joint =
      ∑ p : α × β, (joint p).toReal *
        Real.logb 2 ((joint p).toReal /
          ((joint.map Prod.fst p.1).toReal * (joint.map Prod.snd p.2).toReal)) :=
    tsum_eq_sum fun _ h => absurd (Finset.mem_univ _) h
  have hmi : PMF.mutualInfo joint =
      PMF.entropy (joint.map Prod.fst) + PMF.entropy (joint.map Prod.snd) - PMF.entropy joint := by
    have h1 := PMF.mutualInfo_map joint Prod.fst Prod.snd
    have hid : (joint.map fun ω => (ω.1, ω.2)) = joint := PMF.map_id joint
    rw [hid] at h1
    exact h1
  rw [hsum, hmi]
  have hterm : ∀ p : α × β,
      (joint p).toReal *
        Real.logb 2 ((joint p).toReal /
          ((joint.map Prod.fst p.1).toReal * (joint.map Prod.snd p.2).toReal)) =
      (joint p).toReal * Real.logb 2 (joint p).toReal -
      (joint p).toReal * Real.logb 2 (joint.map Prod.fst p.1).toReal -
      (joint p).toReal * Real.logb 2 (joint.map Prod.snd p.2).toReal := by
    intro p
    by_cases hp : joint p = 0
    · simp [hp]
    · have hp_pos : 0 < (joint p).toReal :=
        ENNReal.toReal_pos hp (PMF.apply_ne_top joint p)
      have h1_ne : joint.map Prod.fst p.1 ≠ 0 := by
        intro h0
        have hmem : p.1 ∈ (joint.map Prod.fst).support :=
          (PMF.mem_support_map_iff _ _ _).mpr ⟨p, (PMF.mem_support_iff _ _).mpr hp, rfl⟩
        exact (PMF.mem_support_iff _ _).mp hmem h0
      have h2_ne : joint.map Prod.snd p.2 ≠ 0 := by
        intro h0
        have hmem : p.2 ∈ (joint.map Prod.snd).support :=
          (PMF.mem_support_map_iff _ _ _).mpr ⟨p, (PMF.mem_support_iff _ _).mpr hp, rfl⟩
        exact (PMF.mem_support_iff _ _).mp hmem h0
      have h1_pos : 0 < (joint.map Prod.fst p.1).toReal :=
        ENNReal.toReal_pos h1_ne (PMF.apply_ne_top _ _)
      have h2_pos : 0 < (joint.map Prod.snd p.2).toReal :=
        ENNReal.toReal_pos h2_ne (PMF.apply_ne_top _ _)
      rw [Real.logb_div hp_pos.ne' (mul_pos h1_pos h2_pos).ne',
        Real.logb_mul h1_pos.ne' h2_pos.ne']
      ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hH_joint : PMF.entropy joint =
      -∑ p : α × β, (joint p).toReal * Real.logb 2 (joint p).toReal := by
    rw [PMF.entropy_eq_sum_surprisal]
    simp [PMF.surprisal, Finset.sum_neg_distrib]
  have hH_fst : PMF.entropy (joint.map Prod.fst) =
      -∑ p : α × β, (joint p).toReal * Real.logb 2 (joint.map Prod.fst p.1).toReal := by
    rw [PMF.entropy_eq_sum_surprisal]
    simp only [PMF.surprisal, mul_neg, Finset.sum_neg_distrib]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    rw [← Finset.sum_mul]
    congr 1
    rw [PMF.map_apply]
    have hts : (∑' x : α × β, if a = x.1 then joint x else 0) =
        ∑ b : β, joint (a, b) := by
      rw [tsum_eq_sum (s := Finset.univ) (fun _ h => absurd (Finset.mem_univ _) h),
        Fintype.sum_prod_type, Finset.sum_comm]
      simp
    rw [hts, ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
  have hH_snd : PMF.entropy (joint.map Prod.snd) =
      -∑ p : α × β, (joint p).toReal * Real.logb 2 (joint.map Prod.snd p.2).toReal := by
    rw [PMF.entropy_eq_sum_surprisal]
    simp only [PMF.surprisal, mul_neg, Finset.sum_neg_distrib]
    congr 1
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only
    rw [← Finset.sum_mul]
    congr 1
    rw [PMF.map_apply]
    have hts : (∑' x : α × β, if b = x.2 then joint x else 0) =
        ∑ a : α, joint (a, b) := by
      rw [tsum_eq_sum (s := Finset.univ) (fun _ h => absurd (Finset.mem_univ _) h),
        Fintype.sum_prod_type_right, Finset.sum_comm]
      simp
    rw [hts, ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
  linarith

/-! ### Non-uniform polynomial-time algorithms, PPTs, and samplers -/

/-- A non-uniform deterministic polynomial-time algorithm mapping inputs of type `α` (encoded by
`encA`) to outputs of type `β` (encoded by `encB`) at security parameter `n`, realized by one
uniform polynomial-time multi-tape machine together with a polynomially bounded advice family. -/
structure NonuniformPolyTime (α β : Type) (encA : α ↪ List Bool) (encB : β ↪ List Bool) where
  /-- The uniform polynomial-time evaluator taking `((1ⁿ, advice n), a)`. -/
  eval : (ℕ × List Bool) × α → β
  /-- The advice word for each security parameter `n`. -/
  advice : ℕ → List Bool
  /-- The evaluator runs in uniform polynomial time on the framed encoding. -/
  polyTime : ComputableInPolyTime eval (encPair (encPair encUnary encBits) encA) encB
  /-- The advice length grows at most polynomially in `n`. -/
  advicePoly : PolynomiallyBounded (fun n => (advice n).length)

/-- Run a non-uniform polynomial-time algorithm at security parameter `n` on input `a`. -/
@[expose] def NonuniformPolyTime.run {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (A : NonuniformPolyTime α β encA encB) (n : ℕ) (a : α) : β :=
  A.eval ((n, A.advice n), a)

/-- Semantic evaluation of `NonuniformPolyTime.run` via `A.eval` and `A.advice`. -/
theorem NonuniformPolyTime.run_eq_eval {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (A : NonuniformPolyTime α β encA encB) (n : ℕ) (a : α) :
    A.run n a = A.eval ((n, A.advice n), a) := rfl

/-- A non-uniform probabilistic polynomial-time (PPT) algorithm mapping inputs of type `α` to
distributions over `β` at security parameter `n`, realized by a uniform strict PPT program with
a polynomially bounded advice family. -/
structure NonuniformPPT (α β : Type) (encA : α ↪ List Bool) (encB : β ↪ List Bool) where
  /-- The uniform strict PPT program taking `((1ⁿ, advice n), a)`. -/
  prog : (ℕ × List Bool) × α → ProbComp β
  /-- The advice word for each security parameter `n`. -/
  advice : ℕ → List Bool
  /-- The program is strict PPT on the framed advised input encoding. -/
  ppt : IsPPTOn (encPair (encPair encUnary encBits) encA) encB prog
  /-- The advice length grows at most polynomially in `n`. -/
  advicePoly : PolynomiallyBounded (fun n => (advice n).length)

/-- Execute a non-uniform PPT algorithm as a `ProbComp` at security parameter `n`. -/
@[expose] def NonuniformPPT.run {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (A : NonuniformPPT α β encA encB) (n : ℕ) (a : α) : ProbComp β :=
  A.prog ((n, A.advice n), a)

/-- The output `PMF` of a non-uniform PPT algorithm at security parameter `n` on input `a`. -/
@[expose] noncomputable def NonuniformPPT.dist {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} (A : NonuniformPPT α β encA encB) (n : ℕ) (a : α) : PMF β :=
  ProbComp.eval (A.run n a)

/-- Semantic evaluation of `NonuniformPPT.dist` directly via `A.prog` and `A.advice`. -/
theorem NonuniformPPT.dist_eq_eval {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (A : NonuniformPPT α β encA encB) (n : ℕ) (a : α) :
    A.dist n a = ProbComp.eval (A.prog ((n, A.advice n), a)) := rfl

/-- A non-uniform polynomial-time sampler outputting a distribution over bit-strings on `1ⁿ`. -/
structure NonuniformSampler where
  /-- The uniform strict PPT sampling program taking `(1ⁿ, advice n)`. -/
  prog : ℕ × List Bool → ProbComp (List Bool)
  /-- The advice word for each security parameter `n`. -/
  advice : ℕ → List Bool
  /-- The sampler is strict PPT on `(1ⁿ, advice n)`. -/
  ppt : IsPPTOn (encPair encUnary encBits) encBits prog
  /-- The advice length grows at most polynomially in `n`. -/
  advicePoly : PolynomiallyBounded (fun n => (advice n).length)

/-- Execute a non-uniform sampler at security parameter `n`. -/
@[expose] def NonuniformSampler.run (S : NonuniformSampler) (n : ℕ) : ProbComp (List Bool) :=
  S.prog (n, S.advice n)

/-- The output distribution `S(1ⁿ)` of a non-uniform sampler. -/
@[expose] noncomputable def NonuniformSampler.dist (S : NonuniformSampler) (n : ℕ) :
    PMF (List Bool) :=
  ProbComp.eval (S.run n)

/-- Semantic evaluation of `NonuniformSampler.dist` directly via `S.prog` and `S.advice`. -/
theorem NonuniformSampler.dist_eq_eval (S : NonuniformSampler) (n : ℕ) :
    S.dist n = ProbComp.eval (S.prog (n, S.advice n)) := rfl

/-- A non-uniform PPT distinguisher / decider taking `(1ⁿ, x)` and outputting a Boolean. -/
abbrev NonuniformDistinguisher : Type := NonuniformPPT (List Bool) Bool encBits encBool

/-- A non-uniform PPT algorithm taking `(1ⁿ, x)` and outputting a bit-string. -/
abbrev NonuniformAlgorithm : Type := NonuniformPPT (List Bool) (List Bool) encBits encBits

/-- Convert a deterministic non-uniform poly-time algorithm to a non-uniform PPT algorithm. -/
def NonuniformPolyTime.toPPT {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (A : NonuniformPolyTime α β encA encB) : NonuniformPPT α β encA encB where
  prog := fun x => pure (A.eval x)
  advice := A.advice
  ppt := A.polyTime.isPPTOn
  advicePoly := A.advicePoly

/-- A deterministic `NonuniformPolyTime` evaluated as a `NonuniformPPT` gives a point mass. -/
@[simp] theorem NonuniformPolyTime.toPPT_dist {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} (A : NonuniformPolyTime α β encA encB) (n : ℕ) (a : α) :
    A.toPPT.dist n a = PMF.pure (A.run n a) := by
  simp [NonuniformPolyTime.toPPT, NonuniformPPT.dist, NonuniformPPT.run, NonuniformPolyTime.run]

/-- Every `NonuniformSampler` admits a polynomial-time seeded deterministic evaluator on uniform
random bit-strings of polynomial length. -/
theorem NonuniformSampler.exists_seeded_evaluator (S : NonuniformSampler) :
    ∃ (coinLen : ℕ → ℕ) (eval : (ℕ × List Bool) × List Bool → List Bool),
      PolynomiallyBounded coinLen ∧
      ComputableInPolyTime coinLen encUnary encUnary ∧
      ComputableInPolyTime eval (encPair (encPair encUnary encBits) encBits) encBits ∧
      (∀ n r, eval ((n, S.advice n), r) ∈ (S.dist n).support) ∧
      ∀ n, S.dist n =
        (BitString.uniformList (coinLen n)).map (fun r => eval ((n, S.advice n), r)) := by
  obtain ⟨c, d, evaluate, heval, hsupp, hrealize⟩ := S.ppt.exists_total_seeded_evaluator
  obtain ⟨C, D, hC⟩ := polynomiallyBounded_iff_le.mp S.advicePoly
  let coinBound : ℕ → ℕ := fun n => c * (2 * n + 1 + C * (n + 1) ^ D + 1) ^ d
  have hcoinPoly : ComputableInPolyTime coinBound encUnary encUnary := by
    dsimp only [coinBound]
    polytime
  have hcoinLe : ∀ n,
      c * ((encPair encUnary encBits (n, S.advice n)).length + 1) ^ d ≤ coinBound n := by
    intro n
    dsimp only [coinBound]
    simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
    have h1 := hC n
    gcongr
  refine ⟨coinBound, fun x => evaluate x.1 x.2, hcoinPoly.polynomiallyBounded, hcoinPoly,
    heval, fun n r => hsupp (n, S.advice n) r, fun n => ?_⟩
  rw [NonuniformSampler.dist, NonuniformSampler.run]
  exact hrealize (n, S.advice n) (coinBound n) (hcoinLe n)

/-- Every `NonuniformPPT` algorithm has finite support on every input `(n, a)`. -/
theorem NonuniformPPT.support_dist_finite {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} (A : NonuniformPPT α β encA encB) (n : ℕ) (a : α) :
    (A.dist n a).support.Finite := by
  obtain ⟨c, d, evaluate, _, _, hrealize⟩ := A.ppt.exists_total_seeded_evaluator
  set L := c * ((encPair (encPair encUnary encBits) encA ((n, A.advice n), a)).length + 1) ^ d
  rw [NonuniformPPT.dist, NonuniformPPT.run, hrealize ((n, A.advice n), a) L le_rfl]
  have hfin : (BitString.uniformList L).support.Finite := by
    have hsub : (BitString.uniformList L).support ⊆
        Set.range (fun v : BitString L => List.ofFn v) := by
      intro w hw
      have hwL := BitString.length_of_mem_support_uniformList hw
      refine ⟨fun i => w[i.val]'(by omega), ?_⟩
      refine List.ext_getElem (by simp [hwL]) fun i hi1 hi2 => ?_
      simp
    exact (Set.finite_range _).subset hsub
  rw [PMF.support_map]
  exact hfin.image _

/-! ### Cryptographic primitives in the non-uniform setting -/

/-- A **non-uniform one-way function** (Footnote 6): a family `{F_n}` computable in non-uniform
polynomial time such that every non-uniform PPT inverter succeeds in inverting `F_n(U_n)` with
negligible probability in `n`. -/
structure NonuniformOWF where
  /-- The non-uniform polynomial-time function family `F_n : {0,1}ⁿ → {0,1}*`. -/
  fn : NonuniformPolyTime (List Bool) (List Bool) encBits encBits
  /-- Every non-uniform PPT inverter succeeds with negligible probability. -/
  hard : ∀ A : NonuniformAlgorithm,
    Negligible (fun n =>
      ((BitString.uniformList n).bind fun x =>
        (A.dist n (fn.run n x)).map fun x' =>
          decide (x'.length = n ∧ fn.run n x' = fn.run n x)) true |>.toNNReal)

/-- Existence of non-uniform One-Way Functions. -/
@[expose] def OWFExists : Prop := Nonempty NonuniformOWF

/-- A **non-uniform weak one-way function** (Appendix A.1): a family `{F_n}` computable in
non-uniform polynomial time for which there exists a polynomial `q` (with `q(n) > 0`) such that
every non-uniform PPT inverter fails to invert `F_n(U_n)` with probability at least `1 / q(n)`
for all sufficiently large `n`. -/
structure NonuniformWeakOWF where
  /-- The non-uniform polynomial-time function family. -/
  fn : NonuniformPolyTime (List Bool) (List Bool) encBits encBits
  /-- Polynomial denominator for the failure probability bound. -/
  poly : Polynomial ℕ
  /-- Positivity of the polynomial denominator. -/
  poly_pos : ∀ n, 0 < poly.eval n
  /-- Every non-uniform PPT inverter succeeds with probability at most `1 - 1 / poly(n)`. -/
  weakHard : ∀ A : NonuniformAlgorithm,
    ∀ᶠ n in atTop,
      (((BitString.uniformList n).bind fun x =>
        (A.dist n (fn.run n x)).map fun x' =>
          decide (x'.length = n ∧ fn.run n x' = fn.run n x)) true).toReal ≤
        1 - 1 / ((poly.eval n : ℕ) : ℝ)

/-- A **non-uniform γ-distributional one-way function** (Impagliazzo–Luby 1989): a family `{F_n}`
computable in non-uniform polynomial time on `m(n)`-bit inputs such that no non-uniform PPT
algorithm `A` produces outputs `(F_n(X), A(F_n(X)))` within TV distance `≤ γ(n)` of
`(F_n(X), X)`. -/
structure NonuniformDistOWF (γ : ℕ → ℝ) where
  /-- Input length at security parameter `n`. -/
  inLen : ℕ → ℕ
  /-- The input length is computable in polynomial time in unary. -/
  inLen_polyTime : ComputableInPolyTime inLen encUnary encUnary
  /-- The non-uniform polynomial-time function family. -/
  fn : NonuniformPolyTime (List Bool) (List Bool) encBits encBits
  /-- Every non-uniform PPT distributional inverter has TV error greater than `γ(n)`. -/
  distHard : ∀ A : NonuniformAlgorithm,
    ∀ᶠ n in atTop,
      γ n < tvDist
        ((BitString.uniformList (inLen n)).map fun x => (fn.run n x, x))
        ((BitString.uniformList (inLen n)).bind fun x =>
          (A.dist n (fn.run n x)).map fun x' => (fn.run n x, x'))

/-- **Auxiliary-input one-way functions** (Footnote 6 / Ostrovsky–Wigderson 1993): there is a
polynomial-time indexed family `F(1ⁿ, z, x)` (taking auxiliary input `z` of length at most
`auxBound n` and input `x ∈ {0,1}ⁿ`) such that for every non-uniform PPT adversary `A`, there
exists an auxiliary-input sequence `z_n` (with `(z n).length ≤ auxBound n`) on which `A` fails
to invert `F(1ⁿ, z n, ·)` given `z n` with negligible probability. -/
structure NonuniformAuxInputOWF where
  /-- Upper bound on the length of the auxiliary input `z_n`. -/
  auxBound : ℕ → ℕ
  /-- The auxiliary-input length bound is polynomially bounded. -/
  auxBound_poly : PolynomiallyBounded auxBound
  /-- Uniform polynomial-time evaluator taking `((1ⁿ, z), x)`. -/
  eval : (ℕ × List Bool) × List Bool → List Bool
  /-- The evaluator is computable in polynomial time. -/
  polyTime : ComputableInPolyTime eval (encPair (encPair encUnary encBits) encBits) encBits
  /-- For every non-uniform PPT adversary, there exists an auxiliary-input sequence foiling it. -/
  hard :
    ∀ A : NonuniformPPT (List Bool × List Bool) (List Bool) (encPair encBits encBits) encBits,
      ∃ z : ℕ → List Bool, (∀ n, (z n).length ≤ auxBound n) ∧
        Negligible (fun n =>
          ((BitString.uniformList n).bind fun x =>
            (A.dist n (z n, eval ((n, z n), x))).map fun x' =>
              decide (x'.length = n ∧
                eval ((n, z n), x') = eval ((n, z n), x))) true |>.toNNReal)

/-- Existence of non-uniform Auxiliary-Input One-Way Functions. -/
@[expose] def AuxInputOWFExists : Prop := Nonempty NonuniformAuxInputOWF

/-- **Definition 30 (Collision-Resistant Hash Functions)**: a keyed hash function family
`(Gen, Eval)` with input length `inLen n > outLen n` (for all large enough `n`) such that
every non-uniform PPT collision-finder finds a collision with negligible probability. -/
structure NonuniformCRHF where
  /-- Input bit-length `ℓ(n)`. -/
  inLen : ℕ → ℕ
  /-- Output bit-length `ℓ'(n)`. -/
  outLen : ℕ → ℕ
  /-- `ℓ(n)` is polynomially bounded. -/
  inLen_poly : PolynomiallyBounded inLen
  /-- `ℓ'(n)` is polynomially bounded. -/
  outLen_poly : PolynomiallyBounded outLen
  /-- Compression: `ℓ(n) > ℓ'(n)` for all sufficiently large `n`. -/
  compressing : ∀ᶠ n in atTop, outLen n < inLen n
  /-- Key generation algorithm `Gen(1ⁿ)`. -/
  gen : NonuniformSampler
  /-- Evaluation algorithm `Eval(1ⁿ, s, y)`. -/
  eval : NonuniformPolyTime (List Bool × List Bool) (List Bool) (encPair encBits encBits) encBits
  /-- Output length guarantee: on `y ∈ {0,1}^{ℓ(n)}`, `Eval(1ⁿ, s, y)` has length `ℓ'(n)`. -/
  eval_length : ∀ᶠ n in atTop, ∀ s ∈ (gen.dist n).support, ∀ y : List Bool,
    y.length = inLen n → (eval.run n (s, y)).length = outLen n
  /-- Collision resistance against all non-uniform PPT adversaries. -/
  collisionResistant :
    ∀ A : NonuniformPPT (List Bool) (List Bool × List Bool) encBits (encPair encBits encBits),
      Negligible (fun n =>
        ((gen.dist n).bind fun s =>
          (A.dist n s).map fun yy =>
            decide (yy.1.length = inLen n ∧ yy.2.length = inLen n ∧
              yy.1 ≠ yy.2 ∧ eval.run n (s, yy.1) = eval.run n (s, yy.2))) true |>.toNNReal)

/-- Existence of Collision-Resistant Hash Functions (Definition 30). -/
@[expose] def CRHFExists : Prop := Nonempty NonuniformCRHF

/-! ### Promise problems and hardness definitions (Section 2) -/

/-- A promise problem over bit-strings (`{0,1}*`), reusing `Cslib.Complexity.PromiseProblem`. -/
abbrev BitPromiseProblem : Type := PromiseProblem (List Bool)

/-- The set of `n`-bit YES instances `L_Y ∩ {0,1}ⁿ`. -/
@[expose] def yesSlice (L : BitPromiseProblem) (n : ℕ) : Set (List Bool) :=
  L.yes ∩ {x | x.length = n}

/-- The set of `n`-bit NO instances `L_N ∩ {0,1}ⁿ`. -/
@[expose] def noSlice (L : BitPromiseProblem) (n : ℕ) : Set (List Bool) :=
  L.no ∩ {x | x.length = n}

/-- The set of `n`-bit promised instances `(L_Y ∪ L_N) ∩ {0,1}ⁿ`. -/
@[expose] def promiseSlice (L : BitPromiseProblem) (n : ℕ) : Set (List Bool) :=
  L.promise ∩ {x | x.length = n}

/-- The expected indicator of `x ∈ L_Y` vs `x ∈ L_N` on `L.promise`: returns `true` for
`x ∈ L_Y` and `false` for `x ∈ L_N`. -/
noncomputable def promiseBit (L : BitPromiseProblem) (x : List Bool) : Bool :=
  by classical exact decide (x ∈ L.yes)

/-- On YES instances `x ∈ L.yes`, `promiseBit L x = true`. -/
theorem promiseBit_of_mem_yes {L : BitPromiseProblem} {x : List Bool} (hx : x ∈ L.yes) :
    promiseBit L x = true := by
  classical
  simp [promiseBit, hx]

/-- On NO instances `x ∈ L.no`, `promiseBit L x = false`. -/
theorem promiseBit_of_mem_no {L : BitPromiseProblem} {x : List Bool} (hx : x ∈ L.no) :
    promiseBit L x = false := by
  classical
  have hnot : x ∉ L.yes := fun hy => Set.disjoint_left.mp L.disjoint hy hx
  simp [promiseBit, hnot]

/-- **Definition 1 (Worst-Case Hardness)**: for every non-uniform PPT algorithm `A` and all
sufficiently large `n`, there is an input `x ∈ (L_Y ∪ L_N) ∩ {0,1}ⁿ` such that
`Pr[A(x) = L(x)] < 2 / 3`. -/
@[expose] def WorstCaseHard (L : BitPromiseProblem) : Prop :=
  ∀ A : NonuniformDistinguisher,
    ∀ᶠ n in atTop, ∃ x ∈ promiseSlice L n,
      ((A.dist n x) (promiseBit L x)).toReal < 2 / 3

/-- **Definition 2 (Average-Case Hardness)**: there is a non-uniform PPT sampler `D` such that
`Pr_{x ← D(1ⁿ)}[x ∉ L_Y ∪ L_N] ≤ 0.1` for all large enough `n`, and for every non-uniform PPT
algorithm `A` and all large enough `n`,
`Pr_{x ← D(1ⁿ)}[A(x) = L(x) ∨ x ∉ L_Y ∪ L_N] ≤ 1/2 + 0.15`. -/
@[expose] def AverageCaseHard (L : BitPromiseProblem) : Prop :=
  ∃ D : NonuniformSampler,
    (∀ᶠ n in atTop, ((D.dist n).toOuterMeasure L.promiseᶜ).toReal ≤ 1 / 10) ∧
    ∀ A : NonuniformDistinguisher,
      ∀ᶠ n in atTop,
        ((((D.dist n).bind fun x => (A.dist n x).map (x, ·)).toOuterMeasure
          {p : List Bool × Bool |
            p.1 ∈ L.yes ∧ p.2 = true ∨ p.1 ∈ L.no ∧ p.2 = false ∨ p.1 ∉ L.promise}).toReal) ≤
          1 / 2 + 3 / 20

/-- **Definition 3 (Two-Sided Average-Case Hardness)**: there are non-uniform PPT samplers `Y`
and `N` mostly sampling from `L_Y` and `L_N` respectively (error `≤ 0.1`) whose outputs cannot
be distinguished by any non-uniform PPT algorithm `A` with advantage greater than `0.3`. -/
@[expose] def TwoSidedAverageCaseHard (L : BitPromiseProblem) : Prop :=
  ∃ Y N : NonuniformSampler,
    (∀ᶠ n in atTop, ((Y.dist n).toOuterMeasure L.yesᶜ).toReal ≤ 1 / 10) ∧
    (∀ᶠ n in atTop, ((N.dist n).toOuterMeasure L.noᶜ).toReal ≤ 1 / 10) ∧
    ∀ A : NonuniformDistinguisher,
      ∀ᶠ n in atTop,
        |(((Y.dist n).bind (A.dist n)) true).toReal -
          (((N.dist n).bind (A.dist n)) true).toReal| ≤ 3 / 10

/-- **Definition 5 (One-Sided Average-Case Hardness)**: there is a non-uniform PPT sampler `N`
mostly sampling from `L_N` (error `≤ 0.1`) such that for every non-uniform PPT algorithm `A`,
there exists a (possibly inefficient) family of distributions `Y_A` mostly over `L_Y`
(error `≤ 0.1`) that `A` cannot distinguish from `N` with advantage greater than `0.3`. -/
@[expose] def OneSidedAverageCaseHard (L : BitPromiseProblem) : Prop :=
  ∃ N : NonuniformSampler,
    (∀ᶠ n in atTop, ((N.dist n).toOuterMeasure L.noᶜ).toReal ≤ 1 / 10) ∧
    ∀ A : NonuniformDistinguisher,
      ∃ Y : ℕ → PMF (List Bool),
        (∀ᶠ n in atTop, ((Y n).toOuterMeasure L.yesᶜ).toReal ≤ 1 / 10) ∧
        ∀ᶠ n in atTop,
          |(((N.dist n).bind (A.dist n)) true).toReal -
            (((Y n).bind (A.dist n)) true).toReal| ≤ 3 / 10

/-- **Definition 5 (Weak One-Sided Average-Case Hardness with Perfect Sampling)**: `N` and every
`Y_A` sample strictly from `L_N` and `L_Y` respectively (error `0`), and there is a constant
`c : ℕ` such that every non-uniform PPT `A` has distinguishing advantage `< 1 - 1 / n ^ c`
for all large enough `n`. -/
@[expose] def WeakOneSidedAverageCaseHardPerfect (L : BitPromiseProblem) : Prop :=
  ∃ (N : NonuniformSampler) (c : ℕ),
    (∀ᶠ n in atTop, ((N.dist n).toOuterMeasure L.noᶜ).toReal = 0) ∧
    ∀ A : NonuniformDistinguisher,
      ∃ Y : ℕ → PMF (List Bool),
        (∀ᶠ n in atTop, ((Y n).toOuterMeasure L.yesᶜ).toReal = 0) ∧
        ∀ᶠ n in atTop,
          |(((N.dist n).bind (A.dist n)) true).toReal -
            (((Y n).bind (A.dist n)) true).toReal| < 1 - 1 / (n : ℝ) ^ c

/-- **Definition 5 (Strong One-Sided Average-Case Hardness with Perfect Sampling)**: `N(1ⁿ)`
outputs `n`-bit instances strictly in `L_N` (as in Section 5), and for every non-uniform PPT
`A`, there exists a family `Y_A` sampling strictly from `L_Y` whose distinguishing advantage from
`N` is negligible in `n`. -/
@[expose] def StrongOneSidedAverageCaseHardPerfect (L : BitPromiseProblem) : Prop :=
  ∃ N : NonuniformSampler,
    (∀ᶠ n in atTop, ∀ x ∈ (N.dist n).support, x ∈ noSlice L n) ∧
    ∀ A : NonuniformDistinguisher,
      ∃ Y : ℕ → PMF (List Bool),
        (∀ᶠ n in atTop, ∀ x ∈ (Y n).support, x ∈ L.yes) ∧
        Negligible (fun n =>
          Real.toNNReal |(((N.dist n).bind (A.dist n)) true).toReal -
            (((Y n).bind (A.dist n)) true).toReal|)

/-! ### Reductions (Section 2.1) -/

/-- **Definition 7 (Karp Reduction with error `ε`)**: a non-uniform PPT algorithm `R` mapping
`L_Y ∩ {0,1}ⁿ` into `L'_Y` and `L_N ∩ {0,1}ⁿ` into `L'_N`, each with error at most `ε(n)`. -/
@[expose] def IsKarpReductionWithError (R : NonuniformAlgorithm)
    (L L' : BitPromiseProblem) (ε : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop,
    (∀ x ∈ yesSlice L n, ((R.dist n x).toOuterMeasure L'.yesᶜ).toReal ≤ ε n) ∧
    (∀ x ∈ noSlice L n, ((R.dist n x).toOuterMeasure L'.noᶜ).toReal ≤ ε n)

/-- **Definition 7 (Karp Reduction)**: error at most `0.1` (`≥ 0.9` correctness). -/
@[expose] def IsKarpReduction (R : NonuniformAlgorithm) (L L' : BitPromiseProblem) : Prop :=
  IsKarpReductionWithError R L L' (fun _ => 1 / 10)

/-- **Definition 7 (Perfect Karp Reduction)**: error `0` (correctness probability `1`). -/
@[expose] def IsPerfectKarpReduction (R : NonuniformAlgorithm) (L L' : BitPromiseProblem) : Prop :=
  IsKarpReductionWithError R L L' (fun _ => 0)

/-- **Definition 8 (Two-Sided Average-Case Karp Reduction)**: a non-uniform PPT `R` with
samplers `Y` and `N` mostly over `L'_Y` and `L'_N` such that `Δ(R(x); N(1ⁿ)) ≤ 0.1` on
`L_N ∩ {0,1}ⁿ` and `Δ(R(x); Y(1ⁿ)) ≤ 0.1` on `L_Y ∩ {0,1}ⁿ`. -/
@[expose] def HasTwoSidedAverageCaseReduction (L L' : BitPromiseProblem) : Prop :=
  ∃ (R : NonuniformAlgorithm) (Y N : NonuniformSampler),
    ∀ᶠ n in atTop,
      ((Y.dist n).toOuterMeasure L'.yesᶜ).toReal ≤ 1 / 10 ∧
      ((N.dist n).toOuterMeasure L'.noᶜ).toReal ≤ 1 / 10 ∧
      (∀ x ∈ noSlice L n, tvDist (R.dist n x) (N.dist n) ≤ 1 / 10) ∧
      (∀ x ∈ yesSlice L n, tvDist (R.dist n x) (Y.dist n) ≤ 1 / 10)

/-- **Definition 10 (One-Sided Average-Case Karp Reduction)**: a non-uniform PPT `R` with a
sampler `N` mostly over `L'_N` such that `Δ(R(x); N(1ⁿ)) ≤ 0.1` on `L_N ∩ {0,1}ⁿ` and
`Pr[R(x) ∉ L'_Y] ≤ 0.1` on `L_Y ∩ {0,1}ⁿ`. -/
@[expose] def HasOneSidedAverageCaseReduction (L L' : BitPromiseProblem) : Prop :=
  ∃ (R : NonuniformAlgorithm) (N : NonuniformSampler),
    ∀ᶠ n in atTop,
      ((N.dist n).toOuterMeasure L'.noᶜ).toReal ≤ 1 / 10 ∧
      (∀ x ∈ noSlice L n, tvDist (R.dist n x) (N.dist n) ≤ 1 / 10) ∧
      (∀ x ∈ yesSlice L n, ((R.dist n x).toOuterMeasure L'.yesᶜ).toReal ≤ 1 / 10)

/-- **Definition 10 (Weak One-Sided Average-Case Karp Reduction with Perfect Sampling)**:
`N` and `R(x)` (for `x ∈ L_Y`) sample strictly from `L'_N` and `L'_Y` (error `0`), and there is
a constant `c : ℕ` with `Δ(R(x); N(1ⁿ)) ≤ 1 - 1 / n ^ c` on `L_N ∩ {0,1}ⁿ`. -/
@[expose] def HasWeakOneSidedAverageCaseReductionPerfect (L L' : BitPromiseProblem) : Prop :=
  ∃ (R : NonuniformAlgorithm) (N : NonuniformSampler) (c : ℕ),
    ∀ᶠ n in atTop,
      ((N.dist n).toOuterMeasure L'.noᶜ).toReal = 0 ∧
      (∀ x ∈ noSlice L n, tvDist (R.dist n x) (N.dist n) ≤ 1 - 1 / (n : ℝ) ^ c) ∧
      (∀ x ∈ yesSlice L n, ((R.dist n x).toOuterMeasure L'.yesᶜ).toReal = 0)

/-! ### Statistical Zero Knowledge and Statistical Randomized Encodings (Section 3) -/

/-- The Statistical Difference promise problem `SD` encoded as bit-strings via `encSDInstance`,
with strict thresholds `> 2 / 3` and `< 1 / 3` as in Definition 12. -/
@[expose] def sdBitProblem : BitPromiseProblem where
  yes := {w | ∃ x : SDInstance, encSDInstance x = w ∧ 2 / 3 < x.distance}
  no := {w | ∃ x : SDInstance, encSDInstance x = w ∧ x.distance < 1 / 3}
  disjoint := Set.disjoint_left.mpr fun _ ⟨x, hx, hgt⟩ ⟨y, hy, hlt⟩ => by
    have hxy : x = y := encSDInstance.injective (hx.trans hy.symm)
    subst hxy
    linarith

/-- **Definition 12 (Statistical Zero Knowledge)**: the class of promise problems admitting a
perfect non-uniform Karp reduction to the Statistical Difference problem `sdBitProblem`. -/
@[expose] def InSZK (L : BitPromiseProblem) : Prop :=
  ∃ R : NonuniformAlgorithm, IsPerfectKarpReduction R L sdBitProblem

/-- **Statistical Randomized Encodings (`SRE`, Section 3 / Applebaum–Raykov)**: a promise problem
`L` admits a non-uniform PPT encoder `E` and two non-uniform PPT simulators `S₀, S₁` with a
(possibly inefficient) statistical decoder `D : List Bool → Bool` achieving privacy error `≤ 0.1`
and correctness error `≤ 0.2`. -/
@[expose] def InSRE (L : BitPromiseProblem) : Prop :=
  ∃ (E : NonuniformAlgorithm) (S₀ S₁ : NonuniformSampler) (D : List Bool → Bool),
    ∀ᶠ n in atTop,
      (∀ x ∈ noSlice L n, tvDist (E.dist n x) (S₀.dist n) ≤ 1 / 10 ∧
        ((E.dist n x).toOuterMeasure {z | D z = true}).toReal ≤ 1 / 5) ∧
      (∀ x ∈ yesSlice L n, tvDist (E.dist n x) (S₁.dist n) ≤ 1 / 10 ∧
        ((E.dist n x).toOuterMeasure {z | D z = false}).toReal ≤ 1 / 5)

/-! ### Composed problems `f ∘ L` and lossy / compressing reductions (Sections 4–5) -/

/-- Flatten a tuple of `m` bit-strings of length `n` into one bit-string of length `m * n`. -/
@[expose] def flattenTuple {m n : ℕ} (xs : Fin m → BitString n) : List Bool :=
  (List.ofFn xs).flatMap List.ofFn

/-- `flattenTuple` equals `(List.ofFn xs).flatMap List.ofFn`. -/
theorem flattenTuple_eq_flatMap {m n : ℕ} (xs : Fin m → BitString n) :
    flattenTuple xs = (List.ofFn xs).flatMap List.ofFn := rfl

/-- The flattened tuple of `m` strings of length `n` has exact length `m * n`. -/
@[simp] theorem length_flattenTuple {m n : ℕ} (xs : Fin m → BitString n) :
    (flattenTuple xs).length = m * n := by
  simp [flattenTuple, List.length_flatMap, List.map_ofFn, Function.comp_def]

/-- Split a bit-string of length `m * n` into `m` chunks of length `n`. -/
@[expose] def unflattenTuple (m n : ℕ) (w : List Bool) : Fin m → BitString n :=
  fun i j => (w.drop (i.val * n)).getD j.val false

/-- Coordinate access for `unflattenTuple`. -/
theorem unflattenTuple_coord (m n : ℕ) (w : List Bool) (i : Fin m) (j : Fin n) :
    unflattenTuple m n w i j = (w.drop (i.val * n)).getD j.val false := rfl

/-- `flattenTuple` equals `List.ofFn` indexed by `Fin.divNat` and `Fin.modNat`. -/
theorem flattenTuple_eq_ofFn {m n : ℕ} (xs : Fin m → BitString n) :
    flattenTuple xs = List.ofFn (fun p : Fin (m * n) => xs (Fin.divNat p) (Fin.modNat p)) := by
  induction m with
  | zero => simp [flattenTuple]
  | succ m' ih =>
    unfold flattenTuple
    rw [List.ofFn_succ, List.flatMap_cons]
    have htail : (List.ofFn fun i : Fin m' => xs i.succ).flatMap List.ofFn =
        List.ofFn (fun p : Fin (m' * n) => xs p.divNat.succ p.modNat) := ih (fun i => xs i.succ)
    rw [htail]
    refine List.ext_getElem ?_ fun k hk1 hk2 => ?_
    · simp [Nat.succ_mul, Nat.add_comm]
    · have hk : k < (m' + 1) * n := by simpa using hk2
      rw [List.getElem_ofFn]
      by_cases hkn : k < n
      · rw [List.getElem_append_left (by simp [hkn]), List.getElem_ofFn]
        have hdiv : Fin.divNat (⟨k, hk⟩ : Fin ((m' + 1) * n)) = 0 := by
          ext; exact Nat.div_eq_of_lt hkn
        have hmod : Fin.modNat (⟨k, hk⟩ : Fin ((m' + 1) * n)) = ⟨k, hkn⟩ := by
          ext; exact Nat.mod_eq_of_lt hkn
        rw [hdiv, hmod]
      · have hge : n ≤ k := Nat.le_of_not_lt hkn
        rw [List.getElem_append_right (by simp [hge]), List.getElem_ofFn]
        have hk' : k - n < m' * n := by
          have : (m' + 1) * n = m' * n + n := Nat.succ_mul m' n
          omega
        have hn_pos : 0 < n := by
          rcases Nat.eq_zero_or_pos n with rfl | hpos
          · simp at hk
          · exact hpos
        have hdiv : (⟨k, hk⟩ : Fin ((m' + 1) * n)).divNat =
            (⟨k - (List.ofFn (xs 0)).length, by simpa using hk'⟩ : Fin (m' * n)).divNat.succ := by
          ext
          simp only [Fin.divNat, Fin.val_succ, List.length_ofFn]
          have h1 : k / n = (k - n) / n + 1 := Nat.div_eq_sub_div hn_pos hge
          omega
        have hmod : (⟨k, hk⟩ : Fin ((m' + 1) * n)).modNat =
            (⟨k - (List.ofFn (xs 0)).length, by simpa using hk'⟩ : Fin (m' * n)).modNat := by
          ext
          simp only [Fin.modNat, List.length_ofFn]
          exact Nat.mod_eq_sub_mod hge
        rw [hdiv, hmod]

/-- Unflattening recovers the original tuple of `m` bit-strings of length `n`. -/
theorem unflattenTuple_flattenTuple {m n : ℕ} (xs : Fin m → BitString n) :
    unflattenTuple m n (flattenTuple xs) = xs := by
  ext i j
  rw [unflattenTuple, flattenTuple_eq_ofFn]
  have hidx : i.val * n + j.val < m * n := by
    calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * n := by ring
      _ ≤ m * n := Nat.mul_le_mul_right n i.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_ofFn]
  simp only [hidx, ↓reduceDIte, Option.getD_some]
  have hdiv : Fin.divNat (⟨i.val * n + j.val, hidx⟩ : Fin (m * n)) = i := by
    ext
    simp only [Fin.divNat]
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (by omega)
    rw [Nat.mul_comm i.val n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : Fin.modNat (⟨i.val * n + j.val, hidx⟩ : Fin (m * n)) = j := by
    ext
    simp only [Fin.modNat]
    rw [Nat.mul_comm i.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  rw [hdiv, hmod]

/-- Flattening `m` bit-strings of length `n` is injective. -/
theorem flattenTuple_injective {m n : ℕ} :
    Function.Injective (flattenTuple (m := m) (n := n)) :=
  Function.LeftInverse.injective unflattenTuple_flattenTuple

/-- A family of partial Boolean functions `f = {f_n : {0,1,⊥}^{m(n)} → {0,1,⊥}}`, represented as
a family of `Option Bool`-valued functions on `Fin (m n) → Bool` (where `none` is `⊥`, `some true`
is `1`, `some false` is `0`; outside the promise of any coordinate the composition is `⊥`). -/
abbrev PartialBoolFamily (m : ℕ → ℕ) : Type :=
  ∀ n, (Fin (m n) → Bool) → Option Bool

/-- The `OR_m` Boolean function family: `true` iff at least one input is `true`. -/
@[expose] def orFamily (m : ℕ → ℕ) : PartialBoolFamily m :=
  fun _ b => some (∃ i, b i = true)

/-- Characterization of `orFamily m n b = some true`. -/
theorem orFamily_eq_some_true {m : ℕ → ℕ} {n : ℕ} {b : Fin (m n) → Bool} :
    orFamily m n b = some true ↔ ∃ i, b i = true := by
  simp [orFamily]

/-- Characterization of `orFamily m n b = some false`. -/
theorem orFamily_eq_some_false {m : ℕ → ℕ} {n : ℕ} {b : Fin (m n) → Bool} :
    orFamily m n b = some false ↔ ∀ i, b i ≠ true := by
  simp [orFamily]

/-- The `AND_m` Boolean function family: `true` iff all inputs are `true`. -/
@[expose] def andFamily (m : ℕ → ℕ) : PartialBoolFamily m :=
  fun _ b => some (∀ i, b i = true)

/-- Characterization of `andFamily m n b = some true`. -/
theorem andFamily_eq_some_true {m : ℕ → ℕ} {n : ℕ} {b : Fin (m n) → Bool} :
    andFamily m n b = some true ↔ ∀ i, b i = true := by
  simp [andFamily]

/-- Characterization of `andFamily m n b = some false`. -/
theorem andFamily_eq_some_false {m : ℕ → ℕ} {n : ℕ} {b : Fin (m n) → Bool} :
    andFamily m n b = some false ↔ ∃ i, b i ≠ true := by
  simp [andFamily]

/-- The `MAJ_m` Boolean function family: `true` iff strictly more than `m(n) / 2` inputs are
`true` (`2 * count > m(n)`). -/
@[expose] def majFamily (m : ℕ → ℕ) : PartialBoolFamily m :=
  fun n b => some (m n < 2 * (Finset.univ.filter fun i => b i = true).card)

/-- Characterization of `majFamily m n b = some true`. -/
theorem majFamily_eq_some_true {m : ℕ → ℕ} {n : ℕ} {b : Fin (m n) → Bool} :
    majFamily m n b = some true ↔
      m n < 2 * (Finset.univ.filter fun i => b i = true).card := by
  simp [majFamily]

/-- Characterization of `majFamily m n b = some false`. -/
theorem majFamily_eq_some_false {m : ℕ → ℕ} {n : ℕ} {b : Fin (m n) → Bool} :
    majFamily m n b = some false ↔
      2 * (Finset.univ.filter fun i => b i = true).card ≤ m n := by
  simp [majFamily]

/-- Composed promise problem `(f ∘ L)_n` on `m(n)`-tuples of `n`-bit strings (Section 4):
`xs ∈ (f ∘ L)_n.yes` iff each `xs i ∈ L_Y ∪ L_N` and `f_n(L(xs 1), …, L(xs m(n))) = 1`, and
`xs ∈ (f ∘ L)_n.no` iff each `xs i ∈ L_Y ∪ L_N` and `f_n(L(xs 1), …, L(xs m(n))) = 0`. -/
@[expose] def composeSlice (m : ℕ → ℕ) (f : PartialBoolFamily m) (L : BitPromiseProblem)
    (n : ℕ) : PromiseProblem (Fin (m n) → BitString n) where
  yes := {xs | ∃ b : Fin (m n) → Bool,
    (∀ i, if b i then List.ofFn (xs i) ∈ L.yes else List.ofFn (xs i) ∈ L.no) ∧
    f n b = some true}
  no := {xs | ∃ b : Fin (m n) → Bool,
    (∀ i, if b i then List.ofFn (xs i) ∈ L.yes else List.ofFn (xs i) ∈ L.no) ∧
    f n b = some false}
  disjoint := by
    refine Set.disjoint_left.mpr ?_
    rintro xs ⟨b₁, hmem₁, hf₁⟩ ⟨b₂, hmem₂, hf₂⟩
    have hb : b₁ = b₂ := by
      funext i
      specialize hmem₁ i
      specialize hmem₂ i
      cases h1 : b₁ i <;> cases h2 : b₂ i
      · rfl
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hmem₁
        simp only [h2, ↓reduceIte] at hmem₂
        exact False.elim (Set.disjoint_left.mp L.disjoint hmem₂ hmem₁)
      · simp only [h1, ↓reduceIte] at hmem₁
        simp only [h2, Bool.false_eq_true, ↓reduceIte] at hmem₂
        exact False.elim (Set.disjoint_left.mp L.disjoint hmem₁ hmem₂)
      · rfl
    rw [hb, hf₂] at hf₁
    exact Option.some.inj hf₁ |> Bool.false_ne_true

/-- A non-uniform `f`-reduction from `f ∘ L` to `L'` with error at most `ε(n)` (Section 4):
at parameter `n`, given the flattened `(m(n) · n)`-bit encoding of `m(n)` inputs of length `n`,
`R` outputs an instance of `L'_Y` (resp. `L'_N`) with error at most `ε(n)`. -/
@[expose] def IsFReductionWithError (R : NonuniformAlgorithm) (m : ℕ → ℕ)
    (f : PartialBoolFamily m) (L L' : BitPromiseProblem) (ε : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop,
    (∀ xs ∈ (composeSlice m f L n).yes,
      ((R.dist n (flattenTuple xs)).toOuterMeasure L'.yesᶜ).toReal ≤ ε n) ∧
    (∀ xs ∈ (composeSlice m f L n).no,
      ((R.dist n (flattenTuple xs)).toOuterMeasure L'.noᶜ).toReal ≤ ε n)

/-- A Karp `f`-reduction (error `≤ 0.1`, Definition 7 / Section 4). -/
@[expose] def IsFReduction (R : NonuniformAlgorithm) (m : ℕ → ℕ)
    (f : PartialBoolFamily m) (L L' : BitPromiseProblem) : Prop :=
  IsFReductionWithError R m f L L' (fun _ => 1 / 10)

/-- A perfect Karp `f`-reduction (error `0`, Definition 7 / Section 4). -/
@[expose] def IsPerfectFReduction (R : NonuniformAlgorithm) (m : ℕ → ℕ)
    (f : PartialBoolFamily m) (L L' : BitPromiseProblem) : Prop :=
  IsFReductionWithError R m f L L' (fun _ => 0)

/-- **Definition 19 (Lossy Algorithm)**: `C` is `t`-lossy on `N`-bit inputs at security parameter
`n` if for every random variable `X` over `{0,1}^N`, `I(X; C(X)) ≤ t`. -/
@[expose] def IsLossyAlg (C : NonuniformAlgorithm) (n N : ℕ) (t : ℝ) : Prop :=
  ∀ X : PMF (BitString N),
    pmfMutualInfo (X.bind fun x => (C.dist n (List.ofFn x)).map (x, ·)) ≤ t

/-- **Definition 20 (Lossy Reduction)**: a Karp reduction `R` is `t`-lossy if for every `n`, it
is `t(n)`-lossy on `n`-bit inputs. -/
@[expose] def IsLossyReduction (R : NonuniformAlgorithm) (t : ℕ → ℝ) : Prop :=
  ∀ n, IsLossyAlg R n n (t n)

/-- **Definition 21 (Lossy `f`-Reduction)**: an `f`-reduction `R` of tuple width `m` is `t`-lossy
if for every `n`, it is `t(n)`-lossy on `(m(n) · n)`-bit inputs. -/
@[expose] def IsLossyFReduction (R : NonuniformAlgorithm) (m : ℕ → ℕ) (t : ℕ → ℝ) : Prop :=
  ∀ n, IsLossyAlg R n (m n * n) (t n)

/-- **Definition 31 (Compressing Algorithm)**: `C` compresses `N`-bit inputs to `t` bits at
security parameter `n` if every output on `x ∈ {0,1}^N` has bit length at most `t`. -/
@[expose] def IsCompressingAlg (C : NonuniformAlgorithm) (n N t : ℕ) : Prop :=
  ∀ x : BitString N, ∀ y ∈ (C.dist n (List.ofFn x)).support, y.length ≤ t

/-- **Definition 31 (Compressing Reduction)**: `R` is `t`-compressing on `n`-bit inputs. -/
@[expose] def IsCompressingReduction (R : NonuniformAlgorithm) (t : ℕ → ℕ) : Prop :=
  ∀ n, IsCompressingAlg R n n (t n)

/-- **Definition 31 (Compressing `f`-Reduction)**: `R` compresses `(m(n) · n)`-bit inputs to
`t(n)` bits for every `n`. -/
@[expose] def IsCompressingFReduction (R : NonuniformAlgorithm) (m t : ℕ → ℕ) : Prop :=
  ∀ n, IsCompressingAlg R n (m n * n) (t n)

/-! ### Helper lemmas on non-uniform algorithms and promise slices -/

/-- Worst-case hardness implies that both `L_Y ∩ {0,1}ⁿ` and `L_N ∩ {0,1}ⁿ` are nonempty for
all sufficiently large `n`. -/
theorem WorstCaseHard.eventually_nonempty_slices {L : BitPromiseProblem}
    (hL : WorstCaseHard L) :
    (∀ᶠ n in atTop, (yesSlice L n).Nonempty) ∧ (∀ᶠ n in atTop, (noSlice L n).Nonempty) := by
  let constTrue : NonuniformDistinguisher :=
    { prog := fun _ => pure true
      advice := fun _ => []
      ppt := (ComputableInPolyTime.const true).isPPTOn
      advicePoly := PolynomiallyBounded.const 0 }
  let constFalse : NonuniformDistinguisher :=
    { prog := fun _ => pure false
      advice := fun _ => []
      ppt := (ComputableInPolyTime.const false).isPPTOn
      advicePoly := PolynomiallyBounded.const 0 }
  constructor
  · filter_upwards [hL constFalse] with n ⟨x, hx, hlt⟩
    rcases hx.1 with hY | hN
    · exact ⟨x, hY, hx.2⟩
    · exfalso
      have hbit : promiseBit L x = false := by
        classical
        simp only [promiseBit, decide_eq_false_iff_not]
        exact Set.disjoint_right.mp L.disjoint hN
      simp only [constFalse, NonuniformPPT.dist, NonuniformPPT.run, ProbComp.eval_pure,
        hbit, PMF.pure_apply_self, ENNReal.toReal_one] at hlt
      linarith
  · filter_upwards [hL constTrue] with n ⟨x, hx, hlt⟩
    rcases hx.1 with hY | hN
    · exfalso
      have hbit : promiseBit L x = true := by
        classical
        simp [promiseBit, hY]
      simp only [constTrue, NonuniformPPT.dist, NonuniformPPT.run, ProbComp.eval_pure,
        hbit, PMF.pure_apply_self, ENNReal.toReal_one] at hlt
      linarith
    · exact ⟨x, hN, hx.2⟩

/-- Combining two advice families by framing the first before the second preserves polynomial
length bounds. -/
theorem polynomiallyBounded_encPair_advice {a₁ a₂ : ℕ → List Bool}
    (h₁ : PolynomiallyBounded (fun n => (a₁ n).length))
    (h₂ : PolynomiallyBounded (fun n => (a₂ n).length)) :
    PolynomiallyBounded (fun n => (encPair encBits encBits (a₁ n, a₂ n)).length) := by
  have hlen : (fun n => (encPair encBits encBits (a₁ n, a₂ n)).length) =
      fun n => 2 * (a₁ n).length + 1 + (a₂ n).length := by
    funext n
    simp
  rw [hlen]
  fun_prop

end Papers.lipics_itcs_2020_81
