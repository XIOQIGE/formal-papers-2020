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

public import Papers.lipics_itcs_2020_81.Basic
import Papers.lipics_itcs_2020_81.DistOWFReductions
import Papers.lipics_itcs_2020_81.OWFToHardness
import Papers.lipics_itcs_2020_81.YaoAmplification
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average-Case Hardness, One-Way Functions, and Reductions (Section 2 & Appendix A)

This module proves the foundational equivalences and worst-case-to-average-case reductions of
Section 2 and Appendix A of Ball–Boyle–Degwekar–Deshpande–Rosen–Vaikuntanathan–Vasudevan
(ITCS 2020):

* **Lemma 4 (`lemma4`)**: Two-sided average-case hardness exists iff non-uniform one-way
  functions exist (`(∃ L, TwoSidedAverageCaseHard L) ↔ OWFExists`).
* **Lemma 6 (`lemma6`)**: Weak one-sided average-case hardness with perfect sampling implies
  non-uniform one-way functions (`(∃ L, WeakOneSidedAverageCaseHardPerfect L) → OWFExists`).
* **Lemma 9 (`lemma9`)**: Any two-sided average-case Karp reduction from a worst-case hard
  problem `L` to `L'` yields two-sided average-case hardness of `L'`.
* **Lemma 11 (`lemma11`, `lemma11_weakPerfect`)**: Any one-sided average-case Karp reduction (or
  weak one-sided reduction with perfect sampling) from a worst-case hard problem `L` to `L'`
  yields one-sided (resp. weak one-sided perfect) average-case hardness of `L'`.

## Main results

* `lemma4`: `(∃ L, TwoSidedAverageCaseHard L) ↔ OWFExists`.
* `lemma6`: `(∃ L, WeakOneSidedAverageCaseHardPerfect L) → OWFExists`.
* `lemma9`: `HasTwoSidedAverageCaseReduction L L' → WorstCaseHard L → TwoSidedAverageCaseHard L'`.
* `lemma11`: `HasOneSidedAverageCaseReduction L L' → WorstCaseHard L → OneSidedAverageCaseHard L'`.
* `lemma11_weakPerfect`: `HasWeakOneSidedAverageCaseReductionPerfect L L' → WorstCaseHard L →
  WeakOneSidedAverageCaseHardPerfect L'`.
-/

open Filter Topology
open scoped BigOperators ENNReal NNReal
open Cslib Cslib.Probability Cslib.ProbComp Cslib.BitString Cslib.Crypto
open Turing.MultiTapeTM

public section

namespace Papers.lipics_itcs_2020_81

/-! ### Lemma 4: Two-sided average-case hardness ↔ OWF -/

/-- **Lemma 4**: There exists a two-sided average-case hard promise problem if and only if
non-uniform one-way functions exist. -/
theorem lemma4 : (∃ L : BitPromiseProblem, TwoSidedAverageCaseHard L) ↔ OWFExists := by
  constructor
  · rintro ⟨L, Y, N, hY, hN, hind⟩
    have hfar : ∀ᶠ n in atTop, (4 / 5 : ℝ) ≤ tvDist (N.dist n) (Y.dist n) := by
      filter_upwards [hY, hN] with n hYn hNn
      have hY_yes : 1 - 1 / 10 ≤ ((Y.dist n).toOuterMeasure L.yes).toReal := by
        have hcomp := PMF.toOuterMeasure_toReal_add_compl (Y.dist n) L.yes
        linarith
      have hN_yes : ((N.dist n).toOuterMeasure L.yes).toReal ≤ 1 / 10 := by
        have hsub : L.yes ⊆ L.noᶜ := fun x hx hno => Set.disjoint_left.mp L.disjoint hx hno
        exact (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
          ((N.dist n).toOuterMeasure.mono hsub)).trans hNn
      have htv := abs_toOuterMeasure_sub_le_tvDist (N.dist n) (Y.dist n) L.yes
      linarith [(abs_le.mp htv).1]
    exact owfExists_of_statFar_compIndist N Y (Δ := 4 / 5) (β := 3 / 10)
      (by norm_num) (by norm_num) hfar fun T => by
        filter_upwards [hind T] with n hn
        exact (abs_le.mp hn).2
  · exact twoSidedAverageCaseHard_of_owfExists

/-! ### Lemma 6: Weak one-sided average-case hardness with perfect sampling → OWF -/

/-- **Lemma 6**: Any promise problem with weak one-sided average-case hardness and perfect
sampling implies the existence of non-uniform one-way functions. -/
theorem lemma6 (h : ∃ L : BitPromiseProblem, WeakOneSidedAverageCaseHardPerfect L) :
    OWFExists := by
  classical
  rcases h with ⟨L, N, c, hN0, hind⟩
  obtain ⟨coinLen, evalN, _, hcoinPoly, hevalPoly, hsuppN, hlawN⟩ := N.exists_seeded_evaluator
  let fn : NonuniformPolyTime (List Bool) (List Bool) encBits encBits :=
    { eval := evalN
      advice := N.advice
      polyTime := hevalPoly
      advicePoly := N.advicePoly }
  let qDen (n : ℕ) : ℕ := max 1 (n ^ c)
  have hqPoly : ComputableInPolyTime qDen encUnary encUnary := by
    dsimp only [qDen]; polytime
  refine owfExists_of_familyWeakOWF hcoinPoly hqPoly (fun n => by dsimp only [qDen]; omega) fn
    fun A => ?_
  -- Build a non-uniform PPT distinguisher `D_A` that runs `A` and verifies the preimage.
  let decAdv := Decoder.pair Decoder.bits Decoder.bits
  let progD : (ℕ × List Bool) × List Bool → ProbComp Bool := fun p => do
    let pair := decAdv.decode p.1.2
    let r' ← A.prog ((p.1.1, pair.2), p.2)
    return decide (r'.length = coinLen p.1.1 ∧ evalN ((p.1.1, pair.1), r') = p.2)
  have hpptD : IsPPTOn (encPair (encPair encUnary encBits) encBits) encBool progD := by
    let e0 := encPair (encPair encUnary encBits) encBits
    let e1 := encPair e0 encBits
    have hn0 : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1) e0 encUnary :=
      (ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.fst _ _)
    have hx0 : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2) e0 encBits :=
      ComputableInPolyTime.snd _ _
    have hdec : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool => decAdv.decode p.1.2) e0 (encPair encBits encBits) :=
      decAdv.computableInPolyTime.comp
        ((ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.fst _ _))
    have hadvF : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool => (decAdv.decode p.1.2).1) e0 encBits :=
      (ComputableInPolyTime.fst encBits encBits).comp hdec
    have hadvA : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool => (decAdv.decode p.1.2).2) e0 encBits :=
      (ComputableInPolyTime.snd encBits encBits).comp hdec
    have hA_run : IsPPTOn e0 encBits
        (fun p => A.prog ((p.1.1, (decAdv.decode p.1.2).2), p.2)) :=
      A.ppt.preprocess ((hn0.prod hadvA).prod hx0)
    have h10 : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × List Bool => q.1)
        e1 e0 := ComputableInPolyTime.fst e0 encBits
    have hr' : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × List Bool => q.2)
        e1 encBits := ComputableInPolyTime.snd e0 encBits
    have hlen_eq : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × List Bool) × List Bool =>
          decide (q.2.length = coinLen q.1.1.1)) e1 encBool :=
      ComputableInPolyTime.decide_eq' (ComputableInPolyTime.length_bits.comp hr')
        (hcoinPoly.comp (hn0.comp h10))
    have hval_eq : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × List Bool) × List Bool =>
          decide (evalN ((q.1.1.1, (decAdv.decode q.1.1.2).1), q.2) = q.1.2)) e1 encBool :=
      ComputableInPolyTime.decide_eq'
        (hevalPoly.comp (((hn0.comp h10).prod (hadvF.comp h10)).prod hr')) (hx0.comp h10)
    have hchk : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × List Bool) × List Bool =>
          decide (q.2.length = coinLen q.1.1.1 ∧
            evalN ((q.1.1.1, (decAdv.decode q.1.1.2).1), q.2) = q.1.2)) e1 encBool :=
      ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.bool_and' hlen_eq hval_eq) fun _ => by
        simp
    exact hA_run.bind_with hchk.isPPTOn
  let advD (n : ℕ) : List Bool := encPair encBits encBits (fn.advice n, A.advice n)
  have hadvD : PolynomiallyBounded (fun n => (advD n).length) := by
    obtain ⟨cf, df, hcf⟩ := polynomiallyBounded_iff_le.mp fn.advicePoly
    obtain ⟨ca, da, hca⟩ := polynomiallyBounded_iff_le.mp A.advicePoly
    refine polynomiallyBounded_iff_le.mpr ⟨2 * cf + ca + 1, max df da, fun n => ?_⟩
    simp only [advD, length_encPair, encBits_apply]
    have h1 := (hcf n).trans (Nat.mul_le_mul_left cf
      (Nat.pow_le_pow_right (by omega) (le_max_left df da)))
    have h2 := (hca n).trans (Nat.mul_le_mul_left ca
      (Nat.pow_le_pow_right (by omega) (le_max_right df da)))
    have h3 : 1 ≤ (n + 1) ^ max df da := Nat.one_le_pow _ _ (by omega)
    nlinarith
  let D_A : NonuniformDistinguisher :=
    { prog := progD
      advice := advD
      ppt := hpptD
      advicePoly := hadvD }
  obtain ⟨Y, hY0, hgap⟩ := hind D_A
  filter_upwards [hN0, hY0, hgap, eventually_ge_atTop 1] with n hNn hYn hgn hn1
  -- Show `Pr[D_A(Y n) = true] = 0` because every output of `evalN` lies in `L.no`, disjoint from
  -- `L.yes`, while `Y n` is supported strictly inside `L.yes`.
  have hY_zero : (((Y n).bind (D_A.dist n)) true).toReal = 0 := by
    have hsuppY : ∀ y ∈ (Y n).support, y ∈ L.yes := by
      intro y hy
      by_contra hnot
      have hle : (Y n y).toReal ≤ ((Y n).toOuterMeasure L.yesᶜ).toReal := by
        refine ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) ?_
        rw [PMF.toOuterMeasure_apply]
        have hsing := le_tsum (L.yesᶜ.indicator (Y n)) y
        simpa [Set.indicator, hnot] using hsing
      have hpos : 0 < (Y n y).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hy) (PMF.apply_ne_top _ _)
      linarith
    have hsuppN_no : ∀ y ∈ (N.dist n).support, y ∈ L.no := by
      intro y hy
      by_contra hnot
      have hle : (N.dist n y).toReal ≤ ((N.dist n).toOuterMeasure L.noᶜ).toReal := by
        refine ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) ?_
        rw [PMF.toOuterMeasure_apply]
        have hsing := le_tsum (L.noᶜ.indicator (N.dist n)) y
        simpa [Set.indicator, hnot] using hsing
      have hpos : 0 < (N.dist n y).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hy) (PMF.apply_ne_top _ _)
      linarith
    have hzero_enn : ((Y n).bind (D_A.dist n)) true = 0 := by
      rw [PMF.bind_apply, tsum_eq_zero_iff]
      intro y
      by_cases hy : Y n y = 0
      · simp [hy]
      · have hy_yes : y ∈ L.yes := hsuppY y hy
        have hDy : D_A.dist n y true = 0 := by
          simp only [D_A, NonuniformPPT.dist_eq_eval, progD, advD, decAdv.decode_enc,
            ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply, PMF.pure_apply,
            tsum_eq_zero_iff]
          intro r'
          have hne : evalN ((n, fn.advice n), r') ≠ y := fun heq => by
            have hno : y ∈ L.no := hsuppN_no y (heq ▸ hsuppN n r')
            exact Set.disjoint_left.mp L.disjoint hy_yes hno
          simp [hne]
        simp [hDy]
    simp [hzero_enn]
  -- Show `Pr[D_A(N n) = true]` equals the inversion success probability of `A` on `fn`.
  have hN_eq : (((N.dist n).bind (D_A.dist n)) true).toReal =
      (((BitString.uniformList (coinLen n)).bind fun x =>
        (A.dist n (fn.run n x)).map fun x' =>
          decide (x'.length = coinLen n ∧ fn.run n x' = fn.run n x)) true).toReal := by
    congr 1; refine congrArg (fun p : PMF Bool => p true) ?_
    rw [hlawN n, PMF.bind_map]
    congr 1; funext x
    simp only [D_A, NonuniformPPT.dist_eq_eval, progD, advD, decAdv.decode_enc,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, fn, NonuniformPolyTime.run_eq_eval,
      Function.comp_def]
    rfl
  rw [hY_zero, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg, hN_eq] at hgn
  have hq_eq : (qDen n : ℝ) = (n : ℝ) ^ c := by
    have hpos : 1 ≤ n ^ c := Nat.one_le_pow c n hn1
    dsimp only [qDen]; rw [max_eq_right hpos]; push_cast; rfl
  rw [hq_eq]
  exact hgn.le

/-! ### Shared Hoeffding threshold-decider helper for Lemmas 9 and 11 -/

/-- If a reduction `R` and distinguisher `A` separate `noSlice L n` (within distance `rNo n` of
center `pCenter n`) from `yesSlice L n` (at distance at least `rYes n` from `pCenter n`) for
infinitely many `n`, with inverse-polynomial gap `rYes n - rNo n`, then `L` cannot be
worst-case hard. -/
theorem not_worstCaseHard_of_frequent_distinguish_gap
    {L : BitPromiseProblem} (R : NonuniformAlgorithm) (A : NonuniformDistinguisher)
    (M : ℕ → ℕ) (hM_poly : ComputableInPolyTime M encUnary encUnary)
    (pCenter rNo rYes γ : ℕ → ℝ)
    (hγ_pos : ∀ n, 0 < γ n)
    (hhoeff : ∀ᶠ n in atTop, 2 * Real.exp (-2 * (M n : ℝ) * (γ n) ^ 2) < 1 / 3)
    (hfreq : ∃ᶠ n in atTop,
      (0 ≤ pCenter n ∧ pCenter n ≤ 1) ∧
      (0 ≤ rNo n ∧ rYes n ≤ 1 ∧ rNo n + 2 * γ n + 4 / (M n : ℝ) ≤ rYes n) ∧
      (∀ x ∈ noSlice L n,
        |(((R.dist n x).bind (A.dist n)) true).toReal - pCenter n| ≤ rNo n) ∧
      (∀ x ∈ yesSlice L n,
        rYes n ≤ |(((R.dist n x).bind (A.dist n)) true).toReal - pCenter n|)) :
    ¬ WorstCaseHard L := by
  classical
  intro hL
  -- Construct a non-uniform PPT decider `B` repeating `A(R(x))` `M n` times and checking if the
  -- empirical count of `true` differs from `centerNat n` by at least `radNat n`.
  let decAdv := Decoder.pair Decoder.bits (Decoder.pair Decoder.bits
    (Decoder.pair Decoder.unary Decoder.unary))
  let oneTrial : (ℕ × List Bool) × List Bool → ProbComp Bool := fun p => do
    let dec := decAdv.decode p.1.2
    let y ← R.prog ((p.1.1, dec.1), p.2)
    A.prog ((p.1.1, dec.2.1), y)
  let progB : (ℕ × List Bool) × List Bool → ProbComp Bool := fun p => do
    let dec := decAdv.decode p.1.2
    let center := dec.2.2.1
    let rad := dec.2.2.2
    let outs ← OracleComp.replicate (M p.1.1) (oneTrial p)
    let cnt := outs.countP id
    return decide (center + rad ≤ cnt ∨ cnt + rad ≤ center)
  have hppt_trial : IsPPTOn (encPair (encPair encUnary encBits) encBits) encBool oneTrial := by
    let e0 := encPair (encPair encUnary encBits) encBits
    let e1 := encPair e0 encBits
    have hn0 : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1) e0 encUnary :=
      (ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.fst _ _)
    have hx0 : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2) e0 encBits :=
      ComputableInPolyTime.snd _ _
    have hdec : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool => decAdv.decode p.1.2)
        e0 (encPair encBits (encPair encBits (encPair encUnary encUnary))) :=
      decAdv.computableInPolyTime.comp
        ((ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.fst _ _))
    have hadvR : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool => (decAdv.decode p.1.2).1) e0 encBits :=
      (ComputableInPolyTime.fst _ _).comp hdec
    have hadvA : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool => (decAdv.decode p.1.2).2.1) e0 encBits :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hdec)
    have hR_run : IsPPTOn e0 encBits (fun p => R.prog ((p.1.1, (decAdv.decode p.1.2).1), p.2)) :=
      R.ppt.preprocess ((hn0.prod hadvR).prod hx0)
    have h10 : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × List Bool => q.1)
        e1 e0 := ComputableInPolyTime.fst e0 encBits
    have hA_run : IsPPTOn e1 encBool
        (fun q => A.prog ((q.1.1.1, (decAdv.decode q.1.1.2).2.1), q.2)) :=
      A.ppt.preprocess (((hn0.comp h10).prod (hadvA.comp h10)).prod (ComputableInPolyTime.snd _ _))
    exact hR_run.bind_with hA_run
  have hpptB : IsPPTOn (encPair (encPair encUnary encBits) encBits) encBool progB := by
    let e0 := encPair (encPair encUnary encBits) encBits
    let e1 := encPair e0 (encList encBool)
    have hn0 : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1) e0 encUnary :=
      (ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.fst _ _)
    have hrep : IsPPTOn e0 (encList encBool) (fun p => OracleComp.replicate (M p.1.1) (oneTrial p))
      :=
      hppt_trial.replicate (hM_poly.comp hn0)
    have h10 : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × List Bool) × List Bool => q.1) e1 e0 :=
      ComputableInPolyTime.fst e0 (encList encBool)
    have hdec1 : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × List Bool) × List Bool => decAdv.decode q.1.1.2)
        e1 (encPair encBits (encPair encBits (encPair encUnary encUnary))) :=
      decAdv.computableInPolyTime.comp
        ((ComputableInPolyTime.snd encUnary encBits).comp
          ((ComputableInPolyTime.fst _ _).comp h10))
    have hctr : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × List Bool) × List Bool => (decAdv.decode q.1.1.2).2.2.1)
        e1 encUnary :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hdec1))
    have hrad : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × List Bool) × List Bool => (decAdv.decode q.1.1.2).2.2.2)
        e1 encUnary :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hdec1))
    have hcnt : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × List Bool) × List Bool => q.2.countP id) e1 encUnary :=
      ComputableInPolyTime.countPWith (encP := encBool) (encA := encBool) (encL := encList encBool)
        (test := fun p : Bool × Bool => p.2) (ComputableInPolyTime.snd encBool encBool)
        (.const false) (ComputableInPolyTime.snd e0 (encList encBool))
    have hc1 : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × List Bool) × List Bool =>
          decide ((decAdv.decode q.1.1.2).2.2.1 + (decAdv.decode q.1.1.2).2.2.2 ≤ q.2.countP id))
        e1 encBool :=
      ComputableInPolyTime.unary_le.comp ((hctr.unary_add' hrad).prod hcnt)
    have hc2 : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × List Bool) × List Bool =>
          decide (q.2.countP id + (decAdv.decode q.1.1.2).2.2.2 ≤ (decAdv.decode q.1.1.2).2.2.1))
        e1 encBool :=
      ComputableInPolyTime.unary_le.comp ((hcnt.unary_add' hrad).prod hctr)
    have hdec_out : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × List Bool) × List Bool =>
          decide ((decAdv.decode q.1.1.2).2.2.1 + (decAdv.decode q.1.1.2).2.2.2 ≤ q.2.countP id ∨
            q.2.countP id + (decAdv.decode q.1.1.2).2.2.2 ≤ (decAdv.decode q.1.1.2).2.2.1))
        e1 encBool :=
      ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.bool_or' hc1 hc2) fun _ => by simp
    exact hrep.bind_with hdec_out.isPPTOn
  let ctrNat (n : ℕ) : ℕ := min (M n) (Nat.floor ((M n : ℝ) * pCenter n))
  let radNat (n : ℕ) : ℕ := min (M n) (Nat.ceil ((M n : ℝ) * ((rNo n + rYes n) / 2)))
  let advB (n : ℕ) : List Bool :=
    encPair encBits (encPair encBits (encPair encUnary encUnary))
      (R.advice n, (A.advice n, (ctrNat n, radNat n)))
  have hadvB : PolynomiallyBounded (fun n => (advB n).length) := by
    obtain ⟨cr, dr, hcr⟩ := polynomiallyBounded_iff_le.mp R.advicePoly
    obtain ⟨ca, da, hca⟩ := polynomiallyBounded_iff_le.mp A.advicePoly
    obtain ⟨cm, dm, hcm⟩ := polynomiallyBounded_iff_le.mp hM_poly.polynomiallyBounded
    refine polynomiallyBounded_iff_le.mpr
      ⟨2 * cr + 4 * ca + 8 * cm + 20, max dr (max da dm), fun n => ?_⟩
    simp only [advB, length_encPair, encBits_apply, encUnary_apply, List.length_replicate]
    have h1 := (hcr n).trans (Nat.mul_le_mul_left cr
      (Nat.pow_le_pow_right (by omega) (le_max_left dr (max da dm))))
    have h2 := (hca n).trans (Nat.mul_le_mul_left ca
      (Nat.pow_le_pow_right (by omega) ((le_max_left da dm).trans (le_max_right dr (max da dm)))))
    have h3 := (hcm n).trans (Nat.mul_le_mul_left cm
      (Nat.pow_le_pow_right (by omega) ((le_max_right da dm).trans (le_max_right dr (max da dm)))))
    have hctr_le : ctrNat n ≤ M n := min_le_left _ _
    have hrad_le : radNat n ≤ M n := min_le_left _ _
    have hpow1 : 1 ≤ (n + 1) ^ max dr (max da dm) := Nat.one_le_pow _ _ (by omega)
    nlinarith
  let B : NonuniformDistinguisher :=
    { prog := progB
      advice := advB
      ppt := hpptB
      advicePoly := hadvB }
  -- Combine `hfreq`, `hhoeff`, and `hL B` to reach a contradiction at a single large `n`.
  obtain ⟨n, ⟨⟨hp0, hp1⟩, ⟨hrNo0, hrYes1, hsep⟩, hno_n, hyes_n⟩, hhf, ⟨x, hx_prom, hBx_lt⟩⟩ :=
    (hfreq.and_eventually (hhoeff.and (hL B))).exists
  have hM_pos : 0 < M n := by
    by_contra h0
    have hM0 : M n = 0 := by omega
    rw [hM0] at hhf
    norm_num at hhf
  have hMR_pos : (0 : ℝ) < (M n : ℝ) := Nat.cast_pos.mpr hM_pos
  -- Compute exact law of `B.dist n x` as a threshold on `PMF.pi` of `M n` i.i.d. `Bool` trials.
  let pTrial : PMF Bool := (R.dist n x).bind (A.dist n)
  have hB_law : B.dist n x =
      (PMF.pi fun _ : Fin (M n) => pTrial).map fun v =>
        let cnt : ℕ := (List.ofFn v).countP id
        decide (ctrNat n + radNat n ≤ cnt ∨ cnt + radNat n ≤ ctrNat n) := by
    simp only [B, NonuniformPPT.dist_eq_eval, progB, advB, decAdv.decode_enc,
      ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_replicate, oneTrial, pTrial]
    rw [PMF.bind_map, PMF.map]
    rfl
  -- Note `ctrNat n = Nat.floor ((M n : ℝ) * pCenter n)`.
  have hctr_eq : (ctrNat n : ℝ) = (Nat.floor ((M n : ℝ) * pCenter n) : ℝ) := by
    have hle : Nat.floor ((M n : ℝ) * pCenter n) ≤ M n :=
      Nat.floor_le_of_le (by nlinarith)
    dsimp only [ctrNat]; rw [min_eq_right hle]
  let μ : ℝ := (pTrial true).toReal
  have hμ_bounds : 0 ≤ μ ∧ μ ≤ 1 := ⟨ENNReal.toReal_nonneg, PMF.toReal_apply_le_one pTrial true⟩
  -- Hoeffding bound on empirical count `∑ j, (if v j then 1 else 0)` deviating by `M n * γ n`.
  have hhoeff_bad :
      ((PMF.pi fun _ : Fin (M n) => pTrial).toOuterMeasure
        { v | (M n : ℝ) * γ n ≤ |(∑ j : Fin (M n), if v j then (1 : ℝ) else 0) -
          (M n : ℝ) * μ| }).toReal < 1 / 3 := by
    have hconc := PMF.pi_sum_abs_sub_mean_ge_card_mul (p := fun _ : Fin (M n) => pTrial)
      (score := fun _ b => if b then (1 : ℝ) else 0)
      (fun _ b _ => by cases b <;> simp) (hγ_pos n).le
    have hmean : ∑ _j : Fin (M n), ∑ b : Bool,
        (pTrial b).toReal * (if b then (1 : ℝ) else 0) = (M n : ℝ) * μ := by
      simp [μ]
    rw [hmean, Fintype.card_fin] at hconc
    exact hconc.trans_lt hhf
  have hcnt_eq : ∀ v : Fin (M n) → Bool,
      ((List.ofFn v).countP id : ℝ) = ∑ j : Fin (M n), if v j then (1 : ℝ) else 0 := by
    intro v
    have hnat : (List.ofFn v).countP id = ∑ j : Fin (M n), if v j then 1 else 0 := by
      rw [List.countP_eq_length_filter]
      have h1 : ∀ l : List Bool, (l.filter id).length =
        (l.map fun b => if b then 1 else 0).sum := by
        intro l; induction l with
        | nil => simp
        | cons b bs ih => cases b <;> simp [ih, add_comm]
      rw [h1, List.map_ofFn, List.sum_ofFn]; rfl
    rw [hnat]; push_cast; rfl
  -- Case split on `x ∈ yesSlice L n` vs `x ∈ noSlice L n`.
  rcases hx_prom with ⟨hx_yes | hx_no, hx_len⟩
  · -- `x ∈ yesSlice L n`: `promiseBit L x = true` and `rYes n ≤ |μ - pCenter n|`.
    have hx_slice : x ∈ yesSlice L n := ⟨hx_yes, hx_len⟩
    have hgap_x : rYes n ≤ |μ - pCenter n| := hyes_n x hx_slice
    have hbit : promiseBit L x = true := promiseBit_of_mem_yes hx_yes
    rw [hbit] at hBx_lt
    -- Any `v` where `B` outputs `false` must violate the Hoeffding event!
    have hfail_sub : (fun v : Fin (M n) → Bool =>
        let cnt := (List.ofFn v).countP id
        decide (ctrNat n + radNat n ≤ cnt ∨ cnt + radNat n ≤ ctrNat n)) ⁻¹' {false} ⊆
        { v | (M n : ℝ) * γ n ≤ |(∑ j : Fin (M n), if v j then (1 : ℝ) else 0) -
          (M n : ℝ) * μ| } := by
      intro v hv
      simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_false_iff_not, not_or,
        not_le] at hv
      have hcntR : ((List.ofFn v).countP id : ℝ) = ∑ j : Fin (M n), if v j then (1 : ℝ) else 0 :=
        hcnt_eq v
      have hlt1 : (∑ j : Fin (M n), if v j then (1 : ℝ) else 0) < (ctrNat n : ℝ) +
        (radNat n : ℝ) := by
        rw [← hcntR]; exact_mod_cast hv.1
      have hlt2 : (ctrNat n : ℝ) < (∑ j : Fin (M n), if v j then (1 : ℝ) else 0) +
        (radNat n : ℝ) := by
        rw [← hcntR]; exact_mod_cast hv.2
      have habs_cnt : |(∑ j : Fin (M n), if v j then (1 : ℝ) else 0) - (ctrNat n : ℝ)| <
          (radNat n : ℝ) := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hctr_close : (M n : ℝ) * pCenter n - 1 < (ctrNat n : ℝ) ∧
          (ctrNat n : ℝ) ≤ (M n : ℝ) * pCenter n := by
        rw [hctr_eq]
        exact ⟨by linarith [Nat.lt_floor_add_one ((M n : ℝ) * pCenter n)],
          Nat.floor_le (by positivity)⟩
      have hrad_le : (radNat n : ℝ) ≤ (M n : ℝ) * ((rNo n + rYes n) / 2) + 1 := by
        have h1 : (radNat n : ℝ) ≤ (Nat.ceil ((M n : ℝ) * ((rNo n + rYes n) / 2)) : ℝ) := by
          exact_mod_cast min_le_right (M n) _
        have hpos_div : (0 : ℝ) < 4 / (M n : ℝ) := by positivity
        have h2 : (Nat.ceil ((M n : ℝ) * ((rNo n + rYes n) / 2)) : ℝ) <
            (M n : ℝ) * ((rNo n + rYes n) / 2) + 1 :=
          Nat.ceil_lt_add_one (mul_nonneg hMR_pos.le (by linarith [hγ_pos n, hsep, hrNo0,
            hpos_div]))
        linarith
      have hM_mul_sep : (M n : ℝ) * rNo n + 2 * (M n : ℝ) * γ n + 4 ≤ (M n : ℝ) * rYes n := by
        have h1 := mul_le_mul_of_nonneg_left hsep hMR_pos.le
        have h2 : (M n : ℝ) * (rNo n + 2 * γ n + 4 / (M n : ℝ)) =
            (M n : ℝ) * rNo n + 2 * (M n : ℝ) * γ n + 4 := by field_simp
        linarith
      have hdist_ctr : (M n : ℝ) * rYes n - 1 < |(M n : ℝ) * μ - (ctrNat n : ℝ)| := by
        have h1 : (M n : ℝ) * rYes n ≤ |(M n : ℝ) * μ - (M n : ℝ) * pCenter n| := by
          rw [← mul_sub, abs_mul, abs_of_pos hMR_pos]
          exact mul_le_mul_of_nonneg_left hgap_x hMR_pos.le
        have h2 : |(M n : ℝ) * pCenter n - (ctrNat n : ℝ)| < 1 :=
          abs_lt.mpr ⟨by linarith, by linarith⟩
        have htri := abs_sub_abs_le_abs_sub ((M n : ℝ) * μ - (M n : ℝ) * pCenter n)
          ((ctrNat n : ℝ) - (M n : ℝ) * pCenter n)
        rw [show ((M n : ℝ) * μ - (M n : ℝ) * pCenter n) -
          ((ctrNat n : ℝ) - (M n : ℝ) * pCenter n) = (M n : ℝ) * μ - (ctrNat n : ℝ) by ring] at htri
        rw [abs_sub_comm] at h2
        linarith
      have htri2 := abs_sub_abs_le_abs_sub ((M n : ℝ) * μ - (ctrNat n : ℝ))
        ((∑ j : Fin (M n), if v j then (1 : ℝ) else 0) - (ctrNat n : ℝ))
      rw [show ((M n : ℝ) * μ - (ctrNat n : ℝ)) -
          ((∑ j : Fin (M n), if v j then (1 : ℝ) else 0) - (ctrNat n : ℝ)) =
          -((∑ j : Fin (M n), if v j then (1 : ℝ) else 0) - (M n : ℝ) * μ) by ring,
        abs_neg] at htri2
      simp only [Set.mem_ofPred_eq]
      linarith
    have hfalse_lt : (B.dist n x false).toReal < 1 / 3 := by
      have hsing : (B.dist n x false).toReal = ((B.dist n x).toOuterMeasure {false}).toReal := by
        simp
      rw [hsing, hB_law, PMF.toOuterMeasure_map_apply]
      exact (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
        ((PMF.pi _).toOuterMeasure.mono hfail_sub)).trans_lt hhoeff_bad
    have hsum1 : (B.dist n x true).toReal + (B.dist n x false).toReal = 1 := by
      have h1 := congrArg ENNReal.toReal (B.dist n x).tsum_coe
      rwa [tsum_fintype, Fintype.sum_bool,
        ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        ENNReal.toReal_one] at h1
    linarith
  · -- `x ∈ noSlice L n`: `promiseBit L x = false` and `|μ - pCenter n| ≤ rNo n`.
    have hx_slice : x ∈ noSlice L n := ⟨hx_no, hx_len⟩
    have hgap_x : |μ - pCenter n| ≤ rNo n := hno_n x hx_slice
    have hbit : promiseBit L x = false := promiseBit_of_mem_no hx_no
    rw [hbit] at hBx_lt
    have hfail_sub : (fun v : Fin (M n) → Bool =>
        let cnt := (List.ofFn v).countP id
        decide (ctrNat n + radNat n ≤ cnt ∨ cnt + radNat n ≤ ctrNat n)) ⁻¹' {true} ⊆
        { v | (M n : ℝ) * γ n ≤ |(∑ j : Fin (M n), if v j then (1 : ℝ) else 0) -
          (M n : ℝ) * μ| } := by
      intro v hv
      simp only [Set.mem_preimage, Set.mem_singleton_iff, decide_eq_true_eq] at hv
      have hcntR : ((List.ofFn v).countP id : ℝ) = ∑ j : Fin (M n), if v j then (1 : ℝ) else 0 :=
        hcnt_eq v
      have habs_cnt : (radNat n : ℝ) ≤
          |(∑ j : Fin (M n), if v j then (1 : ℝ) else 0) - (ctrNat n : ℝ)| := by
        rcases hv with h1 | h2
        · have h1R : (ctrNat n : ℝ) + (radNat n : ℝ) ≤
              ∑ j : Fin (M n), if v j then (1 : ℝ) else 0 := by rw [← hcntR]; exact_mod_cast h1
          exact (by linarith : (radNat n : ℝ) ≤ _).trans (le_abs_self _)
        · have h2R : (∑ j : Fin (M n), if v j then (1 : ℝ) else 0) + (radNat n : ℝ) ≤
              (ctrNat n : ℝ) := by rw [← hcntR]; exact_mod_cast h2
          exact (by linarith : (radNat n : ℝ) ≤ -(_)).trans (neg_le_abs _)
      have hctr_close : (M n : ℝ) * pCenter n - 1 < (ctrNat n : ℝ) ∧
          (ctrNat n : ℝ) ≤ (M n : ℝ) * pCenter n := by
        rw [hctr_eq]
        exact ⟨by linarith [Nat.lt_floor_add_one ((M n : ℝ) * pCenter n)],
          Nat.floor_le (by positivity)⟩
      have hM_mul_sep : (M n : ℝ) * rNo n + 2 * (M n : ℝ) * γ n + 4 ≤ (M n : ℝ) * rYes n := by
        have h1 := mul_le_mul_of_nonneg_left hsep hMR_pos.le
        have h2 : (M n : ℝ) * (rNo n + 2 * γ n + 4 / (M n : ℝ)) =
            (M n : ℝ) * rNo n + 2 * (M n : ℝ) * γ n + 4 := by field_simp
        linarith
      -- Either `radNat n = M n` or `radNat n = ceil(M * (rNo + rYes) / 2)`.
      have hrad_ge : (M n : ℝ) * rNo n + (M n : ℝ) * γ n + 1 ≤ (radNat n : ℝ) ∨
          (radNat n : ℝ) = (M n : ℝ) := by
        by_cases hle : Nat.ceil ((M n : ℝ) * ((rNo n + rYes n) / 2)) ≤ M n
        · left
          have heq : radNat n = Nat.ceil ((M n : ℝ) * ((rNo n + rYes n) / 2)) := min_eq_right hle
          rw [heq]
          have hcl := Nat.le_ceil ((M n : ℝ) * ((rNo n + rYes n) / 2))
          linarith
        · right
          have heq : radNat n = M n := min_eq_left (le_of_not_ge hle)
          rw [heq]
      have hdist_ctr : |(M n : ℝ) * μ - (ctrNat n : ℝ)| ≤ (M n : ℝ) * rNo n + 1 := by
        have h1 : |(M n : ℝ) * μ - (M n : ℝ) * pCenter n| ≤ (M n : ℝ) * rNo n := by
          rw [← mul_sub, abs_mul, abs_of_pos hMR_pos]
          exact mul_le_mul_of_nonneg_left hgap_x hMR_pos.le
        have h2 : |(M n : ℝ) * pCenter n - (ctrNat n : ℝ)| ≤ 1 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        have htri := abs_add_le ((M n : ℝ) * μ - (M n : ℝ) * pCenter n)
          ((M n : ℝ) * pCenter n - (ctrNat n : ℝ))
        rw [show ((M n : ℝ) * μ - (M n : ℝ) * pCenter n) +
          ((M n : ℝ) * pCenter n - (ctrNat n : ℝ)) = (M n : ℝ) * μ - (ctrNat n : ℝ) by ring] at htri
        linarith
      have htri2 := abs_sub_abs_le_abs_sub
        ((∑ j : Fin (M n), if v j then (1 : ℝ) else 0) - (ctrNat n : ℝ))
        ((M n : ℝ) * μ - (ctrNat n : ℝ))
      rw [show ((∑ j : Fin (M n), if v j then (1 : ℝ) else 0) - (ctrNat n : ℝ)) -
          ((M n : ℝ) * μ - (ctrNat n : ℝ)) =
          (∑ j : Fin (M n), if v j then (1 : ℝ) else 0) - (M n : ℝ) * μ by ring] at htri2
      simp only [Set.mem_ofPred_eq]
      rcases hrad_ge with hge | hM_eq
      · linarith
      · have hMrYes : (M n : ℝ) * rYes n ≤ (M n : ℝ) := by nlinarith
        have hMγ_pos : 0 < (M n : ℝ) * γ n := mul_pos hMR_pos (hγ_pos n)
        linarith
    have htrue_lt : (B.dist n x true).toReal < 1 / 3 := by
      have hsing : (B.dist n x true).toReal = ((B.dist n x).toOuterMeasure {true}).toReal := by
        simp
      rw [hsing, hB_law, PMF.toOuterMeasure_map_apply]
      exact (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
        ((PMF.pi _).toOuterMeasure.mono hfail_sub)).trans_lt hhoeff_bad
    have hsum1 : (B.dist n x true).toReal + (B.dist n x false).toReal = 1 := by
      have h1 := congrArg ENNReal.toReal (B.dist n x).tsum_coe
      rwa [tsum_fintype, Fintype.sum_bool,
        ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
        ENNReal.toReal_one] at h1
    linarith

/-! ### Lemma 9: Two-sided average-case reductions preserve hardness -/

/-- **Lemma 9**: If `L` is worst-case hard and has a two-sided average-case Karp reduction to `L'`,
then `L'` is two-sided average-case hard. -/
theorem lemma9 {L L' : BitPromiseProblem}
    (hred : HasTwoSidedAverageCaseReduction L L') (hL : WorstCaseHard L) :
    TwoSidedAverageCaseHard L' := by
  rcases hred with ⟨R, Y, N, hred_ev⟩
  refine ⟨Y, N, hred_ev.mono fun _ h => h.1, hred_ev.mono fun _ h => h.2.1, fun A => ?_⟩
  by_contra hnot
  have hfreqA : ∃ᶠ n in atTop,
      (3 / 10 : ℝ) < |(((Y.dist n).bind (A.dist n)) true).toReal -
        (((N.dist n).bind (A.dist n)) true).toReal| := by
    exact (Filter.not_eventually.mp hnot).mono fun _ h => lt_of_not_ge h
  refine not_worstCaseHard_of_frequent_distinguish_gap R A (fun _ => 1000) (by polytime)
    (fun n => (((N.dist n).bind (A.dist n)) true).toReal)
    (fun _ => 1 / 10) (fun _ => 1 / 5) (fun _ => 1 / 25) (fun _ => by norm_num) ?_ ?_ hL
  · refine Eventually.of_forall fun _ => ?_
    have hexp : Real.exp (-(16 / 5 : ℝ)) < 1 / 6 := by
      have h1 : (6 : ℝ) < Real.exp (16 / 5 : ℝ) := by
        have hsq : Real.exp (16 / 5 : ℝ) = (Real.exp (8 / 5 : ℝ)) ^ 2 := by
          rw [← Real.exp_nat_mul]; congr 1; norm_num
        have h85 : (13 / 5 : ℝ) ≤ Real.exp (8 / 5 : ℝ) := by
          linarith [Real.add_one_le_exp (8 / 5 : ℝ)]
        nlinarith
      rw [Real.exp_neg, ← one_div, one_div_lt_one_div (Real.exp_pos _) (by norm_num)]
      exact h1
    have hval : -2 * ((1000 : ℕ) : ℝ) * (1 / 25 : ℝ) ^ 2 = -(16 / 5 : ℝ) := by norm_num
    rw [hval]; linarith
  · refine (hfreqA.and_eventually hred_ev).mono fun n ⟨hdist, _, _, hno_tv, hyes_tv⟩ => ?_
    refine ⟨⟨ENNReal.toReal_nonneg, PMF.toReal_apply_le_one _ _⟩,
      ⟨by norm_num, by norm_num, by norm_num⟩,
      fun x hx => ?_, fun x hx => ?_⟩
    · have htv := (tvDist_bind_left_le (R.dist n x) (N.dist n) (A.dist n)).trans (hno_tv x hx)
      exact (abs_toReal_sub_le_tvDist _ _ true).trans htv
    · have htv := (tvDist_bind_left_le (R.dist n x) (Y.dist n) (A.dist n)).trans (hyes_tv x hx)
      have hclose := (abs_toReal_sub_le_tvDist _ _ true).trans htv
      have htri := abs_sub_abs_le_abs_sub
        ((((Y.dist n).bind (A.dist n)) true).toReal - (((N.dist n).bind (A.dist n)) true).toReal)
        ((((Y.dist n).bind (A.dist n)) true).toReal - (((R.dist n x).bind (A.dist n)) true).toReal)
      rw [show ((((Y.dist n).bind (A.dist n)) true).toReal -
            (((N.dist n).bind (A.dist n)) true).toReal) -
          ((((Y.dist n).bind (A.dist n)) true).toReal -
            (((R.dist n x).bind (A.dist n)) true).toReal) =
          (((R.dist n x).bind (A.dist n)) true).toReal -
            (((N.dist n).bind (A.dist n)) true).toReal by ring] at htri
      rw [abs_sub_comm] at hclose
      linarith

/-! ### Lemma 11: One-sided average-case reductions preserve hardness -/

/-- **Lemma 11**: If `L` is worst-case hard and has a one-sided average-case Karp reduction to
`L'`, then `L'` is one-sided average-case hard. -/
theorem lemma11 {L L' : BitPromiseProblem}
    (hred : HasOneSidedAverageCaseReduction L L') (hL : WorstCaseHard L) :
    OneSidedAverageCaseHard L' := by
  classical
  rcases hred with ⟨R, N, hred_ev⟩
  refine ⟨N, hred_ev.mono fun _ h => h.1, fun A => ?_⟩
  let GoodX (n : ℕ) : Prop :=
    ∃ x ∈ yesSlice L n,
      |(((N.dist n).bind (A.dist n)) true).toReal -
        (((R.dist n x).bind (A.dist n)) true).toReal| ≤ 3 / 10
  have hGood_ev : ∀ᶠ n in atTop, GoodX n := by
    by_contra hnot
    have hfreq : ∃ᶠ n in atTop, ∀ x ∈ yesSlice L n,
        (3 / 10 : ℝ) < |(((R.dist n x).bind (A.dist n)) true).toReal -
          (((N.dist n).bind (A.dist n)) true).toReal| := by
      have hf : ∃ᶠ n in atTop, ¬ GoodX n := Filter.not_eventually.mp hnot
      refine hf.mono fun n hn x hx => ?_
      have := not_exists.mp hn x
      have hgt : (3 / 10 : ℝ) < |(((N.dist n).bind (A.dist n)) true).toReal -
          (((R.dist n x).bind (A.dist n)) true).toReal| := by
        by_contra hle; exact this ⟨hx, le_of_not_gt hle⟩
      rwa [abs_sub_comm]
    refine not_worstCaseHard_of_frequent_distinguish_gap R A (fun _ => 1000) (by polytime)
      (fun n => (((N.dist n).bind (A.dist n)) true).toReal)
      (fun _ => 1 / 10) (fun _ => 3 / 10) (fun _ => 1 / 25) (fun _ => by norm_num) ?_ ?_ hL
    · refine Eventually.of_forall fun _ => ?_
      have hexp : Real.exp (-(16 / 5 : ℝ)) < 1 / 6 := by
        have h1 : (6 : ℝ) < Real.exp (16 / 5 : ℝ) := by
          have hsq : Real.exp (16 / 5 : ℝ) = (Real.exp (8 / 5 : ℝ)) ^ 2 := by
            rw [← Real.exp_nat_mul]; congr 1; norm_num
          have h85 : (13 / 5 : ℝ) ≤ Real.exp (8 / 5 : ℝ) := by
            linarith [Real.add_one_le_exp (8 / 5 : ℝ)]
          nlinarith
        rw [Real.exp_neg, ← one_div, one_div_lt_one_div (Real.exp_pos _) (by norm_num)]
        exact h1
      have hval : -2 * ((1000 : ℕ) : ℝ) * (1 / 25 : ℝ) ^ 2 = -(16 / 5 : ℝ) := by norm_num
      rw [hval]; linarith
    · refine (hfreq.and_eventually hred_ev).mono fun n ⟨hyes_gt, _, hno_tv, _⟩ => ?_
      refine ⟨⟨ENNReal.toReal_nonneg, PMF.toReal_apply_le_one _ _⟩,
        ⟨by norm_num, by norm_num, by norm_num⟩,
        fun x hx => ?_, fun x hx => (hyes_gt x hx).le⟩
      have htv := (tvDist_bind_left_le (R.dist n x) (N.dist n) (A.dist n)).trans (hno_tv x hx)
      exact (abs_toReal_sub_le_tvDist _ _ true).trans htv
  let Y_A (n : ℕ) : PMF (List Bool) :=
    if h : GoodX n then R.dist n (Classical.choose h) else PMF.pure []
  refine ⟨Y_A, ?_, ?_⟩
  · filter_upwards [hGood_ev, hred_ev] with n hg ⟨_, _, hyes_err⟩
    simp only [Y_A, hg, ↓reduceDIte]
    exact hyes_err _ (Classical.choose_spec hg).1
  · filter_upwards [hGood_ev] with n hg
    simp only [Y_A, hg, ↓reduceDIte]
    exact (Classical.choose_spec hg).2

/-- **Lemma 11 (weak one-sided perfect variant)**: If `L` is worst-case hard and has a weak
one-sided average-case Karp reduction with perfect sampling to `L'`, then `L'` has weak
one-sided average-case hardness with perfect sampling. -/
theorem lemma11_weakPerfect {L L' : BitPromiseProblem}
    (hred : HasWeakOneSidedAverageCaseReductionPerfect L L') (hL : WorstCaseHard L) :
    WeakOneSidedAverageCaseHardPerfect L' := by
  classical
  rcases hred with ⟨R, N, c, hred_ev⟩
  refine ⟨N, c + 1, hred_ev.mono fun _ h => h.1, fun A => ?_⟩
  let GoodX (n : ℕ) : Prop :=
    ∃ x ∈ yesSlice L n,
      |(((N.dist n).bind (A.dist n)) true).toReal -
        (((R.dist n x).bind (A.dist n)) true).toReal| < 1 - 1 / (n : ℝ) ^ (c + 1)
  have hGood_ev : ∀ᶠ n in atTop, GoodX n := by
    by_contra hnot
    have hfreq : ∃ᶠ n in atTop, ∀ x ∈ yesSlice L n,
        1 - 1 / (n : ℝ) ^ (c + 1) ≤ |(((R.dist n x).bind (A.dist n)) true).toReal -
          (((N.dist n).bind (A.dist n)) true).toReal| := by
      have hf : ∃ᶠ n in atTop, ¬ GoodX n := Filter.not_eventually.mp hnot
      refine hf.mono fun n hn x hx => ?_
      have := not_exists.mp hn x
      have hge : 1 - 1 / (n : ℝ) ^ (c + 1) ≤ |(((N.dist n).bind (A.dist n)) true).toReal -
          (((R.dist n x).bind (A.dist n)) true).toReal| := by
        by_contra hlt; exact this ⟨hx, lt_of_not_ge hlt⟩
      rwa [abs_sub_comm]
    let M (n : ℕ) : ℕ := 32 * (n + 1) ^ (2 * c)
    have hM_poly : ComputableInPolyTime M encUnary encUnary := by dsimp only [M]; polytime
    refine not_worstCaseHard_of_frequent_distinguish_gap R A M hM_poly
      (fun n => (((N.dist n).bind (A.dist n)) true).toReal)
      (fun n => 1 - 1 / (n : ℝ) ^ c)
      (fun n => 1 - 1 / (n : ℝ) ^ (c + 1))
      (fun n => 1 / (4 * ((n + 1 : ℕ) : ℝ) ^ c))
      (fun _ => by positivity) ?_ ?_ hL
    · filter_upwards [eventually_ge_atTop 1] with n _
      have hval : -2 * (M n : ℝ) * (1 / (4 * ((n + 1 : ℕ) : ℝ) ^ c)) ^ 2 = -(4 : ℝ) := by
        dsimp only [M]; push_cast
        have hpos : (0 : ℝ) < ((n : ℝ) + 1) ^ c := by positivity
        field_simp; ring
      rw [hval]
      have hexp : Real.exp (-(4 : ℝ)) < 1 / 6 := by
        have h1 : (6 : ℝ) < Real.exp (4 : ℝ) := by
          have hsq : Real.exp (4 : ℝ) = (Real.exp (2 : ℝ)) ^ 2 := by
            rw [← Real.exp_nat_mul]; congr 1; norm_num
          have h2 : (3 : ℝ) ≤ Real.exp (2 : ℝ) := by linarith [Real.add_one_le_exp (2 : ℝ)]
          nlinarith
        rw [Real.exp_neg, ← one_div, one_div_lt_one_div (Real.exp_pos _) (by norm_num)]
        exact h1
      linarith
    · refine (hfreq.and_eventually (hred_ev.and (eventually_ge_atTop 8))).mono fun n
        ⟨hyes_ge, ⟨_, hno_tv, _⟩, hn8⟩ => ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hnc_pos : (0 : ℝ) < (n : ℝ) ^ c := pow_pos hn_pos c
      have hn1c_ge : (n : ℝ) ^ c ≤ ((n + 1 : ℕ) : ℝ) ^ c := by
        exact_mod_cast Nat.pow_le_pow_left (Nat.le_succ n) c
      have hnc_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ c := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ n))
      refine ⟨⟨ENNReal.toReal_nonneg, PMF.toReal_apply_le_one _ _⟩, ⟨?_, ?_, ?_⟩,
        fun x hx => ?_, fun x hx => hyes_ge x hx⟩
      · have h1 : 1 / (n : ℝ) ^ c ≤ 1 := div_le_one_of_le₀ hnc_ge1 hnc_pos.le
        linarith
      · have hpos1 : (0 : ℝ) < 1 / (n : ℝ) ^ (c + 1) := by positivity
        linarith
      · -- Show `(1 - 1/n^c) + 2/(4(n+1)^c) + 2/(32(n+1)^{2c}) ≤ 1 - 1/n^{c+1}` for `n ≥ 8`.
        have h1 : 1 / (n : ℝ) ^ (c + 1) ≤ 1 / (8 * (n : ℝ) ^ c) := by
          rw [pow_succ]
          exact one_div_le_one_div_of_le (by positivity)
            (by nlinarith [show (8 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn8])
        have h2 : 2 * (1 / (4 * ((n + 1 : ℕ) : ℝ) ^ c)) ≤ 1 / (2 * (n : ℝ) ^ c) := by
          rw [show 2 * (1 / (4 * ((n + 1 : ℕ) : ℝ) ^ c)) = 1 / (2 * ((n + 1 : ℕ) : ℝ) ^ c) by ring]
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        have h3 : 4 / (M n : ℝ) ≤ 1 / (8 * (n : ℝ) ^ c) := by
          dsimp only [M]; push_cast
          have hsq : (n : ℝ) ^ c ≤ ((n : ℝ) + 1) ^ (2 * c) := by
            calc (n : ℝ) ^ c ≤ ((n : ℝ) + 1) ^ c := by
                  exact_mod_cast Nat.pow_le_pow_left (Nat.le_succ n) c
              _ ≤ ((n : ℝ) + 1) ^ (2 * c) :=
                pow_le_pow_right₀ (by linarith) (by omega)
          rw [show (4 : ℝ) / (32 * ((n : ℝ) + 1) ^ (2 * c)) =
            1 / (8 * ((n : ℝ) + 1) ^ (2 * c)) by ring]
          exact one_div_le_one_div_of_le (by positivity) (by linarith)
        have hsum : 1 / (2 * (n : ℝ) ^ c) + 1 / (8 * (n : ℝ) ^ c) + 1 / (8 * (n : ℝ) ^ c) ≤
            1 / (n : ℝ) ^ c := by
          rw [show 1 / (2 * (n : ℝ) ^ c) + 1 / (8 * (n : ℝ) ^ c) + 1 / (8 * (n : ℝ) ^ c) =
            (3 / 4 : ℝ) * (1 / (n : ℝ) ^ c) by field_simp; ring]
          nlinarith [one_div_pos.mpr hnc_pos]
        linarith
      · have htv := (tvDist_bind_left_le (R.dist n x) (N.dist n) (A.dist n)).trans (hno_tv x hx)
        exact (abs_toReal_sub_le_tvDist _ _ true).trans htv
  let Y_A (n : ℕ) : PMF (List Bool) :=
    if h : GoodX n then R.dist n (Classical.choose h) else PMF.pure []
  refine ⟨Y_A, ?_, ?_⟩
  · filter_upwards [hGood_ev, hred_ev] with n hg ⟨_, _, hyes_err⟩
    simp only [Y_A, hg, ↓reduceDIte]
    exact hyes_err _ (Classical.choose_spec hg).1
  · filter_upwards [hGood_ev] with n hg
    simp only [Y_A, hg, ↓reduceDIte]
    exact (Classical.choose_spec hg).2

end Papers.lipics_itcs_2020_81
