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
import Papers.lipics_itcs_2020_81.HardcoreMasking
import Papers.lipics_itcs_2020_81.OWFExtraction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.Pseudoentropy.HashPair
import CslibFrontier.Crypto.Computational.Pseudoentropy.MaskedExtraction
import CslibFrontier.Probability.BitString.LinearHash
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Sided Average-Case Hardness from Non-Uniform One-Way Functions

This module completes the proof of the reverse direction of Lemma 4: any non-uniform one-way
function yields a promise problem `L` that is two-sided average-case hard
(`twoSidedAverageCaseHard_of_owfExists`).

Combining the hashed-parity prediction bound and statistical-distance bound from
`OWFExtraction.lean` with non-uniform hardcore masking and clipped predictors from
`HardcoreMasking.lean`, we prove that the real and ideal extraction samplers `extractY` and
`extractN` are computationally indistinguishable against all non-uniform PPT distinguishers,
and partition their tagged support into `L.yes` and `L.no` by likelihood comparison.

## Main results

* `twoSidedAverageCaseHard_of_owfExists`: `OWFExists → ∃ L, TwoSidedAverageCaseHard L`.
-/

open Filter Topology
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF
open Cslib Cslib.Probability Cslib.ProbComp Cslib.BitString Cslib.Crypto
open Cslib.Crypto.Pseudoentropy Cslib.Crypto.Pseudoentropy.HashPair
open Turing.MultiTapeTM

public section

namespace Papers.lipics_itcs_2020_81

/-! ### Clipped predictor numerator in unary `ℕ` arithmetic -/

private theorem computable_clippedCoinNumNat {α : Type} {enc : α ↪ List Bool}
    {K B pos neg : α → ℕ}
    (hK : ComputableInPolyTime K enc encUnary)
    (hB : ComputableInPolyTime B enc encUnary)
    (hpos : ComputableInPolyTime pos enc encUnary)
    (hneg : ComputableInPolyTime neg enc encUnary) :
    ComputableInPolyTime (fun a => clippedCoinNumNat (K a) (B a) (pos a) (neg a))
      enc encUnary := by
  simp_rw [clippedCoinNumNat_eq_ite]
  have hc1 : ComputableInPolyTime (fun a => decide (pos a + K a ≤ neg a)) enc encBool :=
    ComputableInPolyTime.unary_le.comp ((hpos.unary_add' hK).prod hneg)
  have hc2 : ComputableInPolyTime (fun a => decide (neg a + K a ≤ pos a)) enc encBool :=
    ComputableInPolyTime.unary_le.comp ((hneg.unary_add' hK).prod hpos)
  have hdyad : ComputableInPolyTime (fun a => dyadicSize (B a)) enc encUnary :=
    ComputableInPolyTime.unary_dyadicSize.comp hB
  have hdiv : ComputableInPolyTime
      (fun a => ((K a + pos a - neg a) * dyadicSize (B a)) / (2 * K a)) enc encUnary :=
    ComputableInPolyTime.unary_div'
      (((hK.unary_add' hpos).unary_sub' hneg).unary_mul' hdyad)
      ((ComputableInPolyTime.const 2).unary_mul' hK)
  have hinner : ComputableInPolyTime
      (fun a => if neg a + K a ≤ pos a then dyadicSize (B a)
        else ((K a + pos a - neg a) * dyadicSize (B a)) / (2 * K a)) enc encUnary := by
    simpa only [decide_eq_true_eq] using ComputableInPolyTime.ite hc2 hdyad hdiv
  simpa only [decide_eq_true_eq] using ComputableInPolyTime.ite hc1 (.const 0) hinner

/-! ### Clipped predictor program and PPT certificate -/

private abbrev TestItem : Type := ℕ × List (List Bool) × List Bool × List Bool

private abbrev encTestItem : TestItem ↪ List Bool :=
  encPair encUnary (encPair (encList encBits) (encPair encBits encBits))

private def decTestItem : Decoder encTestItem :=
  Decoder.pair Decoder.unary
    (Decoder.pair (Decoder.list Decoder.bits) (Decoder.pair Decoder.bits Decoder.bits))

private abbrev ClipAdvice : Type := List Bool × List Bool × Bool × ℕ × ℕ × List TestItem

private abbrev encClipAdvice : ClipAdvice ↪ List Bool :=
  encPair encBits (encPair encBits (encPair encBool (encPair encUnary
    (encPair encUnary (encList encTestItem)))))

private def decClipAdvice : Decoder encClipAdvice :=
  Decoder.pair Decoder.bits
    (Decoder.pair Decoder.bits
      (Decoder.pair Decoder.bool
        (Decoder.pair Decoder.unary
          (Decoder.pair Decoder.unary (Decoder.list decTestItem)))))

private def evalClipItem (evalA : (ℕ × List Bool) × List Bool → List Bool → Bool)
    (n : ℕ) (advA rA : List Bool) (flip : Bool) (kOut : ℕ)
    (item : TestItem) (o : List Bool) (b : Bool) : Bool :=
  let obs' := item.2.1.take item.1 ++ o :: item.2.1.drop (item.1 + 1)
  let bits' := item.2.2.1.take item.1 ++ b :: item.2.2.1.drop (item.1 + 1)
  let w := tagExtractOutput n obs' item.2.2.2 (LinearHash.wordHash kOut item.2.2.2 bits')
  xor (evalA ((n, advA), w) rA) flip

private theorem computable_evalClipItem
    {evalA : (ℕ × List Bool) × List Bool → List Bool → Bool}
    (hevalA : ComputableInPolyTime (fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
      evalA p.1 p.2) (encPair (encPair (encPair encUnary encBits) encBits) encBits) encBool)
    (b : Bool) :
    ComputableInPolyTime
      (fun p : (((ℕ × List Bool) × List Bool) × TestItem) =>
        let dec := decClipAdvice.decode p.1.1.2
        evalClipItem evalA p.1.1.1 dec.1 dec.2.1 dec.2.2.1 dec.2.2.2.2.1 p.2 p.1.2 b)
      (encPair (encPair (encPair encUnary encBits) encBits) encTestItem) encBool := by
  let encIn := encPair (encPair (encPair encUnary encBits) encBits) encTestItem
  have hdec : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × TestItem => decClipAdvice.decode p.1.1.2)
      encIn encClipAdvice :=
    decClipAdvice.computableInPolyTime.comp (by fun_prop)
  have hadvA : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × TestItem => (decClipAdvice.decode p.1.1.2).1)
      encIn encBits := (ComputableInPolyTime.fst _ _).comp hdec
  have hrA : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × TestItem => (decClipAdvice.decode p.1.1.2).2.1)
      encIn encBits :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hdec)
  have hflip : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × TestItem => (decClipAdvice.decode p.1.1.2).2.2.1)
      encIn encBool :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hdec))
  have hkOut : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × TestItem =>
        (decClipAdvice.decode p.1.1.2).2.2.2.2.1) encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hdec))))
  have hi : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × TestItem => p.2.1) encIn encUnary := by fun_prop
  have hrestObs : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × TestItem => p.2.2.1) encIn (encList encBits) := by
    fun_prop
  have hrestBits : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × TestItem => p.2.2.2.1) encIn encBits := by
    fun_prop
  have hG : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × TestItem => p.2.2.2.2) encIn encBits := by
    fun_prop
  have ho : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × TestItem => p.1.2) encIn encBits := by fun_prop
  have hn : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × TestItem => p.1.1.1) encIn encUnary := by fun_prop
  have hobs' : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × TestItem =>
        p.2.2.1.take p.2.1 ++ p.1.2 :: p.2.2.1.drop (p.2.1 + 1)) encIn (encList encBits) := by
    have htake := (ComputableInPolyTime.takeUnary encBits).comp (hrestObs.prod hi)
    have hdrop := (ComputableInPolyTime.dropUnary (encA := encBits) (encL := encList encBits)).comp
      (hrestObs.prod (ComputableInPolyTime.unary_add' hi (.const 1)))
    have hcons := (ComputableInPolyTime.cons encBits).comp (ho.prod hdrop)
    exact (ComputableInPolyTime.listAppend encBits).comp (htake.prod hcons)
  have hbits' : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × TestItem =>
        p.2.2.2.1.take p.2.1 ++ b :: p.2.2.2.1.drop (p.2.1 + 1)) encIn encBits := by
    have htake := ComputableInPolyTime.bitsTakeWithInput hrestBits hi
    have hdrop := ComputableInPolyTime.bitsDropWithInput hrestBits
      (ComputableInPolyTime.unary_add' hi (.const 1))
    have hcons := ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [b]) hdrop
    exact ComputableInPolyTime.bitsAppend htake hcons
  have hwh := LinearHash.computableInPolyTime_wordHash hkOut hG hbits'
  have hw := computable_tagExtractOutput hn hobs' hG hwh
  have ha := hevalA.comp (((hn.prod hadvA).prod hw).prod hrA)
  exact ComputableInPolyTime.bool_xor.comp (ha.prod hflip)

private def clipPosTest (evalA : (ℕ × List Bool) × List Bool → List Bool → Bool)
    (a : (ℕ × List Bool) × List Bool) (item : TestItem) : Bool :=
  let dec := decClipAdvice.decode a.1.2
  evalClipItem evalA a.1.1 dec.1 dec.2.1 dec.2.2.1 dec.2.2.2.2.1 item a.2 true &&
    !(evalClipItem evalA a.1.1 dec.1 dec.2.1 dec.2.2.1 dec.2.2.2.2.1 item a.2 false)

private def clipNegTest (evalA : (ℕ × List Bool) × List Bool → List Bool → Bool)
    (a : (ℕ × List Bool) × List Bool) (item : TestItem) : Bool :=
  let dec := decClipAdvice.decode a.1.2
  !(evalClipItem evalA a.1.1 dec.1 dec.2.1 dec.2.2.1 dec.2.2.2.2.1 item a.2 true) &&
    evalClipItem evalA a.1.1 dec.1 dec.2.1 dec.2.2.1 dec.2.2.2.2.1 item a.2 false

private def clipPosCount (evalA : (ℕ × List Bool) × List Bool → List Bool → Bool)
    (a : (ℕ × List Bool) × List Bool) : ℕ :=
  (decClipAdvice.decode a.1.2).2.2.2.2.2.countP (clipPosTest evalA a)

private def clipNegCount (evalA : (ℕ × List Bool) × List Bool → List Bool → Bool)
    (a : (ℕ × List Bool) × List Bool) : ℕ :=
  (decClipAdvice.decode a.1.2).2.2.2.2.2.countP (clipNegTest evalA a)

private noncomputable def clippedPredictorProg
    (evalA : (ℕ × List Bool) × List Bool → List Bool → Bool)
    (p : (ℕ × List Bool) × List Bool) : ProbComp Bool :=
  sampleDyadicCoin (16 * hashCount p.1.1)
    (clippedCoinNumNat (decClipAdvice.decode p.1.2).2.2.2.1 (16 * hashCount p.1.1)
      (clipPosCount evalA p) (clipNegCount evalA p))

private theorem isPPTOn_clippedPredictorProg
    {evalA : (ℕ × List Bool) × List Bool → List Bool → Bool}
    (hevalA : ComputableInPolyTime (fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
      evalA p.1 p.2) (encPair (encPair (encPair encUnary encBits) encBits) encBits) encBool) :
    IsPPTOn (encPair (encPair encUnary encBits) encBits) encBool
      (clippedPredictorProg evalA) := by
  let encIn := encPair (encPair encUnary encBits) encBits
  have hdec : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => decClipAdvice.decode p.1.2)
      encIn encClipAdvice :=
    decClipAdvice.computableInPolyTime.comp
      ((ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.fst _ _))
  have hK : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => (decClipAdvice.decode p.1.2).2.2.2.1)
      encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hdec)))
  have hws : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => (decClipAdvice.decode p.1.2).2.2.2.2.2)
      encIn (encList encTestItem) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hdec))))
  have heT := computable_evalClipItem hevalA true
  have heF := computable_evalClipItem hevalA false
  have hposTest : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × TestItem => clipPosTest evalA p.1 p.2)
      (encPair encIn encTestItem) encBool :=
    ComputableInPolyTime.bool_and' heT (ComputableInPolyTime.bool_not.comp heF)
  have hnegTest : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × TestItem => clipNegTest evalA p.1 p.2)
      (encPair encIn encTestItem) encBool :=
    ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_not.comp heT) heF
  have hpos : ComputableInPolyTime (clipPosCount evalA) encIn encUnary :=
    ComputableInPolyTime.countPWithInput (test := clipPosTest evalA) hws hposTest
  have hneg : ComputableInPolyTime (clipNegCount evalA) encIn encUnary :=
    ComputableInPolyTime.countPWithInput (test := clipNegTest evalA) hws hnegTest
  have hnIn : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1)
      encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.fst _ _)
  have hB : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => 16 * hashCount p.1.1)
      encIn encUnary :=
    (ComputableInPolyTime.const 16).unary_mul' (computableInPolyTime_hashCount hnIn)
  exact isPPTOn_sampleDyadicCoin hB (computable_clippedCoinNumNat hK hB hpos hneg)

private theorem encList_length_le {α : Type} (enc : α ↪ List Bool) (B : ℕ) (l : List α)
    (hl : ∀ x ∈ l, (enc x).length ≤ B) :
    (encList enc l).length ≤ l.length * (2 * B + 2) + 1 := by
  induction l with
  | nil =>
    change ([] : List Bool).length ≤ 0 * (2 * B + 2) + 1
    simp
  | cons x xs ih =>
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    have hx := hl x List.mem_cons_self
    have hxs := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    nlinarith

private theorem good_extract_params (n k N : ℕ) (h_n : ℝ)
    (hn2 : 2 ≤ n) (hh_nn : 0 ≤ h_n)
    (hN_card : N = hashCount n * 2 ^ (hashCount n * n + 2 * n))
    (hN_le : N ≤ 2 ^ sourceBits n)
    (hHle : h_n + 1 / (hashCount n : ℝ) ≤ 1)
    (hkU : (k : ℝ) ≤ (qCount n : ℝ) * (h_n + 1 / (2 * (hashCount n : ℝ)))) :
    let gap : ℝ := 1 / (hashCount n : ℝ)
    let tCountN : ℕ := 512 * qCount n ^ 2 * (sourceBits n + 10)
    (1 ≤ Nat.ceil ((h_n + 13 / 16 * gap) * (N : ℝ)) ∧
      Nat.ceil ((h_n + 13 / 16 * gap) * (N : ℝ)) ≤ N) ∧
    (1 / (dyadicSize (16 * qCount n) : ℝ) ≤ gap / 16) ∧
    (Real.sqrt ((2 : ℝ) ^ k * (2 * (2 : ℝ) ^ (-((qCount n : ℝ) *
      (h_n + 3 / 4 * gap) - (qCount n : ℝ) * gap / 8)))) / 2 ≤ 1 / 40) ∧
    (2 * (N : ℝ) * Real.exp (-((tCountN : ℝ) * ((1 / (4 * (qCount n : ℝ))) / 4) ^ 2) / 2) < 1) ∧
    (1 / (N : ℝ) + 2 / (dyadicSize (16 * hashCount n) : ℝ) < 3 / 16 * gap) := by
  dsimp only
  set gap : ℝ := 1 / (hashCount n : ℝ)
  set tCountN : ℕ := 512 * qCount n ^ 2 * (sourceBits n + 10)
  have hhc_pos : (0 : ℝ) < (hashCount n : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hgap_pos : 0 < gap := by dsimp only [gap]; positivity
  have hN_gt_hc : 64 * hashCount n < N := by
    have hhc6 := hashCount_ge n
    have h2 : 64 < 2 ^ (hashCount n * n + 2 * n) :=
      calc 64 < 2 ^ 16 := by norm_num
        _ ≤ 2 ^ (hashCount n * n + 2 * n) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    rw [hN_card, mul_comm (64 : ℕ)]
    exact Nat.mul_lt_mul_of_pos_left h2 (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : 0 < N := by omega
      exact_mod_cast this
    have hpos : 0 < (h_n + 13 / 16 * gap) * (N : ℝ) := by positivity
    have hsum_le1 : h_n + 13 / 16 * gap ≤ 1 := by
      have : h_n + gap ≤ 1 := hHle
      linarith
    have hle : (h_n + 13 / 16 * gap) * (N : ℝ) ≤ (N : ℝ) := by nlinarith only [hsum_le1, hN_pos]
    exact ⟨Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne', Nat.ceil_le.mpr hle⟩
  · have hlt : 16 * qCount n < dyadicSize (16 * qCount n) := lt_dyadicSize _
    have hhc_le_q : hashCount n ≤ qCount n := by
      have hle := hashCount_le n
      have h1 : 2 * (n + 7) ≤ (n + 10) ^ 2 := by nlinarith only []
      have hpow : (n + 10) ^ 2 ≤ (n + 10) ^ 8 :=
        Nat.pow_le_pow_right (by omega) (by omega)
      change hashCount n ≤ (n + 10) ^ 8
      omega
    have h16 : (16 * (hashCount n : ℝ)) ≤ (dyadicSize (16 * qCount n) : ℝ) := by
      exact_mod_cast (show 16 * hashCount n ≤ dyadicSize (16 * qCount n) by omega)
    rw [show gap / 16 = 1 / (16 * (hashCount n : ℝ)) by dsimp only [gap]; ring]
    exact one_div_le_one_div_of_le (by positivity) h16
  · have hprod : (2 : ℝ) ^ k * (2 * (2 : ℝ) ^ (-((qCount n : ℝ) *
        (h_n + 3 / 4 * gap) - (qCount n : ℝ) * gap / 8))) =
        (2 : ℝ) ^ ((k : ℝ) + 1 - ((qCount n : ℝ) * (h_n + 3 / 4 * gap) -
          (qCount n : ℝ) * gap / 8)) := by
      calc (2 : ℝ) ^ k * (2 * (2 : ℝ) ^ (-((qCount n : ℝ) *
              (h_n + 3 / 4 * gap) - (qCount n : ℝ) * gap / 8)))
          = (2 : ℝ) ^ (k : ℝ) * ((2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-((qCount n : ℝ) *
              (h_n + 3 / 4 * gap) - (qCount n : ℝ) * gap / 8))) := by
              rw [Real.rpow_natCast, Real.rpow_one]
        _ = (2 : ℝ) ^ ((k : ℝ) + 1 - ((qCount n : ℝ) * (h_n + 3 / 4 * gap) -
              (qCount n : ℝ) * gap / 8)) := by
              rw [← mul_assoc, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
              congr 1
    rw [hprod]
    have hexp : (k : ℝ) + 1 - ((qCount n : ℝ) * (h_n + 3 / 4 * gap) -
        (qCount n : ℝ) * gap / 8) ≤ -(14 : ℝ) := by
      have hhc_le : (hashCount n : ℝ) ≤ 2 * ((n : ℝ) + 10) := by
        have := hashCount_le n; exact_mod_cast (by omega : hashCount n ≤ 2 * (n + 10))
      have hq_ge : (120 : ℝ) ≤ (qCount n : ℝ) * gap / 8 := by
        have hmul : (120 : ℝ) * (8 * (hashCount n : ℝ)) ≤ ((n : ℝ) + 10) ^ 8 := by
          have hn10 : (10 : ℝ) ≤ (n : ℝ) + 10 := by linarith
          nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hn10 7]
        have hdiv : (120 : ℝ) ≤ (((n : ℝ) + 10) ^ 8) / (8 * (hashCount n : ℝ)) :=
          (le_div_iff₀ (by positivity)).mpr hmul
        have heq : (((n : ℝ) + 10) ^ 8 : ℝ) / (8 * (hashCount n : ℝ)) =
            (qCount n : ℝ) * gap / 8 := by
          dsimp only [qCount, gap]; push_cast; ring
        linarith
      have hhalf : 1 / (2 * (hashCount n : ℝ)) = gap / 2 := by dsimp only [gap]; ring
      rw [hhalf] at hkU
      linarith
    have hle2 : (2 : ℝ) ^ ((k : ℝ) + 1 - ((qCount n : ℝ) * (h_n + 3 / 4 * gap) -
        (qCount n : ℝ) * gap / 8)) ≤ (2 : ℝ) ^ (-(14 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hsq : Real.sqrt ((2 : ℝ) ^ (-(14 : ℝ))) ≤ 1 / 20 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    linarith [Real.sqrt_le_sqrt hle2]
  · have hcard_le : (N : ℝ) ≤ (2 : ℝ) ^ (sourceBits n) := by exact_mod_cast hN_le
    have hexp_eq : -((tCountN : ℝ) * ((1 / (4 * (qCount n : ℝ))) / 4) ^ 2) / 2 =
        -((sourceBits n : ℝ) + 10) := by
      dsimp only [tCountN]
      have hqpos : (0 : ℝ) < (qCount n : ℝ) := by dsimp only [qCount]; positivity
      push_cast; field_simp; ring
    rw [hexp_eq]
    have h2_le_e : (2 : ℝ) ^ (sourceBits n) ≤ Real.exp (sourceBits n : ℝ) := by
      have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (2 : ℝ) ^ (sourceBits n) ≤ (Real.exp 1) ^ (sourceBits n) :=
            pow_le_pow_left₀ (by norm_num) h1 _
        _ = Real.exp (sourceBits n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    have he10 : 2 * Real.exp (-(10 : ℝ)) < 1 := by
      have h1 : (3 : ℝ) < Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 10)]; linarith
    calc 2 * (N : ℝ) * Real.exp (-((sourceBits n : ℝ) + 10))
        ≤ 2 * (2 : ℝ) ^ (sourceBits n) * Real.exp (-((sourceBits n : ℝ) + 10)) := by gcongr
      _ ≤ 2 * Real.exp (sourceBits n : ℝ) * Real.exp (-((sourceBits n : ℝ) + 10)) := by gcongr
      _ = 2 * Real.exp (-(10 : ℝ)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ < 1 := he10
  · have h1 : 1 / (N : ℝ) < 1 / (64 * (hashCount n : ℝ)) :=
      one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast hN_gt_hc)
    have h2 : 2 / (dyadicSize (16 * hashCount n) : ℝ) < 2 / (16 * (hashCount n : ℝ)) := by
      have hlt : (16 * (hashCount n : ℝ)) < (dyadicSize (16 * hashCount n) : ℝ) := by
        exact_mod_cast lt_dyadicSize (16 * hashCount n)
      exact div_lt_div_of_pos_left (by norm_num) (by positivity) hlt
    have hsum : 1 / (64 * (hashCount n : ℝ)) + 2 / (16 * (hashCount n : ℝ)) < 3 / 16 * gap := by
      dsimp only [gap]
      rw [show 1 / (64 * (hashCount n : ℝ)) + 2 / (16 * (hashCount n : ℝ)) =
        9 / 64 * (1 / (hashCount n : ℝ)) by field_simp; ring]
      nlinarith
    linarith

/-! ### Computational indistinguishability of `extractY` and `extractN` -/

private theorem extract_hoeffding_eventually :
    ∀ᶠ n : ℕ in atTop,
      2 * Real.exp (-2 * ((qCount n : ℝ) * (1 / (hashCount n : ℝ)) / 8) ^ 2 /
        ((qCount n : ℝ) * ((sourceBits n + Nat.log 2 (16 * qCount n) + 2 : ℕ) : ℝ) ^ 2)) ≤
        1 / 40 := by
  have htend : Tendsto (fun n : ℕ => ((n : ℝ) + 10) ^ 2 / 10000) atTop atTop := by
    refine Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 10000) ?_
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 10) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1
  filter_upwards [htend.eventually_ge_atTop (Real.log 80)] with n hn
  have hhc : (hashCount n : ℝ) ≤ 2 * ((n : ℝ) + 10) := by
    have := hashCount_le n; exact_mod_cast (by omega : hashCount n ≤ 2 * (n + 10))
  have hlog : Nat.log 2 (16 * qCount n) ≤ 8 * (n + 10) + 4 := by
    have hpow : 16 * qCount n ≤ 2 ^ (8 * (n + 10) + 4) := by
      have h1 : n + 10 ≤ 2 ^ (n + 10) := (Nat.lt_two_pow_self).le
      have h2 : qCount n ≤ 2 ^ (8 * (n + 10)) := by
        calc qCount n = (n + 10) ^ 8 := rfl
          _ ≤ (2 ^ (n + 10)) ^ 8 := Nat.pow_le_pow_left h1 8
          _ = 2 ^ (8 * (n + 10)) := by rw [← pow_mul, mul_comm]
      have h3 : 2 ^ (8 * (n + 10) + 4) = 16 * 2 ^ (8 * (n + 10)) := by
        rw [pow_add]; norm_num; ring
      omega
    exact (Nat.log_mono_right hpow).trans (by rw [Nat.log_pow Nat.one_lt_two])
  have hinfo : ((sourceBits n + Nat.log 2 (16 * qCount n) + 2 : ℕ) : ℝ) ≤
      4 * ((n : ℝ) + 10) ^ 2 := by
    have h1 := hashCount_le n
    have hprod : hashCount n * n ≤ 2 * (n + 7) * n := Nat.mul_le_mul_right n h1
    have hsb_le : sourceBits n ≤ 2 * (n + 7) * n + 3 * n + 4 := by
      rw [sourceBits_eq]; omega
    have hpoly : ∀ m : ℕ,
        2 * (m + 7) * m + 3 * m + 4 + (8 * (m + 10) + 4) + 2 ≤ 4 * (m + 10) ^ 2 :=
      fun m => by nlinarith only []
    have hnat : sourceBits n + Nat.log 2 (16 * qCount n) + 2 ≤ 4 * (n + 10) ^ 2 :=
      (Nat.add_le_add_right (Nat.add_le_add hsb_le hlog) 2).trans (hpoly n)
    exact_mod_cast hnat
  have hhc_pos : (0 : ℝ) < (hashCount n : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hinfo_pos : (0 : ℝ) < ((sourceBits n + Nat.log 2 (16 * qCount n) + 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < sourceBits n + Nat.log 2 (16 * qCount n) + 2)
  have hq_eq : (qCount n : ℝ) = ((n : ℝ) + 10) ^ 8 := by dsimp only [qCount]; push_cast; rfl
  have hsimp : 2 * ((qCount n : ℝ) * (1 / (hashCount n : ℝ)) / 8) ^ 2 /
        ((qCount n : ℝ) * ((sourceBits n + Nat.log 2 (16 * qCount n) + 2 : ℕ) : ℝ) ^ 2) =
      (qCount n : ℝ) / (32 * (hashCount n : ℝ) ^ 2 *
        ((sourceBits n + Nat.log 2 (16 * qCount n) + 2 : ℕ) : ℝ) ^ 2) := by
    field_simp; ring
  have hexp_ge : Real.log 80 ≤
      2 * ((qCount n : ℝ) * (1 / (hashCount n : ℝ)) / 8) ^ 2 /
        ((qCount n : ℝ) * ((sourceBits n + Nat.log 2 (16 * qCount n) + 2 : ℕ) : ℝ) ^ 2) := by
    rw [hsimp, hq_eq]
    have hsq1 : (hashCount n : ℝ) ^ 2 ≤ 4 * ((n : ℝ) + 10) ^ 2 := by
      nlinarith only [hhc, hhc_pos]
    have hsq2 : ((sourceBits n + Nat.log 2 (16 * qCount n) + 2 : ℕ) : ℝ) ^ 2 ≤
        16 * ((n : ℝ) + 10) ^ 4 := by
      nlinarith only [hinfo, hinfo_pos]
    have hden : 32 * (hashCount n : ℝ) ^ 2 *
        ((sourceBits n + Nat.log 2 (16 * qCount n) + 2 : ℕ) : ℝ) ^ 2 ≤
        2048 * ((n : ℝ) + 10) ^ 6 := by
      nlinarith only [hsq1, hsq2, sq_nonneg (hashCount n : ℝ),
        sq_nonneg ((sourceBits n + Nat.log 2 (16 * qCount n) + 2 : ℕ) : ℝ)]
    refine hn.trans ?_
    have hpow6 : (0 : ℝ) ≤ ((n : ℝ) + 10) ^ 6 := by positivity
    calc ((n : ℝ) + 10) ^ 2 / 10000
        ≤ ((n : ℝ) + 10) ^ 8 / (2048 * ((n : ℝ) + 10) ^ 6) := by
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          nlinarith only [hpow6, show ((n : ℝ) + 10) ^ 8 = ((n : ℝ) + 10) ^ 2 *
            ((n : ℝ) + 10) ^ 6 by ring]
      _ ≤ ((n : ℝ) + 10) ^ 8 / (32 * (hashCount n : ℝ) ^ 2 *
            ((sourceBits n + Nat.log 2 (16 * qCount n) + 2 : ℕ) : ℝ) ^ 2) := by gcongr
  calc 2 * Real.exp (-2 * ((qCount n : ℝ) * (1 / (hashCount n : ℝ)) / 8) ^ 2 /
          ((qCount n : ℝ) * ((sourceBits n + Nat.log 2 (16 * qCount n) + 2 : ℕ) : ℝ) ^ 2))
      = 2 * Real.exp (-(2 * ((qCount n : ℝ) * (1 / (hashCount n : ℝ)) / 8) ^ 2 /
          ((qCount n : ℝ) * ((sourceBits n + Nat.log 2 (16 * qCount n) +
            2 : ℕ) : ℝ) ^ 2))) := by
        congr 2; ring
    _ ≤ 2 * Real.exp (-Real.log 80) := by gcongr
    _ = 1 / 40 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; ring

private theorem clippedPredictorProg_eq {W : Type*} {n m t : ℕ}
    (evalA : (ℕ × List Bool) × List Bool → List Bool → Bool)
    (advA rA : List Bool) (flip : Bool) (K kOutN : ℕ) (hK1 : 1 ≤ K)
    (ws : Fin t → W) (items : Fin t → TestItem)
    (adv : ClipAdvice) (hadv : adv = (advA, rA, flip, K, kOutN, List.ofFn items))
    (T : W → HashPair.Observation n (hashCount n) (BitString m) → Bool → Bool)
    (hmatch : ∀ (j : Fin t) (o : HashPair.Observation n (hashCount n) (BitString m)) (b : Bool),
      evalClipItem evalA n advA rA flip kOutN (items j)
        (HashPair.encodeObservation List.ofFn o) b = T (ws j) o b)
    (o : HashPair.Observation n (hashCount n) (BitString m)) :
    clippedPredictorProg evalA ((n, encClipAdvice adv), HashPair.encodeObservation List.ofFn o) =
      sampleDyadicCoin (16 * hashCount n)
        (clippedCoinNum K (16 * hashCount n) (∑ j : Fin t, testBias (T (ws j)) o)) := by
  dsimp only [clippedPredictorProg, clipPosCount, clipNegCount]
  rw [decClipAdvice.decode_enc]
  refine congrArg (sampleDyadicCoin (16 * hashCount n)) ?_
  have hK_eq : adv.2.2.2.1 = K := by rw [hadv]
  have hitems_eq : adv.2.2.2.2.2 = List.ofFn items := by rw [hadv]
  rw [hK_eq, hitems_eq, clippedCoinNumNat_eq hK1]
  refine congrArg (clippedCoinNum K (16 * hashCount n)) ?_
  have hpos_fun : clipPosTest evalA ((n, encClipAdvice adv),
        HashPair.encodeObservation List.ofFn o) =
      fun item =>
        evalClipItem evalA n advA rA flip kOutN item
            (HashPair.encodeObservation List.ofFn o) true &&
          !(evalClipItem evalA n advA rA flip kOutN item
            (HashPair.encodeObservation List.ofFn o) false) := by
    funext item; simp only [clipPosTest, decClipAdvice.decode_enc, hadv]
  have hneg_fun : clipNegTest evalA ((n, encClipAdvice adv),
        HashPair.encodeObservation List.ofFn o) =
      fun item =>
        !(evalClipItem evalA n advA rA flip kOutN item
            (HashPair.encodeObservation List.ofFn o) true) &&
          evalClipItem evalA n advA rA flip kOutN item
            (HashPair.encodeObservation List.ofFn o) false := by
    funext item; simp only [clipNegTest, decClipAdvice.decode_enc, hadv]
  rw [hpos_fun, hneg_fun]
  have hcp_eq : ∀ P : Bool × Bool → Bool,
      (List.ofFn items).countP
        (fun item => P (evalClipItem evalA n advA rA flip kOutN
            item (HashPair.encodeObservation List.ofFn o) true,
          evalClipItem evalA n advA rA flip kOutN
            item (HashPair.encodeObservation List.ofFn o) false)) =
      (List.ofFn fun j : Fin t => (T (ws j) o true, T (ws j) o false)).countP P := by
    intro P
    have h1 : ∀ l : List TestItem, ∀ g : TestItem → Bool × Bool,
        l.countP (fun x => P (g x)) = (l.map g).countP P := by
      intro l g; rw [List.countP_map]; rfl
    rw [h1, List.map_ofFn]
    refine congrArg (List.countP P) (congrArg List.ofFn (funext fun j => ?_))
    simp only [Function.comp_def, hmatch]
  rw [hcp_eq (fun p => p.1 && !p.2), hcp_eq (fun p => !p.1 && p.2),
    ← sum_testBias_eq_countP_sub]
  rfl

private theorem card_inv_sum_eq_of_fintype {α : Type*} (i₁ i₂ : Fintype α) (f : α → ℝ) :
    (@Fintype.card α i₁ : ℝ)⁻¹ * ∑ z ∈ @Finset.univ α i₁, f z =
    (@Fintype.card α i₂ : ℝ)⁻¹ * ∑ z ∈ @Finset.univ α i₂, f z := by
  cases Subsingleton.elim i₁ i₂
  rfl

private theorem dyadic_predictor_corr_eq {n m : ℕ}
    (finF : BitString n → BitString m)
    (P : HashPair.Observation n (hashCount n) (BitString m) → ProbComp Bool)
    (q : HashPair.Observation n (hashCount n) (BitString m) → ProbComp Bool)
    (hPq : ∀ o, P o = q o) :
    ∀ (inst : Fintype (HashLatent n)),
      2 * (((HashPair.joint (count := hashCount n) finF |>.bind fun p =>
        (ProbComp.eval (P p.1)).map fun g => decide (g = p.2)) true).toReal) - 1 =
      (@Fintype.card (HashLatent n) inst : ℝ)⁻¹ * ∑ z ∈ @Finset.univ (HashLatent n) inst,
        let pTrue : ℝ := (ProbComp.eval (q (hashLatentObs finF z)) true).toReal
        if hashLatentBit z then 2 * pTrue - 1 else 1 - 2 * pTrue := by
  let i₀ : Fintype (HashLatent n) := inferInstance
  have hbase :
      2 * (((HashPair.joint (count := hashCount n) finF |>.bind fun p =>
        (ProbComp.eval (P p.1)).map fun g => decide (g = p.2)) true).toReal) - 1 =
      (@Fintype.card (HashLatent n) i₀ : ℝ)⁻¹ * ∑ z ∈ @Finset.univ (HashLatent n) i₀,
        let pTrue : ℝ := (ProbComp.eval (q (hashLatentObs finF z)) true).toReal
        if hashLatentBit z then 2 * pTrue - 1 else 1 - 2 * pTrue := by
    rw [← uniform_map_hashLatent_eq_joint finF, PMF.bind_map, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun z _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _)]
    have hterm : ∀ z : HashLatent n,
        2 * ((PMF.uniformOfFintype (HashLatent n) z *
          ((ProbComp.eval (P (hashLatentObs finF z))).map
            fun g => decide (g = hashLatentBit z)) true).toReal) -
        (Fintype.card (HashLatent n) : ℝ)⁻¹ =
        (Fintype.card (HashLatent n) : ℝ)⁻¹ *
          (let pTrue : ℝ := (ProbComp.eval (q (hashLatentObs finF z)) true).toReal
           if hashLatentBit z then 2 * pTrue - 1 else 1 - 2 * pTrue) := by
      intro z
      rw [hPq, ENNReal.toReal_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
        ENNReal.toReal_natCast]
      dsimp only
      set coin := ProbComp.eval (q (hashLatentObs finF z))
      have hsum_coin : (coin true).toReal + (coin false).toReal = 1 := by
        have h1 := congrArg ENNReal.toReal coin.tsum_coe
        rwa [tsum_fintype, Fintype.sum_bool,
          ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
          ENNReal.toReal_one] at h1
      have hcf : (coin false).toReal = 1 - (coin true).toReal := by linarith only [hsum_coin]
      cases hbz : hashLatentBit z
      · have hmap : ((coin.map fun g => decide (g = false)) true).toReal =
            (coin false).toReal := by
          rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simp
        rw [hmap, hcf]
        simp only [Bool.false_eq_true, ↓reduceIte]
        ring
      · have hmap : ((coin.map fun g => decide (g = true)) true).toReal =
            (coin true).toReal := by
          rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simp
        rw [hmap]
        simp only [↓reduceIte]
        ring
    have h1_sum : (1 : ℝ) = ∑ _z : HashLatent n, (Fintype.card (HashLatent n) : ℝ)⁻¹ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ (by exact_mod_cast (Fintype.card_pos (α := HashLatent n)).ne')]
    conv_lhs => rw [Finset.mul_sum, h1_sum, ← Finset.sum_sub_distrib]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => hterm z
  intro inst
  exact hbase.trans (card_inv_sum_eq_of_fintype i₀ inst _)

private theorem clipped_corr_transfer {α : Type*} (i₁ i₂ : Fintype α) (a b c₁ c₂ : ℝ) (k : ℕ)
    (f g : α → ℝ) (hfg : ∀ z, f z = g z) (hc : c₁ = c₂)
    (h1 : a < 1 - (k : ℝ) / (@Fintype.card α i₂ : ℝ) - b)
    (h2 : 1 - (k : ℝ) / (@Fintype.card α i₁ : ℝ) - b ≤
      (@Fintype.card α i₁ : ℝ)⁻¹ * ∑ z ∈ @Finset.univ α i₁, f z)
    (h3 : c₁ = (@Fintype.card α i₂ : ℝ)⁻¹ * ∑ z ∈ @Finset.univ α i₂, g z) :
    a < c₂ := by
  cases Subsingleton.elim i₁ i₂
  rw [← hc, h3, show (∑ z ∈ @Finset.univ α i₁, g z) = ∑ z ∈ @Finset.univ α i₁, f z from
    Finset.sum_congr rfl fun z _ => (hfg z).symm]
  exact lt_of_lt_of_le h1 h2

private def tCount (n : ℕ) : ℕ := 512 * (qCount n) ^ 2 * (sourceBits n + 10)

private theorem exists_clipAdvice_at
    (owf : NonuniformOWF) (imgLen : ℕ → ℕ)
    (hlen : ∀ n (x : List Bool), x.length = n → (owf.fn.run n x).length = imgLen n)
    (kOut obsLenBound coinLenA : ℕ → ℕ) (A : NonuniformDistinguisher)
    (evalA : ((ℕ × List Bool) × List Bool) → List Bool → Bool) (n : ℕ)
    (hobs_len : ∀ o : HashPair.Observation n (hashCount n) (BitString (imgLen n)),
      (HashPair.encodeObservation List.ofFn o).length ≤ obsLenBound n)
    (hA_real : ∀ t :
        (Fin (qCount n) → HashPair.Observation n (hashCount n) (BitString (imgLen n))) ×
        BitString (kOut n * qCount n) × BitString (kOut n),
      let encP := tagExtractOutput n
        (List.ofFn fun j => HashPair.encodeObservation List.ofFn (t.1 j))
        (List.ofFn t.2.1) (List.ofFn t.2.2)
      A.dist n encP = (BitString.uniformList (coinLenA n)).map fun r =>
        evalA ((n, A.advice n), encP) r)
    (hdist : (3 / 10 : ℝ) <
      |(((ProbComp.eval (extractYProg owf.fn.eval
            (n, encPair encBits encUnary (owf.fn.advice n, kOut n)))).bind
          (A.dist n)) true).toReal -
       (((ProbComp.eval (extractNProg owf.fn.eval
            (n, encPair encBits encUnary (owf.fn.advice n, kOut n)))).bind
          (A.dist n)) true).toReal|)
    (hgp : let finF : BitString n → BitString (imgLen n) :=
          fun x => BitString.ofList (imgLen n) (owf.fn.run n (List.ofFn x))
        let h_n : ℝ := PMF.conditionalEntropy (HashPair.joint (count := hashCount n) finF)
        let gap : ℝ := 1 / (hashCount n : ℝ)
        let N := Fintype.card (HashLatent n)
        let kMask := Nat.ceil ((h_n + 13 / 16 * gap) * (N : ℝ))
        let infoBits := sourceBits n + Nat.log 2 (16 * qCount n) + 2
        (h_n + gap ≤ 1) ∧
        ((kOut n : ℝ) ≤ (qCount n : ℝ) * (h_n + 1 / (2 * (hashCount n : ℝ)))) ∧
        (1 ≤ kMask ∧ kMask ≤ N) ∧ (1 / (dyadicSize (16 * qCount n) : ℝ) ≤ gap / 16) ∧
        (2 * Real.exp (-2 * ((qCount n : ℝ) * gap / 8) ^ 2 /
            ((qCount n : ℝ) * (infoBits : ℝ) ^ 2)) +
          Real.sqrt ((2 : ℝ) ^ (kOut n) * (2 * (2 : ℝ) ^ (-((qCount n : ℝ) *
            (h_n + 3 / 4 * gap) - (qCount n : ℝ) * gap / 8)))) / 2 ≤ 1 / 20) ∧
        (2 * (N : ℝ) * Real.exp (-((tCount n : ℝ) * ((1 / (4 * (qCount n : ℝ))) / 4) ^ 2) / 2) <
          1) ∧ (1 / (N : ℝ) + 2 / (dyadicSize (16 * hashCount n) : ℝ) < 3 / 16 * gap)) :
    ∃ adv : ClipAdvice,
      adv.1 = A.advice n ∧ adv.2.1.length = coinLenA n ∧ adv.2.2.2.1 ≤ tCount n ∧
      adv.2.2.2.2.1 = kOut n ∧ adv.2.2.2.2.2.length = tCount n ∧
      (∀ item ∈ adv.2.2.2.2.2, item.1 ≤ qCount n ∧ item.2.1.length = qCount n ∧
        (∀ o ∈ item.2.1, o.length ≤ obsLenBound n) ∧ item.2.2.1.length = qCount n ∧
        item.2.2.2.length = kOut n * qCount n) ∧
      (let finF : BitString n → BitString (imgLen n) :=
          fun x => BitString.ofList (imgLen n) (owf.fn.run n (List.ofFn x));
        1 - PMF.conditionalEntropy (HashPair.joint (count := hashCount n) finF) -
            1 / (hashCount n : ℝ) <
          2 * (((HashPair.joint (count := hashCount n) finF).bind fun p =>
            (ProbComp.eval (clippedPredictorProg evalA
              ((n, encClipAdvice adv), HashPair.encodeObservation List.ofFn p.1))).map
              (fun g => decide (g = p.2))) true).toReal - 1) := by
  let instHL : Fintype (HashLatent n) := inferInstance
  classical
  rcases hgp with ⟨hHle, hkU, ⟨hk1, hkN⟩, hdyad_q, hextr_le, hhoeff, hmargin⟩
  let finF : BitString n → BitString (imgLen n) :=
    fun x => BitString.ofList (imgLen n) (owf.fn.run n (List.ofFn x))
  let Obs := HashPair.Observation n (hashCount n) (BitString (imgLen n))
  let joint := HashPair.joint (count := hashCount n) finF
  let h_n : ℝ := PMF.conditionalEntropy joint
  let gap : ℝ := 1 / (hashCount n : ℝ)
  let N := @Fintype.card (HashLatent n) instHL
  let kMask := Nat.ceil ((h_n + 13 / 16 * gap) * (N : ℝ))
  have : Fintype Obs := Fintype.ofFinite Obs
  let encPayload :
      ((Fin (qCount n) → Obs) × BitString (kOut n * qCount n) × BitString (kOut n)) →
        List Bool :=
    fun t => tagExtractOutput n
      (List.ofFn fun j => HashPair.encodeObservation List.ofFn (t.1 j))
      (List.ofFn t.2.1) (List.ofFn t.2.2)
  have hA_real' : ∀ t, A.dist n (encPayload t) =
      (BitString.uniformList (coinLenA n)).map fun r =>
        evalA ((n, A.advice n), encPayload t) r := hA_real
  let μY : PMF ((Fin (qCount n) → Obs) × BitString (kOut n * qCount n) × BitString (kOut n)) :=
    (PMF.pi fun _ : Fin (qCount n) => joint).bind fun ps =>
      (PMF.uniformOfFintype (BitString (kOut n * qCount n))).map fun G =>
        (fun j => (ps j).1, G, LinearHash.hash (blocksEquiv G) (fun j => (ps j).2))
  let μN : PMF ((Fin (qCount n) → Obs) × BitString (kOut n * qCount n) × BitString (kOut n)) :=
    (PMF.pi fun _ : Fin (qCount n) => joint).bind fun ps =>
      (PMF.uniformOfFintype (BitString (kOut n * qCount n))).bind fun G =>
        (PMF.uniformOfFintype (BitString (kOut n))).map fun u => (fun j => (ps j).1, G, u)
  have havg_prob : ∀ μ : PMF ((Fin (qCount n) → Obs) × BitString (kOut n * qCount n) ×
      BitString (kOut n)),
      (((μ.map encPayload).bind (A.dist n)) true).toReal =
        ∑ r : BitString (coinLenA n),
          (PMF.uniformOfFintype (BitString (coinLenA n)) r).toReal *
            ((μ.map fun t => evalA ((n, A.advice n),
              encPayload t) (List.ofFn r)) true).toReal := by
    intro μ
    rw [PMF.bind_map]
    have hswap : (μ.bind (A.dist n ∘ encPayload)) =
        (PMF.uniformOfFintype (BitString (coinLenA n))).bind fun r =>
          μ.map fun t => evalA ((n, A.advice n), encPayload t) (List.ofFn r) := by
      simp_rw [Function.comp_def, hA_real', BitString.uniformList, PMF.map_comp, PMF.map]
      rw [PMF.bind_comm]
      rfl
    rw [hswap, PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun r _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _)]
    refine Finset.sum_congr rfl fun r _ => ENNReal.toReal_mul
  rw [eval_extractYProg_eq_map owf imgLen hlen n (kOut n),
    eval_extractNProg_eq_map owf imgLen hlen n (kOut n)] at hdist
  have hY_avg := havg_prob μY
  have hN_avg := havg_prob μN
  have hexists_r : ∃ (rA : BitString (coinLenA n)) (flip : Bool),
      (3 / 10 : ℝ) ≤
        ((μY.map fun t => xor (evalA ((n, A.advice n), encPayload t) (List.ofFn rA)) flip)
          true).toReal -
        ((μN.map fun t => xor (evalA ((n, A.advice n), encPayload t) (List.ofFn rA)) flip)
          true).toReal := by
    have hgap_r : ∃ rA : BitString (coinLenA n),
        (3 / 10 : ℝ) <
          |((μY.map fun t => evalA ((n, A.advice n), encPayload t) (List.ofFn rA)) true).toReal -
           ((μN.map fun t => evalA ((n, A.advice n),
             encPayload t) (List.ofFn rA)) true).toReal| := by
      by_contra hall; push Not at hall
      have hle : |(((μY.map encPayload).bind (A.dist n)) true).toReal -
          (((μN.map encPayload).bind (A.dist n)) true).toReal| ≤ 3 / 10 := by
        rw [hY_avg, hN_avg, ← Finset.sum_sub_distrib]
        simp_rw [← mul_sub]
        calc |∑ r : BitString (coinLenA n),
                (PMF.uniformOfFintype (BitString (coinLenA n)) r).toReal *
                  (((μY.map fun t => evalA ((n, A.advice n),
                    encPayload t) (List.ofFn r)) true).toReal -
                   ((μN.map fun t => evalA ((n, A.advice n),
                     encPayload t) (List.ofFn r)) true).toReal)|
            ≤ ∑ r : BitString (coinLenA n),
                |(PMF.uniformOfFintype (BitString (coinLenA n)) r).toReal *
                  (((μY.map fun t => evalA ((n, A.advice n),
                    encPayload t) (List.ofFn r)) true).toReal -
                   ((μN.map fun t => evalA ((n, A.advice n),
                     encPayload t) (List.ofFn r)) true).toReal)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ r : BitString (coinLenA n),
                (PMF.uniformOfFintype (BitString (coinLenA n)) r).toReal * (3 / 10) := by
              refine Finset.sum_le_sum fun r _ => ?_
              rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
              exact mul_le_mul_of_nonneg_left (hall r) ENNReal.toReal_nonneg
          _ = 3 / 10 := by
              rw [← Finset.sum_mul]
              have h1 := congrArg ENNReal.toReal
                (PMF.uniformOfFintype (BitString (coinLenA n))).tsum_coe
              rw [tsum_fintype, ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _,
                ENNReal.toReal_one] at h1
              rw [h1, one_mul]
      exact not_le_of_gt hdist hle
    obtain ⟨rA, hrA⟩ := hgap_r
    by_cases hsign :
        ((μN.map fun t => evalA ((n, A.advice n), encPayload t) (List.ofFn rA)) true).toReal ≤
        ((μY.map fun t => evalA ((n, A.advice n), encPayload t) (List.ofFn rA)) true).toReal
    · refine ⟨rA, false, ?_⟩
      simp only [Bool.xor_false]
      rw [abs_of_nonneg (sub_nonneg.mpr hsign)] at hrA
      exact hrA.le
    · refine ⟨rA, true, ?_⟩
      have hcomp : ∀ μ : PMF ((Fin (qCount n) → Obs) × BitString (kOut n * qCount n) ×
          BitString (kOut n)),
          ((μ.map fun t => xor (evalA ((n, A.advice n), encPayload t) (List.ofFn rA)) true)
            true).toReal =
          1 - ((μ.map fun t => evalA ((n, A.advice n),
            encPayload t) (List.ofFn rA)) true).toReal := by
        intro μ
        have hnot_eq : (μ.map fun t => xor (evalA ((n, A.advice n), encPayload t) (List.ofFn rA))
            true) true =
            (μ.map fun t => evalA ((n, A.advice n), encPayload t) (List.ofFn rA)) false := by
          simp only [PMF.map_apply, Bool.xor_true]
          refine tsum_congr fun t => ?_
          cases evalA ((n, A.advice n), encPayload t) (List.ofFn rA) <;> simp
        rw [hnot_eq]
        have h1 := congrArg ENNReal.toReal
          (μ.map fun t => evalA ((n, A.advice n), encPayload t) (List.ofFn rA)).tsum_coe
        rw [tsum_fintype, Fintype.sum_bool,
          ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _),
          ENNReal.toReal_one] at h1
        linarith
      rw [hcomp μY, hcomp μN]
      rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hsign))] at hrA
      linarith
  obtain ⟨rA, flip, hD_gap⟩ := hexists_r
  let D_det : ((Fin (qCount n) → Obs) × BitString (kOut n * qCount n) × BitString (kOut n)) →
      Bool :=
    fun t => xor (evalA ((n, A.advice n), encPayload t) (List.ofFn rA)) flip
  let W := Fin (qCount n) × (Fin (qCount n) → Obs) × BitString (qCount n) ×
    BitString (kOut n * qCount n)
  have hW_ne : Nonempty W :=
    ⟨(⟨0, by dsimp only [qCount]; positivity⟩,
      fun _ => hashLatentObs finF (Classical.arbitrary (HashLatent n)),
      fun _ => false, fun _ => false)⟩
  let T_w (w : W) (o : Obs) (b : Bool) : Bool :=
    D_det (Function.update w.2.1 w.1 o, w.2.2.2,
      LinearHash.hash (blocksEquiv w.2.2.2) (Function.update w.2.2.1 w.1 b))
  have hno_mask : ∀ m : HashLatent n → ℝ, (∀ z, 0 ≤ m z ∧ m z ≤ 1) →
      (N : ℝ)⁻¹ * ∑ z, m z = (kMask : ℝ) / (N : ℝ) →
      ∃ w : W, 1 / (4 * (qCount n : ℝ)) ≤
        (N : ℝ)⁻¹ * ∑ z, m z * (pairBias (T_w w) (hashLatentObs finF) hashLatentBit z : ℝ) := by
    intro m hm_bounds hm_avg
    let Bmask := 16 * qCount n
    let maskDyad (z : HashLatent n) : ProbComp Bool :=
      sampleDyadicCoin Bmask (Nat.floor (m z * (dyadicSize Bmask : ℝ)))
    have hm_diff : ∀ z : HashLatent n,
        m z - 1 / (dyadicSize Bmask : ℝ) ≤ (ProbComp.eval (maskDyad z) true).toReal ∧
        (ProbComp.eval (maskDyad z) true).toReal ≤ m z := by
      intro z
      have hnum_le : Nat.floor (m z * (dyadicSize Bmask : ℝ)) ≤ dyadicSize Bmask := by
        refine Nat.floor_le_of_le ?_
        calc m z * (dyadicSize Bmask : ℝ) ≤ 1 * (dyadicSize Bmask : ℝ) :=
              mul_le_mul_of_nonneg_right (hm_bounds z).2 (by positivity)
          _ = (dyadicSize Bmask : ℝ) := one_mul _
      have hev := eval_sampleDyadicCoin_true_toReal Bmask
        (Nat.floor (m z * (dyadicSize Bmask : ℝ)))
      rw [min_eq_right hnum_le] at hev
      have hdyad_pos : (0 : ℝ) < (dyadicSize Bmask : ℝ) :=
        Nat.cast_pos.mpr (dyadicSize_pos Bmask)
      have hfl_le : (Nat.floor (m z * (dyadicSize Bmask : ℝ)) : ℝ) ≤
          m z * (dyadicSize Bmask : ℝ) :=
        Nat.floor_le (mul_nonneg (hm_bounds z).1 hdyad_pos.le)
      have hlt_fl : m z * (dyadicSize Bmask : ℝ) - 1 <
          (Nat.floor (m z * (dyadicSize Bmask : ℝ)) : ℝ) := by
        linarith [Nat.lt_floor_add_one (m z * (dyadicSize Bmask : ℝ))]
      constructor
      · dsimp only [maskDyad]
        rw [hev, le_div_iff₀ hdyad_pos, sub_mul, one_div, inv_mul_cancel₀ hdyad_pos.ne']
        linarith
      · dsimp only [maskDyad]; rw [hev, div_le_iff₀ hdyad_pos]; exact hfl_le
    let srcLat : ProbComp (HashLatent n) := ProbComp.uniform (HashLatent n)
    have hsrc_eval : ProbComp.eval srcLat = PMF.uniformOfFintype (HashLatent n) :=
      ProbComp.eval_uniform (HashLatent n)
    have hdens : h_n + 3 / 4 * gap ≤ Pr[srcLat >>= maskDyad] := by
      rw [ProbComp.eval_bind, PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _), hsrc_eval]
      simp_rw [ENNReal.toReal_mul]
      have havg_ge : (N : ℝ)⁻¹ * ∑ z, (m z - 1 / (dyadicSize Bmask : ℝ)) ≤
          ∑ z : HashLatent n, (PMF.uniformOfFintype (HashLatent n) z).toReal *
            (ProbComp.eval (maskDyad z) true).toReal := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun z _ => ?_
        rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
        exact mul_le_mul_of_nonneg_left (hm_diff z).1 (by positivity)
      have hsub_avg : (N : ℝ)⁻¹ * ∑ z : HashLatent n, (m z - 1 / (dyadicSize Bmask : ℝ)) =
          (kMask : ℝ) / (N : ℝ) - 1 / (dyadicSize Bmask : ℝ) := by
        rw [Finset.sum_sub_distrib, mul_sub, hm_avg, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := HashLatent n)).ne'
        rw [← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
      have hkMask_ge : h_n + 13 / 16 * gap ≤ (kMask : ℝ) / (N : ℝ) := by
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
        rw [le_div_iff₀ hN_pos]
        exact Nat.le_ceil _
      linarith
    have hdyad_mass := maskedSample_dyadic_mass_ge srcLat id hashLatentBit maskDyad
      (sourceBits n) Bmask
      (fun z _ => by rw [hsrc_eval]; exact hashLatent_uniform_mass_ge n z)
      (fun z _ => inv_dyadicSize_le_eval_sampleDyadicCoin Bmask _)
    have hhash2 :
        IsTwoUniversal (ProbComp.eval (ProbComp.uniform (BitString (kOut n * qCount n))))
        (fun G (bits : Fin (qCount n) → Bool) =>
          LinearHash.hash (blocksEquiv G) (BitString.ofList (qCount n) (List.ofFn bits))) := by
      rw [ProbComp.eval_uniform]
      simpa only [BitString.ofList_ofFn] using LinearHash.isTwoUniversal_flat (qCount n) (kOut n)
    let testBool : List Obs × BitString (kOut n * qCount n) × BitString (kOut n) → PMF Bool :=
      fun r => PMF.pure (D_det
        (fun j => r.1.getD j.val (hashLatentObs finF (Classical.arbitrary _)), r.2.1, r.2.2))
    have hextr := maskedSample_extract_dist_bind_le srcLat (hashLatentObs finF) hashLatentBit
      maskDyad (qCount n) (sourceBits n + Nat.log 2 Bmask + 2) hdyad_mass
      (ProbComp.uniform (BitString (kOut n * qCount n)))
      (fun G bs => LinearHash.hash (blocksEquiv G) (BitString.ofList (qCount n) bs))
      hhash2 hdens (by positivity : (0 : ℝ) ≤ (qCount n : ℝ) * gap / 8) testBool
    have hextr_bound : dist
        ((ProbComp.eval (extractLabelsReal (maskedSample srcLat (hashLatentObs finF)
          hashLatentBit maskDyad) (qCount n)
          (ProbComp.uniform (BitString (kOut n * qCount n)))
          (fun G bs => LinearHash.hash (blocksEquiv G) (BitString.ofList (qCount n) bs)))).bind
          testBool)
        ((extractLabelsIdeal (Output := BitString (kOut n)) ((hashLatentObs finF) <$> srcLat)
          (qCount n) (ProbComp.uniform (BitString (kOut n * qCount n)))).bind testBool) ≤
        1 / 20 := by
      refine hextr.trans ?_
      simpa only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_ofNat] using hextr_le
    have hmask_eq :
        (((ProbComp.eval (extractLabelsReal (maskedSample srcLat (hashLatentObs finF)
          hashLatentBit maskDyad) (qCount n)
          (ProbComp.uniform (BitString (kOut n * qCount n)))
          (fun G bs => LinearHash.hash (blocksEquiv G) (BitString.ofList (qCount n) bs)))).bind
          testBool) true).toReal =
        (((PMF.pi fun _ : Fin (qCount n) =>
            (PMF.uniformOfFintype (HashLatent n)).bind fun z =>
              (ProbComp.eval (maskBit (maskDyad z) (hashLatentBit z))).map
                (hashLatentObs finF z, ·)).bind fun ps =>
          (PMF.uniformOfFintype (BitString (kOut n * qCount n))).map fun G =>
            D_det (fun j => (ps j).1, G,
              LinearHash.hash (blocksEquiv G) (fun j => (ps j).2))) true).toReal := by
      congr 1; refine congrArg (fun p : PMF Bool => p true) ?_
      simp only [extractLabelsReal, extractLabels, ProbComp.eval_bind, ProbComp.eval_pure,
        ProbComp.eval_replicate, ProbComp.eval_uniform, eval_maskedSample, hsrc_eval,
        PMF.bind_bind, PMF.bind_map, PMF.pure_bind, testBool, Function.comp_def]
      refine congrArg (PMF.bind _) (funext fun ps => ?_)
      refine congrArg (fun f => PMF.map f _) (funext fun G => ?_)
      simp only [List.map_ofFn, Function.comp_def, BitString.ofList_ofFn]
      refine congrArg D_det (Prod.ext (funext fun j => ?_) rfl)
      simp [List.getD_eq_getElem?_getD]
    have hideal_eq :
        (((extractLabelsIdeal (Output := BitString (kOut n)) ((hashLatentObs finF) <$> srcLat)
          (qCount n) (ProbComp.uniform (BitString (kOut n * qCount n)))).bind testBool)
          true).toReal =
        ((μN.map D_det) true).toReal := by
      congr 1; refine congrArg (fun p : PMF Bool => p true) ?_
      simp only [extractLabelsIdeal, ProbComp.eval_replicate, ProbComp.eval_map,
        ProbComp.eval_uniform, hsrc_eval, μN, joint, ← uniform_map_hashLatent_eq_joint finF,
        PMF.pi_map, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp,
        testBool, Function.comp_def, PMF.monad_bind_eq_bind]
      refine congrArg (PMF.bind _) (funext fun zs => ?_)
      refine congrArg (PMF.bind _) (funext fun G => ?_)
      rw [PMF.map]
      refine congrArg (PMF.bind _) (funext fun u => ?_)
      refine congrArg PMF.pure (congrArg D_det (Prod.ext (funext fun j => ?_) rfl))
      simp [List.getD_eq_getElem?_getD]
    have hreal_eq :
        ((μY.map D_det) true).toReal =
        (((PMF.pi fun _ : Fin (qCount n) =>
            (PMF.uniformOfFintype (HashLatent n)).map fun z =>
              (hashLatentObs finF z, hashLatentBit z)).bind fun ps =>
          (PMF.uniformOfFintype (BitString (kOut n * qCount n))).map fun G =>
            D_det (fun j => (ps j).1, G,
              LinearHash.hash (blocksEquiv G) (fun j => (ps j).2))) true).toReal := by
      simp only [μY, joint, ← uniform_map_hashLatent_eq_joint finF, PMF.map_bind, PMF.map_comp,
        Function.comp_def]
    have hmask_close :
        |(((PMF.pi fun _ : Fin (qCount n) =>
            (PMF.uniformOfFintype (HashLatent n)).bind fun z =>
              (ProbComp.eval (maskBit (maskDyad z) (hashLatentBit z))).map
                (hashLatentObs finF z, ·)).bind fun ps =>
          (PMF.uniformOfFintype (BitString (kOut n * qCount n))).map fun G =>
            D_det (fun j => (ps j).1, G,
              LinearHash.hash (blocksEquiv G) (fun j => (ps j).2))) true).toReal -
          ((μN.map D_det) true).toReal| ≤ 1 / 20 := by
      rw [← hmask_eq, ← hideal_eq, ← tvDist_bool, tvDist_eq_dist]
      exact hextr_bound
    have hgap_quarter : (1 / 4 : ℝ) ≤
        (((PMF.pi fun _ : Fin (qCount n) =>
            (PMF.uniformOfFintype (HashLatent n)).map fun z =>
              (hashLatentObs finF z, hashLatentBit z)).bind fun ps =>
          (PMF.uniformOfFintype (BitString (kOut n * qCount n))).map fun G =>
            D_det (fun j => (ps j).1, G,
              LinearHash.hash (blocksEquiv G) (fun j => (ps j).2))) true).toReal -
        (((PMF.pi fun _ : Fin (qCount n) =>
            (PMF.uniformOfFintype (HashLatent n)).bind fun z =>
              (ProbComp.eval (maskBit (maskDyad z) (hashLatentBit z))).map
                (hashLatentObs finF z, ·)).bind fun ps =>
          (PMF.uniformOfFintype (BitString (kOut n * qCount n))).map fun G =>
            D_det (fun j => (ps j).1, G,
              LinearHash.hash (blocksEquiv G) (fun j => (ps j).2))) true).toReal := by
      rw [← hreal_eq]
      linarith [(abs_le.mp hmask_close).2]
    obtain ⟨i, restObs, restBits, G, hbias_dyad⟩ := exists_hybrid_test_bias_ge
      (hashLatentObs finF) hashLatentBit maskDyad (by dsimp only [qCount]; positivity)
      (PMF.uniformOfFintype (BitString (kOut n * qCount n)))
      (fun G bs => LinearHash.hash (blocksEquiv G) bs) D_det hgap_quarter
    refine ⟨(i, restObs, restBits, G), ?_⟩
    have hdiff_m :
        |(N : ℝ)⁻¹ * ∑ z : HashLatent n,
            (ProbComp.eval (maskDyad z) true).toReal *
              (pairBias (T_w (i, restObs, restBits,
                G)) (hashLatentObs finF) hashLatentBit z : ℝ) -
          (N : ℝ)⁻¹ * ∑ z : HashLatent n,
            m z * (pairBias (T_w (i, restObs, restBits,
              G)) (hashLatentObs finF) hashLatentBit z : ℝ)| ≤
          1 / (16 * (qCount n : ℝ)) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
      have hsum_abs :
          |∑ z : HashLatent n,
              ((ProbComp.eval (maskDyad z) true).toReal - m z) *
                (pairBias (T_w (i, restObs, restBits,
                  G)) (hashLatentObs finF) hashLatentBit z : ℝ)| ≤
            (N : ℝ) * (1 / (dyadicSize Bmask : ℝ)) := by
        calc |∑ z : HashLatent n,
                ((ProbComp.eval (maskDyad z) true).toReal - m z) *
                  (pairBias (T_w (i, restObs, restBits,
                    G)) (hashLatentObs finF) hashLatentBit z : ℝ)|
            ≤ ∑ z : HashLatent n,
                |((ProbComp.eval (maskDyad z) true).toReal - m z) *
                  (pairBias (T_w (i, restObs, restBits,
                    G)) (hashLatentObs finF) hashLatentBit z : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _z : HashLatent n, (1 / (dyadicSize Bmask : ℝ)) := by
              refine Finset.sum_le_sum fun z _ => ?_
              rw [abs_mul]
              have hpos_d : (0 : ℝ) ≤ 1 / (dyadicSize Bmask : ℝ) := by positivity
              have h1 : |(ProbComp.eval (maskDyad z) true).toReal - m z| ≤
                  1 / (dyadicSize Bmask : ℝ) := abs_le.mpr ⟨by linarith [(hm_diff z).1],
                    by linarith [(hm_diff z).2]⟩
              have h2 := abs_pairBias_le_one (T_w (i, restObs, restBits, G))
                (hashLatentObs finF) hashLatentBit z
              nlinarith only [h1, h2, hpos_d,
                abs_nonneg ((ProbComp.eval (maskDyad z) true).toReal - m z),
                abs_nonneg (pairBias (T_w (i, restObs, restBits, G)) (hashLatentObs finF)
                  hashLatentBit z : ℝ)]
          _ = (N : ℝ) * (1 / (dyadicSize Bmask : ℝ)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hsub_eq : ∀ z : HashLatent n,
          (ProbComp.eval (maskDyad z) true).toReal *
            (pairBias (T_w (i, restObs, restBits, G)) (hashLatentObs finF) hashLatentBit z : ℝ) -
          m z * (pairBias (T_w (i, restObs, restBits,
            G)) (hashLatentObs finF) hashLatentBit z : ℝ) =
          ((ProbComp.eval (maskDyad z) true).toReal - m z) *
            (pairBias (T_w (i, restObs, restBits, G)) (hashLatentObs finF) hashLatentBit z : ℝ) :=
        fun z => by ring
      simp_rw [hsub_eq]
      have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := HashLatent n)).ne'
      have hlt_dyad : (16 * (qCount n : ℝ)) < (dyadicSize Bmask : ℝ) := by
        exact_mod_cast lt_dyadicSize Bmask
      have hq_pos0 : (0 : ℝ) < (qCount n : ℝ) := by dsimp only [qCount]; positivity
      calc (N : ℝ)⁻¹ * |∑ z : HashLatent n, _|
          ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (1 / (dyadicSize Bmask : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_abs (by positivity)
        _ = 1 / (dyadicSize Bmask : ℝ) := by rw [← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]
        _ ≤ 1 / (16 * (qCount n : ℝ)) :=
            one_div_le_one_div_of_le (mul_pos (by norm_num) hq_pos0) hlt_dyad.le
    have hq_pos : (0 : ℝ) < (qCount n : ℝ) := by dsimp only [qCount]; positivity
    have h14 : 1 / (4 * (qCount n : ℝ)) ≤ 2 * (1 / 4) / (qCount n : ℝ) -
        1 / (16 * (qCount n : ℝ)) := by
      rw [show 2 * (1 / 4 : ℝ) / (qCount n : ℝ) - 1 / (16 * (qCount n : ℝ)) =
        7 / (16 * (qCount n : ℝ)) by field_simp; ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith [(abs_le.mp hdiff_m).2]
  obtain ⟨ws, K, hK1, hKt, hcorr⟩ := exists_clipped_predictor_of_no_hardcore_mask
    (B := 16 * hashCount n)
    (hashLatentObs finF) hashLatentBit T_w
    (by dsimp only [qCount]; positivity : (0 : ℝ) < 1 / (4 * (qCount n : ℝ)))
    hk1 hkN (by dsimp only [tCount, qCount]; rw [sourceBits_eq]; positivity) hhoeff hno_mask
  let encodeW (w : W) : TestItem :=
    (w.1.val, List.ofFn fun j => HashPair.encodeObservation List.ofFn (w.2.1 j),
      List.ofFn w.2.2.1, List.ofFn w.2.2.2)
  let adv : ClipAdvice :=
    (A.advice n, List.ofFn rA, flip, K, kOut n, List.ofFn fun j => encodeW (ws j))
  refine ⟨adv, rfl, by simp [adv], hKt, rfl, by simp [adv], ?_, ?_⟩
  · intro item hitem
    dsimp only [adv] at hitem
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hitem
    refine ⟨(ws j).1.isLt.le, List.length_ofFn, ?_, List.length_ofFn, List.length_ofFn⟩
    intro o ho
    obtain ⟨idx, rfl⟩ := List.mem_ofFn.mp ho
    exact hobs_len ((ws j).2.1 idx)
  · have heval_match : ∀ (j : Fin (tCount n)) (o : Obs) (b : Bool),
        evalClipItem evalA n (A.advice n) (List.ofFn rA) flip (kOut n)
          (encodeW (ws j)) (HashPair.encodeObservation List.ofFn o) b = T_w (ws j) o b := by
      intro j o b
      dsimp only [evalClipItem, encodeW, T_w, D_det, encPayload]
      rw [list_update_eq_take_drop
        (fun idx => HashPair.encodeObservation List.ofFn ((ws j).2.1 idx))
        (ws j).1 (HashPair.encodeObservation List.ofFn o)]
      rw [list_update_eq_take_drop (ws j).2.2.1 (ws j).1 b]
      have hobs_upd :
          Function.update (fun idx => HashPair.encodeObservation List.ofFn ((ws j).2.1 idx))
            (ws j).1 (HashPair.encodeObservation List.ofFn o) =
          fun idx => HashPair.encodeObservation List.ofFn
            (Function.update (ws j).2.1 (ws j).1 o idx) := by
        funext idx; by_cases h : idx = (ws j).1 <;> simp [Function.update, h]
      rw [hobs_upd, LinearHash.wordHash_eq_ofFn, BitString.ofList_ofFn]
      rfl
    have hpred_eq := dyadic_predictor_corr_eq finF
      (fun o => clippedPredictorProg evalA ((n, encClipAdvice adv),
        HashPair.encodeObservation List.ofFn o))
      (fun o => sampleDyadicCoin (16 * hashCount n)
        (clippedCoinNum K (16 * hashCount n) (∑ j : Fin (tCount n), testBias (T_w (ws j)) o)))
      (clippedPredictorProg_eq evalA (A.advice n) (List.ofFn rA) flip K (kOut n) hK1 ws
        (fun j => encodeW (ws j)) adv rfl T_w heval_match) instHL
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcl := Nat.ceil_lt_add_one (mul_nonneg
      (by linarith only [PMF.conditionalEntropy_nonneg joint, (by positivity : 0 ≤ gap)])
      hN_pos.le : (0 : ℝ) ≤ (h_n + 13 / 16 * gap) * (N : ℝ))
    have hkMask_lt : (kMask : ℝ) / (N : ℝ) < h_n + 13 / 16 * gap + 1 / (N : ℝ) := by
      rw [div_lt_iff₀ hN_pos, add_mul, one_div, inv_mul_cancel₀ hN_pos.ne']
      linarith only [hcl]
    exact clipped_corr_transfer _ instHL _ _ _ _ kMask _ _
      (fun _ => by dsimp only) (by dsimp only) (by linarith only [hkMask_lt, hmargin])
      hcorr hpred_eq

private theorem comp_indist_extract_eventually
    (owf : NonuniformOWF) (imgLen : ℕ → ℕ)
    (himgPoly : PolynomiallyBounded imgLen)
    (hlen : ∀ n (x : List Bool), x.length = n → (owf.fn.run n x).length = imgLen n)
    (kOut : ℕ → ℕ)
    (hkOut_le_q : ∀ n, kOut n ≤ qCount n)
    (hkOut_upper : ∀ᶠ n in atTop,
      let finF : BitString n → BitString (imgLen n) :=
        fun x => BitString.ofList (imgLen n) (owf.fn.run n (List.ofFn x))
      (kOut n : ℝ) ≤ (qCount n : ℝ) *
        (PMF.conditionalEntropy (HashPair.joint (count := hashCount n) finF) +
          1 / (2 * (hashCount n : ℝ))))
    (A : NonuniformDistinguisher) :
    ∀ᶠ n in atTop,
      |(((ProbComp.eval (extractYProg owf.fn.eval
            (n, encPair encBits encUnary (owf.fn.advice n, kOut n)))).bind
          (A.dist n)) true).toReal -
       (((ProbComp.eval (extractNProg owf.fn.eval
            (n, encPair encBits encUnary (owf.fn.advice n, kOut n)))).bind
          (A.dist n)) true).toReal| ≤ 3 / 10 := by
  classical
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop,
      (3 / 10 : ℝ) <
        |(((ProbComp.eval (extractYProg owf.fn.eval
              (n, encPair encBits encUnary (owf.fn.advice n, kOut n)))).bind
            (A.dist n)) true).toReal -
         (((ProbComp.eval (extractNProg owf.fn.eval
              (n, encPair encBits encUnary (owf.fn.advice n, kOut n)))).bind
            (A.dist n)) true).toReal| :=
    (Filter.not_eventually.mp hnot).mono fun _ h => lt_of_not_ge h
  obtain ⟨cA, dA, evalA, hevalA, _, hrealA⟩ := A.ppt.exists_total_seeded_evaluator
  obtain ⟨cAdvA, dAdvA, hcAdvA⟩ := polynomiallyBounded_iff_le.mp A.advicePoly
  obtain ⟨cImg, dImg, hcImg⟩ := polynomiallyBounded_iff_le.mp himgPoly
  let obsLenBound (n : ℕ) : ℕ :=
    2 * (imgLen n) + 2 * (hashCount n) + 2 * (hashCount n * n) + 2 * (hashCount n) + n + 20
  have hobs_len : ∀ n (o : HashPair.Observation n (hashCount n) (BitString (imgLen n))),
      (HashPair.encodeObservation List.ofFn o).length ≤ obsLenBound n := by
    intro n o
    simp only [HashPair.encodeObservation, wordObservation, length_encPair, encBits_apply,
      encUnary_apply, List.length_replicate, List.length_ofFn, obsLenBound]
    have := o.index.isLt; omega
  let payloadLenBound (n : ℕ) : ℕ :=
    2 * n + 1 + 2 * (qCount n * (2 * obsLenBound n + 2) + 1) + 1 +
      2 * (qCount n * qCount n) + 1 + qCount n + 10
  have hpayload_len : ∀ n (os : Fin (qCount n) →
        HashPair.Observation n (hashCount n) (BitString (imgLen n)))
      (G : BitString (kOut n * qCount n)) (u : BitString (kOut n)),
      (tagExtractOutput n
        (List.ofFn fun j => HashPair.encodeObservation List.ofFn (os j))
        (List.ofFn G) (List.ofFn u)).length ≤ payloadLenBound n := by
    intro n os G u
    simp only [tagExtractOutput_eq, length_encPair, encUnary_apply, List.length_replicate,
      encBits_apply, List.length_ofFn]
    have hlist_len : (encList encBits
        (List.ofFn fun j => HashPair.encodeObservation List.ofFn (os j))).length ≤
        qCount n * (2 * obsLenBound n + 2) + 1 := by
      have h1 := encList_length_le encBits (obsLenBound n)
        (List.ofFn fun j => HashPair.encodeObservation List.ofFn (os j))
        fun x hx => by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx; exact hobs_len n (os j)
      simpa [List.length_ofFn] using h1
    have hkmul : kOut n * qCount n ≤ qCount n * qCount n := Nat.mul_le_mul_right _ (hkOut_le_q n)
    have hk_le := hkOut_le_q n; dsimp only [payloadLenBound]; omega
  let coinLenA (n : ℕ) : ℕ :=
    cA * (2 * (2 * n + 1 + cAdvA * (n + 1) ^ dAdvA) + 1 + payloadLenBound n + 1) ^ dA
  have hcoinA_le : ∀ n (w : List Bool), w.length ≤ payloadLenBound n →
      cA * ((encPair (encPair encUnary encBits) encBits ((n, A.advice n), w)).length + 1) ^ dA ≤
        coinLenA n := by
    intro n w hw
    dsimp only [coinLenA]
    simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
    have ha := hcAdvA n; gcongr
  have hgood_params : ∀ᶠ n : ℕ in atTop,
      let finF : BitString n → BitString (imgLen n) :=
        fun x => BitString.ofList (imgLen n) (owf.fn.run n (List.ofFn x))
      let h_n : ℝ := PMF.conditionalEntropy (HashPair.joint (count := hashCount n) finF)
      let gap : ℝ := 1 / (hashCount n : ℝ)
      let N := Fintype.card (HashLatent n)
      let kMask := Nat.ceil ((h_n + 13 / 16 * gap) * (N : ℝ))
      let infoBits := sourceBits n + Nat.log 2 (16 * qCount n) + 2
      (h_n + gap ≤ 1) ∧
      ((kOut n : ℝ) ≤ (qCount n : ℝ) * (h_n + 1 / (2 * (hashCount n : ℝ)))) ∧
      (1 ≤ kMask ∧ kMask ≤ N) ∧ (1 / (dyadicSize (16 * qCount n) : ℝ) ≤ gap / 16) ∧
      (2 * Real.exp (-2 * ((qCount n : ℝ) * gap / 8) ^ 2 /
          ((qCount n : ℝ) * (infoBits : ℝ) ^ 2)) +
        Real.sqrt ((2 : ℝ) ^ (kOut n) * (2 * (2 : ℝ) ^ (-((qCount n : ℝ) *
          (h_n + 3 / 4 * gap) - (qCount n : ℝ) * gap / 8)))) / 2 ≤ 1 / 20) ∧
      (2 * (N : ℝ) * Real.exp (-((tCount n : ℝ) * ((1 / (4 * (qCount n : ℝ))) / 4) ^ 2) / 2) <
        1) ∧ (1 / (N : ℝ) + 2 / (dyadicSize (16 * hashCount n) : ℝ) < 3 / 16 * gap) := by
    filter_upwards [conditionalEntropy_hashPair_le_one_sub owf imgLen hlen, hkOut_upper,
      extract_hoeffding_eventually, eventually_ge_atTop 2] with n hHle hkU hconc hn2
    dsimp only at hHle hkU ⊢
    set finF : BitString n → BitString (imgLen n) :=
      fun x => BitString.ofList (imgLen n) (owf.fn.run n (List.ofFn x))
    set h_n : ℝ := PMF.conditionalEntropy (HashPair.joint (count := hashCount n) finF)
    have hN_card : Fintype.card (HashLatent n) = hashCount n * 2 ^ (hashCount n * n + 2 * n) := by
      simp only [HashPair.Seed, BitString, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fun, Fintype.card_bool]
      rw [pow_add, show (2 : ℕ) ^ (2 * n) = 2 ^ n * 2 ^ n by rw [← pow_add, two_mul]]; ring
    obtain ⟨hceil, hdyad, hlhl, hexp, hgap_err⟩ :=
      good_extract_params n (kOut n) (Fintype.card (HashLatent n)) h_n hn2
        (PMF.conditionalEntropy_nonneg _) hN_card (card_hashLatent_le_two_pow n) hHle hkU
    exact ⟨hHle, hkU, hceil, hdyad, by linarith, hexp, hgap_err⟩
  let BadProp (n : ℕ) : Prop :=
    ∃ adv : ClipAdvice,
      adv.1 = A.advice n ∧ adv.2.1.length = coinLenA n ∧ adv.2.2.2.1 ≤ tCount n ∧
      adv.2.2.2.2.1 = kOut n ∧ adv.2.2.2.2.2.length = tCount n ∧
      (∀ item ∈ adv.2.2.2.2.2, item.1 ≤ qCount n ∧ item.2.1.length = qCount n ∧
        (∀ o ∈ item.2.1, o.length ≤ obsLenBound n) ∧ item.2.2.1.length = qCount n ∧
        item.2.2.2.length = kOut n * qCount n) ∧
      (let finF : BitString n → BitString (imgLen n) :=
          fun x => BitString.ofList (imgLen n) (owf.fn.run n (List.ofFn x));
        1 - PMF.conditionalEntropy (HashPair.joint (count := hashCount n) finF) -
            1 / (hashCount n : ℝ) <
          2 * (((HashPair.joint (count := hashCount n) finF).bind fun p =>
            (ProbComp.eval (clippedPredictorProg evalA
              ((n, encClipAdvice adv), HashPair.encodeObservation List.ofFn p.1))).map
              (fun g => decide (g = p.2))) true).toReal - 1)
  have hBadProp_freq : ∃ᶠ n in atTop, BadProp n := by
    refine (hfreq.and_eventually hgood_params).mono fun n ⟨hdist, hgp⟩ =>
      exists_clipAdvice_at owf imgLen hlen kOut obsLenBound coinLenA A evalA n (hobs_len n)
        (fun t => hrealA ((n, A.advice n), _) (coinLenA n)
          (hcoinA_le n _ (hpayload_len n t.1 t.2.1 t.2.2))) hdist hgp
  -- Assemble one `NonuniformDistinguisher` `P_clip` using the chosen advice at bad `n` (and `[]`
  -- elsewhere), and contradict `hashPair_nonuniform_prediction_bound owf imgLen hlen P_clip`!
  let advP (n : ℕ) : List Bool :=
    if h : BadProp n then encClipAdvice (Classical.choose h) else []
  have hadvP_poly : PolynomiallyBounded (fun n => (advP n).length) := by
    -- Compute a polynomial upper bound on `(encClipAdvice adv).length` for any valid `adv`.
    have hitem_bound : ∀ n (item : TestItem),
        item.1 ≤ qCount n → item.2.1.length = qCount n →
        (∀ o ∈ item.2.1, o.length ≤ obsLenBound n) →
        item.2.2.1.length = qCount n → item.2.2.2.length = kOut n * qCount n →
        (encTestItem item).length ≤
          2 * qCount n + 1 + 2 * (qCount n * (2 * obsLenBound n + 2) + 1) + 1 +
            2 * qCount n + 1 + qCount n * qCount n := by
      intro n item hi hlo ho hlb hlG
      simp only [encTestItem, length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
      have hlist := encList_length_le encBits (obsLenBound n) item.2.1 ho
      rw [hlo] at hlist
      have hkmul : kOut n * qCount n ≤ qCount n * qCount n := Nat.mul_le_mul_right _ (hkOut_le_q n)
      omega
    let itemB (n : ℕ) : ℕ :=
      2 * qCount n + 1 + 2 * (qCount n * (2 * obsLenBound n + 2) + 1) + 1 +
        2 * qCount n + 1 + qCount n * qCount n
    let totalB (n : ℕ) : ℕ :=
      2 * (cAdvA * (n + 1) ^ dAdvA) + 1 + 2 * coinLenA n + 1 + 3 +
        2 * tCount n + 1 + 2 * qCount n + 1 + tCount n * (2 * itemB n + 2) + 1
    have htotal_poly : PolynomiallyBounded totalB := by
      have hhc_poly := hashCount_polynomiallyBounded
      have hq_poly := computable_qCount.polynomiallyBounded
      have hsb_poly : PolynomiallyBounded sourceBits :=
        polynomiallyBounded_iff_le.mpr ⟨18, 2, fun n => by
          have hhc := hashCount_le n; change hashCount n * n + 3 * n + 4 ≤ 18 * (n + 1) ^ 2
          nlinarith only [hhc]⟩
      have : PolynomiallyBounded obsLenBound := by dsimp only [obsLenBound]; fun_prop
      have : PolynomiallyBounded payloadLenBound := by dsimp only [payloadLenBound]; fun_prop
      have : PolynomiallyBounded coinLenA := by dsimp only [coinLenA]; fun_prop
      have : PolynomiallyBounded tCount := by unfold tCount; fun_prop
      have : PolynomiallyBounded itemB := by dsimp only [itemB]; fun_prop
      dsimp only [totalB]; fun_prop
    obtain ⟨C, D, hCD⟩ := polynomiallyBounded_iff_le.mp htotal_poly
    refine polynomiallyBounded_iff_le.mpr ⟨C, D, fun n => ?_⟩
    dsimp only [advP]
    split_ifs with h
    · refine le_trans ?_ (hCD n)
      have hadv := Classical.choose_spec h
      generalize Classical.choose h = adv at hadv ⊢
      rcases hadv with ⟨h1, h2, h3, h4, h5, h6, _⟩
      simp only [encClipAdvice, length_encPair, encBits_apply, encUnary_apply,
        List.length_replicate]
      have hbl : (encBool adv.2.2.1).length = 1 := by cases adv.2.2.1 <;> rfl
      have hws_len := encList_length_le encTestItem (itemB n) adv.2.2.2.2.2
        fun item hmem => by
          rcases h6 item hmem with ⟨a1, a2, a3, a4, a5⟩
          exact hitem_bound n item a1 a2 a3 a4 a5
      rw [h5] at hws_len
      have ha1 : adv.1.length ≤ cAdvA * (n + 1) ^ dAdvA := by rw [h1]; exact hcAdvA n
      have hk4 : adv.2.2.2.2.1 ≤ qCount n := by rw [h4]; exact hkOut_le_q n
      dsimp only [totalB]
      omega
    · simp
  let P_clip : NonuniformDistinguisher :=
    { prog := clippedPredictorProg evalA
      advice := advP
      ppt := isPPTOn_clippedPredictorProg hevalA
      advicePoly := hadvP_poly }
  have hbound := hashPair_nonuniform_prediction_bound owf imgLen hlen P_clip
  obtain ⟨n, hbad, hle⟩ := (hBadProp_freq.and_eventually hbound).exists
  have hspec := Classical.choose_spec hbad
  have hlt := hspec.2.2.2.2.2.2
  have hadv_eq : advP n = encClipAdvice (Classical.choose hbad) := by
    dsimp only [advP]; split_ifs; rfl
  simp only [NonuniformPPT.dist_eq_eval, P_clip] at hle
  dsimp only at hlt
  rw [hadv_eq] at hle
  linarith

/-! ### Reverse direction of Lemma 4: `OWFExists → ∃ L, TwoSidedAverageCaseHard L` -/

private def mkPaddedOWF (owf : NonuniformOWF) (imgLen0 : ℕ → ℕ)
    (himgLen0_poly : ComputableInPolyTime imgLen0 encUnary encUnary)
    (himgLen0_le : ∀ n (x : List Bool), x.length = n → (owf.fn.run n x).length ≤ imgLen0 n) :
    NonuniformOWF where
  fn :=
    { eval := fun p => padWord (imgLen0 p.1.1) (owf.fn.eval p)
      advice := owf.fn.advice
      polyTime :=
        let hnPad : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1)
            (encPair (encPair encUnary encBits) encBits) encUnary :=
          (ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.fst _ _)
        computable_padWord.comp ((himgLen0_poly.comp hnPad).prod owf.fn.polyTime)
      advicePoly := owf.fn.advicePoly }
  hard := fun B => by
    let e0 := encPair (encPair encUnary encBits) encBits
    have hn0 : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1) e0 encUnary :=
      (ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.fst _ _)
    have hadv0 : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.2) e0 encBits :=
      (ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.fst _ _)
    have hx0 : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2) e0 encBits :=
      ComputableInPolyTime.snd _ _
    let B' : NonuniformAlgorithm :=
      { prog := fun p => B.prog ((p.1.1, p.1.2), padWord (imgLen0 p.1.1) p.2)
        advice := B.advice
        ppt := B.ppt.preprocess ((hn0.prod hadv0).prod
          (computable_padWord.comp ((himgLen0_poly.comp hn0).prod hx0)))
        advicePoly := B.advicePoly }
    refine negligible_of_eventually_le (owf.hard B') (Eventually.of_forall fun n => ?_)
    apply le_of_eq
    refine congrArg ENNReal.toNNReal (congrArg (fun p : PMF Bool => p true) ?_)
    ext b
    simp only [PMF.bind_apply]
    refine tsum_congr fun x => ?_
    by_cases hx0 : BitString.uniformList n x = 0
    · simp [hx0]
    · have hxl : x.length = n := BitString.length_of_mem_support_uniformList hx0
      have hdist_eq :
          B.dist n (padWord (imgLen0 n) (owf.fn.run n x)) = B'.dist n (owf.fn.run n x) := rfl
      change BitString.uniformList n x *
          ((B.dist n (padWord (imgLen0 n) (owf.fn.run n x))).map fun x' =>
            decide (x'.length = n ∧
              padWord (imgLen0 n) (owf.fn.run n x') = padWord (imgLen0 n) (owf.fn.run n x))) b = _
      rw [hdist_eq]
      congr 1
      simp only [PMF.map_apply]
      refine tsum_congr fun x' => ?_
      by_cases hx'l : x'.length = n
      · have heq_iff :
            padWord (imgLen0 n) (owf.fn.run n x') = padWord (imgLen0 n) (owf.fn.run n x) ↔
              owf.fn.run n x' = owf.fn.run n x :=
          ⟨padWord_inj_of_le (himgLen0_le n x' hx'l) (himgLen0_le n x hxl),
            fun heq => congrArg (padWord (imgLen0 n)) heq⟩
        simp [hx'l, heq_iff]
      · simp [hx'l]

private theorem twoSidedAverageCaseHard_of_tagged_samplers (Y N : NonuniformSampler)
    (hY_tag : ∀ n w, w ∈ (Y.dist n).support → ∃ z, w = encPair encUnary encBits (n, z))
    (hN_tag : ∀ n w, w ∈ (N.dist n).support → ∃ z, w = encPair encUnary encBits (n, z))
    (hfar : ∀ᶠ n in atTop, (9 / 10 : ℝ) ≤ tvDist (Y.dist n) (N.dist n))
    (hind : ∀ A : NonuniformDistinguisher, ∀ᶠ n in atTop,
      |(((Y.dist n).bind (A.dist n)) true).toReal -
        (((N.dist n).bind (A.dist n)) true).toReal| ≤ 3 / 10) :
    ∃ L : BitPromiseProblem, TwoSidedAverageCaseHard L := by
  classical
  let L : BitPromiseProblem :=
    { yes := { w | ∃ n z, w = encPair encUnary encBits (n, z) ∧ N.dist n w ≤ Y.dist n w }
      no := { w | ∃ n z, w = encPair encUnary encBits (n, z) ∧ Y.dist n w < N.dist n w }
      disjoint := Set.disjoint_left.mpr fun w ⟨n₁, z₁, hw1, hle⟩ ⟨n₂, z₂, hw2, hlt⟩ => by
        obtain ⟨rfl, _⟩ := Prod.mk.inj ((encPair encUnary encBits).injective (hw1.symm.trans hw2))
        exact not_lt_of_ge hle hlt }
  have hlik_err : ∀ (μ ν : PMF (List Bool)) (A B : Set (List Bool)),
      (∀ w, w ∈ μ.support → w ∈ B → w ∈ A) → (∀ w, w ∉ B → μ w ≤ ν w) →
      (μ.toOuterMeasure Aᶜ).toReal ≤ 1 - tvDist μ ν := fun μ ν A B hsub hB => by
    have hle_enn : (∑' w, (μ w - ν w)) ≤ μ.toOuterMeasure A := by
      rw [PMF.toOuterMeasure_apply]
      refine tsum_le_tsum fun w => ?_
      by_cases hw : μ w = 0
      · simp [hw]
      · by_cases hBw : w ∈ B
        · simp only [Set.indicator_of_mem (hsub w hw hBw)]; exact tsub_le_self
        · simp only [tsub_eq_zero_of_le (hB w hBw), zero_le]
    have htv_le : tvDist μ ν ≤ (μ.toOuterMeasure A).toReal :=
      ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) hle_enn
    linarith [PMF.toOuterMeasure_toReal_add_compl μ A]
  refine ⟨L, Y, N, ?_, ?_, hind⟩
  · filter_upwards [hfar] with n htv
    have hle := hlik_err (Y.dist n) (N.dist n) L.yes { w | N.dist n w ≤ Y.dist n w }
      (fun w hw hSn => by obtain ⟨z, hz⟩ := hY_tag n w hw; exact ⟨n, z, hz, hSn⟩)
      (fun w hnot => le_of_not_ge hnot)
    linarith
  · filter_upwards [hfar] with n htv
    have hle := hlik_err (N.dist n) (Y.dist n) L.no { w | Y.dist n w < N.dist n w }
      (fun w hw hTn => by obtain ⟨z, hz⟩ := hN_tag n w hw; exact ⟨n, z, hz, hTn⟩)
      (fun w hnot => le_of_not_gt hnot)
    rw [tvDist_comm] at hle; linarith

private theorem twoSidedAverageCaseHard_of_paddedOWF (padOWF : NonuniformOWF)
    (imgLen : ℕ → ℕ) (himgLen_poly : PolynomiallyBounded imgLen)
    (hpad_len : ∀ n (x : List Bool), x.length = n → (padOWF.fn.run n x).length = imgLen n)
    (kOut : ℕ → ℕ) (hkOut_le_q : ∀ n, kOut n ≤ qCount n)
    (hkOut_bounds : ∀ᶠ n in atTop,
      let finF : BitString n → BitString (imgLen n) :=
        fun x => BitString.ofList (imgLen n) (padOWF.fn.run n (List.ofFn x))
      ((qCount n : ℝ) * (PMF.conditionalEntropy (HashPair.joint (count := hashCount n) finF) +
          1 / (2 * (hashCount n : ℝ))) - 1 ≤ (kOut n : ℝ)) ∧
      ((kOut n : ℝ) ≤ (qCount n : ℝ) *
        (PMF.conditionalEntropy (HashPair.joint (count := hashCount n) finF) +
          1 / (2 * (hashCount n : ℝ))))) :
    ∃ L : BitPromiseProblem, TwoSidedAverageCaseHard L := by
  let advYN (n : ℕ) : List Bool := encPair encBits encUnary (padOWF.fn.advice n, kOut n)
  have hadvYN_poly : PolynomiallyBounded (fun n => (advYN n).length) := by
    obtain ⟨cf, df, hcf⟩ := polynomiallyBounded_iff_le.mp padOWF.fn.advicePoly
    obtain ⟨cq, dq, hcq⟩ := polynomiallyBounded_iff_le.mp computable_qCount.polynomiallyBounded
    refine polynomiallyBounded_iff_le.mpr ⟨2 * cf + cq + 1, max df dq, fun n => ?_⟩
    simp only [advYN, length_encPair, encBits_apply, encUnary_apply, List.length_replicate]
    have h1 := (hcf n).trans (Nat.mul_le_mul_left cf
      (Nat.pow_le_pow_right (by omega) (le_max_left df dq)))
    have h2 := (hkOut_le_q n).trans ((hcq n).trans (Nat.mul_le_mul_left cq
      (Nat.pow_le_pow_right (by omega) (le_max_right df dq))))
    have h3 : 1 ≤ (n + 1) ^ max df dq := Nat.one_le_pow _ _ (by omega)
    nlinarith only [h1, h2, h3]
  let Y : NonuniformSampler :=
    { prog := extractYProg padOWF.fn.eval, advice := advYN
      ppt := isPPTOn_extractYProg padOWF.fn.polyTime, advicePoly := hadvYN_poly }
  let N : NonuniformSampler :=
    { prog := extractNProg padOWF.fn.eval, advice := advYN
      ppt := isPPTOn_extractNProg padOWF.fn.polyTime, advicePoly := hadvYN_poly }
  have hY_dist : ∀ n, Y.dist n = (extractYProg padOWF.fn.eval
      (n, encPair encBits encUnary (padOWF.fn.advice n, kOut n))).eval := fun _ => rfl
  have hN_dist : ∀ n, N.dist n = (extractNProg padOWF.fn.eval
      (n, encPair encBits encUnary (padOWF.fn.advice n, kOut n))).eval := fun _ => rfl
  refine twoSidedAverageCaseHard_of_tagged_samplers Y N ?_ ?_ ?_ ?_
  · intro n w hw
    rw [hY_dist n, eval_extractYProg_eq_map padOWF imgLen hpad_len n (kOut n)] at hw
    obtain ⟨t, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw; exact ⟨_, rfl⟩
  · intro n w hw
    rw [hN_dist n, eval_extractNProg_eq_map padOWF imgLen hpad_len n (kOut n)] at hw
    obtain ⟨t, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hw; exact ⟨_, rfl⟩
  · filter_upwards [stat_far_extract_eventually padOWF imgLen hpad_len kOut
      (hkOut_bounds.mono fun _ h => h.1)] with n htv
    rw [hY_dist n, hN_dist n]; exact htv
  · intro A
    filter_upwards [comp_indist_extract_eventually padOWF imgLen himgLen_poly hpad_len kOut
      hkOut_le_q (hkOut_bounds.mono fun _ h => h.2) A] with n hn
    rw [hY_dist n, hN_dist n]; exact hn

/-- **Lemma 4 (`⇐`)**: The existence of a non-uniform one-way function implies the existence of a
promise problem `L` that is two-sided average-case hard. -/
theorem twoSidedAverageCaseHard_of_owfExists (h : OWFExists) :
    ∃ L : BitPromiseProblem, TwoSidedAverageCaseHard L := by
  obtain ⟨owf⟩ := h
  obtain ⟨imgLen0, himgLen0_poly, himgLen0_le⟩ := exists_output_length_bound owf.fn
  let padOWF := mkPaddedOWF owf imgLen0 himgLen0_poly himgLen0_le
  let imgLen (n : ℕ) : ℕ := imgLen0 n + 1
  have hpad_len : ∀ n (x : List Bool), x.length = n → (padOWF.fn.run n x).length = imgLen n :=
    fun n x hx => length_padWord_of_le (himgLen0_le n x hx)
  let kOut (n : ℕ) : ℕ :=
    let finF : BitString n → BitString (imgLen n) :=
      fun x => BitString.ofList (imgLen n) (padOWF.fn.run n (List.ofFn x))
    min (qCount n) (Nat.floor ((qCount n : ℝ) *
      (PMF.conditionalEntropy (HashPair.joint (count := hashCount n) finF) +
        1 / (2 * (hashCount n : ℝ)))))
  have hkOut_bounds : ∀ᶠ n in atTop,
      let finF : BitString n → BitString (imgLen n) :=
        fun x => BitString.ofList (imgLen n) (padOWF.fn.run n (List.ofFn x))
      ((qCount n : ℝ) * (PMF.conditionalEntropy (HashPair.joint (count := hashCount n) finF) +
          1 / (2 * (hashCount n : ℝ))) - 1 ≤ (kOut n : ℝ)) ∧
      ((kOut n : ℝ) ≤ (qCount n : ℝ) *
        (PMF.conditionalEntropy (HashPair.joint (count := hashCount n) finF) +
          1 / (2 * (hashCount n : ℝ)))) := by
    filter_upwards [conditionalEntropy_hashPair_le_one_sub padOWF imgLen hpad_len] with n hn
    dsimp only [kOut] at hn ⊢
    set h_n : ℝ := PMF.conditionalEntropy (HashPair.joint (count := hashCount n)
      (fun x : BitString n => BitString.ofList (imgLen n) (padOWF.fn.run n (List.ofFn x))))
    have hle1 : h_n + 1 / (2 * (hashCount n : ℝ)) ≤ 1 := by
      have hhc_pos : (0 : ℝ) < (hashCount n : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
      have hhalf : 1 / (2 * (hashCount n : ℝ)) ≤ 1 / (hashCount n : ℝ) :=
        one_div_le_one_div_of_le hhc_pos (by linarith)
      linarith
    rw [min_eq_right (Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) (qCount n)]))]
    have hnn : 0 ≤ (qCount n : ℝ) * (h_n + 1 / (2 * (hashCount n : ℝ))) :=
      mul_nonneg (Nat.cast_nonneg _) (add_nonneg (PMF.conditionalEntropy_nonneg _) (by positivity))
    exact ⟨by linarith [Nat.lt_floor_add_one ((qCount n : ℝ) * (h_n +
      1 / (2 * (hashCount n : ℝ))))], Nat.floor_le hnn⟩
  exact twoSidedAverageCaseHard_of_paddedOWF padOWF imgLen
    (himgLen0_poly.polynomiallyBounded.add (PolynomiallyBounded.const 1))
    hpad_len kOut (fun _ => min_le_left _ _) hkOut_bounds

end Papers.lipics_itcs_2020_81
