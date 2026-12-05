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
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Crypto.Computational.Pseudoentropy.HashPair
public import CslibFrontier.Probability.BitString.LinearHash
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Dot
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.GoldreichLevin.WordDecoder
import CslibFrontier.Crypto.Computational.Pseudoentropy.OneWay
import CslibFrontier.Crypto.Computational.Pseudoentropy.WordReduction
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.EntropyConcentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hashed-Parity Prediction Bound and Extraction Samplers for Non-Uniform OWFs

This module builds the non-uniform hashed-parity extraction infrastructure used in
`OWFToHardness.lean` to prove the reverse direction of Lemma 4 (`OWFExists → ∃ L,
TwoSidedAverageCaseHard L`):

* fixed-length injective padding of any non-uniform OWF;
* the non-uniform hashed-parity prediction bound (`hashPair_nonuniform_prediction_bound`) via an
  advised Goldreich–Levin word inverter (`HashPair.word_prediction_entropy_le`);
* the extraction sampler programs `extractYProg` and `extractNProg` with their strict PPT
  certificates and exact finite-distribution characterizations;
* statistical distance `tvDist (Y n) (N n) ≥ 9 / 10` eventually via conditional-surprisal
  concentration (`stat_far_extract_eventually`).

## Main definitions

* `padWord`: injective fixed-length padding `w ↦ w.take L ++ [true] ++ 0^{L - |w|}`.
* `qCount`, `sourceBits`: polynomial repetition and latent-space bit-length schedules.
* `tagExtractOutput`, `extractYProg`, `extractNProg`: tagged real and ideal extraction samplers.
* `HashLatent`, `hashLatentObs`, `hashLatentBit`: finite latent space for `HashPair.joint`.

## Main results

* `hashPair_nonuniform_prediction_bound`: every non-uniform PPT predictor on the hashed-parity
  pair of a fixed-length non-uniform OWF has signed correlation at most `1 - h_n - 1 / hashCount n`.
* `conditionalEntropy_hashPair_le_one_sub`: `h_n + 1 / hashCount n ≤ 1` eventually.
* `stat_far_extract_eventually`: `tvDist (Y n) (N n) ≥ 9 / 10` for all sufficiently large `n`.
-/

open Filter Topology
open scoped BigOperators ENNReal NNReal
open Cslib Cslib.Probability Cslib.ProbComp Cslib.BitString Cslib.Crypto
open Cslib.Crypto.Pseudoentropy Cslib.Crypto.Pseudoentropy.HashPair
open Turing.MultiTapeTM

public section

namespace Papers.lipics_itcs_2020_81

/-! ### Fixed-length injective padding of a non-uniform OWF -/

/-- Injectively pad any bit-string `w` (of length `≤ L`) to exact length `L + 1`. -/
@[expose] def padWord (L : ℕ) (w : List Bool) : List Bool :=
  w.take L ++ true :: List.replicate (L - w.length) false

/-- `padWord L w` has exact length `L + 1` whenever `w.length ≤ L`. -/
theorem length_padWord_of_le {L : ℕ} {w : List Bool} (hw : w.length ≤ L) :
    (padWord L w).length = L + 1 := by
  simp only [padWord, List.length_append, List.length_take, List.length_cons,
    List.length_replicate]
  omega

/-- `padWord L` is injective on bit-strings of length at most `L`. -/
theorem padWord_inj_of_le {L : ℕ} {w₁ w₂ : List Bool}
    (hw₁ : w₁.length ≤ L) (hw₂ : w₂.length ≤ L) (heq : padWord L w₁ = padWord L w₂) :
    w₁ = w₂ := by
  have h1 : w₁.take L = w₁ := List.take_of_length_le hw₁
  have h2 : w₂.take L = w₂ := List.take_of_length_le hw₂
  simp only [padWord, h1, h2] at heq
  have hlen : w₁.length = w₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlast1 : ∀ j, w₁.length < j →
          (w₁ ++ true :: List.replicate (L - w₁.length) false)[j]? ≠ some true := by
        intro j hj
        by_cases hjb : j < (w₁ ++ true :: List.replicate (L - w₁.length) false).length
        · rw [List.getElem?_append_right (by omega)]
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : j - w₁.length ≠ 0) with ⟨k, hk⟩
          rw [hk, List.getElem?_cons_succ]
          by_cases hklt : k < L - w₁.length <;> simp [hklt]
        · rw [List.getElem?_eq_none (by omega)]; simp
      have hlast2 : (w₂ ++ true :: List.replicate (L - w₂.length) false)[w₂.length]? =
          some true := by
        rw [List.getElem?_append_right le_rfl]; simp
      rw [← heq] at hlast2
      exact hlast1 w₂.length hlt hlast2
    · have hlast2 : ∀ j, w₂.length < j →
          (w₂ ++ true :: List.replicate (L - w₂.length) false)[j]? ≠ some true := by
        intro j hj
        by_cases hjb : j < (w₂ ++ true :: List.replicate (L - w₂.length) false).length
        · rw [List.getElem?_append_right (by omega)]
          rcases Nat.exists_eq_succ_of_ne_zero (by omega : j - w₂.length ≠ 0) with ⟨k, hk⟩
          rw [hk, List.getElem?_cons_succ]
          by_cases hklt : k < L - w₂.length <;> simp [hklt]
        · rw [List.getElem?_eq_none (by omega)]; simp
      have hlast1 : (w₁ ++ true :: List.replicate (L - w₁.length) false)[w₁.length]? =
          some true := by
        rw [List.getElem?_append_right le_rfl]; simp
      rw [heq] at hlast1
      exact hlast2 w₁.length hgt hlast1
  have htake := congrArg (List.take w₁.length) heq
  simpa [List.take_left, hlen] using htake

/-- `padWord` is computable in uniform polynomial time. -/
theorem computable_padWord :
    ComputableInPolyTime (fun p : ℕ × List Bool => padWord p.1 p.2)
      (encPair encUnary encBits) encBits := by
  unfold padWord
  have h1 : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.take p.1)
      (encPair encUnary encBits) encBits :=
    ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd encUnary encBits)
      (ComputableInPolyTime.fst encUnary encBits)
  have h2 : ComputableInPolyTime
      (fun p : ℕ × List Bool => true :: List.replicate (p.1 - p.2.length) false)
      (encPair encUnary encBits) encBits := by
    have hsub : ComputableInPolyTime (fun p : ℕ × List Bool => p.1 - p.2.length)
        (encPair encUnary encBits) encUnary :=
      ComputableInPolyTime.unary_sub' (ComputableInPolyTime.fst encUnary encBits)
        (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encUnary encBits))
    have hrep : ComputableInPolyTime
        (fun p : ℕ × List Bool => List.replicate (p.1 - p.2.length) false)
        (encPair encUnary encBits) encBits :=
      (ComputableInPolyTime.bitsReplicate false).comp hsub
    exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true]) hrep
  exact ComputableInPolyTime.bitsAppend h1 h2

/-- Extract a unary-polytime upper bound `imgLen` on the output length of a `NonuniformPolyTime`
bit-string function on `n`-bit inputs. -/
theorem exists_output_length_bound
    (fn : NonuniformPolyTime (List Bool) (List Bool) encBits encBits) :
    ∃ imgLen : ℕ → ℕ,
      ComputableInPolyTime imgLen encUnary encUnary ∧
      ∀ n (x : List Bool), x.length = n → (fn.run n x).length ≤ imgLen n := by
  obtain ⟨t, _, ht, _, hmach⟩ := fn.polyTime
  obtain ⟨ct, dt, hct⟩ := polynomiallyBounded_iff_le.mp ht
  obtain ⟨ca, da, hca⟩ := polynomiallyBounded_iff_le.mp fn.advicePoly
  let imgLen (n : ℕ) : ℕ :=
    ct * (2 * (2 * n + 1 + ca * (n + 1) ^ da) + 1 + n + 1) ^ dt
  have hpoly : ComputableInPolyTime imgLen encUnary encUnary := by
    dsimp only [imgLen]; polytime
  refine ⟨imgLen, hpoly, fun n x hx => ?_⟩
  have hlen := hmach.length_le ((n, fn.advice n), x)
  have hle : (fn.run n x).length ≤
      ct * ((encPair (encPair encUnary encBits) encBits ((n, fn.advice n), x)).length + 1) ^ dt :=
    (show (fn.run n x).length ≤ _ from hlen).trans (hct _)
  refine hle.trans ?_
  dsimp only [imgLen]
  simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply, hx]
  have ha := hca n
  gcongr

/-! ### Advised word decoder and non-uniform hashed-parity prediction bound -/

private def advisedWordDecode (fEval : (ℕ × List Bool) × List Bool → List Bool)
    (n : ℕ) (advF : List Bool) (predictor : List Bool → Bool) (degree : ℕ)
    (image masks : List Bool) : List Bool :=
  ((GoldreichLevin.wordCandidates predictor n
    (BitString.listRows (GoldreichLevin.maskCount n (GoldreichLevin.precision degree n)) n masks)
    (BitString.enumList (GoldreichLevin.maskCount n (GoldreichLevin.precision degree n)))).find?
      (fun cand => fEval ((n, advF), cand) == image)).getD (List.replicate n false)

private theorem advisedWordDecode_eq_wordDecode
    (fEval : (ℕ × List Bool) × List Bool → List Bool)
    (n : ℕ) (advF : List Bool) (predictor : List Bool → Bool) (degree : ℕ)
    (image masks : List Bool) :
    advisedWordDecode fEval n advF predictor degree image masks =
      GoldreichLevin.wordDecode (fun x => fEval ((n, advF), x)) predictor degree n image masks :=
  rfl

private noncomputable def advisedWordInverter
    (fEval : (ℕ × List Bool) × List Bool → List Bool)
    (evaluate : (ℕ × List Bool) × List Bool → List Bool → Bool)
    (c d degree : ℕ) (p : (ℕ × List Bool) × List Bool) : ProbComp (List Bool) := do
  let pair := (Decoder.pair Decoder.bits Decoder.bits).decode p.1.2
  let advF := pair.1
  let advP := pair.2
  let n := p.1.1
  let image := p.2
  let coins ← sampleList (coinBudget c d n image.length)
  let index ← sampleDyadicIndex (n + 6)
  let matrix ← sampleList (hashCount n * n)
  let digest ← sampleList (index + 1)
  let masks ← sampleList (GoldreichLevin.maskCount n (GoldreichLevin.precision degree n) * n)
  return advisedWordDecode fEval n advF
    (predictWithCoins (fun obs tape => evaluate ((obs.1, advP), obs.2) tape)
      n image index matrix digest coins)
    degree image masks

private theorem isPPTOn_advisedWordInverter
    {fEval : (ℕ × List Bool) × List Bool → List Bool}
    (hfEval : ComputableInPolyTime fEval (encPair (encPair encUnary encBits) encBits) encBits)
    {evaluate : (ℕ × List Bool) × List Bool → List Bool → Bool}
    (heval : ComputableInPolyTime (fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
      evaluate p.1 p.2) (encPair (encPair (encPair encUnary encBits) encBits) encBits) encBool)
    (c d degree : ℕ) :
    IsPPTOn (encPair (encPair encUnary encBits) encBits) encBits
      (advisedWordInverter fEval evaluate c d degree) := by
  let encIn := encPair (encPair encUnary encBits) encBits
  let e₁ := encPair encIn encBits
  let e₂ := encPair e₁ encUnary
  let e₃ := encPair e₂ encBits
  let e₄ := encPair e₃ encBits
  let e₅ := encPair e₄ encBits
  let e₆ := encPair e₅ encBits
  have hn0 : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp (ComputableInPolyTime.fst _ _)
  have himg0 : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2) encIn encBits :=
    ComputableInPolyTime.snd _ _
  have hdecPair : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool =>
        (Decoder.pair Decoder.bits Decoder.bits).decode p.1.2)
      encIn (encPair encBits encBits) :=
    (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime.comp
      ((ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.fst _ _))
  have hf54 : ComputableInPolyTime (fun q => q.1) e₅ e₄ := ComputableInPolyTime.fst e₄ encBits
  have hf43 : ComputableInPolyTime (fun q => q.1) e₄ e₃ := ComputableInPolyTime.fst e₃ encBits
  have hf32 : ComputableInPolyTime (fun q => q.1) e₃ e₂ := ComputableInPolyTime.fst e₂ encBits
  have hf21 : ComputableInPolyTime (fun q => q.1) e₂ e₁ := ComputableInPolyTime.fst e₁ encUnary
  have hf10 : ComputableInPolyTime (fun q => q.1) e₁ encIn := ComputableInPolyTime.fst encIn encBits
  have hbase : ComputableInPolyTime
      (fun q : ((((((ℕ × List Bool) × List Bool) × List Bool) × ℕ) × List Bool) × List Bool) ×
        List Bool => q.1.1.1.1.1) e₅ encIn :=
    hf10.comp (hf21.comp (hf32.comp (hf43.comp hf54)))
  have hn5 : ComputableInPolyTime
      (fun q : ((((((ℕ × List Bool) × List Bool) × List Bool) × ℕ) × List Bool) × List Bool) ×
        List Bool => q.1.1.1.1.1.1.1) e₅ encUnary := hn0.comp hbase
  have himg5 : ComputableInPolyTime
      (fun q : ((((((ℕ × List Bool) × List Bool) × List Bool) × ℕ) × List Bool) × List Bool) ×
        List Bool => q.1.1.1.1.1.2) e₅ encBits := himg0.comp hbase
  have hcoins5 : ComputableInPolyTime
      (fun q : ((((((ℕ × List Bool) × List Bool) × List Bool) × ℕ) × List Bool) × List Bool) ×
        List Bool => q.1.1.1.1.2) e₅ encBits :=
    (ComputableInPolyTime.snd encIn encBits).comp (hf21.comp (hf32.comp (hf43.comp hf54)))
  have hidx5 : ComputableInPolyTime
      (fun q : ((((((ℕ × List Bool) × List Bool) × List Bool) × ℕ) × List Bool) × List Bool) ×
        List Bool => q.1.1.1.2) e₅ encUnary :=
    (ComputableInPolyTime.snd e₁ encUnary).comp (hf32.comp (hf43.comp hf54))
  have hmat5 : ComputableInPolyTime
      (fun q : ((((((ℕ × List Bool) × List Bool) × List Bool) × ℕ) × List Bool) × List Bool) ×
        List Bool => q.1.1.2) e₅ encBits :=
    (ComputableInPolyTime.snd e₂ encBits).comp (hf43.comp hf54)
  have hdig5 : ComputableInPolyTime
      (fun q : ((((((ℕ × List Bool) × List Bool) × List Bool) × ℕ) × List Bool) × List Bool) ×
        List Bool => q.1.2) e₅ encBits :=
    (ComputableInPolyTime.snd e₃ encBits).comp hf54
  have hmasks5 : ComputableInPolyTime
      (fun q : ((((((ℕ × List Bool) × List Bool) × List Bool) × ℕ) × List Bool) × List Bool) ×
        List Bool => q.2) e₅ encBits := ComputableInPolyTime.snd e₄ encBits
  have hadvF5 : ComputableInPolyTime
      (fun q : ((((((ℕ × List Bool) × List Bool) × List Bool) × ℕ) × List Bool) × List Bool) ×
        List Bool => ((Decoder.pair Decoder.bits Decoder.bits).decode q.1.1.1.1.1.1.2).1)
      e₅ encBits :=
    (ComputableInPolyTime.fst encBits encBits).comp (hdecPair.comp hbase)
  have hadvP5 : ComputableInPolyTime
      (fun q : ((((((ℕ × List Bool) × List Bool) × List Bool) × ℕ) × List Bool) × List Bool) ×
        List Bool => ((Decoder.pair Decoder.bits Decoder.bits).decode q.1.1.1.1.1.1.2).2)
      e₅ encBits :=
    (ComputableInPolyTime.snd encBits encBits).comp (hdecPair.comp hbase)
  have h65 : ComputableInPolyTime (fun p => p.1) e₆ e₅ := ComputableInPolyTime.fst e₅ encBits
  have h6q : ComputableInPolyTime (fun p => p.2) e₆ encBits := ComputableInPolyTime.snd e₅ encBits
  have hpred : ComputableInPolyTime
      (fun p : (((((((ℕ × List Bool) × List Bool) × List Bool) × ℕ) × List Bool) × List Bool) ×
        List Bool) × List Bool =>
        predictWithCoins
          (fun obs tape => evaluate
            ((obs.1, ((Decoder.pair Decoder.bits Decoder.bits).decode p.1.1.1.1.1.1.1.2).2),
              obs.2) tape)
          p.1.1.1.1.1.1.1.1 p.1.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.1.1.1.1.2 p.2)
      e₆ encBool := by
    let eEv := encPair (encPair e₆ (encPair encUnary encBits)) encBits
    have hfst_pair : ComputableInPolyTime (fun x => x.1) eEv
        (encPair e₆ (encPair encUnary encBits)) := ComputableInPolyTime.fst _ _
    have hfst1 : ComputableInPolyTime
        (fun x : (((((((((ℕ × List Bool) × List Bool) × List Bool) × ℕ) × List Bool) ×
          List Bool) × List Bool) × List Bool) × (ℕ × List Bool)) × List Bool => x.1.1.1)
        eEv e₅ := h65.comp ((ComputableInPolyTime.fst e₆ _).comp hfst_pair)
    have hobs_pair : ComputableInPolyTime (fun x => x.1.2) eEv (encPair encUnary encBits) :=
      (ComputableInPolyTime.snd e₆ _).comp hfst_pair
    have hobs1 : ComputableInPolyTime (fun x => x.1.2.1) eEv encUnary :=
      (ComputableInPolyTime.fst encUnary encBits).comp hobs_pair
    have hobs2 : ComputableInPolyTime (fun x => x.1.2.2) eEv encBits :=
      (ComputableInPolyTime.snd encUnary encBits).comp hobs_pair
    have htape : ComputableInPolyTime (fun x => x.2) eEv encBits := ComputableInPolyTime.snd _ _
    have hev' : ComputableInPolyTime
        (fun x : (((((((((ℕ × List Bool) × List Bool) × List Bool) × ℕ) × List Bool) ×
          List Bool) × List Bool) × List Bool) × (ℕ × List Bool)) × List Bool =>
          evaluate ((x.1.2.1, ((Decoder.pair Decoder.bits Decoder.bits).decode
            x.1.1.1.1.1.1.1.1.1.2).2), x.1.2.2) x.2)
        eEv encBool :=
      heval.comp (((hobs1.prod (hadvP5.comp hfst1)).prod hobs2).prod htape)
    exact computableInPolyTime_predictWithCoins hev' (hn5.comp h65) (himg5.comp h65)
      (hidx5.comp h65) (hmat5.comp h65) (hdig5.comp h65) (hcoins5.comp h65) h6q
  have hdecode : ComputableInPolyTime
      (fun q : ((((((ℕ × List Bool) × List Bool) × List Bool) × ℕ) × List Bool) × List Bool) ×
        List Bool =>
        advisedWordDecode fEval q.1.1.1.1.1.1.1
          ((Decoder.pair Decoder.bits Decoder.bits).decode q.1.1.1.1.1.1.2).1
          (predictWithCoins
            (fun obs tape => evaluate
              ((obs.1, ((Decoder.pair Decoder.bits Decoder.bits).decode q.1.1.1.1.1.1.2).2),
                obs.2) tape)
            q.1.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.1.1.1.1.2)
          degree q.1.1.1.1.1.2 q.2)
      e₅ encBits := by
    unfold advisedWordDecode
    have hmc : ComputableInPolyTime
        (fun q : ((((((ℕ × List Bool) × List Bool) × List Bool) × ℕ) × List Bool) × List Bool) ×
          List Bool =>
          GoldreichLevin.maskCount q.1.1.1.1.1.1.1
            (GoldreichLevin.precision degree q.1.1.1.1.1.1.1)) e₅ encUnary :=
      GoldreichLevin.polyTime_maskCount hn5 (GoldreichLevin.polyTime_precision hn5 degree)
    have hrows : ComputableInPolyTime
        (fun q : ((((((ℕ × List Bool) × List Bool) × List Bool) × ℕ) × List Bool) × List Bool) ×
          List Bool =>
          BitString.listRows (GoldreichLevin.maskCount q.1.1.1.1.1.1.1
            (GoldreichLevin.precision degree q.1.1.1.1.1.1.1)) q.1.1.1.1.1.1.1 q.2)
        e₅ (encList encBits) :=
      ComputableInPolyTime.bitsRowsWithInput hmc hn5 hmasks5
    have henum : ComputableInPolyTime
        (fun q : ((((((ℕ × List Bool) × List Bool) × List Bool) × ℕ) × List Bool) × List Bool) ×
          List Bool =>
          BitString.enumList (GoldreichLevin.maskCount q.1.1.1.1.1.1.1
            (GoldreichLevin.precision degree q.1.1.1.1.1.1.1)))
        e₅ (encList encBits) :=
      GoldreichLevin.polyTime_enumList_maskCount hn5 degree
    have hcands : ComputableInPolyTime
        (fun q : ((((((ℕ × List Bool) × List Bool) × List Bool) × ℕ) × List Bool) × List Bool) ×
          List Bool =>
          GoldreichLevin.wordCandidates
            (predictWithCoins
              (fun obs tape => evaluate
                ((obs.1, ((Decoder.pair Decoder.bits Decoder.bits).decode q.1.1.1.1.1.1.2).2),
                  obs.2) tape)
              q.1.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.1.1.1.1.2)
            q.1.1.1.1.1.1.1
            (BitString.listRows (GoldreichLevin.maskCount q.1.1.1.1.1.1.1
              (GoldreichLevin.precision degree q.1.1.1.1.1.1.1)) q.1.1.1.1.1.1.1 q.2)
            (BitString.enumList (GoldreichLevin.maskCount q.1.1.1.1.1.1.1
              (GoldreichLevin.precision degree q.1.1.1.1.1.1.1))))
        e₅ (encList encBits) :=
      GoldreichLevin.polyTime_wordCandidates hpred hn5 hrows henum
    have htest : ComputableInPolyTime
        (fun p : (((((((ℕ × List Bool) × List Bool) × List Bool) × ℕ) × List Bool) × List Bool) ×
          List Bool) × List Bool =>
          fEval ((p.1.1.1.1.1.1.1.1,
            ((Decoder.pair Decoder.bits Decoder.bits).decode p.1.1.1.1.1.1.1.2).1), p.2) ==
              p.1.1.1.1.1.1.2)
        e₆ encBool := by
      have hf' : ComputableInPolyTime
          (fun p : (((((((ℕ × List Bool) × List Bool) × List Bool) × ℕ) × List Bool) ×
            List Bool) × List Bool) × List Bool =>
            fEval ((p.1.1.1.1.1.1.1.1,
              ((Decoder.pair Decoder.bits Decoder.bits).decode p.1.1.1.1.1.1.1.2).1), p.2))
          e₆ encBits :=
        hfEval.comp (((hn5.comp h65).prod (hadvF5.comp h65)).prod h6q)
      have hdec_eq := ComputableInPolyTime.decide_eq' hf' (himg5.comp h65)
      simpa only [beq_eq_decide, Function.comp_def] using hdec_eq
    have hfind : ComputableInPolyTime
        (fun q => (GoldreichLevin.wordCandidates _ _ _ _).find?
          (fun cand => fEval ((q.1.1.1.1.1.1.1,
            ((Decoder.pair Decoder.bits Decoder.bits).decode q.1.1.1.1.1.1.2).1), cand) ==
              q.1.1.1.1.1.2))
        e₅ (encOption encBits) :=
      ComputableInPolyTime.findWithInput hcands htest
    have hdef : ComputableInPolyTime (fun q => List.replicate q.1.1.1.1.1.1.1 false) e₅ encBits :=
      (ComputableInPolyTime.bitsReplicate false).comp hn5
    exact (ComputableInPolyTime.optionGetD encBits).comp (hfind.prod hdef)
  have hn1 : ComputableInPolyTime (fun q => q.1.1.1) e₁ encUnary := hn0.comp hf10
  have hn2 : ComputableInPolyTime (fun q => q.1.1.1.1) e₂ encUnary := hn1.comp hf21
  have hn4 : ComputableInPolyTime (fun q => q.1.1.1.1.1.1) e₄ encUnary :=
    hn2.comp (hf32.comp hf43)
  exact IsPPTOn.bind_with (left := encBits)
    (isPPTOn_sampleList.preprocess
      (computableInPolyTime_coinBudget c d hn0 (ComputableInPolyTime.length_bits.comp himg0))) <|
    IsPPTOn.bind_with (left := encUnary)
      (isPPTOn_sampleDyadicIndex (hn1.unary_add' (.const 6))) <|
    IsPPTOn.bind_with (left := encBits)
      (isPPTOn_sampleList.preprocess ((computableInPolyTime_hashCount hn2).unary_mul' hn2)) <|
    IsPPTOn.bind_with (left := encBits)
      (isPPTOn_sampleList.preprocess
        (((ComputableInPolyTime.snd e₁ encUnary).comp hf32).unary_add' (.const 1))) <|
    IsPPTOn.bind_with (left := encBits)
      (isPPTOn_sampleList.preprocess
        ((GoldreichLevin.polyTime_maskCount hn4
          (GoldreichLevin.polyTime_precision hn4 degree)).unary_mul' hn4))
      hdecode.isPPTOn

private theorem exists_advice_budget_le_local {advice : ℕ → List Bool}
    (hadvice : PolynomiallyBounded (fun n => (advice n).length)) (c d : ℕ) :
    ∃ c' d' : ℕ, ∀ n word,
      c * ((encPair (encPair encUnary encBits) encBits ((n, advice n), word)).length + 1) ^ d ≤
        c' * ((encPair encUnary encBits (n, word)).length + 1) ^ d' := by
  obtain ⟨C, D, hC⟩ := polynomiallyBounded_iff_le.mp hadvice
  refine ⟨c * (2 * C + 4) ^ d, (D + 1) * d, fun n word => ?_⟩
  simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
  set L := 2 * n + 1 + word.length + 1
  have hLD : L ≤ L ^ (D + 1) := Nat.le_self_pow (Nat.succ_ne_zero D) L
  have hCL : C * (n + 1) ^ D ≤ C * L ^ (D + 1) :=
    Nat.mul_le_mul_left C
      ((Nat.pow_le_pow_left (by omega) D).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ D)))
  have hC1 : C ≤ C * L ^ (D + 1) := Nat.le_mul_of_pos_right C (by omega)
  have hbase : 2 * (2 * n + 1 + (advice n).length) + 1 + word.length + 1 ≤
      (2 * C + 4) * L ^ (D + 1) := by
    have := hC n
    rw [add_mul, mul_assoc]
    omega
  calc c * (2 * (2 * n + 1 + (advice n).length) + 1 + word.length + 1) ^ d
      ≤ c * ((2 * C + 4) * L ^ (D + 1)) ^ d := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hbase d)
    _ = c * (2 * C + 4) ^ d * L ^ ((D + 1) * d) := by rw [mul_pow, ← pow_mul, mul_assoc]

/-- Non-uniform prediction bound on the hashed-parity pair of a fixed-length non-uniform OWF. -/
theorem hashPair_nonuniform_prediction_bound
    (owf : NonuniformOWF) (imgLen : ℕ → ℕ)
    (hlen : ∀ n (x : List Bool), x.length = n → (owf.fn.run n x).length = imgLen n)
    (P : NonuniformDistinguisher) :
    ∀ᶠ n in atTop,
      let finF : BitString n → BitString (imgLen n) :=
        fun x => BitString.ofList (imgLen n) (owf.fn.run n (List.ofFn x))
      2 * (((HashPair.joint (count := hashCount n) finF).bind fun p =>
        (P.dist n (HashPair.encodeObservation List.ofFn p.1)).map fun g =>
          decide (g = p.2)) true).toReal - 1 ≤
        1 - PMF.conditionalEntropy (HashPair.joint (count := hashCount n) finF) -
          1 / (hashCount n : ℝ) := by
  obtain ⟨c, d, evaluate, heval, _, hrealize⟩ := P.ppt.exists_total_seeded_evaluator
  obtain ⟨c', d', hbudget⟩ := exists_advice_budget_le_local P.advicePoly c d
  let advInv (n : ℕ) : List Bool := encPair encBits encBits (owf.fn.advice n, P.advice n)
  have hadvInv : PolynomiallyBounded (fun n => (advInv n).length) := by
    obtain ⟨cf, df, hcf⟩ := polynomiallyBounded_iff_le.mp owf.fn.advicePoly
    obtain ⟨cp, dp, hcp⟩ := polynomiallyBounded_iff_le.mp P.advicePoly
    refine polynomiallyBounded_iff_le.mpr ⟨2 * cf + cp + 1, max df dp, fun n => ?_⟩
    simp only [advInv, length_encPair, encBits_apply]
    have h1 := (hcf n).trans (Nat.mul_le_mul_left cf
      (Nat.pow_le_pow_right (by omega) (le_max_left df dp)))
    have h2 := (hcp n).trans (Nat.mul_le_mul_left cp
      (Nat.pow_le_pow_right (by omega) (le_max_right df dp)))
    have h3 : 1 ≤ (n + 1) ^ max df dp := Nat.one_le_pow _ _ (by omega)
    nlinarith
  let invA : NonuniformAlgorithm :=
    { prog := advisedWordInverter owf.fn.eval evaluate c' d' 3
      advice := advInv
      ppt := isPPTOn_advisedWordInverter owf.fn.polyTime heval c' d' 3
      advicePoly := hadvInv }
  have hhard_inv := owf.hard invA
  have hloss : Negligible (fun n =>
      128 * (dyadicSize (16 * hashCount n) : ℝ≥0) ^ 2 *
        (((BitString.uniformList n).bind fun x =>
          (invA.dist n (owf.fn.run n x)).map fun x' =>
            decide (x'.length = n ∧ owf.fn.run n x' = owf.fn.run n x)) true).toNNReal) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using
      hhard_inv.polynomiallyBounded_mul
        (show PolynomiallyBounded (fun n => 128 * dyadicSize (16 * hashCount n) ^ 2) by fun_prop)
  filter_upwards [hloss.eventually_le_inv_polynomial hashCount_polynomiallyBounded
    (fun n => Nat.pos_of_ne_zero (NeZero.ne (hashCount n))), eventually_ge_atTop 8]
    with n hsmall hn
  dsimp only
  let finF : BitString n → BitString (imgLen n) :=
    fun x => BitString.ofList (imgLen n) (owf.fn.run n (List.ofFn x))
  have hfinF_enc : ∀ x : BitString n,
      owf.fn.run n (List.ofFn x) = encBitString (imgLen n) (finF x) := by
    intro x
    simp only [finF, encBitString_apply]
    exact (BitString.ofFn_ofList (hlen n (List.ofFn x) (List.length_ofFn))).symm
  have hlen_enc : ∀ img : BitString (imgLen n),
      (encBitString (imgLen n) img).length = imgLen n := fun img => by
    simp [encBitString_apply]
  have hword := HashPair.word_prediction_entropy_le (f := owf.fn.run n) finF
    (encBitString (imgLen n)) hfinF_enc hlen_enc
    (fun m w => P.run m w) (fun (m, w) coins => evaluate ((m, P.advice m), w) coins) c' d'
    (fun m w budget hle => hrealize ((m, P.advice m), w) budget ((hbudget m w).trans hle))
    3 (HashPair.precision_three_ge hn)
  have hpred_eq : Pr[predictionGame (HashPair.sample (owf.fn.run n)) (fun m w => P.run m w) n] =
      (((HashPair.joint (count := hashCount n) finF).bind fun p =>
        (P.dist n (HashPair.encodeObservation List.ofFn p.1)).map fun g =>
          decide (g = p.2)) true).toReal := by
    simp only [predictionGame, predictionExperiment, ProbComp.eval_bind,
      HashPair.eval_sample (owf.fn.run n) finF (encBitString (imgLen n)) hfinF_enc,
      PMF.bind_map, Function.comp_def, NonuniformPPT.dist_eq_eval, beq_eq_decide]
    rfl
  have hinv_eq :
      Pr[inversionGame (owf.fn.run n) (HashPair.wordInverter (owf.fn.run n)
        (fun (m, w) coins => evaluate ((m, P.advice m), w) coins) c' d' 3) n] ≤
      (((BitString.uniformList n).bind fun x =>
        (invA.dist n (owf.fn.run n x)).map fun x' =>
          decide (x'.length = n ∧ owf.fn.run n x' = owf.fn.run n x)) true).toReal := by
    have hinv_dist : ∀ image : List Bool,
        invA.dist n image = ProbComp.eval (HashPair.wordInverter (owf.fn.run n)
          (fun (m, w) coins => evaluate ((m, P.advice m), w) coins) c' d' 3 n image) := by
      intro image
      simp only [invA, NonuniformPPT.dist_eq_eval, advisedWordInverter, advInv,
        (Decoder.pair Decoder.bits Decoder.bits).decode_enc, HashPair.wordInverter,
        advisedWordDecode_eq_wordDecode]
      rfl
    have hsupp_len : ∀ image : List Bool, ∀ x' ∈ (invA.dist n image).support, x'.length = n := by
      intro image x' hx'
      rw [hinv_dist image] at hx'
      simp only [HashPair.wordInverter, ProbComp.eval_bind, ProbComp.eval_pure,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hx'
      obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := hx'
      rw [GoldreichLevin.wordDecode_eq_ofFn, List.length_ofFn]
    apply le_of_eq
    congr 1
    refine congrArg (fun p : PMF Bool => p true) ?_
    simp only [inversionGame, inversionExperiment, ProbComp.eval_bind, ProbComp.eval_pure,
      eval_sampleList, ← hinv_dist, beq_eq_decide]
    congr 1; funext x
    ext b
    simp only [PMF.map_apply, PMF.bind_apply, PMF.pure_apply]
    refine tsum_congr fun x' => ?_
    by_cases hx' : invA.dist n (owf.fn.run n x) x' = 0
    · simp [hx']
    · have hxl : x'.length = n := hsupp_len _ _ hx'
      simp [hxl]
  simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat, NNReal.coe_natCast] at hsmall
  have hsmall' : 128 * (dyadicSize (16 * hashCount n) : ℝ) ^ 2 *
      Pr[(BitString.uniformList n).bind fun x =>
        (invA.dist n (owf.fn.run n x)).map fun x' =>
          decide (x'.length = n ∧ owf.fn.run n x' = owf.fn.run n x)] ≤
      1 / (hashCount n : ℝ) := hsmall
  rw [hpred_eq] at hword
  have hscale_nonneg : (0 : ℝ) ≤ 128 * (dyadicSize (16 * hashCount n) : ℝ) ^ 2 := by positivity
  have hinv_scaled := mul_le_mul_of_nonneg_left hinv_eq hscale_nonneg
  have htwo : (2 : ℝ) / (hashCount n : ℝ) = 2 * (1 / (hashCount n : ℝ)) := by ring
  linarith

/-- Applying the prediction bound to a fair-coin predictor shows `h_n + 1 / hashCount n ≤ 1`
eventually. -/
theorem conditionalEntropy_hashPair_le_one_sub
    (owf : NonuniformOWF) (imgLen : ℕ → ℕ)
    (hlen : ∀ n (x : List Bool), x.length = n → (owf.fn.run n x).length = imgLen n) :
    ∀ᶠ n in atTop,
      let finF : BitString n → BitString (imgLen n) :=
        fun x => BitString.ofList (imgLen n) (owf.fn.run n (List.ofFn x))
      PMF.conditionalEntropy (HashPair.joint (count := hashCount n) finF) +
        1 / (hashCount n : ℝ) ≤ 1 := by
  let P0 : NonuniformDistinguisher :=
    { prog := fun _ => ProbComp.uniform Bool
      advice := fun _ => []
      ppt := isPPTOn_uniform_bool _
      advicePoly := polynomiallyBounded_iff_le.mpr ⟨0, 0, fun _ => by simp⟩ }
  filter_upwards [hashPair_nonuniform_prediction_bound owf imgLen hlen P0] with n hn
  dsimp only at hn ⊢
  have hhalf :
      (((HashPair.joint (count := hashCount n)
          (fun x : BitString n => BitString.ofList (imgLen n) (owf.fn.run n (List.ofFn x)))).bind
        fun p => (P0.dist n (HashPair.encodeObservation List.ofFn p.1)).map fun g =>
          decide (g = p.2)) true).toReal = 1 / 2 := by
    have hinner : ∀ b : Bool,
        (((PMF.uniformOfFintype Bool).map fun g => decide (g = b)) true) = (2 : ℝ≥0∞)⁻¹ := by
      intro b
      cases b
      · rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
        simp [PMF.uniformOfFintype_apply]
      · rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
        simp [PMF.uniformOfFintype_apply]
    have hconst : (HashPair.joint (count := hashCount n)
        (fun x : BitString n => BitString.ofList (imgLen n) (owf.fn.run n (List.ofFn x)))).bind
        (fun p => (P0.dist n (HashPair.encodeObservation List.ofFn p.1)).map fun g =>
          decide (g = p.2)) true = (2 : ℝ≥0∞)⁻¹ := by
      rw [PMF.bind_apply]
      have heq : ∀ p : HashPair.Observation n (hashCount n) (BitString (imgLen n)) × Bool,
          P0.dist n (HashPair.encodeObservation List.ofFn p.1) = PMF.uniformOfFintype Bool :=
        fun _ => by simp [P0, NonuniformPPT.dist_eq_eval, ProbComp.eval_uniform]
      simp_rw [heq, hinner, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [hconst, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  rw [hhalf] at hn
  linarith

/-! ### Extraction samplers `extractYProg` and `extractNProg` -/

/-- Polynomial repetition count `q(n) = (n + 10)^8` for conditional entropy extraction. -/
@[expose] def qCount (n : ℕ) : ℕ := (n + 10) ^ 8

/-- `qCount` is computable in unary polynomial time. -/
theorem computable_qCount : ComputableInPolyTime qCount encUnary encUnary := by
  unfold qCount; polytime

/-- Bit-length upper bound `sourceBits(n)` on the latent space of `HashPair.joint`. -/
@[expose] def sourceBits (n : ℕ) : ℕ := hashCount n * n + 3 * n + 4

/-- Explicit formula for `sourceBits n`. -/
theorem sourceBits_eq (n : ℕ) : sourceBits n = hashCount n * n + 3 * n + 4 := rfl

/-- Advised hashed-parity sampler matching `HashPair.sample (fun x => fEval ((n, advF), x)) n`. -/
@[expose] noncomputable def advisedHashSample
    (fEval : (ℕ × List Bool) × List Bool → List Bool)
    (p : ℕ × List Bool) : ProbComp (List Bool × Bool) := do
  let index ← sampleDyadicIndex (p.1 + 6)
  let matrix ← sampleList (hashCount p.1 * p.1)
  let query ← sampleList p.1
  let input ← sampleList p.1
  return (wordObservation (fEval (p, input)) index matrix
    (LinearHash.wordHash (index + 1) matrix input) query,
    listDot input query)

/-- `advisedHashSample` agrees definitionally with `HashPair.sample`. -/
theorem advisedHashSample_eq_sample
    (fEval : (ℕ × List Bool) × List Bool → List Bool) (n : ℕ) (advF : List Bool) :
    advisedHashSample fEval (n, advF) = HashPair.sample (fun x => fEval ((n, advF), x)) n := rfl

private theorem isPPTOn_advisedHashSample
    {fEval : (ℕ × List Bool) × List Bool → List Bool}
    (hfEval : ComputableInPolyTime fEval (encPair (encPair encUnary encBits) encBits) encBits) :
    IsPPTOn (encPair encUnary encBits) (encPair encBits encBool) (advisedHashSample fEval) := by
  let e0 := encPair encUnary encBits
  let e1 := encPair e0 encUnary
  let e2 := encPair e1 encBits
  let e3 := encPair e2 encBits
  have hp0 : ComputableInPolyTime (fun x : (((ℕ × List Bool) × ℕ) × List Bool) × List Bool =>
      x.1.1.1) e3 e0 := by fun_prop
  have hn0 : ComputableInPolyTime (fun x : ℕ × List Bool => x.1) e0 encUnary := by fun_prop
  have hidx_prog : IsPPTOn e0 encUnary (fun p => sampleDyadicIndex (p.1 + 6)) :=
    isPPTOn_sampleDyadicIndex (ComputableInPolyTime.unary_add' hn0 (.const 6))
  have hmat_prog : IsPPTOn e1 encBits (fun x => sampleList (hashCount x.1.1 * x.1.1)) :=
    isPPTOn_sampleList.preprocess
      ((computableInPolyTime_hashCount (by fun_prop)).unary_mul' (by fun_prop))
  have hqry_prog : IsPPTOn e2 encBits (fun x => sampleList x.1.1.1) :=
    isPPTOn_sampleList.preprocess (by fun_prop)
  have hinp_prog : IsPPTOn e3 encBits (fun x => sampleList x.1.1.1.1) :=
    isPPTOn_sampleList.preprocess (by fun_prop)
  have hout : ComputableInPolyTime
      (fun x : ((((ℕ × List Bool) × ℕ) × List Bool) × List Bool) × List Bool =>
        (wordObservation (fEval (x.1.1.1.1, x.2)) x.1.1.1.2 x.1.1.2
          (LinearHash.wordHash (x.1.1.1.2 + 1) x.1.1.2 x.2) x.1.2,
         listDot x.2 x.1.2))
      (encPair e3 encBits) (encPair encBits encBool) := by
    let e4 := encPair e3 encBits
    have hidx4 : ComputableInPolyTime
        (fun x : ((((ℕ × List Bool) × ℕ) × List Bool) × List Bool) × List Bool => x.1.1.1.2)
        e4 encUnary := by fun_prop
    have hmat4 : ComputableInPolyTime
        (fun x : ((((ℕ × List Bool) × ℕ) × List Bool) × List Bool) × List Bool => x.1.1.2)
        e4 encBits := by fun_prop
    have hqry4 : ComputableInPolyTime
        (fun x : ((((ℕ × List Bool) × ℕ) × List Bool) × List Bool) × List Bool => x.1.2)
        e4 encBits := by fun_prop
    have hinp4 : ComputableInPolyTime
        (fun x : ((((ℕ × List Bool) × ℕ) × List Bool) × List Bool) × List Bool => x.2)
        e4 encBits := by fun_prop
    have hfx : ComputableInPolyTime
        (fun x : ((((ℕ × List Bool) × ℕ) × List Bool) × List Bool) × List Bool =>
          fEval (x.1.1.1.1, x.2)) e4 encBits :=
      hfEval.comp ((hp0.comp (ComputableInPolyTime.fst e3 encBits)).prod hinp4)
    have hwh := LinearHash.computableInPolyTime_wordHash
      (ComputableInPolyTime.unary_add' hidx4 (.const 1)) hmat4 hinp4
    have hwo := computableInPolyTime_wordObservation hfx hidx4 hmat4 hwh hqry4
    have hdot := ComputableInPolyTime.bitsListDot hinp4 hqry4
    exact hwo.prod hdot
  exact hidx_prog.bind_with (hmat_prog.bind_with (hqry_prog.bind_with
    (hinp_prog.bind_with hout.isPPTOn)))

/-- Tag an extraction payload `(obsList, (G, outBits))` with the unary security parameter `n`. -/
@[expose] def tagExtractOutput (n : ℕ) (obsList : List (List Bool)) (G outBits : List Bool) :
    List Bool :=
  encPair encUnary encBits (n,
    encPair (encList encBits) (encPair encBits encBits) (obsList, (G, outBits)))

/-- Expansion of `tagExtractOutput` in terms of `encPair`. -/
theorem tagExtractOutput_eq (n : ℕ) (obsList : List (List Bool)) (G outBits : List Bool) :
    tagExtractOutput n obsList G outBits =
      encPair encUnary encBits (n,
        encPair (encList encBits) (encPair encBits encBits) (obsList, (G, outBits))) := rfl

/-- `tagExtractOutput` is computable in uniform polynomial time. -/
theorem computable_tagExtractOutput {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {obsList : α → List (List Bool)} {G outBits : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hobs : ComputableInPolyTime obsList enc (encList encBits))
    (hG : ComputableInPolyTime G enc encBits)
    (hout : ComputableInPolyTime outBits enc encBits) :
    ComputableInPolyTime (fun a => tagExtractOutput (n a) (obsList a) (G a) (outBits a))
      enc encBits := by
  unfold tagExtractOutput
  have hinner : ComputableInPolyTime
      (fun a => encPair (encList encBits) (encPair encBits encBits) (obsList a, (G a, outBits a)))
      enc encBits :=
    ComputableInPolyTime.of_enc_eq (hobs.prod (hG.prod hout)) fun _ => rfl
  exact ComputableInPolyTime.of_enc_eq (hn.prod hinner) fun _ => rfl

/-- Real extraction sampler program `Y` hashing `q(n)` hashed-parity bits to `k(n)` bits. -/
@[expose] noncomputable def extractYProg
    (fEval : (ℕ × List Bool) × List Bool → List Bool) (p : ℕ × List Bool) :
    ProbComp (List Bool) := do
  let dec := (Decoder.pair Decoder.bits Decoder.unary).decode p.2
  let pairs ← OracleComp.replicate (qCount p.1) (advisedHashSample fEval (p.1, dec.1))
  let G ← sampleList (dec.2 * qCount p.1)
  return tagExtractOutput p.1 (pairs.map Prod.fst) G
    (LinearHash.wordHash dec.2 G (pairs.map Prod.snd))

/-- Ideal extraction sampler program `N` replacing the extracted bits by `k(n)` uniform bits. -/
@[expose] noncomputable def extractNProg
    (fEval : (ℕ × List Bool) × List Bool → List Bool) (p : ℕ × List Bool) :
    ProbComp (List Bool) := do
  let dec := (Decoder.pair Decoder.bits Decoder.unary).decode p.2
  let pairs ← OracleComp.replicate (qCount p.1) (advisedHashSample fEval (p.1, dec.1))
  let G ← sampleList (dec.2 * qCount p.1)
  let u ← sampleList dec.2
  return tagExtractOutput p.1 (pairs.map Prod.fst) G u

/-- Strict PPT certificate for `extractYProg`. -/
theorem isPPTOn_extractYProg
    {fEval : (ℕ × List Bool) × List Bool → List Bool}
    (hfEval : ComputableInPolyTime fEval (encPair (encPair encUnary encBits) encBits) encBits) :
    IsPPTOn (encPair encUnary encBits) encBits (extractYProg fEval) := by
  let e0 := encPair encUnary encBits
  let e1 := encPair e0 (encList (encPair encBits encBool))
  let e2 := encPair e1 encBits
  have hn0 : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) e0 encUnary :=
    ComputableInPolyTime.fst encUnary encBits
  have hdec : ComputableInPolyTime
      (fun p : ℕ × List Bool => (Decoder.pair Decoder.bits Decoder.unary).decode p.2)
      e0 (encPair encBits encUnary) :=
    (Decoder.pair Decoder.bits Decoder.unary).computableInPolyTime.comp
      (ComputableInPolyTime.snd encUnary encBits)
  have hadvF : ComputableInPolyTime
      (fun p : ℕ × List Bool => ((Decoder.pair Decoder.bits Decoder.unary).decode p.2).1)
      e0 encBits := (ComputableInPolyTime.fst encBits encUnary).comp hdec
  have hk : ComputableInPolyTime
      (fun p : ℕ × List Bool => ((Decoder.pair Decoder.bits Decoder.unary).decode p.2).2)
      e0 encUnary := (ComputableInPolyTime.snd encBits encUnary).comp hdec
  have hsample : IsPPTOn e0 (encPair encBits encBool)
      (fun p => advisedHashSample fEval (p.1,
        ((Decoder.pair Decoder.bits Decoder.unary).decode p.2).1)) :=
    (isPPTOn_advisedHashSample hfEval).preprocess (hn0.prod hadvF)
  have hrep : IsPPTOn e0 (encList (encPair encBits encBool))
      (fun p => OracleComp.replicate (qCount p.1) (advisedHashSample fEval (p.1,
        ((Decoder.pair Decoder.bits Decoder.unary).decode p.2).1))) :=
    hsample.replicate (computable_qCount.comp hn0)
  have h10 : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × List (List Bool × Bool) => x.1) e1 e0 :=
    ComputableInPolyTime.fst e0 (encList (encPair encBits encBool))
  have hG : IsPPTOn e1 encBits
      (fun x => sampleList (((Decoder.pair Decoder.bits Decoder.unary).decode x.1.2).2 *
        qCount x.1.1)) :=
    isPPTOn_sampleList.preprocess
      ((hk.comp h10).unary_mul' (computable_qCount.comp (hn0.comp h10)))
  have h21 : ComputableInPolyTime
      (fun x : ((ℕ × List Bool) × List (List Bool × Bool)) × List Bool => x.1) e2 e1 :=
    ComputableInPolyTime.fst e1 encBits
  have h2list : ComputableInPolyTime
      (fun x : ((ℕ × List Bool) × List (List Bool × Bool)) × List Bool => x.1.2)
      e2 (encList (encPair encBits encBool)) :=
    (ComputableInPolyTime.snd e0 (encList (encPair encBits encBool))).comp h21
  have h2G : ComputableInPolyTime
      (fun x : ((ℕ × List Bool) × List (List Bool × Bool)) × List Bool => x.2) e2 encBits :=
    ComputableInPolyTime.snd e1 encBits
  have hout : ComputableInPolyTime
      (fun x : ((ℕ × List Bool) × List (List Bool × Bool)) × List Bool =>
        tagExtractOutput x.1.1.1 (x.1.2.map Prod.fst) x.2
          (LinearHash.wordHash ((Decoder.pair Decoder.bits Decoder.unary).decode x.1.1.2).2
            x.2 (x.1.2.map Prod.snd))) e2 encBits := by
    have hobs : ComputableInPolyTime
        (fun x : ((ℕ × List Bool) × List (List Bool × Bool)) × List Bool =>
          x.1.2.map Prod.fst) e2 (encList encBits) :=
      ComputableInPolyTime.mapWith (encP := encBool) (encA := encPair encBits encBool)
        (encB := encBits) (f := fun p : Bool × (List Bool × Bool) => p.2.1)
        ((ComputableInPolyTime.fst encBits encBool).comp
          (ComputableInPolyTime.snd encBool (encPair encBits encBool)))
        (.const false) h2list
    have hbits : ComputableInPolyTime
        (fun x : ((ℕ × List Bool) × List (List Bool × Bool)) × List Bool =>
          x.1.2.map Prod.snd) e2 encBits := by
      have hm : ComputableInPolyTime
          (fun x : ((ℕ × List Bool) × List (List Bool × Bool)) × List Bool =>
            x.1.2.map Prod.snd) e2 (encList encBool) :=
        ComputableInPolyTime.mapWith (encP := encBool) (encA := encPair encBits encBool)
          (encB := encBool) (f := fun p : Bool × (List Bool × Bool) => p.2.2)
          ((ComputableInPolyTime.snd encBits encBool).comp
            (ComputableInPolyTime.snd encBool (encPair encBits encBool)))
          (.const false) h2list
      exact ComputableInPolyTime.listToBits.comp hm
    have hwh := LinearHash.computableInPolyTime_wordHash (hk.comp (h10.comp h21)) h2G hbits
    exact computable_tagExtractOutput (hn0.comp (h10.comp h21)) hobs h2G hwh
  exact hrep.bind_with (hG.bind_with hout.isPPTOn)

/-- Strict PPT certificate for `extractNProg`. -/
theorem isPPTOn_extractNProg
    {fEval : (ℕ × List Bool) × List Bool → List Bool}
    (hfEval : ComputableInPolyTime fEval (encPair (encPair encUnary encBits) encBits) encBits) :
    IsPPTOn (encPair encUnary encBits) encBits (extractNProg fEval) := by
  let e0 := encPair encUnary encBits
  let e1 := encPair e0 (encList (encPair encBits encBool))
  let e2 := encPair e1 encBits
  let e3 := encPair e2 encBits
  have hn0 : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) e0 encUnary :=
    ComputableInPolyTime.fst encUnary encBits
  have hdec : ComputableInPolyTime
      (fun p : ℕ × List Bool => (Decoder.pair Decoder.bits Decoder.unary).decode p.2)
      e0 (encPair encBits encUnary) :=
    (Decoder.pair Decoder.bits Decoder.unary).computableInPolyTime.comp
      (ComputableInPolyTime.snd encUnary encBits)
  have hadvF : ComputableInPolyTime
      (fun p : ℕ × List Bool => ((Decoder.pair Decoder.bits Decoder.unary).decode p.2).1)
      e0 encBits := (ComputableInPolyTime.fst encBits encUnary).comp hdec
  have hk : ComputableInPolyTime
      (fun p : ℕ × List Bool => ((Decoder.pair Decoder.bits Decoder.unary).decode p.2).2)
      e0 encUnary := (ComputableInPolyTime.snd encBits encUnary).comp hdec
  have hsample : IsPPTOn e0 (encPair encBits encBool)
      (fun p => advisedHashSample fEval (p.1,
        ((Decoder.pair Decoder.bits Decoder.unary).decode p.2).1)) :=
    (isPPTOn_advisedHashSample hfEval).preprocess (hn0.prod hadvF)
  have hrep : IsPPTOn e0 (encList (encPair encBits encBool))
      (fun p => OracleComp.replicate (qCount p.1) (advisedHashSample fEval (p.1,
        ((Decoder.pair Decoder.bits Decoder.unary).decode p.2).1))) :=
    hsample.replicate (computable_qCount.comp hn0)
  have h10 : ComputableInPolyTime
      (fun x : (ℕ × List Bool) × List (List Bool × Bool) => x.1) e1 e0 :=
    ComputableInPolyTime.fst e0 (encList (encPair encBits encBool))
  have hG : IsPPTOn e1 encBits
      (fun x => sampleList (((Decoder.pair Decoder.bits Decoder.unary).decode x.1.2).2 *
        qCount x.1.1)) :=
    isPPTOn_sampleList.preprocess
      ((hk.comp h10).unary_mul' (computable_qCount.comp (hn0.comp h10)))
  have h21 : ComputableInPolyTime
      (fun x : ((ℕ × List Bool) × List (List Bool × Bool)) × List Bool => x.1) e2 e1 :=
    ComputableInPolyTime.fst e1 encBits
  have hu : IsPPTOn e2 encBits
      (fun x => sampleList ((Decoder.pair Decoder.bits Decoder.unary).decode x.1.1.2).2) :=
    isPPTOn_sampleList.preprocess (hk.comp (h10.comp h21))
  have h32 : ComputableInPolyTime
      (fun x : (((ℕ × List Bool) × List (List Bool × Bool)) × List Bool) × List Bool => x.1)
      e3 e2 := ComputableInPolyTime.fst e2 encBits
  have h3list : ComputableInPolyTime
      (fun x : (((ℕ × List Bool) × List (List Bool × Bool)) × List Bool) × List Bool => x.1.1.2)
      e3 (encList (encPair encBits encBool)) :=
    (ComputableInPolyTime.snd e0 (encList (encPair encBits encBool))).comp (h21.comp h32)
  have h3G : ComputableInPolyTime
      (fun x : (((ℕ × List Bool) × List (List Bool × Bool)) × List Bool) × List Bool => x.1.2)
      e3 encBits := (ComputableInPolyTime.snd e1 encBits).comp h32
  have h3u : ComputableInPolyTime
      (fun x : (((ℕ × List Bool) × List (List Bool × Bool)) × List Bool) × List Bool => x.2)
      e3 encBits := ComputableInPolyTime.snd e2 encBits
  have hout : ComputableInPolyTime
      (fun x : (((ℕ × List Bool) × List (List Bool × Bool)) × List Bool) × List Bool =>
        tagExtractOutput x.1.1.1.1 (x.1.1.2.map Prod.fst) x.1.2 x.2) e3 encBits := by
    have hobs : ComputableInPolyTime
        (fun x : (((ℕ × List Bool) × List (List Bool × Bool)) × List Bool) × List Bool =>
          x.1.1.2.map Prod.fst) e3 (encList encBits) :=
      ComputableInPolyTime.mapWith (encP := encBool) (encA := encPair encBits encBool)
        (encB := encBits) (f := fun p : Bool × (List Bool × Bool) => p.2.1)
        ((ComputableInPolyTime.fst encBits encBool).comp
          (ComputableInPolyTime.snd encBool (encPair encBits encBool)))
        (.const false) h3list
    exact computable_tagExtractOutput (hn0.comp (h10.comp (h21.comp h32))) hobs h3G h3u
  exact hrep.bind_with (hG.bind_with (hu.bind_with hout.isPPTOn))

/-! ### Finite latent-space helpers for `HashPair.joint` -/

/-- Uniform finite latent space generating `HashPair.joint (count := hashCount n) f`. -/
abbrev HashLatent (n : ℕ) : Type :=
  Fin (hashCount n) × HashPair.Seed n (hashCount n) × BitString n

/-- Observation determined by a latent sample `z : HashLatent n`. -/
@[expose] def hashLatentObs {n : ℕ} {Image : Type*} (f : BitString n → Image)
    (z : HashLatent n) : HashPair.Observation n (hashCount n) Image :=
  { image := f z.2.2
    index := z.1
    matrix := z.2.1.1
    digest := prefixHash z.1 z.2.1 z.2.2
    query := z.2.1.2 }

/-- Hidden parity bit determined by a latent sample `z : HashLatent n`. -/
@[expose] def hashLatentBit {n : ℕ} (z : HashLatent n) : Bool :=
  z.2.2 ⬝ᵥ z.2.1.2

/-- Pushforward of `uniformOfFintype (HashLatent n)` equals `HashPair.joint`. -/
theorem uniform_map_hashLatent_eq_joint {n : ℕ} {Image : Type*}
    (f : BitString n → Image) :
    (PMF.uniformOfFintype (HashLatent n)).map (fun z => (hashLatentObs f z, hashLatentBit z)) =
      HashPair.joint (count := hashCount n) f := by
  simp only [HashPair.joint, HashLatent, ← PMF.uniformOfFintype_prod, PMF.map_bind,
    PMF.map_comp, Function.comp_def, hashLatentObs, hashLatentBit]

/-- Cardinality of `HashLatent n` is bounded by `2 ^ sourceBits n`. -/
theorem card_hashLatent_le_two_pow (n : ℕ) :
    Fintype.card (HashLatent n) ≤ 2 ^ sourceBits n := by
  have hcard : Fintype.card (HashLatent n) =
      hashCount n * 2 ^ (hashCount n * n + 2 * n) := by
    simp only [HashLatent, HashPair.Seed, BitString, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fun, Fintype.card_bool]
    rw [pow_add, show (2 : ℕ) ^ (2 * n) = 2 ^ n * 2 ^ n by rw [← pow_add, two_mul]]
    ring
  have hhc : hashCount n ≤ 2 ^ (n + 4) := by
    have h1 := hashCount_le n
    have h2 : ∀ m : ℕ, m + 7 ≤ 2 ^ (m + 3) := fun m => by
      induction m with
      | zero => norm_num
      | succ k ih =>
        have hp : 2 ^ (k + 1 + 3) = 2 * 2 ^ (k + 3) := by
          rw [show k + 1 + 3 = (k + 3) + 1 by omega, pow_succ]; ring
        have hpos : 1 ≤ 2 ^ (k + 3) := Nat.one_le_pow _ _ (by norm_num)
        omega
    have h2n := h2 n
    have h3 : 2 ^ (n + 4) = 2 * 2 ^ (n + 3) := by
      rw [show n + 4 = (n + 3) + 1 by omega, pow_succ]; ring
    omega
  rw [hcard]
  calc hashCount n * 2 ^ (hashCount n * n + 2 * n)
      ≤ 2 ^ (n + 4) * 2 ^ (hashCount n * n + 2 * n) := Nat.mul_le_mul_right _ hhc
    _ = 2 ^ sourceBits n := by
        rw [← pow_add]; congr 1; dsimp only [sourceBits]; omega

/-- Pointwise uniform mass lower bound on `HashLatent n`. -/
theorem hashLatent_uniform_mass_ge (n : ℕ) (z : HashLatent n) :
    (2 : ℝ) ^ (-(sourceBits n : ℝ)) ≤ (PMF.uniformOfFintype (HashLatent n) z).toReal := by
  rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, inv_le_inv₀ (by positivity)
      (by exact_mod_cast Fintype.card_pos (α := HashLatent n))]
  exact_mod_cast card_hashLatent_le_two_pow n

/-- Support mass lower bound on `HashPair.joint`. -/
theorem hashJoint_mass_ge {n : ℕ} {Image : Type*} (f : BitString n → Image)
    (p : HashPair.Observation n (hashCount n) Image × Bool)
    (hp : p ∈ (HashPair.joint (count := hashCount n) f).support) :
    (2 : ℝ) ^ (-(sourceBits n : ℝ)) ≤
      (HashPair.joint (count := hashCount n) f p).toReal := by
  rw [← uniform_map_hashLatent_eq_joint f] at hp ⊢
  obtain ⟨z, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  exact (hashLatent_uniform_mass_ge n z).trans
    (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (PMF.le_map_apply _ _ z))

/-- Exact pushforward law of `extractYProg` from finite `HashPair.joint` samples. -/
theorem eval_extractYProg_eq_map
    (owf : NonuniformOWF) (imgLen : ℕ → ℕ)
    (hlen : ∀ n (x : List Bool), x.length = n → (owf.fn.run n x).length = imgLen n)
    (n kOut : ℕ) :
    let finF : BitString n → BitString (imgLen n) :=
      fun x => BitString.ofList (imgLen n) (owf.fn.run n (List.ofFn x))
    let joint := HashPair.joint (count := hashCount n) finF
    ProbComp.eval (extractYProg owf.fn.eval
      (n, encPair encBits encUnary (owf.fn.advice n, kOut))) =
    ((PMF.pi fun _ : Fin (qCount n) => joint).bind fun ps =>
      (PMF.uniformOfFintype (BitString (kOut * qCount n))).map fun G =>
        (fun j => (ps j).1, G, LinearHash.hash (blocksEquiv G) (fun j => (ps j).2))).map
      fun t => tagExtractOutput n
        (List.ofFn fun j => HashPair.encodeObservation List.ofFn (t.1 j))
        (List.ofFn t.2.1) (List.ofFn t.2.2) := by
  dsimp only
  let finF : BitString n → BitString (imgLen n) :=
    fun x => BitString.ofList (imgLen n) (owf.fn.run n (List.ofFn x))
  have hfinF_enc : ∀ x : BitString n,
      owf.fn.run n (List.ofFn x) = List.ofFn (finF x) := fun x => by
    simp only [finF]
    exact (BitString.ofFn_ofList (hlen n (List.ofFn x) (List.length_ofFn))).symm
  have hsample_eq : ProbComp.eval (advisedHashSample owf.fn.eval (n, owf.fn.advice n)) =
      (HashPair.joint (count := hashCount n) finF).map
        fun p => (HashPair.encodeObservation List.ofFn p.1, p.2) := by
    rw [advisedHashSample_eq_sample]
    exact HashPair.eval_sample (owf.fn.run n) finF List.ofFn hfinF_enc
  have hrep_eq : ProbComp.eval (OracleComp.replicate (qCount n)
      (advisedHashSample owf.fn.eval (n, owf.fn.advice n))) =
      (PMF.pi fun _ : Fin (qCount n) => HashPair.joint (count := hashCount n) finF).map
        fun ps => List.ofFn fun j => (HashPair.encodeObservation List.ofFn (ps j).1, (ps j).2) := by
    rw [ProbComp.eval_replicate_iid, hsample_eq, PMF.iid_map, PMF.iid_eq_pi, PMF.map_comp]
    exact congrArg (fun f => PMF.map f _) (funext fun _ => rfl)
  simp only [extractYProg, (Decoder.pair Decoder.bits Decoder.unary).decode_enc,
    ProbComp.eval_bind, ProbComp.eval_pure, hrep_eq, eval_sampleList, uniformList,
    PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun ps => ?_)
  refine congrArg (fun f => PMF.map f _) (funext fun G => ?_)
  simp only [List.map_ofFn, Function.comp_def]
  congr 1
  rw [LinearHash.wordHash_eq_ofFn, BitString.ofList_ofFn]
  rfl

/-- Exact pushforward law of `extractNProg` from finite `HashPair.joint` observations and uniform
extracted bits. -/
theorem eval_extractNProg_eq_map
    (owf : NonuniformOWF) (imgLen : ℕ → ℕ)
    (hlen : ∀ n (x : List Bool), x.length = n → (owf.fn.run n x).length = imgLen n)
    (n kOut : ℕ) :
    let finF : BitString n → BitString (imgLen n) :=
      fun x => BitString.ofList (imgLen n) (owf.fn.run n (List.ofFn x))
    let joint := HashPair.joint (count := hashCount n) finF
    ProbComp.eval (extractNProg owf.fn.eval
      (n, encPair encBits encUnary (owf.fn.advice n, kOut))) =
    ((PMF.pi fun _ : Fin (qCount n) => joint).bind fun ps =>
      (PMF.uniformOfFintype (BitString (kOut * qCount n))).bind fun G =>
        (PMF.uniformOfFintype (BitString kOut)).map fun u => (fun j => (ps j).1, G, u)).map
      fun t => tagExtractOutput n
        (List.ofFn fun j => HashPair.encodeObservation List.ofFn (t.1 j))
        (List.ofFn t.2.1) (List.ofFn t.2.2) := by
  dsimp only
  let finF : BitString n → BitString (imgLen n) :=
    fun x => BitString.ofList (imgLen n) (owf.fn.run n (List.ofFn x))
  have hfinF_enc : ∀ x : BitString n,
      owf.fn.run n (List.ofFn x) = List.ofFn (finF x) := fun x => by
    simp only [finF]
    exact (BitString.ofFn_ofList (hlen n (List.ofFn x) (List.length_ofFn))).symm
  have hsample_eq : ProbComp.eval (advisedHashSample owf.fn.eval (n, owf.fn.advice n)) =
      (HashPair.joint (count := hashCount n) finF).map
        fun p => (HashPair.encodeObservation List.ofFn p.1, p.2) := by
    rw [advisedHashSample_eq_sample]
    exact HashPair.eval_sample (owf.fn.run n) finF List.ofFn hfinF_enc
  have hrep_eq : ProbComp.eval (OracleComp.replicate (qCount n)
      (advisedHashSample owf.fn.eval (n, owf.fn.advice n))) =
      (PMF.pi fun _ : Fin (qCount n) => HashPair.joint (count := hashCount n) finF).map
        fun ps => List.ofFn fun j => (HashPair.encodeObservation List.ofFn (ps j).1, (ps j).2) := by
    rw [ProbComp.eval_replicate_iid, hsample_eq, PMF.iid_map, PMF.iid_eq_pi, PMF.map_comp]
    exact congrArg (fun f => PMF.map f _) (funext fun _ => rfl)
  simp only [extractNProg, (Decoder.pair Decoder.bits Decoder.unary).decode_enc,
    ProbComp.eval_bind, ProbComp.eval_pure, hrep_eq, eval_sampleList, uniformList,
    PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun ps => ?_)
  refine congrArg (PMF.bind _) (funext fun G => ?_)
  refine congrArg (fun f => PMF.map f _) (funext fun u => ?_)
  simp only [List.map_ofFn, Function.comp_def]

/-! ### Statistical distance between `extractYProg` and `extractNProg` -/

private theorem uniformOfFintype_toOuterMeasure_finset {α : Type*} [Fintype α] [Nonempty α]
    (s : Finset α) :
    ((PMF.uniformOfFintype α).toOuterMeasure (s : Set α)).toReal =
      (s.card : ℝ) / (Fintype.card α : ℝ) := by
  classical
  rw [PMF.toOuterMeasure_apply_toReal]
  trans ∑ u : α, if u ∈ s then (Fintype.card α : ℝ)⁻¹ else 0
  · refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u ∈ s <;>
      simp [hu, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- For `kOut n ≈ qCount n * (h_n + 1 / (2 * hashCount n))`, the real and ideal extraction
samplers have total variation distance at least `9 / 10` for all sufficiently large `n`. -/
theorem stat_far_extract_eventually
    (owf : NonuniformOWF) (imgLen : ℕ → ℕ)
    (hlen : ∀ n (x : List Bool), x.length = n → (owf.fn.run n x).length = imgLen n)
    (kOut : ℕ → ℕ)
    (hkOut : ∀ᶠ n in atTop,
      let finF : BitString n → BitString (imgLen n) :=
        fun x => BitString.ofList (imgLen n) (owf.fn.run n (List.ofFn x))
      ((qCount n : ℝ) * (PMF.conditionalEntropy (HashPair.joint (count := hashCount n) finF) +
        1 / (2 * (hashCount n : ℝ))) - 1) ≤ (kOut n : ℝ)) :
    ∀ᶠ n in atTop,
      (9 / 10 : ℝ) ≤ tvDist
        (ProbComp.eval (extractYProg owf.fn.eval
          (n, encPair encBits encUnary (owf.fn.advice n, kOut n))))
        (ProbComp.eval (extractNProg owf.fn.eval
          (n, encPair encBits encUnary (owf.fn.advice n, kOut n)))) := by
  classical
  have hexp1 : ∀ᶠ n : ℕ in atTop,
      Real.exp (-2 * ((qCount n : ℝ) / (8 * (hashCount n : ℝ))) ^ 2 /
        ((qCount n : ℝ) * (sourceBits n : ℝ) ^ 2)) ≤ 1 / 100 := by
    have hlin : ∀ᶠ n : ℕ in atTop,
        Real.log 100 ≤ 2 * ((qCount n : ℝ) / (8 * (hashCount n : ℝ))) ^ 2 /
          ((qCount n : ℝ) * (sourceBits n : ℝ) ^ 2) := by
      have htend : Tendsto (fun n : ℕ => ((n : ℝ) + 10) ^ 2 / 4096) atTop atTop := by
        refine Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 4096) ?_
        have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 10) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1
      filter_upwards [htend.eventually_ge_atTop (Real.log 100)] with n hn
      refine hn.trans ?_
      have hhc : (hashCount n : ℝ) ≤ 2 * ((n : ℝ) + 10) := by
        have := hashCount_le n; exact_mod_cast (by omega : hashCount n ≤ 2 * (n + 10))
      have hsb : (sourceBits n : ℝ) ≤ 2 * ((n : ℝ) + 10) ^ 2 := by
        have h1 := hashCount_le n
        have : sourceBits n ≤ 2 * (n + 10) ^ 2 := by
          dsimp only [sourceBits]; nlinarith
        exact_mod_cast this
      have hhc_pos : (0 : ℝ) < (hashCount n : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
      have hsb_pos : (0 : ℝ) < (sourceBits n : ℝ) := by
        dsimp only [sourceBits]; positivity
      have hq_eq : (qCount n : ℝ) = ((n : ℝ) + 10) ^ 8 := by dsimp only [qCount]; push_cast; rfl
      have hsimp : 2 * ((qCount n : ℝ) / (8 * (hashCount n : ℝ))) ^ 2 /
            ((qCount n : ℝ) * (sourceBits n : ℝ) ^ 2) =
          (qCount n : ℝ) / (32 * (hashCount n : ℝ) ^ 2 * (sourceBits n : ℝ) ^ 2) := by
        field_simp; ring
      rw [hsimp, hq_eq]
      have hden : 32 * (hashCount n : ℝ) ^ 2 * (sourceBits n : ℝ) ^ 2 ≤
          512 * ((n : ℝ) + 10) ^ 6 := by
        have hsq1 : (hashCount n : ℝ) ^ 2 ≤ 4 * ((n : ℝ) + 10) ^ 2 := by nlinarith
        have hsq2 : (sourceBits n : ℝ) ^ 2 ≤ 4 * ((n : ℝ) + 10) ^ 4 := by nlinarith
        nlinarith
      calc ((n : ℝ) + 10) ^ 2 / 4096
          ≤ ((n : ℝ) + 10) ^ 8 / (512 * ((n : ℝ) + 10) ^ 6) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 10) 6]
        _ ≤ ((n : ℝ) + 10) ^ 8 / (32 * (hashCount n : ℝ) ^ 2 * (sourceBits n : ℝ) ^ 2) := by
            gcongr
    filter_upwards [hlin] with n hn
    calc Real.exp (-2 * ((qCount n : ℝ) / (8 * (hashCount n : ℝ))) ^ 2 /
            ((qCount n : ℝ) * (sourceBits n : ℝ) ^ 2))
        = Real.exp (-(2 * ((qCount n : ℝ) / (8 * (hashCount n : ℝ))) ^ 2 /
            ((qCount n : ℝ) * (sourceBits n : ℝ) ^ 2))) := by congr 1; ring
      _ ≤ Real.exp (-Real.log 100) := Real.exp_le_exp.mpr (neg_le_neg hn)
      _ = 1 / 100 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; ring
  have hexp2 : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (1 - 3 * (qCount n : ℝ) / (8 * (hashCount n : ℝ))) ≤ 1 / 100 := by
    have hlin : ∀ᶠ n : ℕ in atTop,
        (9 : ℝ) ≤ 3 * (qCount n : ℝ) / (8 * (hashCount n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n _
      have hhc : (hashCount n : ℝ) ≤ 2 * ((n : ℝ) + 10) := by
        have := hashCount_le n; exact_mod_cast (by omega : hashCount n ≤ 2 * (n + 10))
      have hhc_pos : (0 : ℝ) < (hashCount n : ℝ) :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
      have hq_eq : (qCount n : ℝ) = ((n : ℝ) + 10) ^ 8 := by dsimp only [qCount]; push_cast; rfl
      rw [le_div_iff₀ (by positivity), hq_eq]
      have hn10 : (10 : ℝ) ≤ (n : ℝ) + 10 := by linarith
      nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hn10 7]
    filter_upwards [hlin] with n hn
    calc (2 : ℝ) ^ (1 - 3 * (qCount n : ℝ) / (8 * (hashCount n : ℝ)))
        ≤ (2 : ℝ) ^ (-(8 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ 1 / 100 := by norm_num
  filter_upwards [hkOut, hexp1, hexp2] with n hk he1 he2
  dsimp only at hk
  let finF : BitString n → BitString (imgLen n) :=
    fun x => BitString.ofList (imgLen n) (owf.fn.run n (List.ofFn x))
  let Obs := HashPair.Observation n (hashCount n) (BitString (imgLen n))
  let joint := HashPair.joint (count := hashCount n) finF
  have : Fintype Obs := Fintype.ofFinite Obs
  let μY : PMF ((Fin (qCount n) → Obs) × BitString (kOut n * qCount n) × BitString (kOut n)) :=
    (PMF.pi fun _ : Fin (qCount n) => joint).bind fun ps =>
      (PMF.uniformOfFintype (BitString (kOut n * qCount n))).map fun G =>
        (fun j => (ps j).1, G, LinearHash.hash (blocksEquiv G) (fun j => (ps j).2))
  let μN : PMF ((Fin (qCount n) → Obs) × BitString (kOut n * qCount n) × BitString (kOut n)) :=
    (PMF.pi fun _ : Fin (qCount n) => joint).bind fun ps =>
      (PMF.uniformOfFintype (BitString (kOut n * qCount n))).bind fun G =>
        (PMF.uniformOfFintype (BitString (kOut n))).map fun u => (fun j => (ps j).1, G, u)
  let encPayload :
      ((Fin (qCount n) → Obs) × BitString (kOut n * qCount n) × BitString (kOut n)) → List Bool :=
    fun t => tagExtractOutput n
      (List.ofFn fun j => HashPair.encodeObservation List.ofFn (t.1 j))
      (List.ofFn t.2.1) (List.ofFn t.2.2)
  have henc_inj : Function.Injective encPayload := by
    intro a b hab
    unfold encPayload tagExtractOutput at hab
    have h1 := (encPair encUnary encBits).injective hab
    have h2 := (encPair (encList encBits) (encPair encBits encBits)).injective (Prod.mk.inj h1).2
    have hobs_list : (List.ofFn fun j => HashPair.encodeObservation List.ofFn (a.1 j)) =
        (List.ofFn fun j => HashPair.encodeObservation List.ofFn (b.1 j)) := (Prod.mk.inj h2).1
    have hG_list : List.ofFn a.2.1 = List.ofFn b.2.1 := (Prod.mk.inj (Prod.mk.inj h2).2).1
    have hu_list : List.ofFn a.2.2 = List.ofFn b.2.2 := (Prod.mk.inj (Prod.mk.inj h2).2).2
    refine Prod.ext (funext fun j => ?_) (Prod.ext (List.ofFn_injective hG_list)
      (List.ofFn_injective hu_list))
    have hj := congrArg (fun l => l[j.val]?) hobs_list
    simp only [List.getElem?_ofFn, j.isLt, ↓reduceDIte, Option.some.injEq] at hj
    exact (HashPair.encObservation (encBitString (imgLen n))).injective hj
  rw [eval_extractYProg_eq_map owf imgLen hlen n (kOut n),
    eval_extractNProg_eq_map owf imgLen hlen n (kOut n)]
  change (9 / 10 : ℝ) ≤ tvDist (μY.map encPayload) (μN.map encPayload)
  let ε : ℝ := (qCount n : ℝ) / (8 * (hashCount n : ℝ))
  let h_n : ℝ := PMF.conditionalEntropy joint
  let T : Set (Fin (qCount n) → Obs × Bool) :=
    { ps | (∀ j, ps j ∈ joint.support) ∧
      ∑ j : Fin (qCount n), PMF.surprisal (PMF.conditionalSnd joint (ps j).1) (ps j).2 ≤
        (qCount n : ℝ) * h_n + ε }
  let S : Set ((Fin (qCount n) → Obs) × BitString (kOut n * qCount n) × BitString (kOut n)) :=
    { t | ∃ bs : BitString (qCount n),
      (fun j => (t.1 j, bs j)) ∈ T ∧ LinearHash.hash (blocksEquiv t.2.1) bs = t.2.2 }
  have hT_bad : ((PMF.pi fun _ : Fin (qCount n) => joint).toOuterMeasure Tᶜ).toReal ≤ 1 / 100 := by
    let Ebig : Set (Fin (qCount n) → Obs × Bool) :=
      { ps | (qCount n : ℝ) * h_n + ε ≤
        ∑ j : Fin (qCount n), PMF.surprisal (PMF.conditionalSnd joint (ps j).1) (ps j).2 }
    have hconc := PMF.pi_sum_ge_mean_add (p := fun _ : Fin (qCount n) => joint)
      (score := fun _ pair => PMF.surprisal (PMF.conditionalSnd joint pair.1) pair.2)
      (bound := (sourceBits n : ℝ)) (ε := ε) (by positivity)
      (fun _ pair hpair => ⟨PMF.surprisal_nonneg _ _, PMF.surprisal_le_of_mass_ge _ _
        ((hashJoint_mass_ge finF pair hpair).trans
          (ENNReal.toReal_mono (PMF.apply_ne_top _ _) (PMF.apply_le_conditionalSnd joint _ _)))⟩)
      (by positivity)
    have hmean : ∑ _j : Fin (qCount n), ∑ pair : Obs × Bool,
        (joint pair).toReal * PMF.surprisal (PMF.conditionalSnd joint pair.1) pair.2 =
        (qCount n : ℝ) * h_n := by
      simp_rw [← PMF.conditionalEntropy_eq_sum_surprisal]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hmean, Fintype.card_fin] at hconc
    have hmeas_le : (PMF.pi fun _ : Fin (qCount n) => joint).toOuterMeasure Tᶜ ≤
        (PMF.pi fun _ : Fin (qCount n) => joint).toOuterMeasure Ebig := by
      rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, tsum_fintype, tsum_fintype]
      refine Finset.sum_le_sum fun ps _ => ?_
      by_cases hsupp : ∀ j, ps j ∈ joint.support
      · by_cases hps : ps ∈ Tᶜ
        · have hbig : ps ∈ Ebig := by
            have hnot : ¬ ((∀ j, ps j ∈ joint.support) ∧
                ∑ j : Fin (qCount n),
                  PMF.surprisal (PMF.conditionalSnd joint (ps j).1) (ps j).2 ≤
                (qCount n : ℝ) * h_n + ε) := hps
            push Not at hnot
            exact (hnot hsupp).le
          simp [Set.indicator, hps, hbig]
        · simp [Set.indicator, hps]
      · push Not at hsupp
        obtain ⟨j, hj⟩ := hsupp
        have hzero : (PMF.pi fun _ : Fin (qCount n) => joint) ps = 0 := by
          rw [PMF.pi_apply]
          exact Finset.prod_eq_zero (Finset.mem_univ j)
            (by simpa [PMF.mem_support_iff] using hj)
        simp [Set.indicator, hzero]
    exact (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) hmeas_le).trans (hconc.trans he1)
  have hY_S : 1 - 1 / 100 ≤ (μY.toOuterMeasure S).toReal := by
    have hge : ((PMF.pi fun _ : Fin (qCount n) => joint).toOuterMeasure T).toReal ≤
        (μY.toOuterMeasure S).toReal := by
      dsimp only [μY]
      rw [PMF.toOuterMeasure_bind_toReal, PMF.toOuterMeasure_toReal_eq_sum_ite]
      refine Finset.sum_le_sum fun ps _ => ?_
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      by_cases hps : ps ∈ T
      · simp only [hps, ↓reduceIte]
        have hall : ∀ G : BitString (kOut n * qCount n),
            (fun j => (ps j).1, G, LinearHash.hash (blocksEquiv G) (fun j => (ps j).2)) ∈ S :=
          fun G => ⟨fun j => (ps j).2, hps, rfl⟩
        have h1 : (PMF.map (fun G =>
            (fun j => (ps j).1, G, LinearHash.hash (blocksEquiv G) (fun j => (ps j).2)))
            (PMF.uniformOfFintype (BitString (kOut n * qCount n)))).toOuterMeasure S = 1 := by
          rw [PMF.toOuterMeasure_map_apply,
            show (fun G => (fun j => (ps j).1, G,
              LinearHash.hash (blocksEquiv G) (fun j => (ps j).2))) ⁻¹' S = Set.univ from
                Set.eq_univ_of_forall hall,
            PMF.toOuterMeasure_apply]
          simpa only [Set.indicator_univ] using
            (PMF.uniformOfFintype (BitString (kOut n * qCount n))).tsum_coe
        rw [h1, ENNReal.toReal_one]
      · simp only [hps, ↓reduceIte]
        exact ENNReal.toReal_nonneg
    have hcomp := PMF.toOuterMeasure_toReal_add_compl (PMF.pi fun _ : Fin (qCount n) => joint) T
    linarith
  have hN_S : (μN.toOuterMeasure S).toReal ≤ 1 / 100 := by
    dsimp only [μN]
    rw [PMF.toOuterMeasure_bind_toReal]
    have hpoint : ∀ ps : Fin (qCount n) → Obs × Bool,
        (((PMF.uniformOfFintype (BitString (kOut n * qCount n))).bind fun G =>
          (PMF.uniformOfFintype (BitString (kOut n))).map fun u =>
            (fun j => (ps j).1, G, u)).toOuterMeasure S).toReal ≤ 1 / 100 := by
      intro ps
      let os : Fin (qCount n) → Obs := fun j => (ps j).1
      let Tos : Finset (BitString (qCount n)) :=
        Finset.univ.filter fun bs => (fun j => (os j, bs j)) ∈ T
      have hcard_Tos : (Tos.card : ℝ) ≤ (2 : ℝ) ^ ((qCount n : ℝ) * h_n + ε) := by
        have hsum_le : (Tos.card : ℝ) * (2 : ℝ) ^ (-((qCount n : ℝ) * h_n + ε)) ≤ 1 := by
          have hterm : ∀ bs ∈ Tos,
              (2 : ℝ) ^ (-((qCount n : ℝ) * h_n + ε)) ≤
                ∏ j : Fin (qCount n), (PMF.conditionalSnd joint (os j) (bs j)).toReal := by
            intro bs hbs
            have hbsT : (fun j => (os j, bs j)) ∈ T := (Finset.mem_filter.mp hbs).2
            have hprod_eq :
                ∏ j : Fin (qCount n), (PMF.conditionalSnd joint (os j) (bs j)).toReal =
                  (2 : ℝ) ^ (-∑ j : Fin (qCount n),
                    PMF.surprisal (PMF.conditionalSnd joint (os j)) (bs j)) := by
              rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
                Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2), ← Finset.prod_inv_distrib]
              refine Finset.prod_congr rfl fun j _ => ?_
              have hj_supp : (os j, bs j) ∈ joint.support := hbsT.1 j
              have hcond_pos : 0 < (PMF.conditionalSnd joint (os j) (bs j)).toReal := by
                have hjp : 0 < (joint (os j, bs j)).toReal :=
                  ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hj_supp) (PMF.apply_ne_top _ _)
                exact hjp.trans_le (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
                  (PMF.apply_le_conditionalSnd joint (os j) (bs j)))
              rw [PMF.surprisal, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv,
                Real.rpow_logb (by norm_num) (by norm_num) hcond_pos]
            rw [hprod_eq]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hbsT.2)
          calc (Tos.card : ℝ) * (2 : ℝ) ^ (-((qCount n : ℝ) * h_n + ε))
              = ∑ _bs ∈ Tos, (2 : ℝ) ^ (-((qCount n : ℝ) * h_n + ε)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ bs ∈ Tos, ∏ j : Fin (qCount n),
                  (PMF.conditionalSnd joint (os j) (bs j)).toReal := Finset.sum_le_sum hterm
            _ ≤ ∑ bs : BitString (qCount n), ∏ j : Fin (qCount n),
                  (PMF.conditionalSnd joint (os j) (bs j)).toReal :=
                  Finset.sum_le_univ_sum_of_nonneg fun bs =>
                    Finset.prod_nonneg fun j _ => ENNReal.toReal_nonneg
            _ = ∏ j : Fin (qCount n), ∑ b : Bool,
                  (PMF.conditionalSnd joint (os j) b).toReal :=
                  (Fintype.prod_sum fun j b =>
                    (PMF.conditionalSnd joint (os j) b).toReal).symm
            _ = 1 := by
                  refine Finset.prod_eq_one fun j _ => ?_
                  have h1 := congrArg ENNReal.toReal (PMF.conditionalSnd joint (os j)).tsum_coe
                  rwa [tsum_fintype,
                    ENNReal.toReal_sum fun b _ => PMF.apply_ne_top _ _, ENNReal.toReal_one] at h1
        have hpos : (0 : ℝ) < (2 : ℝ) ^ ((qCount n : ℝ) * h_n + ε) := by positivity
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv,
          div_le_one hpos] at hsum_le
        exact hsum_le
      rw [PMF.toOuterMeasure_bind_toReal]
      have hG_le : ∀ G : BitString (kOut n * qCount n),
          (((PMF.uniformOfFintype (BitString (kOut n))).map fun u =>
            (os, G, u)).toOuterMeasure S).toReal ≤ 1 / 100 := by
        intro G
        let imgG : Finset (BitString (kOut n)) :=
          Tos.image fun bs => LinearHash.hash (blocksEquiv G) bs
        have hsub : (fun u : BitString (kOut n) => (os, G, u)) ⁻¹' S ⊆ (imgG : Set _) := by
          intro u hu
          obtain ⟨bs, hbsT, hGu⟩ := hu
          rw [Finset.mem_coe]
          exact Finset.mem_image.mpr ⟨bs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbsT⟩, hGu⟩
        rw [PMF.toOuterMeasure_map_apply]
        have hmeas : ((PMF.uniformOfFintype (BitString (kOut n))).toOuterMeasure
            (imgG : Set _)).toReal = (imgG.card : ℝ) / (2 : ℝ) ^ (kOut n) := by
          rw [uniformOfFintype_toOuterMeasure_finset imgG]
          congr 1
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
        calc (((PMF.uniformOfFintype (BitString (kOut n))).toOuterMeasure
                ((fun u => (os, G, u)) ⁻¹' S)).toReal)
            ≤ ((PMF.uniformOfFintype (BitString (kOut n))).toOuterMeasure (imgG : Set _)).toReal :=
              PMF.toOuterMeasure_toReal_mono (PMF.uniformOfFintype _) hsub
          _ = (imgG.card : ℝ) / (2 : ℝ) ^ (kOut n) := hmeas
          _ ≤ (Tos.card : ℝ) / (2 : ℝ) ^ (kOut n) := by
              gcongr; exact_mod_cast Finset.card_image_le
          _ ≤ (2 : ℝ) ^ ((qCount n : ℝ) * h_n + ε) / (2 : ℝ) ^ (kOut n : ℝ) := by
              rw [Real.rpow_natCast]; gcongr
          _ = (2 : ℝ) ^ ((qCount n : ℝ) * h_n + ε - (kOut n : ℝ)) :=
              (Real.rpow_sub (by norm_num : (0 : ℝ) < 2) _ _).symm
          _ ≤ (2 : ℝ) ^ (1 - 3 * (qCount n : ℝ) / (8 * (hashCount n : ℝ))) := by
              refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
              have hε_eq : (qCount n : ℝ) * (1 / (2 * (hashCount n : ℝ))) - ε =
                  3 * (qCount n : ℝ) / (8 * (hashCount n : ℝ)) := by
                dsimp only [ε]; ring
              dsimp only [h_n] at hk ⊢
              linarith
          _ ≤ 1 / 100 := he2
      calc ∑ G : BitString (kOut n * qCount n),
            (PMF.uniformOfFintype (BitString (kOut n * qCount n)) G).toReal *
              (((PMF.uniformOfFintype (BitString (kOut n))).map fun u =>
                (os, G, u)).toOuterMeasure S).toReal
          ≤ ∑ G : BitString (kOut n * qCount n),
              (PMF.uniformOfFintype (BitString (kOut n * qCount n)) G).toReal * (1 / 100) :=
            Finset.sum_le_sum fun G _ =>
              mul_le_mul_of_nonneg_left (hG_le G) ENNReal.toReal_nonneg
        _ = 1 / 100 := by
            rw [← Finset.sum_mul]
            have h1 := congrArg ENNReal.toReal
              (PMF.uniformOfFintype (BitString (kOut n * qCount n))).tsum_coe
            rw [tsum_fintype, ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _,
              ENNReal.toReal_one] at h1
            rw [h1, one_mul]
    calc ∑ ps : Fin (qCount n) → Obs × Bool,
          ((PMF.pi fun _ : Fin (qCount n) => joint) ps).toReal *
            (((PMF.uniformOfFintype (BitString (kOut n * qCount n))).bind fun G =>
              (PMF.uniformOfFintype (BitString (kOut n))).map fun u =>
                (fun j => (ps j).1, G, u)).toOuterMeasure S).toReal
        ≤ ∑ ps : Fin (qCount n) → Obs × Bool,
            ((PMF.pi fun _ : Fin (qCount n) => joint) ps).toReal * (1 / 100) :=
          Finset.sum_le_sum fun ps _ =>
            mul_le_mul_of_nonneg_left (hpoint ps) ENNReal.toReal_nonneg
      _ = 1 / 100 := by
          rw [← Finset.sum_mul]
          have h1 := congrArg ENNReal.toReal (PMF.pi fun _ : Fin (qCount n) => joint).tsum_coe
          rw [tsum_fintype, ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _,
            ENNReal.toReal_one] at h1
          rw [h1, one_mul]
  have hdiff := abs_toOuterMeasure_sub_le_tvDist (μY.map encPayload) (μN.map encPayload)
    (encPayload '' S)
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply,
    Set.preimage_image_eq S henc_inj] at hdiff
  linarith [(abs_le.mp hdiff).2]

end Papers.lipics_itcs_2020_81
