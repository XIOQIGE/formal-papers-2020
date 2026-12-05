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
import Papers.lipics_itcs_2020_81.DistOWF
import Papers.lipics_itcs_2020_81.DistOWFInverter
import Papers.lipics_itcs_2020_81.YaoAmplification
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.BitString.LinearHash
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

/-!
# Distributional OWF and Far-Sampler Reductions to Strong OWFs

This file establishes polynomial-time certificates for the Impagliazzo–Luby augmented function and
distributional inverter and combines `DistOWFInverter` with non-uniform Yao amplification
(`YaoAmplification`) to prove that constant-error distributional OWFs and statistically far yet
computationally indistinguishable sampler pairs yield strong OWFs (both standard and
auxiliary-input).

## Main results

* `owfExists_of_familyDistOWF`: schedule-indexed constant-error distributional OWF implies
  `OWFExists`.
* `owfExists_of_statFar_compIndist`: statistically far, computationally indistinguishable
  non-uniform sampler pair implies `OWFExists`.
* `auxInputOWFExists_of_familyDistOWF`: schedule-indexed auxiliary-input distributional OWF implies
  `AuxInputOWFExists`.
* `auxInputOWFExists_of_statFar_compIndist`: auxiliary-input statistically far, computationally
  indistinguishable sampler pair implies `AuxInputOWFExists`.
-/

open Filter Topology
open scoped ENNReal NNReal BigOperators
open Cslib Cslib.Probability Turing.MultiTapeTM

public section

namespace Papers.lipics_itcs_2020_81

private theorem pmf_bind_congr_on_support {α β : Type*} {p : PMF α} {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ha]

/-! ### Polynomial-time certificates for `ilEval` and `ilDistInverter` -/

private theorem computable_ilEval {α : Type} {input : α ↪ List Bool} (s : ℕ)
    {m : α → ℕ} {f : α → List Bool → List Bool} {X : α → List Bool}
    (hm : ComputableInPolyTime m input encUnary)
    (hf : ComputableInPolyTime (fun p : α × List Bool => f p.1 p.2)
      (encPair input encBits) encBits)
    (hX : ComputableInPolyTime X input encBits) :
    ComputableInPolyTime (fun a => ilEval (m a) s (f a) (X a)) input encBits := by
  simp_rw [ilEval_eq]
  have hms : ComputableInPolyTime (fun a => m a + s) input encUnary :=
    ComputableInPolyTime.unary_add' hm (.const s)
  have hb : ComputableInPolyTime (fun a => (m a + s).size) input encUnary :=
    computable_size_unary hms
  have hx := ComputableInPolyTime.bitsTakeWithInput hX hm
  have hdrop_m := ComputableInPolyTime.bitsDropWithInput hX hm
  have hu := ComputableInPolyTime.bitsTakeWithInput hdrop_m hb
  have hh := ComputableInPolyTime.bitsDropWithInput hX (ComputableInPolyTime.unary_add' hm hb)
  have hi := ComputableInPolyTime.bitsBoundedBinaryValueWithInput hms hu
  have hfx := hf.comp (ComputableInPolyTime.id'.prod hx)
  have hwh := BitString.LinearHash.computableInPolyTime_wordHash hi hh hx
  have hquad : ComputableInPolyTime
      (fun a => (f a ((X a).take (m a)),
        (((X a).drop (m a)).take (m a + s).size,
          ((X a).drop (m a + (m a + s).size),
            BitString.LinearHash.wordHash
              (BitString.boundedBinaryValue (m a + s) (((X a).drop (m a)).take (m a + s).size))
              ((X a).drop (m a + (m a + s).size))
              ((X a).take (m a))))))
      input (encPair encBits (encPair encBits (encPair encBits encBits))) :=
    hfx.prod (hu.prod (hh.prod hwh))
  exact ComputableInPolyTime.of_enc_eq hquad (fun _ => rfl)

private theorem computable_ilTrialList {α : Type} {input : α ↪ List Bool} (s R : ℕ)
    {m : α → ℕ} (hm : ComputableInPolyTime m input encUnary) :
    ComputableInPolyTime (fun a => ilTrialList (m a) s R) input
      (encList (encPair encUnary encUnary)) := by
  simp_rw [ilTrialList_eq_flatMap]
  have houter : ComputableInPolyTime
      (fun a => (List.range (m a + s + 1)).map fun d =>
        (List.range R).map fun r => (m a + s - d, d * R + r))
      input (encList (encList (encPair encUnary encUnary))) := by
    apply ComputableInPolyTime.mapWithInput (encA := encUnary)
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hm (.const s))
          (.const 1)))
    apply ComputableInPolyTime.mapWithInput (encA := encUnary)
      (ComputableInPolyTime.range.comp (.const R))
    have hfst := ComputableInPolyTime.fst (encPair input encUnary) encUnary
    have hsnd := ComputableInPolyTime.snd (encPair input encUnary) encUnary
    have ha := (ComputableInPolyTime.fst input encUnary).comp hfst
    have hd := (ComputableInPolyTime.snd input encUnary).comp hfst
    have h1 := ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_add' (hm.comp ha) (.const s)) hd
    have h2 := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul' hd (.const R)) hsnd
    exact h1.prod h2
  have hflat := (ComputableInPolyTime.flatten (encPair encUnary encUnary)).comp houter
  have heq :
      (fun a => (List.range (m a + s + 1)).flatMap fun d =>
        (List.range R).map fun r => (m a + s - d, d * R + r)) =
      List.flatten ∘ fun a => (List.range (m a + s + 1)).map fun d =>
        (List.range R).map fun r => (m a + s - d, d * R + r) := by
    funext a
    simp [List.flatten_eq_flatMap, List.flatMap_map]
  rwa [heq]

private theorem computable_ilTrialOut {α : Type} {input : α ↪ List Bool} (s : ℕ)
    {m i : α → ℕ} {evalA : α → List Bool → List Bool → List Bool} {y seed : α → List Bool}
    (hm : ComputableInPolyTime m input encUnary)
    (hi : ComputableInPolyTime i input encUnary)
    (hevalA : ComputableInPolyTime (fun p : (α × List Bool) × List Bool => evalA p.1.1 p.1.2 p.2)
      (encPair (encPair input encBits) encBits) encBits)
    (hy : ComputableInPolyTime y input encBits)
    (hseed : ComputableInPolyTime seed input encBits) :
    ComputableInPolyTime (fun a => ilTrialOut (m a) s (i a) (evalA a) (y a) (seed a))
      input encBits := by
  simp_rw [ilTrialOut_eq]
  have hms := ComputableInPolyTime.unary_add' hm (.const s)
  have hhLen := ComputableInPolyTime.unary_mul' hms hm
  have hh := ComputableInPolyTime.bitsTakeWithInput hseed hhLen
  have hz := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hseed hhLen) hms) hi
  have hcoins := ComputableInPolyTime.bitsDropWithInput hseed
    (ComputableInPolyTime.unary_add' hhLen hms)
  have hu := computable_highBits (computable_size_unary hms) hi
  have hY : ComputableInPolyTime
      (fun a => encPair encBits (encPair encBits (encPair encBits encBits))
        (y a, (highBits (m a + s).size (i a),
          ((seed a).take ((m a + s) * m a),
            (((seed a).drop ((m a + s) * m a)).take (m a + s)).take (i a)))))
      input encBits :=
    ComputableInPolyTime.of_enc_eq (hy.prod (hu.prod (hh.prod hz))) (fun _ => rfl)
  have hout := hevalA.comp ((ComputableInPolyTime.id'.prod hY).prod hcoins)
  exact ComputableInPolyTime.bitsTakeWithInput hout hm

private theorem computable_ilTrialValid {α : Type} {input : α ↪ List Bool} (s : ℕ)
    {m i : α → ℕ} {f : α → List Bool → List Bool}
    {evalA : α → List Bool → List Bool → List Bool} {y seed : α → List Bool}
    (hm : ComputableInPolyTime m input encUnary)
    (hi : ComputableInPolyTime i input encUnary)
    (hf : ComputableInPolyTime (fun p : α × List Bool => f p.1 p.2)
      (encPair input encBits) encBits)
    (hevalA : ComputableInPolyTime (fun p : (α × List Bool) × List Bool => evalA p.1.1 p.1.2 p.2)
      (encPair (encPair input encBits) encBits) encBits)
    (hy : ComputableInPolyTime y input encBits)
    (hseed : ComputableInPolyTime seed input encBits) :
    ComputableInPolyTime (fun a => ilTrialValid (m a) s (i a) (f a) (evalA a) (y a) (seed a))
      input encBool := by
  simp_rw [ilTrialValid_eq]
  have hms := ComputableInPolyTime.unary_add' hm (.const s)
  have hhLen := ComputableInPolyTime.unary_mul' hms hm
  have hh := ComputableInPolyTime.bitsTakeWithInput hseed hhLen
  have hz := ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsTakeWithInput
      (ComputableInPolyTime.bitsDropWithInput hseed hhLen) hms) hi
  have hx' := computable_ilTrialOut s hm hi hevalA hy hseed
  have h1 := ComputableInPolyTime.unary_beq ((ComputableInPolyTime.length encBool).comp hx') hm
  have h2 := ComputableInPolyTime.beq (hf.comp (ComputableInPolyTime.id'.prod hx')) hy
  have h3 := ComputableInPolyTime.beq
    (BitString.LinearHash.computableInPolyTime_wordHash hi hh hx') hz
  exact ComputableInPolyTime.bool_and.comp
    ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod h3)

private theorem computable_ilDistInverter {α : Type} {input : α ↪ List Bool} (s R : ℕ)
    {m B : α → ℕ} {f : α → List Bool → List Bool}
    {evalA : α → List Bool → List Bool → List Bool} {y allSeeds : α → List Bool}
    (hm : ComputableInPolyTime m input encUnary)
    (hB : ComputableInPolyTime B input encUnary)
    (hf : ComputableInPolyTime (fun p : α × List Bool => f p.1 p.2)
      (encPair input encBits) encBits)
    (hevalA : ComputableInPolyTime (fun p : (α × List Bool) × List Bool => evalA p.1.1 p.1.2 p.2)
      (encPair (encPair input encBits) encBits) encBits)
    (hy : ComputableInPolyTime y input encBits)
    (hallSeeds : ComputableInPolyTime allSeeds input encBits) :
    ComputableInPolyTime
      (fun a => ilDistInverter (m a) s R (B a) (f a) (evalA a) (y a) (allSeeds a))
      input encBits := by
  simp_rw [ilDistInverter_eq]
  have htrials := computable_ilTrialList s R hm
  have htrialLen : ComputableInPolyTime (fun a => (m a + s) * m a + (m a + s) + B a)
      input encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_add' hm (.const s)) hm)
        (ComputableInPolyTime.unary_add' hm (.const s)))
      hB
  have hfst := ComputableInPolyTime.fst input (encPair encUnary encUnary)
  have hsnd := ComputableInPolyTime.snd input (encPair encUnary encUnary)
  have hp1 := (ComputableInPolyTime.fst encUnary encUnary).comp hsnd
  have hp2 := (ComputableInPolyTime.snd encUnary encUnary).comp hsnd
  have hrow := ComputableInPolyTime.bitsRowWithInput (htrialLen.comp hfst) hp2 (hallSeeds.comp hfst)
  have hf' : ComputableInPolyTime (fun q : (α × (ℕ × ℕ)) × List Bool => f q.1.1 q.2)
      (encPair (encPair input (encPair encUnary encUnary)) encBits) encBits :=
    hf.comp ((hfst.comp (.fst _ _)).prod (.snd _ _))
  have hevalA' : ComputableInPolyTime
      (fun q : ((α × (ℕ × ℕ)) × List Bool) × List Bool => evalA q.1.1.1 q.1.2 q.2)
      (encPair (encPair (encPair input (encPair encUnary encUnary)) encBits) encBits) encBits :=
    hevalA.comp (((hfst.comp (.fst _ _)).comp (.fst _ _) |>.prod
      ((ComputableInPolyTime.snd _ _).comp (.fst _ _))).prod (.snd _ _))
  have hfilt : ComputableInPolyTime
      (fun a => (ilTrialList (m a) s R).filter fun p =>
        ilTrialValid (m a) s p.1 (f a) (evalA a) (y a)
          (BitString.listRow ((m a + s) * m a + (m a + s) + B a) p.2 (allSeeds a)))
      input (encList (encPair encUnary encUnary)) :=
    ComputableInPolyTime.filterWithInput htrials
      (computable_ilTrialValid s (hm.comp hfst) hp1 hf' hevalA' (hy.comp hfst) hrow)
  have hmap : ComputableInPolyTime
      (fun a => ((ilTrialList (m a) s R).filter fun p =>
        ilTrialValid (m a) s p.1 (f a) (evalA a) (y a)
          (BitString.listRow ((m a + s) * m a + (m a + s) + B a) p.2 (allSeeds a))).map fun p =>
        ilTrialOut (m a) s p.1 (evalA a) (y a)
          (BitString.listRow ((m a + s) * m a + (m a + s) + B a) p.2 (allSeeds a)))
      input (encList encBits) :=
    ComputableInPolyTime.mapWithInput hfilt
      (computable_ilTrialOut s (hm.comp hfst) hp1 hevalA' (hy.comp hfst) hrow)
  exact (ComputableInPolyTime.headD (encA := encBits) []).comp hmap

/-! ### Non-uniform reductions: constant-error distributional OWF & far samplers → strong OWF -/

/-- **Impagliazzo–Luby (non-uniform, schedule-indexed)**: any schedule-indexed non-uniform
constant-error distributional OWF implies `OWFExists`. -/
theorem owfExists_of_familyDistOWF {inLen : ℕ → ℕ}
    (hInLen : ComputableInPolyTime inLen encUnary encUnary)
    (fn : NonuniformPolyTime (List Bool) (List Bool) encBits encBits)
    {γ : ℝ} (hγ_pos : 0 < γ)
    (hdist : ∀ B : NonuniformAlgorithm, ∀ᶠ n in atTop,
      tvDist
        ((BitString.uniformList (inLen n)).map fun x => (fn.run n x, x))
        ((BitString.uniformList (inLen n)).bind fun x =>
          (B.dist n (fn.run n x)).map fun x' => (fn.run n x, x')) ≥ γ) :
    OWFExists := by
  -- Clamp `γ' = min γ 1 ∈ (0, 1]`.
  let γ' : ℝ := min γ 1
  have hγ'_pos : 0 < γ' := lt_min hγ_pos zero_lt_one
  have hγ'_le : γ' ≤ 1 := min_le_right γ 1
  obtain ⟨s, R, K, hR_pos, hK_pos, hsd, h2, h3, h4, h5⟩ := exists_ilParams hγ'_pos hγ'_le
  let gLen : ℕ → ℕ := fun n => inLen n + (inLen n + s).size + (inLen n + s) * inLen n
  let q_g : ℕ → ℕ := fun n => 256 * (inLen n + s + 1) * K
  have hgLen_poly : ComputableInPolyTime gLen encUnary encUnary := by
    dsimp only [gLen]
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' hInLen
        (computable_size_unary (ComputableInPolyTime.unary_add' hInLen (.const s))))
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_add' hInLen (.const s)) hInLen)
  have hqg_poly : ComputableInPolyTime q_g encUnary encUnary := by
    dsimp only [q_g]; polytime
  have hqg_pos : ∀ n, 0 < q_g n := fun n => by
    dsimp only [q_g]
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos _)) hK_pos
  let g_eval : (ℕ × List Bool) × List Bool → List Bool := fun ((n, adv), X) =>
    ilEval (inLen n) s (fun x => fn.eval ((n, adv), x)) X
  have hg_poly :
      ComputableInPolyTime g_eval (encPair (encPair encUnary encBits) encBits) encBits := by
    dsimp only [g_eval]
    have hfst := ComputableInPolyTime.fst (encPair encUnary encBits) encBits
    have hsnd := ComputableInPolyTime.snd (encPair encUnary encBits) encBits
    have hn := (ComputableInPolyTime.fst encUnary encBits).comp hfst
    have hadv := (ComputableInPolyTime.snd encUnary encBits).comp hfst
    have hfn_step : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × List Bool) × List Bool => fn.eval ((p.1.1.1, p.1.1.2), p.2))
        (encPair (encPair (encPair encUnary encBits) encBits) encBits) encBits :=
      fn.polyTime.comp (((hn.comp (.fst _ _)).prod (hadv.comp (.fst _ _))).prod (.snd _ _))
    exact computable_ilEval s (hInLen.comp hn) hfn_step hsnd
  let g_fn : NonuniformPolyTime (List Bool) (List Bool) encBits encBits :=
    ⟨g_eval, fn.advice, hg_poly, fn.advicePoly⟩
  apply owfExists_of_familyWeakOWF hgLen_poly hqg_poly hqg_pos g_fn
  intro A
  -- Build a non-uniform PPT distributional inverter `B` for `fn` from `A`!
  obtain ⟨cA, dA, evalA, hevalA, _, hlawA⟩ := A.ppt.exists_total_seeded_evaluator
  obtain ⟨cFn, dFn, hFn_len⟩ := fn.polyTime.polyBounded_length.exists_le
  obtain ⟨Ca, Da, hCa⟩ := polynomiallyBounded_iff_le.mp fn.advicePoly
  obtain ⟨Caa, Daa, hCaa⟩ := polynomiallyBounded_iff_le.mp A.advicePoly
  -- Uniform polynomial coin budget `B n` for `A` on any `(y, u, h, z)` of length `≤ yBound n`.
  let yLen (n : ℕ) : ℕ :=
    cFn * (2 * (2 * n + 1 + Ca * (n + 1) ^ Da) + 1 + inLen n + 1) ^ dFn
  let YBound (n : ℕ) : ℕ :=
    2 * yLen n + 1 + (2 * (inLen n + s).size + 1 + (2 * ((inLen n + s) * inLen n) + 1 + (inLen n +
      s)))
  let B (n : ℕ) : ℕ :=
    cA * (2 * (2 * n + 1 + Caa * (n + 1) ^ Daa) + 1 + YBound n + 1) ^ dA
  have hB_ge : ∀ n (y u h z : List Bool),
      y.length ≤ yLen n → u.length ≤ (inLen n + s).size →
      h.length ≤ (inLen n + s) * inLen n → z.length ≤ inLen n + s →
      cA * ((encPair (encPair encUnary encBits) encBits
        ((n, A.advice n),
          encPair encBits (encPair encBits (encPair encBits encBits)) (y, (u, (h, z))))).length +
            1) ^
        dA ≤ B n := by
    intro n y u h z hy hu hh hz
    dsimp only [B, YBound]
    simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
    have haA := hCaa n
    exact Nat.mul_le_mul_left cA (Nat.pow_le_pow_left (by omega) dA)
  let encBAdv : List Bool × List Bool ↪ List Bool := encPair encBits encBits
  let bAdv (n : ℕ) : List Bool := encBAdv (fn.advice n, A.advice n)
  have hbAdv_poly : PolynomiallyBounded (fun n => (bAdv n).length) := by
    refine polynomiallyBounded_iff_le.mpr ?_
    obtain ⟨C, D, hC⟩ := polynomiallyBounded_iff_le.mp
      (((PolynomiallyBounded.const 2).mul fn.advicePoly).add (.const 1) |>.add A.advicePoly)
    refine ⟨C, D, fun n => ?_⟩
    have h1 : (bAdv n).length = 2 * (fn.advice n).length + 1 + (A.advice n).length := by
      simp [bAdv, encBAdv]
    rw [h1]; exact hC n
  let decBAdv : Decoder encBAdv := Decoder.pair Decoder.bits Decoder.bits
  let evalB_core (inp : (ℕ × List Bool) × List Bool) (allSeeds : List Bool) : List Bool :=
    let n := inp.1.1
    let dec := decBAdv.decode inp.1.2
    ilDistInverter (inLen n) s R (B n)
      (fun x => fn.eval ((n, dec.1), x))
      (fun Y coins => evalA ((n, dec.2), Y) coins)
      inp.2 allSeeds
  have hB_comp : ComputableInPolyTime B encUnary encUnary := by
    dsimp only [B, YBound, yLen]
    have hsz := computable_size_unary (ComputableInPolyTime.unary_add' hInLen (.const s))
    polytime
  have hevalB_comp : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × List Bool) × List Bool => evalB_core p.1 p.2)
      (encPair (encPair (encPair encUnary encBits) encBits) encBits) encBits := by
    dsimp only [evalB_core]
    let encIn := encPair (encPair (encPair encUnary encBits) encBits) encBits
    have hfst := ComputableInPolyTime.fst (encPair (encPair encUnary encBits) encBits) encBits
    have hsnd := ComputableInPolyTime.snd (encPair (encPair encUnary encBits) encBits) encBits
    have hn : ComputableInPolyTime (fun p : ((ℕ × List Bool) × List Bool) × List Bool => p.1.1.1)
        encIn encUnary :=
      ((ComputableInPolyTime.fst encUnary encBits).comp (.fst _ _)).comp hfst
    have hdec : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × List Bool) × List Bool => decBAdv.decode p.1.1.2)
        encIn encBAdv :=
      decBAdv.computableInPolyTime.comp
        (((ComputableInPolyTime.snd encUnary encBits).comp (.fst _ _)).comp hfst)
    have hfnAdv := (ComputableInPolyTime.fst encBits encBits).comp hdec
    have haAdv := (ComputableInPolyTime.snd encBits encBits).comp hdec
    have hy := (ComputableInPolyTime.snd (encPair encUnary encBits) encBits).comp hfst
    have hf_step : ComputableInPolyTime
        (fun q : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool =>
          fn.eval ((q.1.1.1.1, (decBAdv.decode q.1.1.1.2).1), q.2))
        (encPair encIn encBits) encBits :=
      fn.polyTime.comp (((hn.comp (.fst _ _)).prod (hfnAdv.comp (.fst _ _))).prod (.snd _ _))
    have hevalA_step : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × List Bool) × List Bool) × List Bool) × List Bool =>
          evalA ((q.1.1.1.1.1, (decBAdv.decode q.1.1.1.1.2).2), q.1.2) q.2)
        (encPair (encPair encIn encBits) encBits) encBits := by
      have houter := ComputableInPolyTime.fst (encPair encIn encBits) encBits
      have hq1 := (ComputableInPolyTime.fst encIn encBits).comp houter
      have hqY := (ComputableInPolyTime.snd encIn encBits).comp houter
      have hqC := ComputableInPolyTime.snd (encPair encIn encBits) encBits
      exact hevalA.comp ((((hn.comp hq1).prod (haAdv.comp hq1)).prod hqY).prod hqC)
    exact computable_ilDistInverter s R (hInLen.comp hn) (hB_comp.comp hn) hf_step hevalA_step
      hy hsnd
  let seedTotal (n : ℕ) : ℕ :=
    ((inLen n + s + 1) * R) * ((inLen n + s) * inLen n + (inLen n + s) + B n)
  have hseedTotal_comp : ComputableInPolyTime seedTotal encUnary encUnary := by
    dsimp only [seedTotal]; polytime
  let B_alg : NonuniformAlgorithm :=
    { prog := fun inp => evalB_core inp <$> BitString.sampleList (seedTotal inp.1.1)
      advice := bAdv
      ppt := by
        have hlen : ComputableInPolyTime
            (fun inp : (ℕ × List Bool) × List Bool => seedTotal inp.1.1)
            (encPair (encPair encUnary encBits) encBits) encUnary :=
          hseedTotal_comp.comp ((ComputableInPolyTime.fst encUnary encBits).comp (.fst _ _))
        exact IsPPTOn.map_with (isPPTOn_sampleList.preprocess hlen) hevalB_comp
      advicePoly := hbAdv_poly }
  filter_upwards [hdist B_alg] with n hdist_n
  -- If `A` inverted `g_fn` with probability `> 1 - 1 / q_g n`, then `tvDist_ilDistInverter_le`
  -- gives `tvDist ≤ 9 * γ' / 16 < γ' ≤ γ`, contradicting `hdist_n`!
  by_contra hlt; push Not at hlt
  have hA_fail :
      (((BitString.uniformList (gLen n)).bind fun X =>
        (BitString.uniformList (B n)).map fun coins =>
          decide (¬((evalA ((n, A.advice n), ilEval (inLen n) s (fn.run n) X) coins).length =
              gLen n ∧
            ilEval (inLen n) s (fn.run n)
                (evalA ((n, A.advice n), ilEval (inLen n) s (fn.run n) X) coins) =
              ilEval (inLen n) s (fn.run n) X))) true).toReal ≤
      1 / (q_g n : ℝ) := by
    -- Express `A.dist n (g_fn.run n X)` as `(BitString.uniformList (B n)).map (evalA ...)`!
    have hlaw_X : ∀ X ∈ (BitString.uniformList (gLen n)).support,
        A.dist n (g_fn.run n X) =
          (BitString.uniformList (B n)).map (evalA ((n, A.advice n),
            ilEval (inLen n) s (fn.run n) X)) := by
      intro X hX
      have hlenX : X.length = gLen n := BitString.length_of_mem_support_uniformList hX
      have hx_len : (X.take (inLen n)).length = inLen n := by
        rw [List.length_take, hlenX]; dsimp only [gLen]; omega
      have hfx_len : (fn.run n (X.take (inLen n))).length ≤ yLen n := by
        have h1 := hFn_len ((n, fn.advice n), X.take (inLen n))
        simp only [encBits_apply, length_encPair, encUnary_apply, List.length_replicate,
          hx_len] at h1
        have ha := hCa n
        exact h1.trans (Nat.mul_le_mul_left cFn (Nat.pow_le_pow_left (by omega) dFn))
      have hu_len : ((X.drop (inLen n)).take (inLen n + s).size).length ≤ (inLen n + s).size :=
        List.length_take_le _ _
      have hh_len : (X.drop (inLen n + (inLen n + s).size)).length ≤ (inLen n + s) * inLen n := by
        rw [List.length_drop, hlenX]; dsimp only [gLen]; omega
      have hz_len : (BitString.LinearHash.wordHash
          (BitString.boundedBinaryValue (inLen n + s) ((X.drop (inLen n)).take (inLen n + s).size))
          (X.drop (inLen n + (inLen n + s).size)) (X.take (inLen n))).length ≤ inLen n + s := by
        rw [BitString.LinearHash.length_wordHash]
        exact BitString.boundedBinaryValue_le _ _
      have hbud := hB_ge n _ _ _ _ hfx_len hu_len hh_len hz_len
      rw [NonuniformPPT.dist_eq_eval]
      exact hlawA ((n, A.advice n), ilEval (inLen n) s (fn.run n) X) (B n) hbud
    have hsucc_eq :
        ((BitString.uniformList (gLen n)).bind fun X =>
          (A.dist n (g_fn.run n X)).map fun X' =>
            decide (X'.length = gLen n ∧ g_fn.run n X' = g_fn.run n X)) =
        ((BitString.uniformList (gLen n)).bind fun X =>
          (BitString.uniformList (B n)).map fun coins =>
            decide ((evalA ((n, A.advice n), ilEval (inLen n) s (fn.run n) X) coins).length =
                gLen n ∧
              ilEval (inLen n) s (fn.run n)
                  (evalA ((n, A.advice n), ilEval (inLen n) s (fn.run n) X) coins) =
                ilEval (inLen n) s (fn.run n) X)) := by
      apply pmf_bind_congr_on_support
      intro X hX
      rw [hlaw_X X hX, PMF.map_comp]
      rfl
    have hcomp :
        (((BitString.uniformList (gLen n)).bind fun X =>
          (BitString.uniformList (B n)).map fun coins =>
            decide (¬((evalA ((n, A.advice n), ilEval (inLen n) s (fn.run n) X) coins).length =
                gLen n ∧
              ilEval (inLen n) s (fn.run n)
                  (evalA ((n, A.advice n), ilEval (inLen n) s (fn.run n) X) coins) =
                ilEval (inLen n) s (fn.run n) X))) true).toReal +
        (((BitString.uniformList (gLen n)).bind fun X =>
          (A.dist n (g_fn.run n X)).map fun X' =>
            decide (X'.length = gLen n ∧ g_fn.run n X' = g_fn.run n X)) true).toReal = 1 := by
      rw [hsucc_eq]
      let μBool : PMF Bool := (BitString.uniformList (gLen n)).bind fun X =>
        (BitString.uniformList (B n)).map fun coins =>
          decide ((evalA ((n, A.advice n), ilEval (inLen n) s (fn.run n) X) coins).length =
              gLen n ∧
            ilEval (inLen n) s (fn.run n)
                (evalA ((n, A.advice n), ilEval (inLen n) s (fn.run n) X) coins) =
              ilEval (inLen n) s (fn.run n) X)
      have hneg_eq :
          ((BitString.uniformList (gLen n)).bind fun X =>
            (BitString.uniformList (B n)).map fun coins =>
              decide (¬((evalA ((n, A.advice n), ilEval (inLen n) s (fn.run n) X) coins).length =
                  gLen n ∧
                ilEval (inLen n) s (fn.run n)
                    (evalA ((n, A.advice n), ilEval (inLen n) s (fn.run n) X) coins) =
                  ilEval (inLen n) s (fn.run n) X))) true = μBool false := by
        simp only [μBool, PMF.bind_apply, PMF.map_apply]
        refine tsum_congr fun X => congrArg _ (tsum_congr fun coins => ?_)
        by_cases hP : (evalA ((n, A.advice n), ilEval (inLen n) s (fn.run n) X) coins).length =
              gLen n ∧
            ilEval (inLen n) s (fn.run n)
                (evalA ((n, A.advice n), ilEval (inLen n) s (fn.run n) X) coins) =
              ilEval (inLen n) s (fn.run n) X
        · simp [hP]
        · simp [hP]
      rw [hneg_eq]
      have h1 := congrArg ENNReal.toReal μBool.tsum_coe
      rw [tsum_fintype, Fintype.sum_bool,
        ENNReal.toReal_add (μBool.apply_ne_top _) (μBool.apply_ne_top _), ENNReal.toReal_one] at h1
      linarith
    linarith
  have hB_dist : ∀ x,
      (B_alg.dist n (fn.run n x)).map (fun x' => (fn.run n x, x')) =
      (BitString.uniformList (seedTotal n)).map fun allSeeds =>
        (fn.run n x, ilDistInverter (inLen n) s R (B n) (fn.run n)
          (fun Y coins => evalA ((n, A.advice n), Y) coins) (fn.run n x) allSeeds) := by
    intro x
    simp only [B_alg, NonuniformPPT.dist_eq_eval, ProbComp.eval_map,
      BitString.eval_sampleList, PMF.map_comp, Function.comp_def, evalB_core, bAdv,
      decBAdv.decode_enc]
    rfl
  have htv := tvDist_ilDistInverter_le (m := inLen n) (s := s) (R := R) (B := B n) hR_pos
    (fn.run n) (fun Y coins => evalA ((n, A.advice n), Y) coins)
    (δ := γ' / 16) (by positivity) hsd (h5 (inLen n) _ hA_fail) h2 h3 h4
  have hB_eq :
      ((BitString.uniformList (inLen n)).bind fun x =>
        (B_alg.dist n (fn.run n x)).map fun x' => (fn.run n x, x')) =
      ((BitString.uniformList (inLen n)).bind fun x =>
        (BitString.uniformList (seedTotal n)).map fun allSeeds =>
          (fn.run n x, ilDistInverter (inLen n) s R (B n) (fn.run n)
            (fun Y coins => evalA ((n, A.advice n), Y) coins) (fn.run n x) allSeeds)) := by
    congr 1; funext x; exact hB_dist x
  rw [hB_eq] at hdist_n
  have hγ'_le_γ : γ' ≤ γ := min_le_left γ 1
  linarith

/-- **Statistically far, computationally indistinguishable samplers imply `OWFExists`**:
if two non-uniform samplers `S₀, S₁` have TV distance `≥ Δ ≥ 0` eventually while every non-uniform
distinguisher `T` has advantage `Pr[T(S₁) = true] - Pr[T(S₀) = true] ≤ β` eventually with
`β < Δ ^ 2`, then `OWFExists`. -/
theorem owfExists_of_statFar_compIndist (S₀ S₁ : NonuniformSampler) {Δ β : ℝ}
    (hΔ : 0 ≤ Δ) (hgap : β < Δ ^ 2)
    (hfar : ∀ᶠ n in atTop, Δ ≤ tvDist (S₀.dist n) (S₁.dist n))
    (hind : ∀ T : NonuniformDistinguisher, ∀ᶠ n in atTop,
      ((S₁.dist n).bind (T.dist n) true).toReal -
        ((S₀.dist n).bind (T.dist n) true).toReal ≤ β) :
    OWFExists := by
  -- Extract total poly-time seeded evaluators for `S₀` and `S₁` on a common coin budget `rLen n`.
  obtain ⟨c₀, d₀, ev₀, hev₀, _, hlaw₀⟩ := S₀.ppt.exists_total_seeded_evaluator
  obtain ⟨c₁, d₁, ev₁, hev₁, _, hlaw₁⟩ := S₁.ppt.exists_total_seeded_evaluator
  obtain ⟨Ca₀, Da₀, hCa₀⟩ := polynomiallyBounded_iff_le.mp S₀.advicePoly
  obtain ⟨Ca₁, Da₁, hCa₁⟩ := polynomiallyBounded_iff_le.mp S₁.advicePoly
  let rLen (n : ℕ) : ℕ :=
    max (c₀ * (2 * (2 * n + 1 + Ca₀ * (n + 1) ^ Da₀) + 1 + 1) ^ d₀)
        (c₁ * (2 * (2 * n + 1 + Ca₁ * (n + 1) ^ Da₁) + 1 + 1) ^ d₁)
  have hrLen_poly : ComputableInPolyTime rLen encUnary encUnary := by
    dsimp only [rLen]; polytime
  have hlaw₀_n : ∀ n, S₀.dist n =
    (BitString.uniformList (rLen n)).map (ev₀ (n, S₀.advice n)) := by
    intro n
    rw [NonuniformSampler.dist_eq_eval]
    refine hlaw₀ (n, S₀.advice n) (rLen n) ?_
    refine le_trans ?_ (le_max_left _ _)
    simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
    have ha := hCa₀ n
    exact Nat.mul_le_mul_left c₀ (Nat.pow_le_pow_left (by omega) d₀)
  have hlaw₁_n : ∀ n, S₁.dist n =
    (BitString.uniformList (rLen n)).map (ev₁ (n, S₁.advice n)) := by
    intro n
    rw [NonuniformSampler.dist_eq_eval]
    refine hlaw₁ (n, S₁.advice n) (rLen n) ?_
    refine le_trans ?_ (le_max_right _ _)
    simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
    have ha := hCa₁ n
    exact Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (by omega) d₁)
  -- Build the selector function `f_n (b :: r) = if b then ev₁ ... r else ev₀ ... r` on `1 + rLen n`
  -- bits.
  let encAdv : List Bool × List Bool ↪ List Bool := encPair encBits encBits
  let decAdv : Decoder encAdv := Decoder.pair Decoder.bits Decoder.bits
  let f_eval : (ℕ × List Bool) × List Bool → List Bool := fun ((n, adv), x) =>
    let dec := decAdv.decode adv
    match x with
    | b :: r => if b then ev₁ (n, dec.2) r else ev₀ (n, dec.1) r
    | [] => []
  have hf_poly :
      ComputableInPolyTime f_eval (encPair (encPair encUnary encBits) encBits) encBits := by
    dsimp only [f_eval]
    let encIn := encPair (encPair encUnary encBits) encBits
    have hfst := ComputableInPolyTime.fst (encPair encUnary encBits) encBits
    have hsnd := ComputableInPolyTime.snd (encPair encUnary encBits) encBits
    have hn := (ComputableInPolyTime.fst encUnary encBits).comp hfst
    have hdec := decAdv.computableInPolyTime.comp
      ((ComputableInPolyTime.snd encUnary encBits).comp hfst)
    have ha0 := (ComputableInPolyTime.fst encBits encBits).comp hdec
    have ha1 := (ComputableInPolyTime.snd encBits encBits).comp hdec
    have hhead : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2.headD false)
        encIn encBool :=
      (ComputableInPolyTime.headD (encA := encBool) false).comp
        (ComputableInPolyTime.bitsToList.comp hsnd)
    have htail : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2.drop 1)
        encIn encBits :=
      ComputableInPolyTime.bitsDropWithInput hsnd (.const 1)
    have hnonempty : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool => !(p.2.length == 0)) encIn encBool :=
      ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.unary_beq ((ComputableInPolyTime.length encBool).comp hsnd)
          (.const 0))
    have h0 : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool =>
          ev₀ (p.1.1, (decAdv.decode p.1.2).1) (p.2.drop 1)) encIn encBits :=
      hev₀.comp ((hn.prod ha0).prod htail)
    have h1 : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool =>
          ev₁ (p.1.1, (decAdv.decode p.1.2).2) (p.2.drop 1)) encIn encBits :=
      hev₁.comp ((hn.prod ha1).prod htail)
    have hite1 := ComputableInPolyTime.ite' hhead h1 h0
    have hite2 := ComputableInPolyTime.ite' hnonempty hite1 (.const [])
    have heq : (fun p : (ℕ × List Bool) × List Bool =>
          let dec := decAdv.decode p.1.2
          match p.2 with
          | b :: r => if b then ev₁ (p.1.1, dec.2) r else ev₀ (p.1.1, dec.1) r
          | [] => []) =
        (fun p : (ℕ × List Bool) × List Bool =>
          if !(p.2.length == 0) then
            if p.2.headD false then ev₁ (p.1.1, (decAdv.decode p.1.2).2) (p.2.drop 1)
            else ev₀ (p.1.1, (decAdv.decode p.1.2).1) (p.2.drop 1)
          else []) := by
      funext ⟨⟨n, adv⟩, x⟩
      cases x with
      | nil => simp
      | cons b r => cases b <;> simp
    rw [heq]; exact hite2
  have hf_advPoly : PolynomiallyBounded (fun n => (encAdv (S₀.advice n, S₁.advice n)).length) := by
    obtain ⟨C, D, hC⟩ := polynomiallyBounded_iff_le.mp
      (((PolynomiallyBounded.const 2).mul S₀.advicePoly).add (.const 1) |>.add S₁.advicePoly)
    refine polynomiallyBounded_iff_le.mpr ⟨C, D, fun n => ?_⟩
    have hlen : (encAdv (S₀.advice n, S₁.advice n)).length =
        2 * (S₀.advice n).length + 1 + (S₁.advice n).length := by
      simp [encAdv]
    rw [hlen]; exact hC n
  let fn : NonuniformPolyTime (List Bool) (List Bool) encBits encBits :=
    ⟨f_eval, fun n => encAdv (S₀.advice n, S₁.advice n), hf_poly, hf_advPoly⟩
  have hInLen : ComputableInPolyTime (fun n => 1 + rLen n) encUnary encUnary :=
    ComputableInPolyTime.unary_add' (.const 1) hrLen_poly
  apply owfExists_of_familyDistOWF hInLen fn (γ := (Δ ^ 2 - β) / 2) (by linarith)
  intro B
  -- Build distinguisher `T(y) := (B(y)).headD false`!
  let T : NonuniformDistinguisher :=
    { prog := fun inp => (fun w : List Bool => w.headD false) <$> B.prog inp
      advice := B.advice
      ppt := B.ppt.map ((ComputableInPolyTime.headD (encA := encBool) false).comp
        ComputableInPolyTime.bitsToList)
      advicePoly := B.advicePoly }
  filter_upwards [hfar, hind T] with n hfar_n hind_n
  have hcs := distinguish_adv_ge_tvDist_sq_sub_two_distInv (rLen n)
    (ev₀ (n, S₀.advice n)) (ev₁ (n, S₁.advice n)) (B.dist n)
  rw [← hlaw₀_n n, ← hlaw₁_n n] at hcs
  have hT_eq : ∀ y, (B.dist n y).map (fun x' => x'.headD false) = T.dist n y := by
    intro y
    simp only [T, NonuniformPPT.dist_eq_eval, ProbComp.eval_map]
  have hfn_eq : ∀ x, fn.run n x =
      match x with
      | b :: r => if b then ev₁ (n, S₁.advice n) r else ev₀ (n, S₀.advice n) r
      | [] => [] := by
    intro x
    simp only [fn, NonuniformPolyTime.run_eq_eval, f_eval, decAdv.decode_enc]
  simp_rw [hT_eq] at hcs
  have hbound : tvDist (S₀.dist n) (S₁.dist n) ^ 2 - 2 *
      tvDist ((BitString.uniformList (1 + rLen n)).map fun x => (fn.run n x, x))
        ((BitString.uniformList (1 + rLen n)).bind fun x =>
          (B.dist n (fn.run n x)).map fun x' => (fn.run n x, x')) ≤ β := by
    refine le_trans ?_ hind_n
    have htv_eq :
        tvDist ((BitString.uniformList (1 + rLen n)).map fun x => (fn.run n x, x))
          ((BitString.uniformList (1 + rLen n)).bind fun x =>
            (B.dist n (fn.run n x)).map fun x' => (fn.run n x, x')) =
        tvDist ((BitString.uniformList (1 + rLen n)).map fun x =>
            (match x with
              | b :: r => if b then ev₁ (n, S₁.advice n) r else ev₀ (n, S₀.advice n) r
              | [] => [], x))
          ((BitString.uniformList (1 + rLen n)).bind fun x =>
            (B.dist n (match x with
              | b :: r => if b then ev₁ (n, S₁.advice n) r else ev₀ (n, S₀.advice n) r
              | [] => [])).map
              fun x' => (match x with
                | b :: r => if b then ev₁ (n, S₁.advice n) r else ev₀ (n, S₀.advice n) r
                | [] => [], x')) := by
      congr 1
      · congr 1; funext x; rw [hfn_eq x]
      · congr 1; funext x; rw [hfn_eq x]
    rw [htv_eq]
    exact hcs
  have hΔ_sq : Δ ^ 2 ≤ tvDist (S₀.dist n) (S₁.dist n) ^ 2 :=
    pow_le_pow_left₀ hΔ hfar_n 2
  linarith

/-! ### Auxiliary-input distributional OWF and far-sampler reductions -/

/-- **Auxiliary-Input Impagliazzo–Luby (schedule-indexed)**: given a uniform polynomial-time
auxiliary-input family `eval ((n, z), x)` on `inLen n`-bit inputs and finite slice sets `S n`
(lengths `≤ auxBound n`, nonempty for large `n`) such that every non-uniform PPT distributional
inverter fails with TV error `≥ γ > 0` on some `z ∈ S n` for all large `n`, there exists a strong
auxiliary-input OWF (`AuxInputOWFExists`). -/
theorem auxInputOWFExists_of_familyDistOWF {inLen auxBound : ℕ → ℕ}
    (hInLen : ComputableInPolyTime inLen encUnary encUnary)
    (hAuxBound : ComputableInPolyTime auxBound encUnary encUnary)
    {eval : (ℕ × List Bool) × List Bool → List Bool}
    (heval : ComputableInPolyTime eval (encPair (encPair encUnary encBits) encBits) encBits)
    (S : ℕ → Set (List Bool))
    (hS_len : ∀ n, ∀ z ∈ S n, z.length ≤ auxBound n)
    (hS_nonempty : ∀ᶠ n in atTop, (S n).Nonempty)
    {γ : ℝ} (hγ_pos : 0 < γ)
    (hdist : ∀ B : NonuniformPPT (List Bool × List Bool) (List Bool)
        (encPair encBits encBits) encBits,
      ∀ᶠ n in atTop, ∃ z ∈ S n,
        tvDist
          ((BitString.uniformList (inLen n)).map fun x => (eval ((n, z), x), x))
          ((BitString.uniformList (inLen n)).bind fun x =>
            (B.dist n (z, eval ((n, z), x))).map fun x' => (eval ((n, z), x), x')) ≥ γ) :
    AuxInputOWFExists := by
  let γ' : ℝ := min γ 1
  have hγ'_pos : 0 < γ' := lt_min hγ_pos zero_lt_one
  have hγ'_le : γ' ≤ 1 := min_le_right γ 1
  obtain ⟨s, R, K, hR_pos, hK_pos, hsd, h2, h3, h4, h5⟩ := exists_ilParams hγ'_pos hγ'_le
  let gLen : ℕ → ℕ := fun n => inLen n + (inLen n + s).size + (inLen n + s) * inLen n
  let q_g : ℕ → ℕ := fun n => 256 * (inLen n + s + 1) * K
  have hgLen_poly : ComputableInPolyTime gLen encUnary encUnary := by
    dsimp only [gLen]
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' hInLen
        (computable_size_unary (ComputableInPolyTime.unary_add' hInLen (.const s))))
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.unary_add' hInLen (.const s)) hInLen)
  have hqg_poly : ComputableInPolyTime q_g encUnary encUnary := by
    dsimp only [q_g]; polytime
  have hqg_pos : ∀ n, 0 < q_g n := fun n => by
    dsimp only [q_g]
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos _)) hK_pos
  let g_eval : (ℕ × List Bool) × List Bool → List Bool := fun ((n, z), X) =>
    ilEval (inLen n) s (fun x => eval ((n, z), x)) X
  have hg_poly : ComputableInPolyTime g_eval
      (encPair (encPair encUnary encBits) encBits) encBits := by
    dsimp only [g_eval]
    have hfst := ComputableInPolyTime.fst (encPair encUnary encBits) encBits
    have hsnd := ComputableInPolyTime.snd (encPair encUnary encBits) encBits
    have hn := (ComputableInPolyTime.fst encUnary encBits).comp hfst
    have hz := (ComputableInPolyTime.snd encUnary encBits).comp hfst
    have hf_step : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × List Bool) × List Bool => eval ((p.1.1.1, p.1.1.2), p.2))
        (encPair (encPair (encPair encUnary encBits) encBits) encBits) encBits :=
      heval.comp (((hn.comp (.fst _ _)).prod (hz.comp (.fst _ _))).prod (.snd _ _))
    exact computable_ilEval s (hInLen.comp hn) hf_step hsnd
  apply auxInputOWFExists_of_familyWeakAuxInput hgLen_poly hqg_poly hqg_pos hAuxBound hg_poly S
    hS_len hS_nonempty
  intro A
  obtain ⟨cA, dA, evalA, hevalA, _, hlawA⟩ := A.ppt.exists_total_seeded_evaluator
  obtain ⟨cEv, dEv, hEv_len⟩ := heval.polyBounded_length.exists_le
  obtain ⟨Cz, Dz, hCz⟩ := polynomiallyBounded_iff_le.mp hAuxBound.polynomiallyBounded
  obtain ⟨Caa, Daa, hCaa⟩ := polynomiallyBounded_iff_le.mp A.advicePoly
  let yLen (n : ℕ) : ℕ :=
    cEv * (2 * (2 * n + 1 + Cz * (n + 1) ^ Dz) + 1 + inLen n + 1) ^ dEv
  let YBound (n : ℕ) : ℕ :=
    2 * yLen n + 1 +
      (2 * (inLen n + s).size + 1 + (2 * ((inLen n + s) * inLen n) + 1 + (inLen n + s)))
  let B (n : ℕ) : ℕ :=
    cA * (2 * (2 * n + 1 + Caa * (n + 1) ^ Daa) + 1 +
      (2 * (Cz * (n + 1) ^ Dz) + 1 + YBound n) + 1) ^ dA
  have hB_ge : ∀ n (z y u h w : List Bool),
      z.length ≤ auxBound n → y.length ≤ yLen n → u.length ≤ (inLen n + s).size →
      h.length ≤ (inLen n + s) * inLen n → w.length ≤ inLen n + s →
      cA * ((encPair (encPair encUnary encBits) (encPair encBits encBits)
        ((n, A.advice n),
          (z, encPair encBits (encPair encBits (encPair encBits encBits))
            (y, (u, (h, w)))))).length + 1) ^ dA ≤ B n := by
    intro n z y u h w hzlen hy hu hh hw
    dsimp only [B, YBound]
    simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
    have haA := hCaa n
    have hz' := hzlen.trans (hCz n)
    exact Nat.mul_le_mul_left cA (Nat.pow_le_pow_left (by omega) dA)
  let evalB_core (inp : (ℕ × List Bool) × (List Bool × List Bool)) (allSeeds : List Bool) :
      List Bool :=
    let n := inp.1.1
    let aAdv := inp.1.2
    let z := inp.2.1
    let y := inp.2.2
    ilDistInverter (inLen n) s R (B n)
      (fun x => eval ((n, z), x))
      (fun Y coins => evalA ((n, aAdv), (z, Y)) coins)
      y allSeeds
  have hB_comp : ComputableInPolyTime B encUnary encUnary := by
    dsimp only [B, YBound, yLen]
    have hsz := computable_size_unary (ComputableInPolyTime.unary_add' hInLen (.const s))
    polytime
  have hevalB_comp : ComputableInPolyTime
      (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) × List Bool => evalB_core p.1 p.2)
      (encPair (encPair (encPair encUnary encBits) (encPair encBits encBits)) encBits) encBits := by
    dsimp only [evalB_core]
    let encIn := encPair (encPair (encPair encUnary encBits) (encPair encBits encBits)) encBits
    have hfst := ComputableInPolyTime.fst
      (encPair (encPair encUnary encBits) (encPair encBits encBits)) encBits
    have hsnd := ComputableInPolyTime.snd
      (encPair (encPair encUnary encBits) (encPair encBits encBits)) encBits
    have hn : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) × List Bool => p.1.1.1)
        encIn encUnary :=
      ((ComputableInPolyTime.fst encUnary encBits).comp (.fst _ _)).comp hfst
    have haAdv : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) × List Bool => p.1.1.2)
        encIn encBits :=
      ((ComputableInPolyTime.snd encUnary encBits).comp (.fst _ _)).comp hfst
    have hz : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) × List Bool => p.1.2.1)
        encIn encBits :=
      ((ComputableInPolyTime.fst encBits encBits).comp (.snd _ _)).comp hfst
    have hy : ComputableInPolyTime
        (fun p : ((ℕ × List Bool) × (List Bool × List Bool)) × List Bool => p.1.2.2)
        encIn encBits :=
      ((ComputableInPolyTime.snd encBits encBits).comp (.snd _ _)).comp hfst
    have hf_step : ComputableInPolyTime
        (fun q : (((ℕ × List Bool) × (List Bool × List Bool)) × List Bool) × List Bool =>
          eval ((q.1.1.1.1, q.1.1.2.1), q.2))
        (encPair encIn encBits) encBits :=
      heval.comp (((hn.comp (.fst _ _)).prod (hz.comp (.fst _ _))).prod (.snd _ _))
    have hevalA_step : ComputableInPolyTime
        (fun q : ((((ℕ × List Bool) × (List Bool × List Bool)) × List Bool) × List Bool) ×
            List Bool =>
          evalA ((q.1.1.1.1.1, q.1.1.1.1.2), (q.1.1.1.2.1, q.1.2)) q.2)
        (encPair (encPair encIn encBits) encBits) encBits := by
      have houter := ComputableInPolyTime.fst (encPair encIn encBits) encBits
      have hq1 := (ComputableInPolyTime.fst encIn encBits).comp houter
      have hqY := (ComputableInPolyTime.snd encIn encBits).comp houter
      have hqC := ComputableInPolyTime.snd (encPair encIn encBits) encBits
      exact hevalA.comp
        ((((hn.comp hq1).prod (haAdv.comp hq1)).prod ((hz.comp hq1).prod hqY)).prod hqC)
    exact computable_ilDistInverter s R (hInLen.comp hn) (hB_comp.comp hn) hf_step hevalA_step
      hy hsnd
  let seedTotal (n : ℕ) : ℕ :=
    ((inLen n + s + 1) * R) * ((inLen n + s) * inLen n + (inLen n + s) + B n)
  have hseedTotal_comp : ComputableInPolyTime seedTotal encUnary encUnary := by
    dsimp only [seedTotal]; polytime
  let B_alg : NonuniformPPT (List Bool × List Bool) (List Bool) (encPair encBits encBits) encBits :=
    { prog := fun inp => evalB_core inp <$> BitString.sampleList (seedTotal inp.1.1)
      advice := A.advice
      ppt := by
        have hlen : ComputableInPolyTime
            (fun inp : (ℕ × List Bool) × (List Bool × List Bool) => seedTotal inp.1.1)
            (encPair (encPair encUnary encBits) (encPair encBits encBits)) encUnary :=
          hseedTotal_comp.comp ((ComputableInPolyTime.fst encUnary encBits).comp (.fst _ _))
        exact IsPPTOn.map_with (isPPTOn_sampleList.preprocess hlen) hevalB_comp
      advicePoly := A.advicePoly }
  filter_upwards [hdist B_alg] with n ⟨z, hzS, hdist_z⟩
  refine ⟨z, hzS, ?_⟩
  by_contra hlt; push Not at hlt
  have hz_len : z.length ≤ auxBound n := hS_len n z hzS
  let f_z : List Bool → List Bool := fun x => eval ((n, z), x)
  have hA_fail :
      (((BitString.uniformList (gLen n)).bind fun X =>
        (BitString.uniformList (B n)).map fun coins =>
          decide (¬((evalA ((n, A.advice n), (z, ilEval (inLen n) s f_z X)) coins).length =
              gLen n ∧
            ilEval (inLen n) s f_z
                (evalA ((n, A.advice n), (z, ilEval (inLen n) s f_z X)) coins) =
              ilEval (inLen n) s f_z X))) true).toReal ≤
      1 / (q_g n : ℝ) := by
    have hlaw_X : ∀ X ∈ (BitString.uniformList (gLen n)).support,
        A.dist n (z, g_eval ((n, z), X)) =
          (BitString.uniformList (B n)).map
            (evalA ((n, A.advice n), (z, ilEval (inLen n) s f_z X))) := by
      intro X hX
      have hlenX : X.length = gLen n := BitString.length_of_mem_support_uniformList hX
      have hx_len : (X.take (inLen n)).length = inLen n := by
        rw [List.length_take, hlenX]; dsimp only [gLen]; omega
      have hfx_len : (f_z (X.take (inLen n))).length ≤ yLen n := by
        have h1 := hEv_len ((n, z), X.take (inLen n))
        simp only [encBits_apply, length_encPair, encUnary_apply, List.length_replicate,
          hx_len] at h1
        have hz' := hz_len.trans (hCz n)
        exact h1.trans (Nat.mul_le_mul_left cEv (Nat.pow_le_pow_left (by omega) dEv))
      have hu_len : ((X.drop (inLen n)).take (inLen n + s).size).length ≤ (inLen n + s).size :=
        List.length_take_le _ _
      have hh_len : (X.drop (inLen n + (inLen n + s).size)).length ≤ (inLen n + s) * inLen n := by
        rw [List.length_drop, hlenX]; dsimp only [gLen]; omega
      have hw_len : (BitString.LinearHash.wordHash
          (BitString.boundedBinaryValue (inLen n + s) ((X.drop (inLen n)).take (inLen n + s).size))
          (X.drop (inLen n + (inLen n + s).size)) (X.take (inLen n))).length ≤ inLen n + s := by
        rw [BitString.LinearHash.length_wordHash]
        exact BitString.boundedBinaryValue_le _ _
      have hbud := hB_ge n z _ _ _ _ hz_len hfx_len hu_len hh_len hw_len
      rw [NonuniformPPT.dist_eq_eval]
      exact hlawA ((n, A.advice n), (z, ilEval (inLen n) s f_z X)) (B n) hbud
    have hsucc_eq :
        ((BitString.uniformList (gLen n)).bind fun X =>
          (A.dist n (z, g_eval ((n, z), X))).map fun X' =>
            decide (X'.length = gLen n ∧ g_eval ((n, z), X') = g_eval ((n, z), X))) =
        ((BitString.uniformList (gLen n)).bind fun X =>
          (BitString.uniformList (B n)).map fun coins =>
            decide ((evalA ((n, A.advice n), (z, ilEval (inLen n) s f_z X)) coins).length =
                gLen n ∧
              ilEval (inLen n) s f_z
                  (evalA ((n, A.advice n), (z, ilEval (inLen n) s f_z X)) coins) =
                ilEval (inLen n) s f_z X)) := by
      apply pmf_bind_congr_on_support
      intro X hX
      rw [hlaw_X X hX, PMF.map_comp]
      rfl
    have hcomp :
        (((BitString.uniformList (gLen n)).bind fun X =>
          (BitString.uniformList (B n)).map fun coins =>
            decide (¬((evalA ((n, A.advice n), (z, ilEval (inLen n) s f_z X)) coins).length =
                gLen n ∧
              ilEval (inLen n) s f_z
                  (evalA ((n, A.advice n), (z, ilEval (inLen n) s f_z X)) coins) =
                ilEval (inLen n) s f_z X))) true).toReal +
        (((BitString.uniformList (gLen n)).bind fun X =>
          (A.dist n (z, g_eval ((n, z), X))).map fun X' =>
            decide (X'.length = gLen n ∧ g_eval ((n, z), X') = g_eval ((n, z), X))) true).toReal =
        1 := by
      rw [hsucc_eq]
      let μBool : PMF Bool := (BitString.uniformList (gLen n)).bind fun X =>
        (BitString.uniformList (B n)).map fun coins =>
          decide ((evalA ((n, A.advice n), (z, ilEval (inLen n) s f_z X)) coins).length =
              gLen n ∧
            ilEval (inLen n) s f_z
                (evalA ((n, A.advice n), (z, ilEval (inLen n) s f_z X)) coins) =
              ilEval (inLen n) s f_z X)
      have hneg_eq :
          ((BitString.uniformList (gLen n)).bind fun X =>
            (BitString.uniformList (B n)).map fun coins =>
              decide (¬((evalA ((n, A.advice n), (z, ilEval (inLen n) s f_z X)) coins).length =
                  gLen n ∧
                ilEval (inLen n) s f_z
                    (evalA ((n, A.advice n), (z, ilEval (inLen n) s f_z X)) coins) =
                  ilEval (inLen n) s f_z X))) true = μBool false := by
        simp only [μBool, PMF.bind_apply, PMF.map_apply]
        refine tsum_congr fun X => congrArg _ (tsum_congr fun coins => ?_)
        by_cases hP : (evalA ((n, A.advice n), (z, ilEval (inLen n) s f_z X)) coins).length =
              gLen n ∧
            ilEval (inLen n) s f_z
                (evalA ((n, A.advice n), (z, ilEval (inLen n) s f_z X)) coins) =
              ilEval (inLen n) s f_z X
        · simp [hP]
        · simp [hP]
      rw [hneg_eq]
      have h1 := congrArg ENNReal.toReal μBool.tsum_coe
      rw [tsum_fintype, Fintype.sum_bool,
        ENNReal.toReal_add (μBool.apply_ne_top _) (μBool.apply_ne_top _), ENNReal.toReal_one] at h1
      linarith
    linarith
  have hB_eq :
      ((BitString.uniformList (inLen n)).bind fun x =>
        (B_alg.dist n (z, f_z x)).map fun x' => (f_z x, x')) =
      ((BitString.uniformList (inLen n)).bind fun x =>
        (BitString.uniformList (seedTotal n)).map fun allSeeds =>
          (f_z x, ilDistInverter (inLen n) s R (B n) f_z
            (fun Y coins => evalA ((n, A.advice n), (z, Y)) coins) (f_z x) allSeeds)) := by
    congr 1; funext x
    simp only [B_alg, NonuniformPPT.dist_eq_eval, ProbComp.eval_map,
      BitString.eval_sampleList, PMF.map_comp, Function.comp_def, evalB_core, f_z]
  have htv := tvDist_ilDistInverter_le (m := inLen n) (s := s) (R := R) (B := B n) hR_pos
    f_z (fun Y coins => evalA ((n, A.advice n), (z, Y)) coins)
    (δ := γ' / 16) (by positivity) hsd (h5 (inLen n) _ hA_fail) h2 h3 h4
  rw [hB_eq] at hdist_z
  have hγ'_le_γ : γ' ≤ γ := min_le_left γ 1
  linarith

/-- **Auxiliary-Input Statistically Far, Computationally Indistinguishable Samplers imply
`AuxInputOWFExists`**: given uniform poly-time seeded samplers `s₀, s₁ ((n, z), r)` on `rLen n`
random bits and slice sets `S n` (lengths `≤ auxBound n`, nonempty for large `n`) where every
`z ∈ S n` has `tvDist (D₀ n z) (D₁ n z) ≥ Δ ≥ 0` while every non-uniform distinguisher `T` has
advantage `≤ β < Δ ^ 2` on some `z ∈ S n`, there exists an auxiliary-input OWF. -/
theorem auxInputOWFExists_of_statFar_compIndist {rLen auxBound : ℕ → ℕ}
    (hrLen : ComputableInPolyTime rLen encUnary encUnary)
    (hAuxBound : ComputableInPolyTime auxBound encUnary encUnary)
    {s₀ s₁ : (ℕ × List Bool) × List Bool → List Bool}
    (hs₀ : ComputableInPolyTime s₀ (encPair (encPair encUnary encBits) encBits) encBits)
    (hs₁ : ComputableInPolyTime s₁ (encPair (encPair encUnary encBits) encBits) encBits)
    (S : ℕ → Set (List Bool))
    (hS_len : ∀ n, ∀ z ∈ S n, z.length ≤ auxBound n)
    (hS_nonempty : ∀ᶠ n in atTop, (S n).Nonempty)
    {Δ β : ℝ} (hΔ : 0 ≤ Δ) (hgap : β < Δ ^ 2)
    (hfar : ∀ᶠ n in atTop, ∀ z ∈ S n,
      Δ ≤ tvDist
        ((BitString.uniformList (rLen n)).map fun r => s₀ ((n, z), r))
        ((BitString.uniformList (rLen n)).map fun r => s₁ ((n, z), r)))
    (hind : ∀ T : NonuniformPPT (List Bool × List Bool) Bool (encPair encBits encBits) encBool,
      ∀ᶠ n in atTop, ∃ z ∈ S n,
        (((BitString.uniformList (rLen n)).map fun r => s₁ ((n, z), r)).bind
            (fun y => T.dist n (z, y)) true).toReal -
          (((BitString.uniformList (rLen n)).map fun r => s₀ ((n, z), r)).bind
            (fun y => T.dist n (z, y)) true).toReal ≤ β) :
    AuxInputOWFExists := by
  let eval : (ℕ × List Bool) × List Bool → List Bool := fun ((n, z), x) =>
    match x with
    | b :: r => if b then s₁ ((n, z), r) else s₀ ((n, z), r)
    | [] => []
  have heval : ComputableInPolyTime eval (encPair (encPair encUnary encBits) encBits) encBits := by
    dsimp only [eval]
    let encIn := encPair (encPair encUnary encBits) encBits
    have hfst := ComputableInPolyTime.fst (encPair encUnary encBits) encBits
    have hsnd := ComputableInPolyTime.snd (encPair encUnary encBits) encBits
    have hhead : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2.headD false)
        encIn encBool :=
      (ComputableInPolyTime.headD (encA := encBool) false).comp
        (ComputableInPolyTime.bitsToList.comp hsnd)
    have htail : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2.drop 1)
        encIn encBits :=
      ComputableInPolyTime.bitsDropWithInput hsnd (.const 1)
    have hnonempty : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool => !(p.2.length == 0)) encIn encBool :=
      ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.unary_beq ((ComputableInPolyTime.length encBool).comp hsnd)
          (.const 0))
    have h0 := hs₀.comp (hfst.prod htail)
    have h1 := hs₁.comp (hfst.prod htail)
    have hite := ComputableInPolyTime.ite' hnonempty (ComputableInPolyTime.ite' hhead h1 h0)
      (.const [])
    have heq : (fun p : (ℕ × List Bool) × List Bool =>
          match p.2 with
          | b :: r => if b then s₁ (p.1, r) else s₀ (p.1, r)
          | [] => []) =
        (fun p : (ℕ × List Bool) × List Bool =>
          if !(p.2.length == 0) then
            if p.2.headD false then s₁ (p.1, p.2.drop 1) else s₀ (p.1, p.2.drop 1)
          else []) := by
      funext ⟨nz, x⟩
      cases x with
      | nil => simp
      | cons b r => cases b <;> simp
    rw [heq]; exact hite
  have hInLen : ComputableInPolyTime (fun n => 1 + rLen n) encUnary encUnary :=
    ComputableInPolyTime.unary_add' (.const 1) hrLen
  apply auxInputOWFExists_of_familyDistOWF hInLen hAuxBound heval S hS_len hS_nonempty
    (γ := (Δ ^ 2 - β) / 2) (by linarith)
  intro B
  let T : NonuniformPPT (List Bool × List Bool) Bool (encPair encBits encBits) encBool :=
    { prog := fun inp => (fun w : List Bool => w.headD false) <$> B.prog inp
      advice := B.advice
      ppt := B.ppt.map ((ComputableInPolyTime.headD (encA := encBool) false).comp
        ComputableInPolyTime.bitsToList)
      advicePoly := B.advicePoly }
  filter_upwards [hfar, hind T] with n hfar_n ⟨z, hzS, hind_z⟩
  refine ⟨z, hzS, ?_⟩
  have hcs := distinguish_adv_ge_tvDist_sq_sub_two_distInv (rLen n)
    (fun r => s₀ ((n, z), r)) (fun r => s₁ ((n, z), r)) (fun y => B.dist n (z, y))
  have hT_eq : ∀ y, (B.dist n (z, y)).map (fun x' => x'.headD false) = T.dist n (z, y) := by
    intro y
    simp only [T, NonuniformPPT.dist_eq_eval, ProbComp.eval_map]
  have heval_eq : ∀ x, eval ((n, z), x) =
      match x with
      | b :: r => if b then s₁ ((n, z), r) else s₀ ((n, z), r)
      | [] => [] := fun _ => rfl
  simp_rw [hT_eq] at hcs
  have hbound : tvDist
      ((BitString.uniformList (rLen n)).map fun r => s₀ ((n, z), r))
      ((BitString.uniformList (rLen n)).map fun r => s₁ ((n, z), r)) ^ 2 - 2 *
      tvDist ((BitString.uniformList (1 + rLen n)).map fun x => (eval ((n, z), x), x))
        ((BitString.uniformList (1 + rLen n)).bind fun x =>
          (B.dist n (z, eval ((n, z), x))).map fun x' => (eval ((n, z), x), x')) ≤ β := by
    refine le_trans ?_ hind_z
    have htv_eq :
        tvDist ((BitString.uniformList (1 + rLen n)).map fun x => (eval ((n, z), x), x))
          ((BitString.uniformList (1 + rLen n)).bind fun x =>
            (B.dist n (z, eval ((n, z), x))).map fun x' => (eval ((n, z), x), x')) =
        tvDist ((BitString.uniformList (1 + rLen n)).map fun x =>
            (match x with
              | b :: r => if b then s₁ ((n, z), r) else s₀ ((n, z), r)
              | [] => [], x))
          ((BitString.uniformList (1 + rLen n)).bind fun x =>
            (B.dist n (z, match x with
              | b :: r => if b then s₁ ((n, z), r) else s₀ ((n, z), r)
              | [] => [])).map
              fun x' => (match x with
                | b :: r => if b then s₁ ((n, z), r) else s₀ ((n, z), r)
                | [] => [], x')) := rfl
    rw [htv_eq]
    exact hcs
  have hΔ_sq : Δ ^ 2 ≤ tvDist
      ((BitString.uniformList (rLen n)).map fun r => s₀ ((n, z), r))
      ((BitString.uniformList (rLen n)).map fun r => s₁ ((n, z), r)) ^ 2 :=
    pow_le_pow_left₀ hΔ (hfar_n z hzS) 2
  linarith

end Papers.lipics_itcs_2020_81
