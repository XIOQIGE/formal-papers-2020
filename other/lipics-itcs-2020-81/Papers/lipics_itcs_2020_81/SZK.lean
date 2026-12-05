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
import Papers.lipics_itcs_2020_81.Hardness
import Papers.lipics_itcs_2020_81.OWFExtraction
import Papers.lipics_itcs_2020_81.SZKComplement
import Papers.lipics_itcs_2020_81.SZKReductions
import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Complexity.Problems.StatisticalDifference
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.PPT
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One-Way Functions and Auxiliary-Input OWFs from SZK Hardness (Section 3)

This module proves Theorem 15 and Corollary 17 (including the Ostrovsky–Wigderson reduction from
worst-case hard problems in `SZK` to auxiliary-input OWFs) of
Ball–Boyle–Degwekar–Deshpande–Rosen–Vaikuntanathan–Vasudevan (ITCS 2020).

## Main results

* `theorem15`: `InSZK L → OneSidedAverageCaseHard L → OWFExists`.
* `auxInputOWFExists_of_inSZK_worstCaseHard`: `InSZK L → WorstCaseHard L → AuxInputOWFExists`.
* `corollary17`: `WorstCaseHard L → HasOneSidedAverageCaseReduction L L' → AuxInputOWFExists`.
-/

open Filter Topology
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF
open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Probability Cslib.ProbComp Cslib.BitString Turing.MultiTapeTM

public section

namespace Papers.lipics_itcs_2020_81

/-! ### Theorem 15: One-sided average-case hardness in `SZK` implies OWFs -/

/-- Upgrade a perfect `SZK` reduction (valid for `∀ᶠ m`) to one valid for **every** input length
`m : ℕ` by hardwiring the finite list of `yesSlice L m` for `m < m₀` in non-uniform advice. -/
private theorem upgrade_inSZK_forall {L : BitPromiseProblem} (hL : InSZK L) :
    ∃ R : NonuniformAlgorithm,
      ∀ m : ℕ,
        (∀ x ∈ yesSlice L m, ∀ w ∈ (R.dist m x).support, w ∈ sdBitProblem.yes) ∧
        (∀ x ∈ noSlice L m, ∀ w ∈ (R.dist m x).support, w ∈ sdBitProblem.no) := by
  classical
  rcases hL with ⟨R₀, hR₀⟩
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hR₀
  let decAdv := Decoder.pair Decoder.bool (Decoder.pair (Decoder.list Decoder.bits) Decoder.bits)
  let progR : (ℕ × List Bool) × List Bool → ProbComp (List Bool) := fun p =>
    let dec := decAdv.decode p.1.2
    if dec.1 then
      pure (if 0 < dec.2.1.countP (fun y => decide (y = p.2)) then
        encSDInstance sdYesConst else encSDInstance sdNoConst)
    else
      R₀.prog ((p.1.1, dec.2.2), p.2)
  have hpptR : IsPPTOn (encPair (encPair encUnary encBits) encBits) encBits progR := by
    let e0 := encPair (encPair encUnary encBits) encBits
    have hdec : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool => decAdv.decode p.1.2) e0
        (encPair encBool (encPair (encList encBits) encBits)) :=
      decAdv.computableInPolyTime.comp
        ((ComputableInPolyTime.snd encUnary encBits).comp
          (ComputableInPolyTime.fst (encPair encUnary encBits) encBits))
    have hflag : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool =>
        (decAdv.decode p.1.2).1) e0 encBool := (ComputableInPolyTime.fst _ _).comp hdec
    have hlist : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool =>
        (decAdv.decode p.1.2).2.1) e0 (encList encBits) :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hdec)
    have hadv : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool =>
        (decAdv.decode p.1.2).2.2) e0 encBits :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hdec)
    have hn : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1) e0 encUnary :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hx : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2) e0 encBits :=
      ComputableInPolyTime.snd _ _
    have htest : ComputableInPolyTime
        (fun q : ((ℕ × List Bool) × List Bool) × List Bool => decide (q.2 = q.1.2))
        (encPair e0 encBits) encBool :=
      ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
        (hx.comp (ComputableInPolyTime.fst _ _))
    have hcnt : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool =>
          (decAdv.decode p.1.2).2.1.countP (fun y => decide (y = p.2))) e0 encUnary :=
      ComputableInPolyTime.countPWithInput (test := fun p y => decide (y = p.2)) hlist htest
    have hpos : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool =>
          decide (0 < (decAdv.decode p.1.2).2.1.countP (fun y => decide (y = p.2)))) e0 encBool :=
      ComputableInPolyTime.unary_lt.comp ((ComputableInPolyTime.const 0).prod hcnt)
    have hsmall : ComputableInPolyTime
        (fun p : (ℕ × List Bool) × List Bool =>
          if 0 < (decAdv.decode p.1.2).2.1.countP (fun y => decide (y = p.2)) then
            encSDInstance sdYesConst
          else encSDInstance sdNoConst) e0 encBits := by
      simpa only [decide_eq_true_eq] using ComputableInPolyTime.ite' hpos
        (.const (encSDInstance sdYesConst)) (.const (encSDInstance sdNoConst))
    have hlarge : IsPPTOn e0 encBits (fun p => R₀.prog ((p.1.1, (decAdv.decode p.1.2).2.2), p.2)) :=
      R₀.ppt.preprocess ((hn.prod hadv).prod hx)
    exact IsPPTOn.ite hflag hsmall.isPPTOn hlarge
  let yesList (m : ℕ) : List (List Bool) :=
    ((Finset.univ : Finset (BitString m)).toList.map List.ofFn).filter fun x => decide (x ∈ L.yes)
  let advR (m : ℕ) : List Bool :=
    if m < m₀ then
      encPair encBool (encPair (encList encBits) encBits) (true, (yesList m, []))
    else
      encPair encBool (encPair (encList encBits) encBits) (false, ([], R₀.advice m))
  have hadvR_poly : PolynomiallyBounded (fun m => (advR m).length) := by
    let C₀ : ℕ := (Finset.range m₀).sup fun m => (advR m).length
    obtain ⟨c₀, d₀, hc₀⟩ := polynomiallyBounded_iff_le.mp R₀.advicePoly
    refine polynomiallyBounded_iff_le.mpr ⟨C₀ + c₀ + 10, d₀, fun m => ?_⟩
    by_cases hm : m < m₀
    · have hle : (advR m).length ≤ C₀ :=
        Finset.le_sup (f := fun k => (advR k).length) (Finset.mem_range.mpr hm)
      have h1 : 1 ≤ (m + 1) ^ d₀ := Nat.one_le_pow _ _ (by omega)
      nlinarith
    · simp only [advR, hm, ↓reduceIte, length_encPair, encBits_apply]
      have hb : (encBool false).length = 1 := rfl
      have hnil : (encList encBits []).length = 0 := rfl
      have ha := hc₀ m
      have h1 : 1 ≤ (m + 1) ^ d₀ := Nat.one_le_pow _ _ (by omega)
      nlinarith
  let R : NonuniformAlgorithm := ⟨progR, advR, hpptR, hadvR_poly⟩
  refine ⟨R, fun m => ?_⟩
  by_cases hm : m < m₀
  · have hmem_yesList : ∀ x : List Bool, x.length = m → (x ∈ yesList m ↔ x ∈ L.yes) :=
    fun x hx => by
      simp only [yesList, List.mem_filter, List.mem_map, Finset.mem_toList, Finset.mem_univ,
        true_and, decide_eq_true_eq]
      constructor
      · exact fun h => h.2
      · intro hxy
        refine ⟨⟨fun i => x[i.val]'(by omega), ?_⟩, hxy⟩
        refine List.ext_getElem (by simp [hx]) fun i hi1 hi2 => by simp
    refine ⟨fun x hx w hw => ?_, fun x hx w hw => ?_⟩
    · have hpos : 0 < (yesList m).countP (fun y => decide (y = x)) :=
        List.countP_pos_iff.mpr ⟨x, (hmem_yesList x hx.2).mpr hx.1, by simp⟩
      simp only [R, NonuniformPPT.dist_eq_eval, progR, advR, hm, ↓reduceIte,
        decAdv.decode_enc, hpos, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hw
      exact hw ▸ ⟨sdYesConst, rfl, by rw [sdYesConst_distance]; norm_num⟩
    · have hnot : ¬ 0 < (yesList m).countP (fun y => decide (y = x)) := by
        intro hpos
        obtain ⟨y, hy_mem, hy_eq⟩ := List.countP_pos_iff.mp hpos
        simp only [decide_eq_true_eq] at hy_eq
        subst hy_eq
        exact Set.disjoint_left.mp L.disjoint ((hmem_yesList y hx.2).mp hy_mem) hx.1
      simp only [R, NonuniformPPT.dist_eq_eval, progR, advR, hm, ↓reduceIte,
        decAdv.decode_enc, hnot, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hw
      exact hw ▸ ⟨sdNoConst, rfl, by rw [sdNoConst_distance]; norm_num⟩
  · have hm' : m₀ ≤ m := by omega
    have hspec := hm₀ m hm'
    have hdist_eq : ∀ x, R.dist m x = R₀.dist m x := fun x => by
      simp only [R, NonuniformPPT.dist_eq_eval, progR, advR, hm, ↓reduceIte,
        decAdv.decode_enc, Bool.false_eq_true]
    have hsupp_of_zero : ∀ {μ : PMF (List Bool)} {A : Set (List Bool)},
        (μ.toOuterMeasure Aᶜ).toReal ≤ 0 → ∀ w ∈ μ.support, w ∈ A := by
      intro μ A h0 w hw
      by_contra hnot
      have hpos : 0 < (μ w).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hw) (PMF.apply_ne_top _ _)
      have hle : (μ w).toReal ≤ (μ.toOuterMeasure Aᶜ).toReal := by
        refine ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) ?_
        rw [PMF.toOuterMeasure_apply]
        have := le_tsum (Aᶜ.indicator μ) w
        simpa [Set.indicator, hnot] using this
      linarith
    exact ⟨fun x hx w hw => hsupp_of_zero (hspec.1 x hx) w (hdist_eq x ▸ hw),
      fun x hx w hw => hsupp_of_zero (hspec.2 x hx) w (hdist_eq x ▸ hw)⟩

/-- Lower bound on `tvDist` between two distributions sharing a prefix `w'` (encoded via
`encPair encBits encBits`) that separates conditional distributions by at least `c` on a good
prefix event `G`. -/
private theorem tvDist_tagged_bind_ge (μ : PMF (List Bool)) (K₀ K₁ : List Bool → PMF (List Bool))
    (G : Set (List Bool)) (c : ℝ) (hc : 0 ≤ c)
    (hG : ∀ w ∈ μ.support, w ∈ G → c ≤ tvDist (K₀ w) (K₁ w)) :
    (μ.toOuterMeasure G).toReal * c ≤
      tvDist (μ.bind fun w => (K₀ w).map fun y => encPair encBits encBits (w, y))
        (μ.bind fun w => (K₁ w).map fun y => encPair encBits encBits (w, y)) := by
  classical
  let encP : List Bool × List Bool → List Bool := encPair encBits encBits
  let unP : List Bool → List Bool × List Bool := (Decoder.pair Decoder.bits Decoder.bits).decode
  have htv_eq :
      tvDist (μ.bind fun w => (K₀ w).map fun y => encP (w, y))
        (μ.bind fun w => (K₁ w).map fun y => encP (w, y)) =
      tvDist (μ.bind fun w => (K₀ w).map (w, ·)) (μ.bind fun w => (K₁ w).map (w, ·)) := by
    have h0 : (μ.bind fun w => (K₀ w).map fun y => encP (w, y)) =
        (μ.bind fun w => (K₀ w).map (w, ·)).map encP := by
      simp [PMF.map_bind, PMF.map_comp, Function.comp_def]
    have h1 : (μ.bind fun w => (K₁ w).map fun y => encP (w, y)) =
        (μ.bind fun w => (K₁ w).map (w, ·)).map encP := by
      simp [PMF.map_bind, PMF.map_comp, Function.comp_def]
    rw [h0, h1]
    exact tvDist_map_of_leftInv unP
      (fun a _ => (Decoder.pair Decoder.bits Decoder.bits).decode_enc a)
      (fun a _ => (Decoder.pair Decoder.bits Decoder.bits).decode_enc a)
  rw [htv_eq]
  have hpoint : ∀ (K : List Bool → PMF (List Bool)) (w y : List Bool),
      (μ.bind fun w' => (K w').map (w', ·)) (w, y) = μ w * K w y := by
    intro K w y
    rw [PMF.bind_apply]
    have hterm : ∀ w' : List Bool, μ w' * (K w').map (w', ·) (w, y) =
        if w' = w then μ w * K w y else 0 := fun w' => by
      by_cases h : w' = w
      · subst h
        simp only [↓reduceIte, PMF.map_apply]
        congr 1
        rw [tsum_eq_single y]
        · simp
        · intro y' hy'; simp [Ne.symm hy']
      · simp only [h, ↓reduceIte, PMF.map_apply]
        refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun y' => ?_)
        have hne : (w, y) ≠ (w', y') := fun heq => h (congrArg Prod.fst heq).symm
        simp [hne]
    simp_rw [hterm, tsum_ite_eq]
  -- Reduce to ENNReal `tsum` over `w ∈ G`.
  have hle_enn : μ.toOuterMeasure G * ENNReal.ofReal c ≤
      ∑' p : List Bool × List Bool,
        ((μ.bind fun w => (K₀ w).map (w, ·)) p - (μ.bind fun w => (K₁ w).map (w, ·)) p) := by
    rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right, tsum_prod']
    refine tsum_le_tsum fun w => ?_
    by_cases hwG : w ∈ G
    · simp only [Set.indicator_of_mem hwG]
      by_cases hw0 : μ w = 0
      · simp [hw0]
      · have hdist_w : ENNReal.ofReal c ≤ ∑' y : List Bool, (K₀ w y - K₁ w y) := by
          have h1 := hG w hw0 hwG
          rw [tvDist_eq_tsum] at h1
          rw [← ENNReal.ofReal_toReal (tsum_tsub_ne_top (K₀ w) (K₁ w))]
          exact ENNReal.ofReal_le_ofReal h1
        calc μ w * ENNReal.ofReal c
            ≤ μ w * ∑' y : List Bool, (K₀ w y - K₁ w y) :=
              mul_le_mul_of_nonneg_left hdist_w zero_le
          _ = ∑' y : List Bool, μ w * (K₀ w y - K₁ w y) := ENNReal.tsum_mul_left.symm
          _ = ∑' y : List Bool,
                ((μ.bind fun w' => (K₀ w').map (w', ·)) (w, y) -
                  (μ.bind fun w' => (K₁ w').map (w', ·)) (w, y)) := by
              refine tsum_congr fun y => ?_
              rw [hpoint K₀ w y, hpoint K₁ w y, ENNReal.mul_sub (fun _ _ => PMF.apply_ne_top _ _)]
    · simp [Set.indicator_of_notMem hwG]
  have hne_top : (∑' p : List Bool × List Bool,
      ((μ.bind fun w => (K₀ w).map (w, ·)) p - (μ.bind fun w => (K₁ w).map (w, ·)) p)) ≠ ⊤ :=
    tsum_tsub_ne_top _ _
  have htr := ENNReal.toReal_mono hne_top hle_enn
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at htr

/-- **Theorem 15**: If there is a problem `L ∈ SZK` that is one-sided average-case hard, then
non-uniform one-way functions exist. -/
theorem theorem15 {L : BitPromiseProblem} (hszk : InSZK L) (hhard : OneSidedAverageCaseHard L) :
    OWFExists := by
  classical
  -- Step 1: By Theorem 14, `Lᶜ ∈ SZK`, upgraded to a perfect reduction `R` valid for all `m : ℕ`.
  obtain ⟨R, hR⟩ := upgrade_inSZK_forall (theorem14_szk_closed_under_complement hszk)
  obtain ⟨mPol, bPol, polRaw, _, hpolRaw_pt, hpolRaw_spec⟩ := exists_polarizeRaw
  rcases hhard with ⟨N, hN_no, hN_ind⟩
  -- Step 2: Compute a polynomial length bound `B n` on outputs of `N(1ⁿ)` and store the advice
  -- table `[R.advice 0, ..., R.advice (B n)]` in non-uniform advice.
  obtain ⟨cLN, dLN, hlenN⟩ := N.ppt.length_le
  obtain ⟨CaN, DaN, hCaN⟩ := polynomiallyBounded_iff_le.mp N.advicePoly
  let B (n : ℕ) : ℕ := cLN * (2 * n + 1 + CaN * (n + 1) ^ DaN + 1) ^ dLN
  have hB_poly : ComputableInPolyTime B encUnary encUnary := by dsimp only [B]; polytime
  have hN_len : ∀ n, ∀ x ∈ (N.dist n).support, x.length ≤ B n := fun n x hx => by
    have h1 := hlenN (n, N.advice n) x hx
    simp only [encBits_apply, length_encPair, encUnary_apply, List.length_replicate] at h1
    have ha := hCaN n
    exact h1.trans (Nat.mul_le_mul_left cLN (Nat.pow_le_pow_left (by omega) dLN))
  let advTable (n : ℕ) : List (List Bool) := (List.range (B n + 1)).map R.advice
  have hadvTable_get : ∀ n k, k ≤ B n → (advTable n).getD k [] = R.advice k := fun n k hk => by
    simp only [advTable, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range
      (by omega : k < B n + 1), Option.map_some, Option.getD_some]
  have hadvTable_poly : PolynomiallyBounded (fun n => (encList encBits (advTable n)).length) := by
    obtain ⟨cR, dR, hcR⟩ := polynomiallyBounded_iff_le.mp R.advicePoly
    let maxAdv (n : ℕ) : ℕ := cR * (B n + 1) ^ dR
    have hB_pb : PolynomiallyBounded B := hB_poly.polynomiallyBounded
    have htot : PolynomiallyBounded (fun n => (B n + 1) * (2 * maxAdv n + 2) + 1) := by
      have hmax : PolynomiallyBounded maxAdv := by dsimp only [maxAdv]; fun_prop
      fun_prop
    refine htot.mono_of_le fun n => ?_
    have h1 := encList_bits_length_le (maxAdv n) (advTable n) fun w hw => by
      obtain ⟨k, hk_mem, rfl⟩ := List.mem_map.mp hw
      have hk_le : k ≤ B n := Nat.lt_succ_iff.mp (List.mem_range.mp hk_mem)
      exact (hcR k).trans (Nat.mul_le_mul_left cR (Nat.pow_le_pow_left (by omega) dR))
    simpa [advTable] using h1
  -- Step 3: Build samplers `D₀` and `D₁` outputting `(w', C_b'(r))`.
  let decSamplerAdv := Decoder.pair Decoder.bits (Decoder.list Decoder.bits)
  let mkSamplerProg (b : Bool) : ℕ × List Bool → ProbComp (List Bool) := fun p => do
    let dec := decSamplerAdv.decode p.2
    let x ← N.prog (p.1, dec.1)
    let rAdv := dec.2.getD x.length []
    let w ← R.prog ((x.length, rAdv), x)
    let w' := polRaw (w, p.1)
    let sd := decSDCode.decode w'
    let r ← BitString.sampleList sd.1.1
    let y := evalCircuitOutputs (if b then sd.2.2 else sd.2.1) r
    return encPair encBits encBits (w', y)
  have hppt_sampler : ∀ b : Bool, IsPPTOn (encPair encUnary encBits) encBits (mkSamplerProg b) := by
    intro b
    let e0 := encPair encUnary encBits
    let e1 := encPair e0 encBits
    let e2 := encPair e1 encBits
    let e3 := encPair e2 encBits
    have hn0 : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) e0 encUnary :=
      ComputableInPolyTime.fst _ _
    have hdec0 :=
      decSamplerAdv.computableInPolyTime.comp (ComputableInPolyTime.snd encUnary encBits)
    have hNadv0 : ComputableInPolyTime (fun p : ℕ × List Bool => (decSamplerAdv.decode p.2).1)
        e0 encBits := (ComputableInPolyTime.fst _ _).comp hdec0
    have htab0 : ComputableInPolyTime (fun p : ℕ × List Bool => (decSamplerAdv.decode p.2).2)
        e0 (encList encBits) := (ComputableInPolyTime.snd _ _).comp hdec0
    have hstep1 : IsPPTOn e0 encBits (fun p => N.prog (p.1, (decSamplerAdv.decode p.2).1)) :=
      N.ppt.preprocess (hn0.prod hNadv0)
    have h10 : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => q.1) e1 e0 :=
      ComputableInPolyTime.fst _ _
    have hx1 : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => q.2) e1 encBits :=
      ComputableInPolyTime.snd _ _
    have hxlen1 : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool => q.2.length)
        e1 encUnary := ComputableInPolyTime.length_bits.comp hx1
    have hrAdv1 : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool =>
        (decSamplerAdv.decode q.1.2).2.getD q.2.length []) e1 encBits :=
      ComputableInPolyTime.listGetDWithInput (htab0.comp h10) hxlen1 []
    have hstep2 : IsPPTOn e1 encBits (fun q =>
        R.prog ((q.2.length, (decSamplerAdv.decode q.1.2).2.getD q.2.length []), q.2)) :=
      R.ppt.preprocess ((hxlen1.prod hrAdv1).prod hx1)
    have h21 : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × List Bool => q.1)
        e2 e1 := ComputableInPolyTime.fst _ _
    have hw2 : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × List Bool => q.2)
        e2 encBits := ComputableInPolyTime.snd _ _
    have hw'2 : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × List Bool =>
        polRaw (q.2, q.1.1.1)) e2 encBits :=
      hpolRaw_pt.comp (hw2.prod (hn0.comp (h10.comp h21)))
    have hsd2 := decSDCode.computableInPolyTime.comp hw'2
    have hinp2 : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × List Bool =>
        (decSDCode.decode (polRaw (q.2, q.1.1.1))).1.1) e2 encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hsd2)
    have hstep3 : IsPPTOn e2 encBits
        (fun q => BitString.sampleList (decSDCode.decode (polRaw (q.2, q.1.1.1))).1.1) :=
      isPPTOn_sampleList.preprocess hinp2
    have h32 : ComputableInPolyTime
        (fun q : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool => q.1) e3 e2 :=
      ComputableInPolyTime.fst _ _
    have hr3 : ComputableInPolyTime
        (fun q : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool => q.2) e3 encBits :=
      ComputableInPolyTime.snd _ _
    have hw'3 := hw'2.comp h32
    have hsd3 := hsd2.comp h32
    have hcode3 : ComputableInPolyTime
        (fun q : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool =>
          if b then (decSDCode.decode (polRaw (q.1.2, q.1.1.1.1))).2.2
          else (decSDCode.decode (polRaw (q.1.2, q.1.1.1.1))).2.1) e3 Boolean.encCode := by
      cases b
      · exact (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hsd3)
      · exact (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hsd3)
    have hy3 := computableInPolyTime_evalCircuitOutputs hcode3 hr3
    have hout3 : ComputableInPolyTime
        (fun q : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool =>
          encPair encBits encBits (polRaw (q.1.2, q.1.1.1.1),
            evalCircuitOutputs (if b then (decSDCode.decode (polRaw (q.1.2, q.1.1.1.1))).2.2
              else (decSDCode.decode (polRaw (q.1.2, q.1.1.1.1))).2.1) q.2)) e3 encBits :=
      ComputableInPolyTime.of_enc_eq (hw'3.prod hy3) fun _ => rfl
    exact hstep1.bind_with (hstep2.bind_with (hstep3.bind_with hout3.isPPTOn))
  let samplerAdv (n : ℕ) : List Bool :=
    encPair encBits (encList encBits) (N.advice n, advTable n)
  have hsamplerAdv_poly : PolynomiallyBounded (fun n => (samplerAdv n).length) := by
    have hlen : (fun n => (samplerAdv n).length) =
        fun n => 2 * (N.advice n).length + 1 + (encList encBits (advTable n)).length := by
      funext n; simp [samplerAdv]
    rw [hlen]
    exact (((PolynomiallyBounded.const 2).mul N.advicePoly).add (.const 1)).add hadvTable_poly
  let D₀ : NonuniformSampler :=
    ⟨mkSamplerProg false, samplerAdv, hppt_sampler false, hsamplerAdv_poly⟩
  let D₁ : NonuniformSampler :=
    ⟨mkSamplerProg true, samplerAdv, hppt_sampler true, hsamplerAdv_poly⟩
  -- Helper expressing `D_b.dist n` as a prefix-tagged bind over `w'`.
  let μW (n : ℕ) : PMF (List Bool) :=
    (N.dist n).bind fun x => (R.dist x.length x).map fun w => polRaw (w, n)
  let condDist (b : Bool) (w' : List Bool) : PMF (List Bool) :=
    let sd := decSDCode.decode w'
    (BitString.uniformList sd.1.1).map fun r =>
      evalCircuitOutputs (if b then sd.2.2 else sd.2.1) r
  have hD_dist : ∀ (b : Bool) (n : ℕ),
      (if b then D₁ else D₀).dist n =
        (μW n).bind fun w' => (condDist b w').map fun y => encPair encBits encBits (w', y) := by
    intro b n
    have hDb : (if b then D₁ else D₀).dist n =
        ProbComp.eval (mkSamplerProg b (n, samplerAdv n)) := by
      cases b <;> rfl
    rw [hDb]
    have hinner : ∀ w' : List Bool,
        (BitString.uniformList (decSDCode.decode w').1.1).bind
          (fun r => PMF.pure (encPair encBits encBits
            (w', evalCircuitOutputs (if b then (decSDCode.decode w').2.2
              else (decSDCode.decode w').2.1) r))) =
        (condDist b w').map fun y => encPair encBits encBits (w', y) := fun w' => by
      dsimp only [condDist]
      rw [PMF.map_comp]
      rfl
    dsimp only [mkSamplerProg, μW]
    simp only [samplerAdv, decSamplerAdv.decode_enc, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, PMF.bind_bind, PMF.bind_map, hinner]
    ext z
    simp only [PMF.bind_apply]
    refine tsum_congr fun x => ?_
    change N.dist n x * _ = N.dist n x * _
    by_cases hx0 : N.dist n x = 0
    · simp [hx0]
    · have hx_le : x.length ≤ B n := hN_len n x hx0
      rw [hadvTable_get n x.length hx_le]
      rfl
  have hcond_inst : ∀ (inst : SDInstance) (b : Bool),
      condDist b (encSDInstance inst) =
        (if b then inst.right.outputDist interpretation
         else inst.left.outputDist interpretation).map List.ofFn := by
    intro inst b
    dsimp only [condDist]
    rw [decSDCode_encSDInstance]
    cases b <;>
      simp [Circuit.outputDist, BitString.uniformList, PMF.map_comp,
        Function.comp_def, evalCircuitOutputs_code]
  have htv_cond : ∀ inst : SDInstance,
      tvDist (condDist false (encSDInstance inst)) (condDist true (encSDInstance inst)) =
        inst.distance := fun inst => by
    rw [hcond_inst inst false, hcond_inst inst true]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [tvDist_map_of_leftInv (BitString.ofList inst.outputs)
      (fun a _ => BitString.ofList_ofFn a) (fun a _ => BitString.ofList_ofFn a),
      tvDist_eq_dist, SDInstance.distance]
  -- Step 4: Apply `owfExists_of_statFar_compIndist` with `Δ = 89 / 100` and `β = 3 / 4`.
  refine owfExists_of_statFar_compIndist D₀ D₁ (Δ := 89 / 100) (β := 3 / 4)
    (by norm_num) (by norm_num) ?_ ?_
  · -- Statistical farness: on `x ∈ L.no` (prob `≥ 9/10` under `N`), `w' = polRaw(w, n)` has
    -- distance `≥ 1 - (1/2)^(n+1)`.
    filter_upwards [hN_no, eventually_ge_atTop 7] with n hNn hn7
    let G : Set (List Bool) :=
      {w' | ∃ inst' : SDInstance, w' = encSDInstance inst' ∧
        1 - (1 / 2 : ℝ) ^ (n + 1) ≤ inst'.distance}
    have hμW_G : (9 / 10 : ℝ) ≤ ((μW n).toOuterMeasure G).toReal := by
      have hN_in : (9 / 10 : ℝ) ≤ ((N.dist n).toOuterMeasure L.no).toReal := by
        have hcomp := PMF.toOuterMeasure_toReal_add_compl (N.dist n) L.no
        linarith
      refine hN_in.trans ?_
      have hle_enn : (N.dist n).toOuterMeasure L.no ≤ (μW n).toOuterMeasure G := by
        dsimp only [μW]
        rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_bind_apply]
        refine tsum_le_tsum fun x => ?_
        by_cases hx : x ∈ L.no
        · simp only [Set.indicator_of_mem hx]
          have hsub : ((R.dist x.length x).map (fun w => polRaw (w, n))).support ⊆ G := by
            intro w' hw'
            rw [PMF.support_map] at hw'
            rcases hw' with ⟨w, hw, rfl⟩
            have hw_yes : w ∈ sdBitProblem.yes := (hR x.length).1 x ⟨hx, rfl⟩ w hw
            rcases hw_yes with ⟨inst, rfl, hgt⟩
            have hps := hpolRaw_spec inst n
            exact ⟨_, hps.1, hps.2.1 hgt.le⟩
          have hcompl0 : ((R.dist x.length x).map (fun w => polRaw (w, n))).toOuterMeasure
              Gᶜ = 0 := by
            rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
            intro w'
            by_cases h0 : ((R.dist x.length x).map (fun w => polRaw (w, n))) w' = 0
            · simp [Set.indicator, h0]
            · have hmem : w' ∈ G := hsub h0
              simp [Set.indicator, hmem]
          have h1 : ((R.dist x.length x).map (fun w => polRaw (w, n))).toOuterMeasure G = 1 := by
            have h := PMF.toOuterMeasure_toReal_add_compl
              ((R.dist x.length x).map (fun w => polRaw (w, n))) G
            rw [hcompl0, ENNReal.toReal_zero, add_zero] at h
            rw [← ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top _ _), h, ENNReal.ofReal_one]
          rw [h1, mul_one]
        · simp [Set.indicator_of_notMem hx]
      exact ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) hle_enn
    have hD0_eq := hD_dist false n
    have hD1_eq := hD_dist true n
    simp only [Bool.false_eq_true, ↓reduceIte] at hD0_eq hD1_eq
    rw [hD0_eq, hD1_eq]
    have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ 8 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hc_nn : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ (n + 1) := by
      linarith [show (1 / 2 : ℝ) ^ 8 = 1 / 256 by norm_num]
    have htag := tvDist_tagged_bind_ge (μW n) (condDist false) (condDist true) G
      (1 - (1 / 2 : ℝ) ^ (n + 1)) hc_nn fun w' _ ⟨inst', hw', hdist⟩ => by
        rw [hw', htv_cond inst']; exact hdist
    have hmul : (89 / 100 : ℝ) ≤ (9 / 10 : ℝ) * (1 - (1 / 2 : ℝ) ^ (n + 1)) := by
      have : (1 / 2 : ℝ) ^ 8 = 1 / 256 := by norm_num
      nlinarith
    exact hmul.trans ((mul_le_mul_of_nonneg_right hμW_G hc_nn).trans htag)
  · -- Computational indistinguishability (`≤ 3 / 4`) against every non-uniform PPT `T`.
    intro T
    -- Build distinguisher `A'` for `L` that tests `T` on a random branch `b ∈ Bool` whenever
    -- `x.length ≤ B n` (and outputs `false` otherwise).
    let decA'Adv := Decoder.pair Decoder.bits (Decoder.list Decoder.bits)
    let progA' : (ℕ × List Bool) × List Bool → ProbComp Bool := fun p => do
      let dec := decA'Adv.decode p.1.2
      let inRange := decide (p.2.length ≤ B p.1.1)
      let x' := if inRange then p.2 else []
      let rAdv := dec.2.getD x'.length []
      let w ← R.prog ((x'.length, rAdv), x')
      let w' := polRaw (w, p.1.1)
      let sd := decSDCode.decode w'
      let bitWord ← BitString.sampleList 1
      let b := bitWord.headD false
      let r ← BitString.sampleList sd.1.1
      let y := evalCircuitOutputs (if b then sd.2.2 else sd.2.1) r
      let g ← T.prog ((p.1.1, dec.1), encPair encBits encBits (w', y))
      return inRange && decide (g = b)
    have hpptA' : IsPPTOn (encPair (encPair encUnary encBits) encBits) encBool progA' := by
      let e0 := encPair (encPair encUnary encBits) encBits
      let e1 := encPair e0 encBits
      let e2 := encPair e1 encBits
      let e3 := encPair e2 encBits
      let e4 := encPair e3 encBool
      have hn0 : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1) e0 encUnary :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      have hx0 : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2) e0 encBits :=
        ComputableInPolyTime.snd _ _
      have hdec0 : ComputableInPolyTime
          (fun p : (ℕ × List Bool) × List Bool => decA'Adv.decode p.1.2) e0
          (encPair encBits (encList encBits)) :=
        decA'Adv.computableInPolyTime.comp
          ((ComputableInPolyTime.snd encUnary encBits).comp
            (ComputableInPolyTime.fst (encPair encUnary encBits) encBits))
      have hTadv0 : ComputableInPolyTime
          (fun p : (ℕ × List Bool) × List Bool => (decA'Adv.decode p.1.2).1) e0 encBits :=
        (ComputableInPolyTime.fst _ _).comp hdec0
      have htab0 : ComputableInPolyTime
          (fun p : (ℕ × List Bool) × List Bool => (decA'Adv.decode p.1.2).2) e0 (encList encBits) :=
        (ComputableInPolyTime.snd _ _).comp hdec0
      have hinR0 : ComputableInPolyTime
          (fun p : (ℕ × List Bool) × List Bool => decide (p.2.length ≤ B p.1.1)) e0 encBool :=
        ComputableInPolyTime.unary_le.comp
          ((ComputableInPolyTime.length_bits.comp hx0).prod (hB_poly.comp hn0))
      have hx'0 : ComputableInPolyTime
          (fun p : (ℕ × List Bool) × List Bool =>
            if decide (p.2.length ≤ B p.1.1) then p.2 else []) e0 encBits :=
        ComputableInPolyTime.ite' hinR0 hx0 (.const [])
      have hx'len0 : ComputableInPolyTime
          (fun p : (ℕ × List Bool) × List Bool =>
            (if decide (p.2.length ≤ B p.1.1) then p.2 else []).length) e0 encUnary :=
        ComputableInPolyTime.length_bits.comp hx'0
      have hrAdv0 : ComputableInPolyTime
          (fun p : (ℕ × List Bool) × List Bool =>
            (decA'Adv.decode p.1.2).2.getD
              (if decide (p.2.length ≤ B p.1.1) then p.2 else []).length []) e0 encBits :=
        ComputableInPolyTime.listGetDWithInput htab0 hx'len0 []
      have hstep1 : IsPPTOn e0 encBits (fun p =>
          let x' := if decide (p.2.length ≤ B p.1.1) then p.2 else []
          R.prog ((x'.length, (decA'Adv.decode p.1.2).2.getD x'.length []), x')) :=
        R.ppt.preprocess ((hx'len0.prod hrAdv0).prod hx'0)
      have hstep2 : IsPPTOn e1 encBits (fun _ => BitString.sampleList 1) :=
        isPPTOn_sampleList.preprocess (.const 1)
      have h21 : ComputableInPolyTime
          (fun q : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool => q.1) e2 e1 :=
        ComputableInPolyTime.fst _ _
      have h10 : ComputableInPolyTime
          (fun q : ((ℕ × List Bool) × List Bool) × List Bool => q.1) e1 e0 :=
        ComputableInPolyTime.fst _ _
      have hw1 : ComputableInPolyTime
          (fun q : ((ℕ × List Bool) × List Bool) × List Bool => q.2) e1 encBits :=
        ComputableInPolyTime.snd _ _
      have hw'2 : ComputableInPolyTime
          (fun q : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool =>
            polRaw (q.1.2, q.1.1.1.1)) e2 encBits :=
        hpolRaw_pt.comp ((hw1.comp h21).prod (hn0.comp (h10.comp h21)))
      have hsd2 := decSDCode.computableInPolyTime.comp hw'2
      have hinp2 : ComputableInPolyTime
          (fun q : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool =>
            (decSDCode.decode (polRaw (q.1.2, q.1.1.1.1))).1.1) e2 encUnary :=
        (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hsd2)
      have hstep3 : IsPPTOn e2 encBits
          (fun q => BitString.sampleList (decSDCode.decode (polRaw (q.1.2, q.1.1.1.1))).1.1) :=
        isPPTOn_sampleList.preprocess hinp2
      have h32 : ComputableInPolyTime
          (fun q : ((((ℕ × List Bool) × List Bool) × List Bool) × List Bool) × List Bool => q.1)
          e3 e2 := ComputableInPolyTime.fst _ _
      have hr3 : ComputableInPolyTime
          (fun q : ((((ℕ × List Bool) × List Bool) × List Bool) × List Bool) × List Bool => q.2)
          e3 encBits := ComputableInPolyTime.snd _ _
      have hb3 : ComputableInPolyTime
          (fun q : ((((ℕ × List Bool) × List Bool) × List Bool) × List Bool) × List Bool =>
            q.1.2.headD false) e3 encBool :=
        (ComputableInPolyTime.headD (encA := encBool) false).comp
          (ComputableInPolyTime.bitsToList.comp ((ComputableInPolyTime.snd _ _).comp h32))
      have hw'3 := hw'2.comp h32
      have hsd3 := hsd2.comp h32
      have hc0_3 : ComputableInPolyTime
          (fun q : ((((ℕ × List Bool) × List Bool) × List Bool) × List Bool) × List Bool =>
            (decSDCode.decode (polRaw (q.1.1.2, q.1.1.1.1.1))).2.1) e3 Boolean.encCode :=
        (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hsd3)
      have hc1_3 : ComputableInPolyTime
          (fun q : ((((ℕ × List Bool) × List Bool) × List Bool) × List Bool) × List Bool =>
            (decSDCode.decode (polRaw (q.1.1.2, q.1.1.1.1.1))).2.2) e3 Boolean.encCode :=
        (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hsd3)
      have hcode3 : ComputableInPolyTime
          (fun q : ((((ℕ × List Bool) × List Bool) × List Bool) × List Bool) × List Bool =>
            if q.1.2.headD false then (decSDCode.decode (polRaw (q.1.1.2, q.1.1.1.1.1))).2.2
            else (decSDCode.decode (polRaw (q.1.1.2, q.1.1.1.1.1))).2.1) e3 Boolean.encCode :=
        ComputableInPolyTime.ite' hb3 hc1_3 hc0_3
      have hy3 := computableInPolyTime_evalCircuitOutputs hcode3 hr3
      have hpair3 : ComputableInPolyTime
          (fun q : ((((ℕ × List Bool) × List Bool) × List Bool) × List Bool) × List Bool =>
            encPair encBits encBits (polRaw (q.1.1.2, q.1.1.1.1.1),
              evalCircuitOutputs (if q.1.2.headD false
                then (decSDCode.decode (polRaw (q.1.1.2, q.1.1.1.1.1))).2.2
                else (decSDCode.decode (polRaw (q.1.1.2, q.1.1.1.1.1))).2.1) q.2)) e3 encBits :=
        ComputableInPolyTime.of_enc_eq (hw'3.prod hy3) fun _ => rfl
      have h30 := h10.comp (h21.comp h32)
      have hstep4 : IsPPTOn e3 encBool (fun q =>
          T.prog ((q.1.1.1.1.1, (decA'Adv.decode q.1.1.1.1.2).1),
            encPair encBits encBits (polRaw (q.1.1.2, q.1.1.1.1.1),
              evalCircuitOutputs (if q.1.2.headD false
                then (decSDCode.decode (polRaw (q.1.1.2, q.1.1.1.1.1))).2.2
                else (decSDCode.decode (polRaw (q.1.1.2, q.1.1.1.1.1))).2.1) q.2))) :=
        T.ppt.preprocess (((hn0.comp h30).prod (hTadv0.comp h30)).prod hpair3)
      have h43 : ComputableInPolyTime
          (fun q : (((((ℕ × List Bool) × List Bool) × List Bool) × List Bool) × List Bool) × Bool =>
            q.1) e4 e3 := ComputableInPolyTime.fst _ _
      have hg4 : ComputableInPolyTime
          (fun q : (((((ℕ × List Bool) × List Bool) × List Bool) × List Bool) × List Bool) × Bool =>
            q.2) e4 encBool := ComputableInPolyTime.snd _ _
      have hout4 : ComputableInPolyTime
          (fun q : (((((ℕ × List Bool) × List Bool) × List Bool) × List Bool) × List Bool) × Bool =>
            decide (q.1.1.1.1.2.length ≤ B q.1.1.1.1.1.1) && decide (q.2 = q.1.1.2.headD false))
          e4 encBool :=
        ComputableInPolyTime.bool_and' (hinR0.comp (h30.comp h43))
          (ComputableInPolyTime.decide_eq' hg4 (hb3.comp h43))
      exact hstep1.bind_with (hstep2.bind_with (hstep3.bind_with (hstep4.bind_with hout4.isPPTOn)))
    let advA' (n : ℕ) : List Bool := encPair encBits (encList encBits) (T.advice n, advTable n)
    have hadvA'_poly : PolynomiallyBounded (fun n => (advA' n).length) := by
      have hlen : (fun n => (advA' n).length) =
          fun n => 2 * (T.advice n).length + 1 + (encList encBits (advTable n)).length := by
        funext n; simp [advA']
      rw [hlen]
      exact (((PolynomiallyBounded.const 2).mul T.advicePoly).add (.const 1)).add hadvTable_poly
    let A' : NonuniformDistinguisher := ⟨progA', advA', hpptA', hadvA'_poly⟩
    obtain ⟨Y, hY_yes, hA'_ind⟩ := hN_ind A'
    -- Helper computing the coin-flip winning probability for any fixed `w'`.
    have hcoin_win : ∀ (n : ℕ) (w' : List Bool),
        (((BitString.uniformList 1).bind fun bitWord =>
          let b := bitWord.headD false
          (condDist b w').bind fun y =>
            (T.dist n (encPair encBits encBits (w', y))).map fun g => decide (g = b)) true).toReal =
          (1 + (((condDist true w').bind fun y => T.dist n (encPair encBits encBits (w', y)))
              true).toReal -
            (((condDist false w').bind fun y => T.dist n (encPair encBits encBits (w', y)))
              true).toReal) / 2 := by
      intro n w'
      have h1 : ((BitString.uniformList 1).bind fun bitWord =>
          let b := bitWord.headD false
          (condDist b w').bind fun y =>
            (T.dist n (encPair encBits encBits (w', y))).map fun g => decide (g = b)) =
        (PMF.uniformOfFintype Bool).bind fun b =>
          ((condDist b w').bind fun y => T.dist n (encPair encBits encBits (w', y))).map
            fun g => decide (g = b) := by
        rw [← uniformList_one_map_headD, PMF.bind_map]
        refine congrArg (PMF.bind (BitString.uniformList 1)) (funext fun bitWord => ?_)
        simp [PMF.map_bind]
      rw [h1, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
        ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
          (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul]
      have hunif : (PMF.uniformOfFintype Bool true).toReal = 1 / 2 ∧
          (PMF.uniformOfFintype Bool false).toReal = 1 / 2 := by
        simp [PMF.uniformOfFintype_apply]
      have htrue_map : ∀ p : PMF Bool, ((p.map fun g => decide (g = true)) true).toReal =
          (p true).toReal := fun p => by
        rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simp
      have hfalse_map : ∀ p : PMF Bool, ((p.map fun g => decide (g = false)) true).toReal =
          1 - (p true).toReal := fun p => by
        have hsum : (p true).toReal + (p false).toReal = 1 := by
          have h := congrArg ENNReal.toReal p.tsum_coe
          rwa [tsum_fintype, Fintype.sum_bool,
            ENNReal.toReal_add (p.apply_ne_top _) (p.apply_ne_top _), ENNReal.toReal_one] at h
        have hmap : ((p.map fun g => decide (g = false)) true).toReal = (p false).toReal := by
          rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simp
        linarith
      rw [hunif.1, hunif.2, htrue_map, hfalse_map]
      ring
    -- Helper evaluating `A'.dist n x` for `x.length ≤ B n` and `B n < x.length`.
    have hA'_inRange : ∀ (n : ℕ) (x : List Bool), x.length ≤ B n →
        A'.dist n x =
          ((R.dist x.length x).map fun w => polRaw (w, n)).bind fun w' =>
            (BitString.uniformList 1).bind fun bitWord =>
              let b := bitWord.headD false
              (condDist b w').bind fun y =>
                (T.dist n (encPair encBits encBits (w', y))).map fun g => decide (g = b) := by
      intro n x hx
      simp only [A', NonuniformPPT.dist_eq_eval, progA', advA', condDist]
      simp only [decA'Adv.decode_enc, hx, decide_true, ↓reduceIte, Bool.true_and,
        hadvTable_get n x.length hx, ProbComp.eval_bind, ProbComp.eval_pure,
        BitString.eval_sampleList, PMF.bind_map]
      rfl
    have hA'_outRange : ∀ (n : ℕ) (x : List Bool), B n < x.length →
        (A'.dist n x true).toReal = 0 := by
      intro n x hx
      have hfalse : ¬ x.length ≤ B n := by omega
      have hzero : A'.dist n x true = 0 := by
        simp only [A', NonuniformPPT.dist_eq_eval, progA', advA']
        simp only [decA'Adv.decode_enc, hfalse, decide_false, ↓reduceIte, Bool.false_and,
          ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_apply, PMF.pure_apply,
          Bool.true_eq_false, mul_zero, tsum_zero]
      simp [hzero]
    filter_upwards [hY_yes, hA'_ind, eventually_ge_atTop 4] with n hYn hA'n hn4
    -- Exact formula for `Pr[A'(N) = true]`.
    have hN_win : (((N.dist n).bind (A'.dist n)) true).toReal =
        (1 + (((D₁.dist n).bind (T.dist n)) true).toReal -
          (((D₀.dist n).bind (T.dist n)) true).toReal) / 2 := by
      have hbind_eq : (N.dist n).bind (A'.dist n) =
          (μW n).bind fun w' => (BitString.uniformList 1).bind fun bitWord =>
            let b := bitWord.headD false
            (condDist b w').bind fun y =>
              (T.dist n (encPair encBits encBits (w', y))).map fun g => decide (g = b) := by
        dsimp only [μW]
        rw [PMF.bind_bind]
        ext b
        simp only [PMF.bind_apply]
        refine tsum_congr fun x => ?_
        by_cases hx0 : N.dist n x = 0
        · simp [hx0]
        · rw [hA'_inRange n x (hN_len n x hx0)]
          rfl
      have havg : ((N.dist n).bind (A'.dist n)) =
          (PMF.uniformOfFintype Bool).bind fun b =>
            (((if b then D₁ else D₀).dist n).bind (T.dist n)).map fun g => decide (g = b) := by
        rw [hbind_eq]
        have hswap : ((μW n).bind fun w' => (BitString.uniformList 1).bind fun bitWord =>
            let b := bitWord.headD false
            (condDist b w').bind fun y =>
              (T.dist n (encPair encBits encBits (w', y))).map fun g => decide (g = b)) =
          (BitString.uniformList 1).bind fun bitWord =>
            let b := bitWord.headD false
            (μW n).bind fun w' => (condDist b w').bind fun y =>
              (T.dist n (encPair encBits encBits (w', y))).map fun g => decide (g = b) :=
          PMF.bind_comm _ _ _
        rw [hswap, ← uniformList_one_map_headD, PMF.bind_map]
        refine congrArg (PMF.bind (BitString.uniformList 1)) (funext fun bitWord => ?_)
        dsimp only [Function.comp_def]
        rw [hD_dist (bitWord.headD false) n]
        simp [PMF.map_bind, PMF.bind_bind, PMF.bind_map]
      rw [havg, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
        ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
          (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul]
      have hunif : (PMF.uniformOfFintype Bool true).toReal = 1 / 2 ∧
          (PMF.uniformOfFintype Bool false).toReal = 1 / 2 := by
        simp [PMF.uniformOfFintype_apply]
      have htrue_map : ∀ p : PMF Bool, ((p.map fun g => decide (g = true)) true).toReal =
          (p true).toReal := fun p => by
        rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simp
      have hfalse_map : ∀ p : PMF Bool, ((p.map fun g => decide (g = false)) true).toReal =
          1 - (p true).toReal := fun p => by
        have hsum : (p true).toReal + (p false).toReal = 1 := by
          have h := congrArg ENNReal.toReal p.tsum_coe
          rwa [tsum_fintype, Fintype.sum_bool,
            ENNReal.toReal_add (p.apply_ne_top _) (p.apply_ne_top _), ENNReal.toReal_one] at h
        have hmap : ((p.map fun g => decide (g = false)) true).toReal = (p false).toReal := by
          rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simp
        linarith
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [hunif.1, hunif.2, htrue_map, hfalse_map]
      ring
    -- Upper bound on `Pr[A'(x) = true]` for every `x ∈ L.yes`.
    have hY_pt : ∀ x ∈ L.yes, (A'.dist n x true).toReal ≤ (1 + (1 / 2 : ℝ) ^ (n + 1)) / 2 := by
      intro x hx
      by_cases hlen : x.length ≤ B n
      · rw [hA'_inRange n x hlen]
        let Q := (R.dist x.length x).map fun w => polRaw (w, n)
        have hbound_enn : (Q.bind fun w' => (BitString.uniformList 1).bind fun bitWord =>
            let b := bitWord.headD false
            (condDist b w').bind fun y =>
              (T.dist n (encPair encBits encBits (w', y))).map fun g => decide (g = b)) true ≤
            ENNReal.ofReal ((1 + (1 / 2 : ℝ) ^ (n + 1)) / 2) := by
          rw [PMF.bind_apply]
          calc ∑' w', Q w' * ((BitString.uniformList 1).bind fun bitWord =>
                  let b := bitWord.headD false
                  (condDist b w').bind fun y =>
                    (T.dist n (encPair encBits encBits (w', y))).map fun g => decide (g = b)) true
              ≤ ∑' w', Q w' * ENNReal.ofReal ((1 + (1 / 2 : ℝ) ^ (n + 1)) / 2) := by
                refine tsum_le_tsum fun w' => ?_
                by_cases hw0 : Q w' = 0
                · simp [hw0]
                · refine mul_le_mul_of_nonneg_left ?_ zero_le
                  have hw0' : w' ∈ Q.support := hw0
                  dsimp only [Q] at hw0'
                  rw [PMF.support_map] at hw0'
                  rcases hw0' with ⟨w, hw, rfl⟩
                  have hw_no : w ∈ sdBitProblem.no := (hR x.length).2 x ⟨hx, rfl⟩ w hw
                  rcases hw_no with ⟨inst, rfl, hlt⟩
                  have hps := hpolRaw_spec inst n
                  have htv_small : tvDist (condDist false (polRaw (encSDInstance inst, n)))
                      (condDist true (polRaw (encSDInstance inst, n))) ≤ (1 / 2 : ℝ) ^ (n + 1) := by
                    rw [hps.1, htv_cond]
                    exact hps.2.2 hlt.le
                  have hdiff :
                      |(((condDist true (polRaw (encSDInstance inst, n))).bind fun y =>
                          T.dist n (encPair encBits encBits
                            (polRaw (encSDInstance inst, n), y))) true).toReal -
                       (((condDist false (polRaw (encSDInstance inst, n))).bind fun y =>
                          T.dist n (encPair encBits encBits
                            (polRaw (encSDInstance inst, n), y))) true).toReal| ≤
                        (1 / 2 : ℝ) ^ (n + 1) := by
                    rw [← tvDist_bool, tvDist_comm]
                    exact (tvDist_bind_left_le _ _ _).trans htv_small
                  have hle_r : (((BitString.uniformList 1).bind fun bitWord =>
                      let b := bitWord.headD false
                      (condDist b (polRaw (encSDInstance inst, n))).bind fun y =>
                        (T.dist n (encPair encBits encBits
                          (polRaw (encSDInstance inst, n), y))).map fun g => decide (g = b))
                      true).toReal ≤ (1 + (1 / 2 : ℝ) ^ (n + 1)) / 2 := by
                    rw [hcoin_win n _]
                    linarith [(abs_le.mp hdiff).2]
                  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
                  exact ENNReal.ofReal_le_ofReal hle_r
            _ = (∑' w', Q w') * ENNReal.ofReal ((1 + (1 / 2 : ℝ) ^ (n + 1)) / 2) :=
                ENNReal.tsum_mul_right
            _ = ENNReal.ofReal ((1 + (1 / 2 : ℝ) ^ (n + 1)) / 2) := by rw [Q.tsum_coe, one_mul]
        exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbound_enn
      · rw [hA'_outRange n x (by omega)]
        positivity
    -- Average over `Y n` (`Pr[Y n ∉ L.yes] ≤ 1/10`).
    have hY_win : (((Y n).bind (A'.dist n)) true).toReal ≤ 575 / 1000 := by
      let c : ℝ := (1 + (1 / 2 : ℝ) ^ (n + 1)) / 2
      have hc_nn : 0 ≤ c := by positivity
      have hle_enn : ((Y n).bind (A'.dist n)) true ≤
          (Y n).toOuterMeasure L.yesᶜ + (Y n).toOuterMeasure L.yes * ENNReal.ofReal c := by
        rw [PMF.bind_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply,
          ← ENNReal.tsum_mul_right, ← tsum_add]
        refine tsum_le_tsum fun x => ?_
        by_cases hx : x ∈ L.yes
        · simp only [Set.indicator_of_mem hx,
          Set.indicator_of_notMem (show x ∉ L.yesᶜ from fun h => h hx),
            zero_add]
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
          exact ENNReal.ofReal_le_ofReal (hY_pt x hx)
        · simp only [Set.indicator_of_notMem hx, Set.indicator_of_mem (show x ∈ L.yesᶜ from hx),
            zero_mul, add_zero]
          exact mul_le_of_le_one_right zero_le (PMF.coe_le_one _ _)
      have htr := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top _ _,
          ENNReal.mul_ne_top (PMF.toOuterMeasure_ne_top _ _) ENNReal.ofReal_ne_top⟩) hle_enn
      rw [ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _)
        (ENNReal.mul_ne_top (PMF.toOuterMeasure_ne_top _ _) ENNReal.ofReal_ne_top),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nn] at htr
      have hcomp := PMF.toOuterMeasure_toReal_add_compl (Y n) L.yes
      have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ 5 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have hc_le : c ≤ 33 / 64 := by
        dsimp only [c]
        have : (1 / 2 : ℝ) ^ 5 = 1 / 32 := by norm_num
        linarith
      have hY_nn : 0 ≤ ((Y n).toOuterMeasure L.yes).toReal := ENNReal.toReal_nonneg
      have hY_c_nn : 0 ≤ ((Y n).toOuterMeasure L.yesᶜ).toReal := ENNReal.toReal_nonneg
      nlinarith
    linarith [(abs_le.mp hA'n).2]

/-! ### Corollary 17: Worst-case hard problem in `SZK` implies auxiliary-input OWFs -/

/-- **Ostrovsky–Wigderson (1993)**: Any worst-case hard promise problem in `SZK` implies the
existence of auxiliary-input one-way functions. -/
theorem auxInputOWFExists_of_inSZK_worstCaseHard {L : BitPromiseProblem}
    (hszk : InSZK L) (hL : WorstCaseHard L) : AuxInputOWFExists := by
  classical
  rcases hszk with ⟨R, hR⟩
  obtain ⟨mPol, bPol, polRaw, _, hpolRaw_pt, hpolRaw_spec⟩ := exists_polarizeRaw
  -- Step 1: Derandomize the perfect reduction `R` using the empty coin tape `[]`.
  obtain ⟨_, _, evR, hevR, hsuppR, _⟩ := R.ppt.exists_total_seeded_evaluator
  let detEval : (ℕ × List Bool) × List Bool → List Bool :=
    fun p => polRaw (evR p [], p.1.1)
  have hdetEval_pt : ComputableInPolyTime detEval
      (encPair (encPair encUnary encBits) encBits) encBits := by
    let e0 := encPair (encPair encUnary encBits) encBits
    have hn : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1) e0 encUnary :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    exact hpolRaw_pt.comp ((hevR.comp (ComputableInPolyTime.id'.prod (.const []))).prod hn)
  let detRed : NonuniformPolyTime (List Bool) (List Bool) encBits encBits :=
    ⟨detEval, R.advice, hdetEval_pt, R.advicePoly⟩
  obtain ⟨auxBound, hAuxBound_pt, hauxLen⟩ := exists_output_length_bound detRed
  -- Also bound the input-arity field `(decSDCode.decode z).1.1` by `auxBound n` (since `n` is
  -- encoded in unary inside `encSDInstance`).
  have hinp_le_len : ∀ inst : SDInstance, inst.inputs ≤ (encSDInstance inst).length :=
    fun inst => by
    simp only [encSDInstance_apply, length_encPair, encUnary_apply, List.length_replicate]
    omega
  -- Step 2: Uniform poly-time seeded samplers `s₀, s₁ ((n, z), r)` evaluating `c₀` / `c₁` on
  -- `r.take inpLen`.
  let s₀ : (ℕ × List Bool) × List Bool → List Bool := fun p =>
    let sd := decSDCode.decode p.1.2
    evalCircuitOutputs sd.2.1 (p.2.take sd.1.1)
  let s₁ : (ℕ × List Bool) × List Bool → List Bool := fun p =>
    let sd := decSDCode.decode p.1.2
    evalCircuitOutputs sd.2.2 (p.2.take sd.1.1)
  have hs₀_pt : ComputableInPolyTime s₀ (encPair (encPair encUnary encBits) encBits) encBits := by
    let e0 := encPair (encPair encUnary encBits) encBits
    have hz : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.2) e0 encBits :=
      (ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.fst _ _)
    have hr : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2) e0 encBits :=
      ComputableInPolyTime.snd _ _
    have hsd := decSDCode.computableInPolyTime.comp hz
    have hinp : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool =>
        (decSDCode.decode p.1.2).1.1) e0 encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hsd)
    have hc₀ : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool =>
        (decSDCode.decode p.1.2).2.1) e0 Boolean.encCode :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hsd)
    exact computableInPolyTime_evalCircuitOutputs hc₀
      (ComputableInPolyTime.bitsTakeWithInput hr hinp)
  have hs₁_pt : ComputableInPolyTime s₁ (encPair (encPair encUnary encBits) encBits) encBits := by
    let e0 := encPair (encPair encUnary encBits) encBits
    have hz : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.2) e0 encBits :=
      (ComputableInPolyTime.snd encUnary encBits).comp (ComputableInPolyTime.fst _ _)
    have hr : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2) e0 encBits :=
      ComputableInPolyTime.snd _ _
    have hsd := decSDCode.computableInPolyTime.comp hz
    have hinp : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool =>
        (decSDCode.decode p.1.2).1.1) e0 encUnary :=
      (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hsd)
    have hc₁ : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool =>
        (decSDCode.decode p.1.2).2.2) e0 Boolean.encCode :=
      (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hsd)
    exact computableInPolyTime_evalCircuitOutputs hc₁
      (ComputableInPolyTime.bitsTakeWithInput hr hinp)
  -- Helper showing `s₀, s₁` realize the exact circuit distributions of `inst'` when
  -- `inst'.inputs ≤ auxBound n`.
  have hs_law : ∀ (n : ℕ) (inst' : SDInstance), inst'.inputs ≤ auxBound n →
      (BitString.uniformList (auxBound n)).map (fun r => s₀ ((n, encSDInstance inst'), r)) =
        (inst'.left.outputDist interpretation).map List.ofFn ∧
      (BitString.uniformList (auxBound n)).map (fun r => s₁ ((n, encSDInstance inst'), r)) =
        (inst'.right.outputDist interpretation).map List.ofFn := by
    intro n inst' hle
    have htake : (BitString.uniformList (auxBound n)).map (List.take inst'.inputs) =
        BitString.uniformList inst'.inputs := BitString.uniformList_take hle
    constructor
    · have h1 : (fun r => s₀ ((n, encSDInstance inst'), r)) =
          (fun u => evalCircuitOutputs inst'.left.code u) ∘ List.take inst'.inputs := by
        funext r; simp only [s₀, decSDCode_encSDInstance, Function.comp_apply]
      rw [h1, ← PMF.map_comp, htake, BitString.uniformList, Circuit.outputDist,
        PMF.map_comp, PMF.map_comp]
      exact congrArg (fun g => PMF.map g _) (funext fun r => evalCircuitOutputs_code inst'.left r)
    · have h1 : (fun r => s₁ ((n, encSDInstance inst'), r)) =
          (fun u => evalCircuitOutputs inst'.right.code u) ∘ List.take inst'.inputs := by
        funext r; simp only [s₁, decSDCode_encSDInstance, Function.comp_apply]
      rw [h1, ← PMF.map_comp, htake, BitString.uniformList, Circuit.outputDist,
        PMF.map_comp, PMF.map_comp]
      exact congrArg (fun g => PMF.map g _) (funext fun r => evalCircuitOutputs_code inst'.right r)
  have htv_inst' : ∀ (n : ℕ) (inst' : SDInstance), inst'.inputs ≤ auxBound n →
      tvDist ((BitString.uniformList (auxBound n)).map fun r => s₀ ((n, encSDInstance inst'), r))
        ((BitString.uniformList (auxBound n)).map fun r => s₁ ((n, encSDInstance inst'), r)) =
        inst'.distance := by
    intro n inst' hle
    rw [(hs_law n inst' hle).1, (hs_law n inst' hle).2,
      tvDist_map_of_leftInv (BitString.ofList inst'.outputs)
        (fun a _ => BitString.ofList_ofFn a) (fun a _ => BitString.ofList_ofFn a),
      tvDist_eq_dist, SDInstance.distance]
  -- Support lemma for `detRed.run n x` on `yesSlice L n` and `noSlice L n`.
  have hdet_spec : ∀ᶠ n in atTop,
      (∀ x ∈ yesSlice L n, ∃ inst' : SDInstance,
        detRed.run n x = encSDInstance inst' ∧ inst'.inputs ≤ auxBound n ∧
        1 - (1 / 2 : ℝ) ^ (n + 1) ≤ inst'.distance) ∧
      (∀ x ∈ noSlice L n, ∃ inst' : SDInstance,
        detRed.run n x = encSDInstance inst' ∧ inst'.inputs ≤ auxBound n ∧
        inst'.distance ≤ (1 / 2 : ℝ) ^ (n + 1)) := by
    have hsupp_zero : ∀ {μ : PMF (List Bool)} {A : Set (List Bool)},
        (μ.toOuterMeasure Aᶜ).toReal ≤ 0 → ∀ w ∈ μ.support, w ∈ A := by
      intro μ A h0 w hw
      by_contra hnot
      have hpos : 0 < (μ w).toReal :=
        ENNReal.toReal_pos ((PMF.mem_support_iff _ _).mp hw) (PMF.apply_ne_top _ _)
      have hle : (μ w).toReal ≤ (μ.toOuterMeasure Aᶜ).toReal := by
        refine ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) ?_
        rw [PMF.toOuterMeasure_apply]
        have := le_tsum (Aᶜ.indicator μ) w
        simpa [Set.indicator, hnot] using this
      linarith
    filter_upwards [hR] with n ⟨hY, hN⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have hw_mem : evR ((n, R.advice n), x) [] ∈ sdBitProblem.yes :=
        hsupp_zero (hY x hx) _ (hsuppR ((n, R.advice n), x) [])
      rcases hw_mem with ⟨inst, heq, hgt⟩
      have hps := hpolRaw_spec inst n
      let inst' := inst.polarize (mPol * (Nat.log 2 (n + 1) + 1) - 1)
        (2 ^ (bPol * (Nat.log 2 (n + 1) + 1))) n
      have hrun : detRed.run n x = encSDInstance inst' := by
        change polRaw (evR ((n, R.advice n), x) [], n) = _
        rw [← heq]
        exact hps.1
      refine ⟨inst', hrun, (hinp_le_len inst').trans (hrun ▸ hauxLen n x hx.2), hps.2.1 hgt.le⟩
    · have hw_mem : evR ((n, R.advice n), x) [] ∈ sdBitProblem.no :=
        hsupp_zero (hN x hx) _ (hsuppR ((n, R.advice n), x) [])
      rcases hw_mem with ⟨inst, heq, hlt⟩
      have hps := hpolRaw_spec inst n
      let inst' := inst.polarize (mPol * (Nat.log 2 (n + 1) + 1) - 1)
        (2 ^ (bPol * (Nat.log 2 (n + 1) + 1))) n
      have hrun : detRed.run n x = encSDInstance inst' := by
        change polRaw (evR ((n, R.advice n), x) [], n) = _
        rw [← heq]
        exact hps.1
      refine ⟨inst', hrun, (hinp_le_len inst').trans (hrun ▸ hauxLen n x hx.2), hps.2.2 hlt.le⟩
  -- Step 3: Apply `auxInputOWFExists_of_statFar_compIndist` on `S n = detRed.run n '' yesSlice L
  -- n`.
  let S (n : ℕ) : Set (List Bool) := {z | ∃ x ∈ yesSlice L n, z = detRed.run n x}
  have hS_len : ∀ n, ∀ z ∈ S n, z.length ≤ auxBound n := by
    rintro n z ⟨x, hx, rfl⟩
    exact hauxLen n x hx.2
  have hS_ne : ∀ᶠ n in atTop, (S n).Nonempty := by
    filter_upwards [hL.eventually_nonempty_slices.1] with n ⟨x, hx⟩
    exact ⟨detRed.run n x, x, hx, rfl⟩
  refine auxInputOWFExists_of_statFar_compIndist hAuxBound_pt hAuxBound_pt hs₀_pt hs₁_pt S hS_len
    hS_ne (Δ := 9 / 10) (β := 1 / 2) (by norm_num) (by norm_num) ?_ ?_
  · filter_upwards [hdet_spec, eventually_ge_atTop 4] with n ⟨hY, _⟩ hn4 z ⟨x, hx, hz⟩
    subst hz
    obtain ⟨inst', hrun, hinp, hdist⟩ := hY x hx
    rw [hrun, htv_inst' n inst' hinp]
    have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ 5 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have : (1 / 2 : ℝ) ^ 5 = 1 / 32 := by norm_num
    linarith
  · -- Indistinguishability (`≤ 1 / 2` on some `z ∈ S n`) via worst-case hardness of `L`.
    intro T
    by_contra hnot
    have hfreq : ∃ᶠ n in atTop, ∀ z ∈ S n,
        (1 / 2 : ℝ) <
          (((BitString.uniformList (auxBound n)).map fun r => s₁ ((n, z), r)).bind
              (fun y => T.dist n (z, y)) true).toReal -
            (((BitString.uniformList (auxBound n)).map fun r => s₀ ((n, z), r)).bind
              (fun y => T.dist n (z, y)) true).toReal := by
      refine (Filter.not_eventually.mp hnot).mono fun n hn => ?_
      push Not at hn
      exact hn
    -- Build non-uniform PPT distinguisher `A_dist` on `(n, z)` flipping `b ← uniform Bool`.
    let progA : (ℕ × List Bool) × List Bool → ProbComp Bool := fun p => do
      let bitWord ← BitString.sampleList 1
      let b := bitWord.headD false
      let r ← BitString.sampleList (auxBound p.1.1)
      let y := if b then s₁ ((p.1.1, p.2), r) else s₀ ((p.1.1, p.2), r)
      let g ← T.prog ((p.1.1, p.1.2), (p.2, y))
      return decide (g = b)
    have hpptA : IsPPTOn (encPair (encPair encUnary encBits) encBits) encBool progA := by
      let e0 := encPair (encPair encUnary encBits) encBits
      let e1 := encPair e0 encBits
      let e2 := encPair e1 encBits
      let e3 := encPair e2 encBool
      have hn0 : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1) e0 encUnary :=
        (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
      have hTadv0 : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.2)
          e0 encBits := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
      have hz0 : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2) e0 encBits :=
        ComputableInPolyTime.snd _ _
      have hstep1 : IsPPTOn e0 encBits (fun _ => BitString.sampleList 1) :=
        isPPTOn_sampleList.preprocess (.const 1)
      have h10 : ComputableInPolyTime (fun q : ((ℕ × List Bool) × List Bool) × List Bool => q.1)
          e1 e0 := ComputableInPolyTime.fst _ _
      have hstep2 : IsPPTOn e1 encBits (fun q => BitString.sampleList (auxBound q.1.1.1)) :=
        isPPTOn_sampleList.preprocess (hAuxBound_pt.comp (hn0.comp h10))
      have h21 : ComputableInPolyTime
          (fun q : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool => q.1) e2 e1 :=
        ComputableInPolyTime.fst _ _
      have hr2 : ComputableInPolyTime
          (fun q : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool => q.2) e2 encBits :=
        ComputableInPolyTime.snd _ _
      have hb2 : ComputableInPolyTime
          (fun q : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool => q.1.2.headD false)
          e2 encBool :=
        (ComputableInPolyTime.headD (encA := encBool) false).comp
          (ComputableInPolyTime.bitsToList.comp ((ComputableInPolyTime.snd _ _).comp h21))
      have h20 := h10.comp h21
      have hy2 : ComputableInPolyTime
          (fun q : (((ℕ × List Bool) × List Bool) × List Bool) × List Bool =>
            if q.1.2.headD false then s₁ ((q.1.1.1.1, q.1.1.2), q.2)
            else s₀ ((q.1.1.1.1, q.1.1.2), q.2)) e2 encBits :=
        ComputableInPolyTime.ite' hb2
          (hs₁_pt.comp (((hn0.comp h20).prod (hz0.comp h20)).prod hr2))
          (hs₀_pt.comp (((hn0.comp h20).prod (hz0.comp h20)).prod hr2))
      have hstep3 : IsPPTOn e2 encBool (fun q =>
          T.prog ((q.1.1.1.1, q.1.1.1.2), (q.1.1.2,
            if q.1.2.headD false then s₁ ((q.1.1.1.1, q.1.1.2), q.2)
            else s₀ ((q.1.1.1.1, q.1.1.2), q.2)))) :=
        T.ppt.preprocess (((hn0.comp h20).prod (hTadv0.comp h20)).prod ((hz0.comp h20).prod hy2))
      have h32 : ComputableInPolyTime
          (fun q : ((((ℕ × List Bool) × List Bool) × List Bool) × List Bool) × Bool => q.1)
          e3 e2 := ComputableInPolyTime.fst _ _
      have hout3 : ComputableInPolyTime
          (fun q : ((((ℕ × List Bool) × List Bool) × List Bool) × List Bool) × Bool =>
            decide (q.2 = q.1.1.2.headD false)) e3 encBool :=
        ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _) (hb2.comp h32)
      exact hstep1.bind_with (hstep2.bind_with (hstep3.bind_with hout3.isPPTOn))
    let A_dist : NonuniformDistinguisher := ⟨progA, T.advice, hpptA, T.advicePoly⟩
    have hA_val : ∀ (n : ℕ) (z : List Bool),
        (A_dist.dist n z true).toReal =
          (1 + (((BitString.uniformList (auxBound n)).map fun r => s₁ ((n, z), r)).bind
              (fun y => T.dist n (z, y)) true).toReal -
            (((BitString.uniformList (auxBound n)).map fun r => s₀ ((n, z), r)).bind
              (fun y => T.dist n (z, y)) true).toReal) / 2 := by
      intro n z
      have h1 : A_dist.dist n z =
          (PMF.uniformOfFintype Bool).bind fun b =>
            (((BitString.uniformList (auxBound n)).map fun r =>
                if b then s₁ ((n, z), r) else s₀ ((n, z), r)).bind
              fun y => T.dist n (z, y)).map fun g => decide (g = b) := by
        simp only [A_dist, NonuniformPPT.dist_eq_eval, progA]
        simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList]
        rw [← uniformList_one_map_headD, PMF.bind_map]
        refine congrArg (PMF.bind (BitString.uniformList 1)) (funext fun bitWord => ?_)
        dsimp only [Function.comp_def]
        simp only [PMF.map_bind, PMF.bind_map]
        rfl
      rw [h1, PMF.bind_apply, tsum_fintype, Fintype.sum_bool,
        ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
          (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_mul]
      have hunif : (PMF.uniformOfFintype Bool true).toReal = 1 / 2 ∧
          (PMF.uniformOfFintype Bool false).toReal = 1 / 2 := by
        simp [PMF.uniformOfFintype_apply]
      have htrue_map : ∀ p : PMF Bool, ((p.map fun g => decide (g = true)) true).toReal =
          (p true).toReal := fun p => by
        rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simp
      have hfalse_map : ∀ p : PMF Bool, ((p.map fun g => decide (g = false)) true).toReal =
          1 - (p true).toReal := fun p => by
        have hsum : (p true).toReal + (p false).toReal = 1 := by
          have h := congrArg ENNReal.toReal p.tsum_coe
          rwa [tsum_fintype, Fintype.sum_bool,
            ENNReal.toReal_add (p.apply_ne_top _) (p.apply_ne_top _), ENNReal.toReal_one] at h
        have hmap : ((p.map fun g => decide (g = false)) true).toReal = (p false).toReal := by
          rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simp
        linarith
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [hunif.1, hunif.2, htrue_map, hfalse_map]
      ring
    -- Apply `not_worstCaseHard_of_frequent_distinguish_gap` to contradict `hL`.
    refine not_worstCaseHard_of_frequent_distinguish_gap detRed.toPPT A_dist (fun _ => 1000)
      (.const 1000) (fun _ => 1 / 2) (fun _ => 1 / 16) (fun _ => 1 / 4) (fun _ => 1 / 16)
      (fun _ => by norm_num) ?_ ?_ hL
    · refine Eventually.of_forall fun _ => ?_
      have hexp : Real.exp (-2 * (1000 : ℝ) * (1 / 16 : ℝ) ^ 2) ≤ Real.exp (-4) :=
        Real.exp_le_exp.mpr (by norm_num)
      have he4 : Real.exp (-4) < 1 / 6 := by
        rw [Real.exp_neg]
        have h1 : (6 : ℝ) < Real.exp 4 := by
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have hpow : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
          rw [← Real.exp_nat_mul] at hpow
          norm_num at hpow
          linarith
        exact (inv_lt_comm₀ (Real.exp_pos 4) (by norm_num)).mpr (by simpa using h1)
      linarith
    · refine ((hfreq.and_eventually hdet_spec).and_eventually (eventually_ge_atTop 4)).mono ?_
      rintro n ⟨⟨hadv_yes, hY_det, hN_det⟩, hn4⟩
      refine ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num, by norm_num⟩,
        fun x hx => ?_, fun x hx => ?_⟩
      · rw [NonuniformPolyTime.toPPT_dist, PMF.pure_bind, hA_val]
        obtain ⟨inst', hrun, hinp, hdist⟩ := hN_det x hx
        have hdiff :
            |(((BitString.uniformList (auxBound n)).map fun r => s₁ ((n, detRed.run n x), r)).bind
                (fun y => T.dist n (detRed.run n x, y)) true).toReal -
             (((BitString.uniformList (auxBound n)).map fun r => s₀ ((n, detRed.run n x), r)).bind
                (fun y => T.dist n (detRed.run n x, y)) true).toReal| ≤
              (1 / 2 : ℝ) ^ (n + 1) := by
          rw [← tvDist_bool, tvDist_comm]
          refine (tvDist_bind_left_le _ _ _).trans ?_
          rw [hrun, htv_inst' n inst' hinp]
          exact hdist
        have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ 5 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        have h32 : (1 / 2 : ℝ) ^ 5 = 1 / 32 := by norm_num
        rw [show (1 + (((BitString.uniformList (auxBound n)).map fun r =>
              s₁ ((n, detRed.run n x), r)).bind (fun y => T.dist n (detRed.run n x,
                y)) true).toReal -
            (((BitString.uniformList (auxBound n)).map fun r =>
              s₀ ((n, detRed.run n x), r)).bind (fun y => T.dist n (detRed.run n x,
                y)) true).toReal) / 2 -
            1 / 2 =
            ((((BitString.uniformList (auxBound n)).map fun r =>
              s₁ ((n, detRed.run n x), r)).bind (fun y => T.dist n (detRed.run n x,
                y)) true).toReal -
            (((BitString.uniformList (auxBound n)).map fun r =>
              s₀ ((n, detRed.run n x), r)).bind (fun y => T.dist n (detRed.run n x,
                y)) true).toReal) / 2 by ring]
        rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        linarith
      · rw [NonuniformPolyTime.toPPT_dist, PMF.pure_bind, hA_val]
        have hgt := hadv_yes (detRed.run n x) ⟨x, hx, rfl⟩
        rw [show (1 + (((BitString.uniformList (auxBound n)).map fun r =>
              s₁ ((n, detRed.run n x), r)).bind (fun y => T.dist n (detRed.run n x,
                y)) true).toReal -
            (((BitString.uniformList (auxBound n)).map fun r =>
              s₀ ((n, detRed.run n x), r)).bind (fun y => T.dist n (detRed.run n x,
                y)) true).toReal) / 2 -
            1 / 2 =
            ((((BitString.uniformList (auxBound n)).map fun r =>
              s₁ ((n, detRed.run n x), r)).bind (fun y => T.dist n (detRed.run n x,
                y)) true).toReal -
            (((BitString.uniformList (auxBound n)).map fun r =>
              s₀ ((n, detRed.run n x), r)).bind (fun y => T.dist n (detRed.run n x,
                y)) true).toReal) / 2 by ring]
        rw [abs_of_pos (by linarith)]
        linarith

/-- **Corollary 17**: If `L` is worst-case hard and admits a one-sided average-case Karp reduction
to any problem `L'`, then auxiliary-input one-way functions exist. -/
theorem corollary17 {L L' : BitPromiseProblem} (hL : WorstCaseHard L)
    (hred : HasOneSidedAverageCaseReduction L L') : AuxInputOWFExists :=
  auxInputOWFExists_of_inSZK_worstCaseHard (lemma16 hred) hL

end Papers.lipics_itcs_2020_81
