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
import Papers.lipics_itcs_2020_81.InfoTheory
import Papers.lipics_itcs_2020_81.LossyReductions
import Papers.lipics_itcs_2020_81.MinimaxStability
import Papers.lipics_itcs_2020_81.PermSampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average-Case Reductions from Lossy `MAJ` Reductions (Appendix B)

This module proves **Lemma 35** (for `t`-lossy `MAJ_m`-reductions with odd `m = 2k + 1`, using the
verified repaired denominator `m + 1`), together with its sharp variant `lemma35_sharp` derived
directly from `proposition37_sharp`, `proposition38`, and the strict PPT sampling infrastructure
in `LossyReductions` and `PermSampling`.

## Main results

* `lemma35_sharp`: Sharp two-sided reduction from a `t`-lossy `MAJ_m`-reduction with odd `m`.
* `lemma35`: **Lemma 35** (repaired denominator `m + 1`, matching `proposition37`).
-/

open Filter
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF
open Cslib Cslib.Complexity Cslib.Probability Cslib.ProbComp Cslib.BitString
open Turing.MultiTapeTM

public section

namespace Papers.lipics_itcs_2020_81

/-! ### Lemma 35: Sharp and repaired bounds for lossy `MAJ_m`-reductions (`m = 2k + 1`) -/

private def majPairListEnc := encPair (encList encBits) (encList encBits)

private noncomputable def decMajAdv :=
  Decoder.pair (Decoder.pair Decoder.unary Decoder.unary)
    (Decoder.pair (Decoder.list (Decoder.pair (Decoder.list Decoder.bits)
      (Decoder.list Decoder.bits))) Decoder.bits)

private theorem decMajAdv_decode_enc
    (x : (ℕ × ℕ) × (List (List (List Bool) × List (List Bool)) × List Bool)) :
    decMajAdv.decode
      (encPair (encPair encUnary encUnary) (encPair (encList majPairListEnc) encBits) x) = x :=
  decMajAdv.decode_enc x

private noncomputable def majSamplerInner (R : NonuniformAlgorithm) (swap : Bool) :
    ℕ × ((ℕ × ℕ) × (List (List (List Bool) × List (List Bool)) × List Bool)) →
      ProbComp (List Bool) := fun q => do
  let rIdx ← sampleModNat q.2.1.2 q.2.2.1.length
  let pairT := q.2.2.1.getD (min q.2.2.1.length rIdx) ([], [])
  let Tmaj := if swap then pairT.2 else pairT.1
  let Tmin := if swap then pairT.1 else pairT.2
  let xsMaj ← sampleIIDFromList q.2.1.2 (q.2.1.1 + 1) Tmaj
  let xsMin ← sampleIIDFromList q.2.1.2 q.2.1.1 Tmin
  let ys ← samplePermList q.2.1.2 (xsMaj ++ xsMin)
  R.prog ((q.1, q.2.2.2), ys.flatten)

private theorem isPPTOn_majSamplerInner (R : NonuniformAlgorithm) (swap : Bool) :
    IsPPTOn (encPair encUnary
        (encPair (encPair encUnary encUnary) (encPair (encList majPairListEnc) encBits)))
      encBits (majSamplerInner R swap) := by
  let eK := encList majPairListEnc
  let eAdv := encPair (encPair encUnary encUnary) (encPair eK encBits)
  let e0 := encPair encUnary eAdv
  have hn0 := ComputableInPolyTime.fst encUnary eAdv
  have hadvAll := ComputableInPolyTime.snd encUnary eAdv
  have hk0 := (ComputableInPolyTime.fst encUnary encUnary).comp
    ((ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair eK encBits)).comp hadvAll)
  have hw0 := (ComputableInPolyTime.snd encUnary encUnary).comp
    ((ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair eK encBits)).comp hadvAll)
  have hK0 := (ComputableInPolyTime.fst eK encBits).comp
    ((ComputableInPolyTime.snd (encPair encUnary encUnary) (encPair eK encBits)).comp hadvAll)
  have hadv0 := (ComputableInPolyTime.snd eK encBits).comp
    ((ComputableInPolyTime.snd (encPair encUnary encUnary) (encPair eK encBits)).comp hadvAll)
  have hKlen0 := (ComputableInPolyTime.length_list majPairListEnc).comp hK0
  have hstep1 : IsPPTOn e0 encNat (fun p => sampleModNat p.2.1.2 p.2.2.1.length) :=
    isPPTOn_sampleModNat hw0 (ComputableInPolyTime.unary_to_binary.comp hKlen0)
  refine IsPPTOn.bind_with hstep1 ?_
  let e1 := encPair e0 encNat
  have h10 := ComputableInPolyTime.fst e0 encNat
  have hpair1 : ComputableInPolyTime (fun q : (ℕ ×
      ((ℕ × ℕ) × (List (List (List Bool) × List (List Bool)) × List Bool))) × ℕ =>
      q.1.2.2.1.getD (min q.1.2.2.1.length q.2) ([], [])) e1 majPairListEnc :=
    (ComputableInPolyTime.listGetD (([] : List (List Bool)), ([] : List (List Bool)))).comp
      ((hK0.comp h10).prod
        (ComputableInPolyTime.binary_min_unary' (hKlen0.comp h10)
          (ComputableInPolyTime.snd e0 encNat)))
  have hTmaj1 : ComputableInPolyTime (fun q : (ℕ ×
      ((ℕ × ℕ) × (List (List (List Bool) × List (List Bool)) × List Bool))) × ℕ =>
      let pairT := q.1.2.2.1.getD (min q.1.2.2.1.length q.2) ([], [])
      if swap then pairT.2 else pairT.1) e1 (encList encBits) := by
    cases swap
    · exact (ComputableInPolyTime.fst (encList encBits) (encList encBits)).comp hpair1
    · exact (ComputableInPolyTime.snd (encList encBits) (encList encBits)).comp hpair1
  have hTmin1 : ComputableInPolyTime (fun q : (ℕ ×
      ((ℕ × ℕ) × (List (List (List Bool) × List (List Bool)) × List Bool))) × ℕ =>
      let pairT := q.1.2.2.1.getD (min q.1.2.2.1.length q.2) ([], [])
      if swap then pairT.1 else pairT.2) e1 (encList encBits) := by
    cases swap
    · exact (ComputableInPolyTime.snd (encList encBits) (encList encBits)).comp hpair1
    · exact (ComputableInPolyTime.fst (encList encBits) (encList encBits)).comp hpair1
  have hk1_1 := ComputableInPolyTime.unary_add' (hk0.comp h10) (.const 1)
  have hstep2 : IsPPTOn e1 (encList encBits) (fun q =>
      let pairT := q.1.2.2.1.getD (min q.1.2.2.1.length q.2) ([], [])
      sampleIIDFromList q.1.2.1.2 (q.1.2.1.1 + 1) (if swap then pairT.2 else pairT.1)) :=
    isPPTOn_sampleIIDFromList.preprocess (((hw0.comp h10).prod hk1_1).prod hTmaj1)
  refine IsPPTOn.bind_with hstep2 ?_
  let e2 := encPair e1 (encList encBits)
  have h21 := ComputableInPolyTime.fst e1 (encList encBits)
  have h20 := h10.comp h21
  have hstep3 : IsPPTOn e2 (encList encBits) (fun q =>
      let pairT := q.1.1.2.2.1.getD (min q.1.1.2.2.1.length q.1.2) ([], [])
      sampleIIDFromList q.1.1.2.1.2 q.1.1.2.1.1 (if swap then pairT.1 else pairT.2)) :=
    isPPTOn_sampleIIDFromList.preprocess
      (((hw0.comp h20).prod (hk0.comp h20)).prod (hTmin1.comp h21))
  refine IsPPTOn.bind_with hstep3 ?_
  let e3 := encPair e2 (encList encBits)
  have h32 := ComputableInPolyTime.fst e2 (encList encBits)
  have h30 := h20.comp h32
  have happ3 := ComputableInPolyTime.listAppend'
    ((ComputableInPolyTime.snd e1 (encList encBits)).comp h32)
    (ComputableInPolyTime.snd e2 (encList encBits))
  have hstep4 : IsPPTOn e3 (encList encBits)
      (fun q => samplePermList q.1.1.1.2.1.2 (q.1.2 ++ q.2)) :=
    isPPTOn_samplePermList.preprocess ((hw0.comp h30).prod happ3)
  refine IsPPTOn.bind_with hstep4 ?_
  let e4 := encPair e3 (encList encBits)
  have h43 := ComputableInPolyTime.fst e3 (encList encBits)
  have h40 := h30.comp h43
  have hflat4 := ComputableInPolyTime.bitsFlatten (ComputableInPolyTime.snd e3 (encList encBits))
  exact R.ppt.preprocess (((hn0.comp h40).prod (hadv0.comp h40)).prod hflat4)

private noncomputable def majSamplerProg (R : NonuniformAlgorithm) (swap : Bool) :
    ℕ × List Bool → ProbComp (List Bool) := fun p =>
  majSamplerInner R swap (p.1, decMajAdv.decode p.2)

private theorem isPPTOn_majSamplerProg (R : NonuniformAlgorithm) (swap : Bool) :
    IsPPTOn (encPair encUnary encBits) encBits (majSamplerProg R swap) := by
  have hn0 := ComputableInPolyTime.fst encUnary encBits
  have hdec0 := decMajAdv.computableInPolyTime.comp (ComputableInPolyTime.snd encUnary encBits)
  exact (isPPTOn_majSamplerInner R swap).preprocess (hn0.prod hdec0)

private noncomputable def majROutInner (R : NonuniformAlgorithm) :
    (ℕ × List Bool) × ((ℕ × ℕ) × (List (List (List Bool) × List (List Bool)) × List Bool)) →
      ProbComp (List Bool) := fun q => do
  let rIdx ← sampleModNat q.2.1.2 q.2.2.1.length
  let pairT := q.2.2.1.getD (min q.2.2.1.length rIdx) ([], [])
  let xs0 ← sampleIIDFromList q.2.1.2 q.2.1.1 pairT.1
  let xs1 ← sampleIIDFromList q.2.1.2 q.2.1.1 pairT.2
  let ys ← samplePermList q.2.1.2 (q.1.2 :: (xs0 ++ xs1))
  R.prog ((q.1.1, q.2.2.2), ys.flatten)

private theorem isPPTOn_majROutInner (R : NonuniformAlgorithm) :
    IsPPTOn (encPair (encPair encUnary encBits)
        (encPair (encPair encUnary encUnary) (encPair (encList majPairListEnc) encBits)))
      encBits (majROutInner R) := by
  let eK := encList majPairListEnc
  let eAdv := encPair (encPair encUnary encUnary) (encPair eK encBits)
  let e0 := encPair (encPair encUnary encBits) eAdv
  have hn0 := (ComputableInPolyTime.fst encUnary encBits).comp
    (ComputableInPolyTime.fst (encPair encUnary encBits) eAdv)
  have hx0 := (ComputableInPolyTime.snd encUnary encBits).comp
    (ComputableInPolyTime.fst (encPair encUnary encBits) eAdv)
  have hadvAll := ComputableInPolyTime.snd (encPair encUnary encBits) eAdv
  have hk0 := (ComputableInPolyTime.fst encUnary encUnary).comp
    ((ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair eK encBits)).comp hadvAll)
  have hw0 := (ComputableInPolyTime.snd encUnary encUnary).comp
    ((ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair eK encBits)).comp hadvAll)
  have hK0 := (ComputableInPolyTime.fst eK encBits).comp
    ((ComputableInPolyTime.snd (encPair encUnary encUnary) (encPair eK encBits)).comp hadvAll)
  have hadv0 := (ComputableInPolyTime.snd eK encBits).comp
    ((ComputableInPolyTime.snd (encPair encUnary encUnary) (encPair eK encBits)).comp hadvAll)
  have hKlen0 := (ComputableInPolyTime.length_list majPairListEnc).comp hK0
  have hstep1 : IsPPTOn e0 encNat (fun p => sampleModNat p.2.1.2 p.2.2.1.length) :=
    isPPTOn_sampleModNat hw0 (ComputableInPolyTime.unary_to_binary.comp hKlen0)
  refine IsPPTOn.bind_with hstep1 ?_
  let e1 := encPair e0 encNat
  have h10 := ComputableInPolyTime.fst e0 encNat
  have hpair1 : ComputableInPolyTime (fun q : ((ℕ × List Bool) ×
      ((ℕ × ℕ) × (List (List (List Bool) × List (List Bool)) × List Bool))) × ℕ =>
      q.1.2.2.1.getD (min q.1.2.2.1.length q.2) ([], [])) e1 majPairListEnc :=
    (ComputableInPolyTime.listGetD (([] : List (List Bool)), ([] : List (List Bool)))).comp
      ((hK0.comp h10).prod
        (ComputableInPolyTime.binary_min_unary' (hKlen0.comp h10)
          (ComputableInPolyTime.snd e0 encNat)))
  have hstep2 : IsPPTOn e1 (encList encBits) (fun q =>
      sampleIIDFromList q.1.2.1.2 q.1.2.1.1
        (q.1.2.2.1.getD (min q.1.2.2.1.length q.2) ([], [])).1) :=
    isPPTOn_sampleIIDFromList.preprocess
      (((hw0.comp h10).prod (hk0.comp h10)).prod
        ((ComputableInPolyTime.fst (encList encBits) (encList encBits)).comp hpair1))
  refine IsPPTOn.bind_with hstep2 ?_
  let e2 := encPair e1 (encList encBits)
  have h21 := ComputableInPolyTime.fst e1 (encList encBits)
  have h20 := h10.comp h21
  have hstep3 : IsPPTOn e2 (encList encBits) (fun q =>
      sampleIIDFromList q.1.1.2.1.2 q.1.1.2.1.1
        (q.1.1.2.2.1.getD (min q.1.1.2.2.1.length q.1.2) ([], [])).2) :=
    isPPTOn_sampleIIDFromList.preprocess
      (((hw0.comp h20).prod (hk0.comp h20)).prod
        (((ComputableInPolyTime.snd (encList encBits) (encList encBits)).comp hpair1).comp h21))
  refine IsPPTOn.bind_with hstep3 ?_
  let e3 := encPair e2 (encList encBits)
  have h32 := ComputableInPolyTime.fst e2 (encList encBits)
  have h30 := h20.comp h32
  have hcons3 := ComputableInPolyTime.cons' (hx0.comp h30)
    (ComputableInPolyTime.listAppend'
      ((ComputableInPolyTime.snd e1 (encList encBits)).comp h32)
      (ComputableInPolyTime.snd e2 (encList encBits)))
  have hstep4 : IsPPTOn e3 (encList encBits)
      (fun q => samplePermList q.1.1.1.2.1.2 (q.1.1.1.1.2 :: (q.1.2 ++ q.2))) :=
    isPPTOn_samplePermList.preprocess ((hw0.comp h30).prod hcons3)
  refine IsPPTOn.bind_with hstep4 ?_
  let e4 := encPair e3 (encList encBits)
  have h43 := ComputableInPolyTime.fst e3 (encList encBits)
  have h40 := h30.comp h43
  have hflat4 := ComputableInPolyTime.bitsFlatten (ComputableInPolyTime.snd e3 (encList encBits))
  exact R.ppt.preprocess (((hn0.comp h40).prod (hadv0.comp h40)).prod hflat4)

private noncomputable def majROutProg (R : NonuniformAlgorithm) :
    (ℕ × List Bool) × List Bool → ProbComp (List Bool) := fun p =>
  majROutInner R ((p.1.1, p.2), decMajAdv.decode p.1.2)

private theorem isPPTOn_majROutProg (R : NonuniformAlgorithm) :
    IsPPTOn (encPair (encPair encUnary encBits) encBits) encBits (majROutProg R) := by
  have hn0 := (ComputableInPolyTime.fst encUnary encBits).comp
    (ComputableInPolyTime.fst (encPair encUnary encBits) encBits)
  have hx0 := ComputableInPolyTime.snd (encPair encUnary encBits) encBits
  have hdec0 := decMajAdv.computableInPolyTime.comp
    ((ComputableInPolyTime.snd encUnary encBits).comp
      (ComputableInPolyTime.fst (encPair encUnary encBits) encBits))
  exact (isPPTOn_majROutInner R).preprocess ((hn0.prod hx0).prod hdec0)

private theorem bind_sampleModNat_getD {α β : Type*} {w N : ℕ} (hN : 0 < N)
    (T : Fin N → α) (d : α) (K : α → PMF β) :
    (ProbComp.eval (sampleModNat w N)).bind (fun j => K ((List.ofFn T).getD (min N j) d)) =
      ((ProbComp.eval (sampleModNat w N)).map fun j => ⟨j % N, Nat.mod_lt j hN⟩).bind
        (fun r => K (T r)) := by
  rw [PMF.bind_map]
  ext z
  simp only [PMF.bind_apply]
  refine tsum_congr fun j => ?_
  by_cases hj : (ProbComp.eval (sampleModNat w N)) j = 0
  · simp [hj]
  · have hj' : j ∈ (ProbComp.eval (sampleModNat w N)).support := hj
    rw [eval_sampleModNat, PMF.mem_support_map_iff] at hj'
    rcases hj' with ⟨rVal, _, rfl⟩
    have hlt : rVal.val % N < N := Nat.mod_lt _ hN
    have hmin : min N (rVal.val % N) = rVal.val % N := min_eq_right hlt.le
    have hmod : (rVal.val % N) % N = rVal.val % N := Nat.mod_mod _ _
    have hget : (List.ofFn T).getD (rVal.val % N) d = T ⟨rVal.val % N, hlt⟩ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp [hlt]
    simp only [hmin, hget, Function.comp_apply, hmod]

private theorem evalPermPairInsert_comm {k n : ℕ} {β : Type*}
    (F : (Fin (2 * k + 1) → BitString n) → PMF β)
    (D₀ D₁ : PMF (BitString n)) (v : BitString n) :
    evalPermPairInsert F D₁ D₀ v = evalPermPairInsert F D₀ D₁ v := by
  rw [show evalPermPairInsert F D₁ D₀ v =
      (PMF.iid D₁ k).bind fun xs =>
        (PMF.iid D₀ k).bind fun ys =>
          evalPerm F (joinTuple (Fin.cons v xs) ys) from rfl,
    show evalPermPairInsert F D₀ D₁ v =
      (PMF.iid D₀ k).bind fun xs =>
        (PMF.iid D₁ k).bind fun ys =>
          evalPerm F (joinTuple (Fin.cons v xs) ys) from rfl,
    PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun xs => congrArg (PMF.bind _) (funext fun ys => ?_))
  let swapPerm : Equiv.Perm (Fin (2 * k + 1)) :=
    { toFun := fun i =>
        if h0 : i.val = 0 then i
        else if h1 : i.val < k + 1 then ⟨i.val + k, by omega⟩
        else ⟨i.val - k, by omega⟩
      invFun := fun i =>
        if h0 : i.val = 0 then i
        else if h1 : i.val < k + 1 then ⟨i.val + k, by omega⟩
        else ⟨i.val - k, by omega⟩
      left_inv := fun i => by
        by_cases h0 : i.val = 0
        · simp [h0]
        · by_cases h1 : i.val < k + 1
          · have hge : ¬ i.val + k < k + 1 := by omega
            ext; simp [h0, h1, hge]
          · have hne : i.val - k ≠ 0 := by omega
            have hlt : i.val - k < k + 1 := by omega
            ext; simp [h0, h1, hne, hlt]; omega
      right_inv := fun i => by
        by_cases h0 : i.val = 0
        · simp [h0]
        · by_cases h1 : i.val < k + 1
          · have hge : ¬ i.val + k < k + 1 := by omega
            ext; simp [h0, h1, hge]
          · have hne : i.val - k ≠ 0 := by omega
            have hlt : i.val - k < k + 1 := by omega
            ext; simp [h0, h1, hne, hlt]; omega }
  have hjoin : joinTuple (Fin.cons v ys) xs = joinTuple (Fin.cons v xs) ys ∘ swapPerm := by
    funext i
    by_cases h0 : i.val = 0
    · have hi0 : i = 0 := Fin.ext h0
      subst hi0
      have hswap0 : swapPerm 0 = 0 := by simp [swapPerm]
      have hlt0 : (0 : Fin (2 * k + 1)).val < k + 1 := Nat.zero_lt_succ k
      rw [Function.comp_apply, hswap0, joinTuple_apply_lt _ _ hlt0, joinTuple_apply_lt _ _ hlt0]
      rfl
    · by_cases h1 : i.val < k + 1
      · have hge : ¬ i.val + k < k + 1 := by omega
        have heq : (⟨i.val, h1⟩ : Fin (k + 1)) = (⟨i.val - 1, by omega⟩ : Fin k).succ :=
          Fin.ext (by dsimp; omega)
        have hswap1 : swapPerm i = ⟨i.val + k, by omega⟩ := by
          simp only [swapPerm, Equiv.coe_fn_mk, h0, h1, ↓reduceDIte]
        rw [Function.comp_apply, hswap1, joinTuple_apply_lt _ _ h1,
          joinTuple_apply_ge _ _ (by simpa using hge), heq, Fin.cons_succ]
        congr 1
        ext; dsimp; omega
      · have hlt : i.val - k < k + 1 := by omega
        have hswap2 : swapPerm i = ⟨i.val - k, by omega⟩ := by
          simp only [swapPerm, Equiv.coe_fn_mk, h0, h1, ↓reduceDIte]
        rw [Function.comp_apply, hswap2, joinTuple_apply_ge _ _ h1,
          joinTuple_apply_lt _ _ (by simpa using hlt)]
        have heq : (⟨i.val - k, hlt⟩ : Fin (k + 1)) =
            (⟨i.val - (k + 1), by omega⟩ : Fin k).succ :=
          Fin.ext (by dsimp; omega)
        rw [heq, Fin.cons_succ]
  rw [hjoin]
  exact evalPerm_comp_perm F (joinTuple (Fin.cons v xs) ys) swapPerm

private theorem perm_card_lt (k : ℕ) (π : Equiv.Perm (Fin (2 * k + 1))) :
    (Finset.univ.filter fun i : Fin (2 * k + 1) => (π i).val < k + 1).card = k + 1 := by
  refine (Finset.card_bij
      (fun i hi => (⟨(π i).val, (Finset.mem_filter.mp hi).2⟩ : Fin (k + 1)))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => π.injective (Fin.ext (by simpa using congrArg Fin.val h)))
      (fun j _ => ⟨π.symm ⟨j.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [j.isLt]⟩,
        Fin.ext (by simp)⟩)).trans (Fintype.card_fin _)

private theorem perm_card_ge (k : ℕ) (π : Equiv.Perm (Fin (2 * k + 1))) :
    (Finset.univ.filter fun i : Fin (2 * k + 1) => ¬ (π i).val < k + 1).card = k := by
  refine (Finset.card_bij
      (fun i hi => (⟨(π i).val - (k + 1), by
        have := (π i).isLt; have := (Finset.mem_filter.mp hi).2; omega⟩ : Fin k))
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb h => by
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        have hv := congrArg Fin.val h
        exact π.injective (Fin.ext (by dsimp at hv; omega)))
      (fun j _ => ⟨π.symm ⟨j.val + (k + 1), by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩,
        Fin.ext (by simp)⟩)).trans (Fintype.card_fin _)

private theorem tvDist_majPair_le {w k m ℓ n : ℕ} [NeZero ℓ] {β : Type}
    (hm_eq : 2 * k + 1 = m) (emb : β → List Bool)
    (F : (Fin (2 * k + 1) → BitString n) → PMF β) (R : NonuniformAlgorithm)
    (hF_eq : ∀ xs, (F xs).map emb = R.dist n (flattenTuple xs))
    (T0 T1 : Fin ℓ → BitString n) :
    tvDist
      ((ProbComp.eval (sampleIIDFromList w (k + 1)
        (List.ofFn fun i => List.ofFn (T0 i)))).bind fun xs0 =>
        (ProbComp.eval (sampleIIDFromList w k
          (List.ofFn fun i => List.ofFn (T1 i)))).bind fun xs1 =>
          ((ProbComp.eval (samplePermList w (xs0 ++ xs1))).map List.flatten).bind (R.dist n))
      ((evalPermPair F (empiricalPMF T0) (empiricalPMF T1)).map emb) ≤
      ((m * ℓ + m * (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ w := by
  let p0 := ProbComp.eval (sampleIIDFromList w (k + 1) (List.ofFn fun i => List.ofFn (T0 i)))
  let p1 := ProbComp.eval (sampleIIDFromList w k (List.ofFn fun i => List.ofFn (T1 i)))
  let q0 := (PMF.iid (empiricalPMF T0) (k + 1)).map fun xs => List.ofFn fun i => List.ofFn (xs i)
  let q1 := (PMF.iid (empiricalPMF T1) k).map fun ys => List.ofFn fun j => List.ofFn (ys j)
  let cont (zs0 zs1 : List (List Bool)) : PMF (List Bool) :=
    ((ProbComp.eval (samplePermList w (zs0 ++ zs1))).map List.flatten).bind (R.dist n)
  have hstep1 : tvDist (p0.bind fun xs0 => p1.bind fun xs1 => cont xs0 xs1)
      (q0.bind fun xs0 => p1.bind fun xs1 => cont xs0 xs1) ≤
      (((k + 1) * ℓ : ℕ) : ℝ) / (2 : ℝ) ^ w :=
    (tvDist_bind_left_le _ _ _).trans (tvDist_sampleIIDFromList_le T0)
  have hstep2 : tvDist (q0.bind fun xs0 => p1.bind fun xs1 => cont xs0 xs1)
      (q0.bind fun xs0 => q1.bind fun xs1 => cont xs0 xs1) ≤
      ((k * ℓ : ℕ) : ℝ) / (2 : ℝ) ^ w :=
    tvDist_bind_right_le _ _ _ (by positivity) fun xs0 _ =>
      (tvDist_bind_left_le _ _ _).trans (tvDist_sampleIIDFromList_le T1)
  have hstep3 : tvDist (q0.bind fun xs0 => q1.bind fun xs1 => cont xs0 xs1)
      ((evalPermPair F (empiricalPMF T0) (empiricalPMF T1)).map emb) ≤
      ((m * (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ w := by
    rw [show evalPermPair F (empiricalPMF T0) (empiricalPMF T1) =
        (PMF.iid (empiricalPMF T0) (k + 1)).bind fun xs =>
          (PMF.iid (empiricalPMF T1) k).bind fun ys =>
            evalPerm F (joinTuple xs ys) from rfl, PMF.map_bind]
    simp only [q0, q1, PMF.bind_map]
    refine tvDist_bind_right_le _ _ _ (by positivity) fun xs _ => ?_
    rw [PMF.map_bind]
    refine tvDist_bind_right_le _ _ _ (by positivity) fun ys _ => ?_
    dsimp only [cont, Function.comp_apply]
    rw [list_ofFn_joinTuple]
    have h1 := eval_samplePermList_flatten_tvDist_le (width := w) emb F R hF_eq (joinTuple xs ys)
    have hnum : (((2 * k + 1) * ((2 * k + 1) + 1) : ℕ) : ℝ) = ((m * (m + 1) : ℕ) : ℝ) := by
      rw [hm_eq]
    exact h1.trans_eq (by rw [hnum])
  calc tvDist _ _
      ≤ tvDist _ _ + tvDist _ _ := tvDist_triangle _ _ _
    _ ≤ tvDist _ _ + (tvDist _ _ + tvDist _ _) := add_le_add le_rfl (tvDist_triangle _ _ _)
    _ ≤ (((k + 1) * ℓ : ℕ) : ℝ) / (2 : ℝ) ^ w +
        (((k * ℓ : ℕ) : ℝ) / (2 : ℝ) ^ w + ((m * (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ w) :=
        add_le_add hstep1 (add_le_add hstep2 hstep3)
    _ = ((m * ℓ + m * (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ w := by
        rw [← add_div, ← add_div]
        refine congrArg (· / (2 : ℝ) ^ w) ?_
        have hcast : (m : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hm_eq.symm
        push_cast; rw [hcast]; ring

private theorem tvDist_majInsert_le {w k m ℓ n : ℕ} [NeZero ℓ] {β : Type}
    (hm_eq : 2 * k + 1 = m) (emb : β → List Bool)
    (F : (Fin (2 * k + 1) → BitString n) → PMF β) (R : NonuniformAlgorithm)
    (hF_eq : ∀ xs, (F xs).map emb = R.dist n (flattenTuple xs))
    (T0 T1 : Fin ℓ → BitString n) (v : BitString n) :
    tvDist
      ((ProbComp.eval (sampleIIDFromList w k
        (List.ofFn fun i => List.ofFn (T0 i)))).bind fun xs0 =>
        (ProbComp.eval (sampleIIDFromList w k
          (List.ofFn fun i => List.ofFn (T1 i)))).bind fun xs1 =>
          ((ProbComp.eval (samplePermList w (List.ofFn v :: (xs0 ++ xs1)))).map
            List.flatten).bind (R.dist n))
      ((evalPermPairInsert F (empiricalPMF T0) (empiricalPMF T1) v).map emb) ≤
      ((m * ℓ + m * (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ w := by
  let p0 := ProbComp.eval (sampleIIDFromList w k (List.ofFn fun i => List.ofFn (T0 i)))
  let p1 := ProbComp.eval (sampleIIDFromList w k (List.ofFn fun i => List.ofFn (T1 i)))
  let q0 := (PMF.iid (empiricalPMF T0) k).map fun xs => List.ofFn fun i => List.ofFn (xs i)
  let q1 := (PMF.iid (empiricalPMF T1) k).map fun ys => List.ofFn fun j => List.ofFn (ys j)
  let cont (zs0 zs1 : List (List Bool)) : PMF (List Bool) :=
    ((ProbComp.eval (samplePermList w (List.ofFn v :: (zs0 ++ zs1)))).map
      List.flatten).bind (R.dist n)
  have hstep1 : tvDist (p0.bind fun xs0 => p1.bind fun xs1 => cont xs0 xs1)
      (q0.bind fun xs0 => p1.bind fun xs1 => cont xs0 xs1) ≤
      ((k * ℓ : ℕ) : ℝ) / (2 : ℝ) ^ w :=
    (tvDist_bind_left_le _ _ _).trans (tvDist_sampleIIDFromList_le T0)
  have hstep2 : tvDist (q0.bind fun xs0 => p1.bind fun xs1 => cont xs0 xs1)
      (q0.bind fun xs0 => q1.bind fun xs1 => cont xs0 xs1) ≤
      ((k * ℓ : ℕ) : ℝ) / (2 : ℝ) ^ w :=
    tvDist_bind_right_le _ _ _ (by positivity) fun xs0 _ =>
      (tvDist_bind_left_le _ _ _).trans (tvDist_sampleIIDFromList_le T1)
  have hstep3 : tvDist (q0.bind fun xs0 => q1.bind fun xs1 => cont xs0 xs1)
      ((evalPermPairInsert F (empiricalPMF T0) (empiricalPMF T1) v).map emb) ≤
      ((m * (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ w := by
    rw [show evalPermPairInsert F (empiricalPMF T0) (empiricalPMF T1) v =
        (PMF.iid (empiricalPMF T0) k).bind fun xs =>
          (PMF.iid (empiricalPMF T1) k).bind fun ys =>
            evalPerm F (joinTuple (Fin.cons v xs) ys) from rfl, PMF.map_bind]
    simp only [q0, q1, PMF.bind_map]
    refine tvDist_bind_right_le _ _ _ (by positivity) fun xs _ => ?_
    rw [PMF.map_bind]
    refine tvDist_bind_right_le _ _ _ (by positivity) fun ys _ => ?_
    dsimp only [cont, Function.comp_apply]
    have hcons : List.ofFn v ::
        ((List.ofFn fun i : Fin k => List.ofFn (xs i)) ++
          (List.ofFn fun j : Fin k => List.ofFn (ys j))) =
        List.ofFn fun i : Fin (2 * k + 1) => List.ofFn (joinTuple (Fin.cons v xs) ys i) := by
      rw [← List.cons_append, ← list_ofFn_joinTuple]
      congr 1
      rw [List.ofFn_succ, Fin.cons_zero]
      simp
    rw [hcons]
    have h1 := eval_samplePermList_flatten_tvDist_le (width := w) emb F R hF_eq
      (joinTuple (Fin.cons v xs) ys)
    have hnum : (((2 * k + 1) * ((2 * k + 1) + 1) : ℕ) : ℝ) = ((m * (m + 1) : ℕ) : ℝ) := by
      rw [hm_eq]
    exact h1.trans_eq (by rw [hnum])
  calc tvDist _ _
      ≤ tvDist _ _ + tvDist _ _ := tvDist_triangle _ _ _
    _ ≤ tvDist _ _ + (tvDist _ _ + tvDist _ _) := add_le_add le_rfl (tvDist_triangle _ _ _)
    _ ≤ ((k * ℓ : ℕ) : ℝ) / (2 : ℝ) ^ w +
        (((k * ℓ : ℕ) : ℝ) / (2 : ℝ) ^ w + ((m * (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ w) :=
        add_le_add hstep1 (add_le_add hstep2 hstep3)
    _ ≤ ((m * ℓ + m * (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ w := by
        rw [← add_div, ← add_div]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hcast : (m : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hm_eq.symm
        push_cast; rw [hcast]; nlinarith [Nat.cast_nonneg (α := ℝ) ℓ]

private theorem flattenTuple_cast {m₁ m₂ n : ℕ} (hm : m₁ = m₂) (xs : Fin m₁ → BitString n) :
    flattenTuple xs = flattenTuple (fun i : Fin m₂ => xs (Fin.cast hm.symm i)) := by
  subst hm; rfl

/-- **Lemma 35 (sharp bound, odd `m = 2k + 1`)**: Given polynomially bounded `m` with `Odd (m n)`
eventually, a `t`-lossy `MAJ_m`-reduction `R` from `L` to `L'` with error `ε`, nonempty slices
`noSlice L n` and `yesSlice L n` eventually, and any constant `c : ℕ`, there exist non-uniform PPT
algorithms `Y`, `N`, and `R_out` such that eventually:
- `Pr[N(1ⁿ) ∉ L'_N] ≤ ε n` and `Pr[Y(1ⁿ) ∉ L'_Y] ≤ ε n`,
- for all `x ∈ noSlice L n`, `Δ(N(1ⁿ); R_out(x)) ≤ δ_sharp(n) + n^(-c)`,
- for all `x ∈ yesSlice L n`, `Δ(Y(1ⁿ); R_out(x)) ≤ δ_sharp(n) + n^(-c)`,
where `δ_sharp(n) = min(√(t(n) * ln 2 / (m(n) + 1)), 1 - 2^(-(2 * t(n) / (m(n) + 1)) - 1))`. -/
theorem lemma35_sharp {m : ℕ → ℕ} (hm_poly : PolynomiallyBounded m)
    (hm_odd : ∀ᶠ n in atTop, Odd (m n))
    {t ε : ℕ → ℝ} (hε_nn : ∀ᶠ n in atTop, 0 ≤ ε n)
    {L L' : BitPromiseProblem} {R : NonuniformAlgorithm}
    (hR_red : IsFReductionWithError R m (majFamily m) L L' ε)
    (hR_loss : IsLossyFReduction R m t)
    (hno_ne : ∀ᶠ n in atTop, (noSlice L n).Nonempty)
    (hyes_ne : ∀ᶠ n in atTop, (yesSlice L n).Nonempty)
    (c : ℕ) :
    ∃ (Y N : NonuniformSampler) (R_out : NonuniformAlgorithm),
      ∀ᶠ n in atTop,
        ((N.dist n).toOuterMeasure L'.noᶜ).toReal ≤ ε n ∧
        ((Y.dist n).toOuterMeasure L'.yesᶜ).toReal ≤ ε n ∧
        (∀ x ∈ noSlice L n, tvDist (N.dist n) (R_out.dist n x) ≤
          min (Real.sqrt (t n * Real.log 2 / ((m n : ℝ) + 1)))
            (1 - (2 : ℝ) ^ (-(2 * t n / ((m n : ℝ) + 1)) - 1)) + 1 / (n : ℝ) ^ c) ∧
        (∀ x ∈ yesSlice L n, tvDist (Y.dist n) (R_out.dist n x) ≤
          min (Real.sqrt (t n * Real.log 2 / ((m n : ℝ) + 1)))
            (1 - (2 : ℝ) ^ (-(2 * t n / ((m n : ℝ) + 1)) - 1)) + 1 / (n : ℝ) ^ c) := by
  classical
  let kVal (n : ℕ) : ℕ := m n / 2
  let ℓ (n : ℕ) : ℕ := 8 * (m n + 1) * (n + 1) ^ c
  let Nsz (n : ℕ) : ℕ := 16 * (n + 2) * (n + 1) ^ (2 * c)
  let serr (n : ℕ) : ℕ := Nsz n + m n * ℓ n + m n * (m n + 1)
  let width (n : ℕ) : ℕ := serr n + (n + 1) ^ c + 4
  have hℓ_pos : ∀ n, 0 < ℓ n := fun n => by dsimp only [ℓ]; positivity
  have hN_pos : ∀ n, 0 < Nsz n := fun n => by dsimp only [Nsz]; positivity
  have hk_poly : PolynomiallyBounded kVal := hm_poly.mono_of_le fun n => Nat.div_le_self (m n) 2
  have hℓ_poly : PolynomiallyBounded ℓ :=
    ((PolynomiallyBounded.const 8).mul (hm_poly.add (.const 1))).mul
      ((PolynomiallyBounded.id.add (.const 1)).pow c)
  have hN_poly : PolynomiallyBounded Nsz :=
    ((PolynomiallyBounded.const 16).mul (PolynomiallyBounded.id.add (.const 2))).mul
      ((PolynomiallyBounded.id.add (.const 1)).pow (2 * c))
  have hw_poly : PolynomiallyBounded width :=
    ((hN_poly.add (hm_poly.mul hℓ_poly)).add (hm_poly.mul (hm_poly.add (.const 1)))).add
      (((PolynomiallyBounded.id.add (.const 1)).pow c).add (.const 4))
  let GoodParam (n : ℕ) : Prop := Odd (m n) ∧ (noSlice L n).Nonempty ∧ (yesSlice L n).Nonempty
  let S₀ (n : ℕ) : Set (BitString n) := {v | List.ofFn v ∈ L.no}
  let S₁ (n : ℕ) : Set (BitString n) := {v | List.ofFn v ∈ L.yes}
  have hdisj_S : ∀ n, Disjoint (S₀ n) (S₁ n) := fun n =>
    Set.disjoint_left.mpr fun v hv0 hv1 => Set.disjoint_left.mp L.disjoint hv1 hv0
  have hminimax : ∀ n, GoodParam n →
      ∃ (β : Type) (_ : Fintype β) (emb : β → List Bool)
        (F : (Fin (2 * kVal n + 1) → BitString n) → PMF β)
        (K : Fin (Nsz n) → (Fin (ℓ n) → BitString n) × (Fin (ℓ n) → BitString n)),
        (∀ xs, (F xs).map emb = R.dist n (flattenTuple xs)) ∧
        (∀ r i, (K r).1 i ∈ S₀ n) ∧
        (∀ r i, (K r).2 i ∈ S₁ n) ∧
        (∀ v ∈ S₀ n,
          (∑ r : Fin (Nsz n),
            dist (evalPermPairInsert F (empiricalPMF (K r).1) (empiricalPMF (K r).2) v)
              (evalPermPair F (empiricalPMF (K r).1) (empiricalPMF (K r).2))) / (Nsz n : ℝ) ≤
            min (Real.sqrt (t n * Real.log 2 / ((m n : ℝ) + 1)))
              (1 - (2 : ℝ) ^ (-(2 * t n / ((m n : ℝ) + 1)) - 1)) +
              2 * (m n : ℝ) / (ℓ n : ℝ) + 1 / (4 * ((n + 1 : ℕ) : ℝ) ^ c)) ∧
        (∀ v ∈ S₁ n,
          (∑ r : Fin (Nsz n),
            dist (evalPermPairInsert F (empiricalPMF (K r).2) (empiricalPMF (K r).1) v)
              (evalPermPair F (empiricalPMF (K r).2) (empiricalPMF (K r).1))) / (Nsz n : ℝ) ≤
            min (Real.sqrt (t n * Real.log 2 / ((m n : ℝ) + 1)))
              (1 - (2 : ℝ) ^ (-(2 * t n / ((m n : ℝ) + 1)) - 1)) +
              2 * (m n : ℝ) / (ℓ n : ℝ) + 1 / (4 * ((n + 1 : ℕ) : ℝ) ^ c)) := by
    intro n ⟨hodd, hno_n, hyes_n⟩
    have hm_eq : 2 * kVal n + 1 = m n := by
      rcases hodd with ⟨q, hq⟩
      dsimp only [kVal]; omega
    have hloss' : IsLossyAlg R n ((2 * kVal n + 1) * n) (t n) := by
      rw [hm_eq]; exact hR_loss n
    obtain ⟨β, instβ, emb, F, hF_eq, hF_mi⟩ :=
      exists_finite_lossy_channel R n (2 * kVal n + 1) hloss'
    have hS₀_ne : (S₀ n).Nonempty := by
      rcases hno_n with ⟨x, hxL, hxlen⟩
      exact ⟨BitString.ofList n x, by simpa [S₀, BitString.ofFn_ofList hxlen] using hxL⟩
    have hS₁_ne : (S₁ n).Nonempty := by
      rcases hyes_n with ⟨x, hxL, hxlen⟩
      exact ⟨BitString.ofList n x, by simpa [S₁, BitString.ofFn_ofList hxlen] using hxL⟩
    have : NeZero (ℓ n) := ⟨(hℓ_pos n).ne'⟩
    have hν_pos : (0 : ℝ) < 1 / (4 * ((n + 1 : ℕ) : ℝ) ^ c) := by positivity
    have hcast : (2 * (kVal n : ℝ) + 1) = (m n : ℝ) := by exact_mod_cast hm_eq
    have hds : ∀ P Q : PMF (BitString n),
        IsDistStable F P Q
          (min (Real.sqrt (t n * Real.log 2 / ((m n : ℝ) + 1)))
            (1 - (2 : ℝ) ^ (-(2 * t n / ((m n : ℝ) + 1)) - 1))) := fun P Q => by
      have h37 := proposition37_sharp F hF_mi P Q
      rwa [hcast] at h37
    obtain ⟨K, hK0, hK1, hB0, hB1⟩ := proposition38 (ℓ := ℓ n) (N := Nsz n) F hν_pos hds
      (hdisj_S n) hS₀_ne hS₁_ne (hN_pos n) (two_pow_mul_exp_lt_one n c)
    refine ⟨β, instβ, emb, F, K, hF_eq, hK0, hK1, ?_, ?_⟩
    · intro v hv; simpa only [hcast] using hB0 v hv
    · intro v hv; simpa only [hcast] using hB1 v hv
  let K_of (n : ℕ) : List (List (List Bool) × List (List Bool)) :=
    if h : GoodParam n then
      let K := (hminimax n h).choose_spec.choose_spec.choose_spec.choose_spec.choose
      List.ofFn fun r : Fin (Nsz n) =>
        (List.ofFn fun i : Fin (ℓ n) => List.ofFn ((K r).1 i),
         List.ofFn fun i : Fin (ℓ n) => List.ofFn ((K r).2 i))
    else
      []
  have hK_poly : PolynomiallyBounded (fun n => (encList majPairListEnc (K_of n)).length) := by
    have hle : ∀ n, (encList majPairListEnc (K_of n)).length ≤
        Nsz n * (2 * (3 * (ℓ n * (2 * n + 1)) + 1) + 1) := fun n => by
      dsimp only [K_of]
      split_ifs with h
      · refine (length_encList_le_of_forall majPairListEnc _ (3 * (ℓ n * (2 * n + 1)) + 1) ?_).trans
          (by simp)
        intro p hp
        rw [List.mem_ofFn] at hp
        rcases hp with ⟨r, rfl⟩
        have h1 : (encList encBits (List.ofFn fun i : Fin (ℓ n) =>
            List.ofFn (((hminimax n h).choose_spec.choose_spec.choose_spec.choose_spec.choose r).1
              i))).length ≤ ℓ n * (2 * n + 1) := by
          refine (length_encList_le_of_forall encBits _ n ?_).trans (by simp)
          intro w hw; rw [List.mem_ofFn] at hw; rcases hw with ⟨i, rfl⟩; simp
        have h2 : (encList encBits (List.ofFn fun i : Fin (ℓ n) =>
            List.ofFn (((hminimax n h).choose_spec.choose_spec.choose_spec.choose_spec.choose r).2
              i))).length ≤ ℓ n * (2 * n + 1) := by
          refine (length_encList_le_of_forall encBits _ n ?_).trans (by simp)
          intro w hw; rw [List.mem_ofFn] at hw; rcases hw with ⟨i, rfl⟩; simp
        simp only [majPairListEnc, length_encPair]
        omega
      · change ([] : List Bool).length ≤ _
        simp
    have hbound : PolynomiallyBounded (fun n =>
        Nsz n * (2 * (3 * (ℓ n * (2 * n + 1)) + 1) + 1)) :=
      hN_poly.mul (((PolynomiallyBounded.const 2).mul
        (((PolynomiallyBounded.const 3).mul
          (hℓ_poly.mul (((PolynomiallyBounded.const 2).mul PolynomiallyBounded.id).add
            (.const 1)))).add (.const 1))).add (.const 1))
    exact hbound.mono_of_le hle
  -- Advice encoding: `((kVal n, width n), (K_of n, R.advice n))`.
  let sharedAdv (n : ℕ) : List Bool :=
    encPair (encPair encUnary encUnary) (encPair (encList majPairListEnc) encBits)
      ((kVal n, width n), (K_of n, R.advice n))
  have hsharedAdv_poly : PolynomiallyBounded (fun n => (sharedAdv n).length) := by
    have hlen : (fun n => (sharedAdv n).length) =
        fun n => 2 * (2 * kVal n + 1 + width n) + 1 +
          (2 * (encList majPairListEnc (K_of n)).length + 1 + (R.advice n).length) := by
      funext n; simp [sharedAdv, encUnary_apply, encBits_apply]
    rw [hlen]
    exact (((PolynomiallyBounded.const 2).mul
        ((((PolynomiallyBounded.const 2).mul hk_poly).add (.const 1)).add hw_poly)).add
      (.const 1)).add
      ((((PolynomiallyBounded.const 2).mul hK_poly).add (.const 1)).add R.advicePoly)
  let N_samp : NonuniformSampler := ⟨majSamplerProg R false, sharedAdv,
    isPPTOn_majSamplerProg R false, hsharedAdv_poly⟩
  let Y_samp : NonuniformSampler := ⟨majSamplerProg R true, sharedAdv,
    isPPTOn_majSamplerProg R true, hsharedAdv_poly⟩
  let R_out : NonuniformAlgorithm := ⟨majROutProg R, sharedAdv, isPPTOn_majROutProg R,
    hsharedAdv_poly⟩
  refine ⟨Y_samp, N_samp, R_out, ?_⟩
  filter_upwards [hm_odd, hε_nn, hR_red, hno_ne, hyes_ne, eventually_ge_atTop 1] with
    n hodd hε0 ⟨hRy, hRn⟩ hno_n hyes_n hn1
  have hgp : GoodParam n := ⟨hodd, hno_n, hyes_n⟩
  have hm_eq : 2 * kVal n + 1 = m n := by rcases hodd with ⟨q, hq⟩; dsimp only [kVal]; omega
  have : NeZero (ℓ n) := ⟨(hℓ_pos n).ne'⟩
  have : NeZero (Nsz n) := ⟨(hN_pos n).ne'⟩
  let β := (hminimax n hgp).choose
  let instβ : Fintype β := (hminimax n hgp).choose_spec.choose
  let emb := (hminimax n hgp).choose_spec.choose_spec.choose
  let F := (hminimax n hgp).choose_spec.choose_spec.choose_spec.choose
  let K := (hminimax n hgp).choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hspec := (hminimax n hgp).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  rcases hspec with ⟨hF_eq, hK0_supp, hK1_supp, hK0_bound, hK1_bound⟩
  have hK0_no : ∀ r i, List.ofFn ((K r).1 i) ∈ L.no := fun r i => hK0_supp r i
  have hK1_yes : ∀ r i, List.ofFn ((K r).2 i) ∈ L.yes := fun r i => hK1_supp r i
  let T0bits (r : Fin (Nsz n)) : List (List Bool) :=
    List.ofFn fun i : Fin (ℓ n) => List.ofFn ((K r).1 i)
  let T1bits (r : Fin (Nsz n)) : List (List Bool) :=
    List.ofFn fun i : Fin (ℓ n) => List.ofFn ((K r).2 i)
  have hK_of_eq : K_of n = List.ofFn fun r : Fin (Nsz n) => (T0bits r, T1bits r) := by
    simp only [K_of, hgp, ↓reduceDIte]
    rfl
  let rDist : PMF (Fin (Nsz n)) :=
    (ProbComp.eval (sampleModNat (width n) (Nsz n))).map
      fun j => ⟨j % Nsz n, Nat.mod_lt j (hN_pos n)⟩
  let nKernel (r : Fin (Nsz n)) : PMF (List Bool) :=
    (ProbComp.eval (sampleIIDFromList (width n) (kVal n + 1) (T0bits r))).bind fun xs0 =>
      (ProbComp.eval (sampleIIDFromList (width n) (kVal n) (T1bits r))).bind fun xs1 =>
        ((ProbComp.eval (samplePermList (width n) (xs0 ++ xs1))).map List.flatten).bind (R.dist n)
  let yKernel (r : Fin (Nsz n)) : PMF (List Bool) :=
    (ProbComp.eval (sampleIIDFromList (width n) (kVal n + 1) (T1bits r))).bind fun xs1 =>
      (ProbComp.eval (sampleIIDFromList (width n) (kVal n) (T0bits r))).bind fun xs0 =>
        ((ProbComp.eval (samplePermList (width n) (xs1 ++ xs0))).map List.flatten).bind (R.dist n)
  let rKernel (x : List Bool) (r : Fin (Nsz n)) : PMF (List Bool) :=
    (ProbComp.eval (sampleIIDFromList (width n) (kVal n) (T0bits r))).bind fun xs0 =>
      (ProbComp.eval (sampleIIDFromList (width n) (kVal n) (T1bits r))).bind fun xs1 =>
        ((ProbComp.eval (samplePermList (width n) (x :: (xs0 ++ xs1)))).map List.flatten).bind
          (R.dist n)
  have hN_eq : N_samp.dist n = rDist.bind nKernel := by
    have h0 := bind_sampleModNat_getD (w := width n) (hN_pos n) (fun r => (T0bits r, T1bits r))
      ([], []) (fun pairT =>
        (ProbComp.eval (sampleIIDFromList (width n) (kVal n + 1) pairT.1)).bind fun xs0 =>
          (ProbComp.eval (sampleIIDFromList (width n) (kVal n) pairT.2)).bind fun xs1 =>
            ((ProbComp.eval (samplePermList (width n) (xs0 ++ xs1))).map List.flatten).bind
              (R.dist n))
    simpa only [N_samp, NonuniformSampler.dist_eq_eval, majSamplerProg,
      majSamplerInner, sharedAdv, decMajAdv_decode_enc, hK_of_eq, List.length_ofFn,
      ProbComp.eval_bind, Bool.false_eq_true, ↓reduceIte, nKernel, rDist, PMF.bind_map,
      Function.comp_def, NonuniformPPT.dist_eq_eval] using h0
  have hY_eq : Y_samp.dist n = rDist.bind yKernel := by
    have h0 := bind_sampleModNat_getD (w := width n) (hN_pos n) (fun r => (T0bits r, T1bits r))
      ([], []) (fun pairT =>
        (ProbComp.eval (sampleIIDFromList (width n) (kVal n + 1) pairT.2)).bind fun xs1 =>
          (ProbComp.eval (sampleIIDFromList (width n) (kVal n) pairT.1)).bind fun xs0 =>
            ((ProbComp.eval (samplePermList (width n) (xs1 ++ xs0))).map List.flatten).bind
              (R.dist n))
    simpa only [Y_samp, NonuniformSampler.dist_eq_eval, majSamplerProg,
      majSamplerInner, sharedAdv, decMajAdv_decode_enc, hK_of_eq, List.length_ofFn,
      ProbComp.eval_bind, ↓reduceIte, yKernel, rDist, PMF.bind_map,
      Function.comp_def, NonuniformPPT.dist_eq_eval] using h0
  have hR_eq : ∀ x, R_out.dist n x = rDist.bind (rKernel x) := fun x => by
    have h0 := bind_sampleModNat_getD (w := width n) (hN_pos n) (fun r => (T0bits r, T1bits r))
      ([], []) (fun pairT =>
        (ProbComp.eval (sampleIIDFromList (width n) (kVal n) pairT.1)).bind fun xs0 =>
          (ProbComp.eval (sampleIIDFromList (width n) (kVal n) pairT.2)).bind fun xs1 =>
            ((ProbComp.eval (samplePermList (width n) (x :: (xs0 ++ xs1)))).map List.flatten).bind
              (R.dist n))
    simpa only [R_out, NonuniformPPT.dist_eq_eval, majROutProg, majROutInner, sharedAdv,
      decMajAdv_decode_enc, hK_of_eq, List.length_ofFn, ProbComp.eval_bind, rKernel, rDist,
      PMF.bind_map, Function.comp_def] using h0
  -- Helper shortcuts from the top-level permutation-cardinality and TV-distance lemmas.
  have hcard_lt := perm_card_lt (kVal n)
  have hcard_ge := perm_card_ge (kVal n)
  have hpair_tv := tvDist_majPair_le (w := width n) (ℓ := ℓ n) hm_eq emb F R hF_eq
  have hinsert_tv := tvDist_majInsert_le (w := width n) (ℓ := ℓ n) hm_eq emb F R hF_eq
  have hinsert_symm : ∀ (D₀ D₁ : PMF (BitString n)) (v : BitString n),
      evalPermPairInsert F D₁ D₀ v = evalPermPairInsert F D₀ D₁ v := evalPermPairInsert_comm F
  -- Shared numerical error bound `(serr/2^w) * 2 + 2m/ℓ + 1/(4(n+1)^c) ≤ 1/n^c`.
  have hserr_le : (serr n : ℝ) / (2 : ℝ) ^ (width n) ≤ 1 / (16 * ((n + 1 : ℕ) : ℝ) ^ c) := by
    have hne : (n + 1) ^ c ≠ 0 := pow_ne_zero c (Nat.succ_ne_zero n)
    rcases nat_div_two_pow_sum_le (serr n) ((n + 1) ^ c) with hle | h0
    · simpa only [width, Nat.cast_pow] using hle
    · exact absurd h0 hne
  have h2m_le : 2 * (m n : ℝ) / (ℓ n : ℝ) ≤ 1 / (4 * ((n + 1 : ℕ) : ℝ) ^ c) := by
    dsimp only [ℓ]; push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1) c]
  have hnc_le : 1 / ((n + 1 : ℕ) : ℝ) ^ c ≤ 1 / (n : ℝ) ^ c :=
    one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.pow_le_pow_left (Nat.le_succ n) c)
  have hsum_err : 2 * (1 / (16 * ((n + 1 : ℕ) : ℝ) ^ c)) +
      1 / (4 * ((n + 1 : ℕ) : ℝ) ^ c) + 1 / (4 * ((n + 1 : ℕ) : ℝ) ^ c) ≤
      1 / ((n + 1 : ℕ) : ℝ) ^ c := by
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ c := by positivity
    have hrew : 2 * (1 / (16 * ((n + 1 : ℕ) : ℝ) ^ c)) +
        1 / (4 * ((n + 1 : ℕ) : ℝ) ^ c) + 1 / (4 * ((n + 1 : ℕ) : ℝ) ^ c) =
        (5 / 8 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) ^ c) := by field_simp; ring
    rw [hrew]; nlinarith [one_div_pos.mpr hpos]
  refine ⟨?_, ?_, ?_, ?_⟩
  -- Part 1: `Pr[N(1ⁿ) ∉ L'_N] ≤ ε n`.
  · rw [hN_eq]
    refine toOuterMeasure_bind_le_of_support _ _ _ hε0 fun r _ => ?_
    refine toOuterMeasure_bind_le_of_support _ _ _ hε0 fun xs0 hxs0 => ?_
    obtain ⟨v0, hv0_mem, rfl⟩ := mem_support_sampleIIDFromList (K r).1 hxs0
    refine toOuterMeasure_bind_le_of_support _ _ _ hε0 fun xs1 hxs1 => ?_
    obtain ⟨v1, hv1_mem, rfl⟩ := mem_support_sampleIIDFromList (K r).2 hxs1
    rw [list_ofFn_joinTuple]
    refine toOuterMeasure_bind_le_of_support _ _ _ hε0 fun flat hflat => ?_
    rw [PMF.mem_support_map_iff] at hflat
    rcases hflat with ⟨ys, hys, rfl⟩
    obtain ⟨π, rfl⟩ := mem_support_samplePermList
      (fun i => List.ofFn (joinTuple v0 v1 i)) hys
    have hflat_eq : (List.ofFn ((fun i => List.ofFn (joinTuple v0 v1 i)) ∘ π)).flatten =
        flattenTuple (joinTuple v0 v1 ∘ π) := flatten_ofFn_ofFn (joinTuple v0 v1 ∘ π)
    rw [hflat_eq]
    let full : Fin (m n) → BitString n := fun i => (joinTuple v0 v1 ∘ π) (Fin.cast hm_eq.symm i)
    rw [flattenTuple_cast hm_eq (joinTuple v0 v1 ∘ π)]
    refine hRn full ⟨fun i => decide (kVal n + 1 ≤ (π (Fin.cast hm_eq.symm i)).val), fun i => ?_,
      ?_⟩
    · by_cases hlt : (π (Fin.cast hm_eq.symm i)).val < kVal n + 1
      · have hnot : ¬ kVal n + 1 ≤ (π (Fin.cast hm_eq.symm i)).val := by omega
        simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte, full, Function.comp_apply,
          joinTuple_apply_lt v0 v1 hlt]
        obtain ⟨q, hq⟩ := hv0_mem ⟨(π (Fin.cast hm_eq.symm i)).val, hlt⟩
        simpa [hq] using hK0_no r q
      · have hge : kVal n + 1 ≤ (π (Fin.cast hm_eq.symm i)).val := by omega
        simp only [hge, decide_true, ↓reduceIte, full, Function.comp_apply,
          joinTuple_apply_ge v0 v1 hlt]
        obtain ⟨q, hq⟩ := hv1_mem ⟨(π (Fin.cast hm_eq.symm i)).val - (kVal n + 1), by omega⟩
        simpa [hq] using hK1_yes r q
    · rw [majFamily_eq_some_false]; simp only [decide_eq_true_eq]
      have hcard : (Finset.univ.filter fun i : Fin (m n) =>
          kVal n + 1 ≤ (π (Fin.cast hm_eq.symm i)).val).card = kVal n :=
        (Finset.card_bij (fun i _ => Fin.cast hm_eq.symm i)
          (fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            omega)
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j hj => ⟨Fin.cast hm_eq j, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            simpa using Nat.le_of_not_lt hj, by simp⟩)).trans (hcard_ge π)
      rw [hcard]; omega
  -- Part 2: `Pr[Y(1ⁿ) ∉ L'_Y] ≤ ε n`.
  · rw [hY_eq]
    refine toOuterMeasure_bind_le_of_support _ _ _ hε0 fun r _ => ?_
    refine toOuterMeasure_bind_le_of_support _ _ _ hε0 fun xs1 hxs1 => ?_
    obtain ⟨v1, hv1_mem, rfl⟩ := mem_support_sampleIIDFromList (K r).2 hxs1
    refine toOuterMeasure_bind_le_of_support _ _ _ hε0 fun xs0 hxs0 => ?_
    obtain ⟨v0, hv0_mem, rfl⟩ := mem_support_sampleIIDFromList (K r).1 hxs0
    rw [list_ofFn_joinTuple]
    refine toOuterMeasure_bind_le_of_support _ _ _ hε0 fun flat hflat => ?_
    rw [PMF.mem_support_map_iff] at hflat
    rcases hflat with ⟨ys, hys, rfl⟩
    obtain ⟨π, rfl⟩ := mem_support_samplePermList
      (fun i => List.ofFn (joinTuple v1 v0 i)) hys
    have hflat_eq : (List.ofFn ((fun i => List.ofFn (joinTuple v1 v0 i)) ∘ π)).flatten =
        flattenTuple (joinTuple v1 v0 ∘ π) := flatten_ofFn_ofFn (joinTuple v1 v0 ∘ π)
    rw [hflat_eq]
    let full : Fin (m n) → BitString n := fun i => (joinTuple v1 v0 ∘ π) (Fin.cast hm_eq.symm i)
    rw [flattenTuple_cast hm_eq (joinTuple v1 v0 ∘ π)]
    refine hRy full ⟨fun i => decide ((π (Fin.cast hm_eq.symm i)).val < kVal n + 1), fun i => ?_,
      ?_⟩
    · by_cases hlt : (π (Fin.cast hm_eq.symm i)).val < kVal n + 1
      · simp only [hlt, decide_true, ↓reduceIte, full, Function.comp_apply,
          joinTuple_apply_lt v1 v0 hlt]
        obtain ⟨q, hq⟩ := hv1_mem ⟨(π (Fin.cast hm_eq.symm i)).val, hlt⟩
        simpa [hq] using hK1_yes r q
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, full, Function.comp_apply,
          joinTuple_apply_ge v1 v0 hlt]
        obtain ⟨q, hq⟩ := hv0_mem ⟨(π (Fin.cast hm_eq.symm i)).val - (kVal n + 1), by omega⟩
        simpa [hq] using hK0_no r q
    · rw [majFamily_eq_some_true]; simp only [decide_eq_true_eq]
      have hcard : (Finset.univ.filter fun i : Fin (m n) =>
          (π (Fin.cast hm_eq.symm i)).val < kVal n + 1).card = kVal n + 1 :=
        (Finset.card_bij (fun i _ => Fin.cast hm_eq.symm i)
          (fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact hi)
          (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j hj => ⟨Fin.cast hm_eq j, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            simpa using hj, by simp⟩)).trans (hcard_lt π)
      rw [hcard]; omega
  -- Part 3: For every `x ∈ noSlice L n`, bound `tvDist (N_samp.dist n) (R_out.dist n x)`.
  · intro x hx
    let v : BitString n := BitString.ofList n x
    have hv_ofFn : List.ofFn v = x := BitString.ofFn_ofList hx.2
    have hv_S₀ : v ∈ S₀ n := by simpa [S₀, hv_ofFn] using hx.1
    let idealN : PMF (List Bool) :=
      ((PMF.uniformOfFintype (Fin (Nsz n))).bind fun r =>
        evalPermPair F (empiricalPMF (K r).1) (empiricalPMF (K r).2)).map emb
    let idealR : PMF (List Bool) :=
      ((PMF.uniformOfFintype (Fin (Nsz n))).bind fun r =>
        evalPermPairInsert F (empiricalPMF (K r).1) (empiricalPMF (K r).2) v).map emb
    have hN_ideal : tvDist (N_samp.dist n) idealN ≤ (serr n : ℝ) / (2 : ℝ) ^ (width n) := by
      rw [hN_eq]
      have hid : idealN = (PMF.uniformOfFintype (Fin (Nsz n))).bind fun r =>
          (evalPermPair F (empiricalPMF (K r).1) (empiricalPMF (K r).2)).map emb :=
        PMF.map_bind _ _ _
      rw [hid]
      have h1 : tvDist (rDist.bind nKernel)
          ((PMF.uniformOfFintype (Fin (Nsz n))).bind nKernel) ≤
          (Nsz n : ℝ) / (2 : ℝ) ^ (width n) :=
        (tvDist_bind_left_le _ _ _).trans (tvDist_sampleModNat_fin_le (width n) (Nsz n))
      have h2 : tvDist ((PMF.uniformOfFintype (Fin (Nsz n))).bind nKernel)
          ((PMF.uniformOfFintype (Fin (Nsz n))).bind fun r =>
            (evalPermPair F (empiricalPMF (K r).1) (empiricalPMF (K r).2)).map emb) ≤
          ((m n * ℓ n + m n * (m n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (width n) :=
        tvDist_bind_right_le _ _ _ (by positivity) fun r _ => hpair_tv (K r).1 (K r).2
      calc tvDist _ _ ≤ tvDist _ _ + tvDist _ _ := tvDist_triangle _ _ _
        _ ≤ (Nsz n : ℝ) / (2 : ℝ) ^ (width n) +
            ((m n * ℓ n + m n * (m n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (width n) := add_le_add h1 h2
        _ = (serr n : ℝ) / (2 : ℝ) ^ (width n) := by
            dsimp only [serr]; rw [← add_div]; push_cast; ring
    have hR_ideal : tvDist (R_out.dist n x) idealR ≤ (serr n : ℝ) / (2 : ℝ) ^ (width n) := by
      rw [hR_eq x]
      have hid : idealR = (PMF.uniformOfFintype (Fin (Nsz n))).bind fun r =>
          (evalPermPairInsert F (empiricalPMF (K r).1) (empiricalPMF (K r).2) v).map emb :=
        PMF.map_bind _ _ _
      rw [hid]
      have h1 : tvDist (rDist.bind (rKernel x))
          ((PMF.uniformOfFintype (Fin (Nsz n))).bind (rKernel x)) ≤
          (Nsz n : ℝ) / (2 : ℝ) ^ (width n) :=
        (tvDist_bind_left_le _ _ _).trans (tvDist_sampleModNat_fin_le (width n) (Nsz n))
      have h2 : tvDist ((PMF.uniformOfFintype (Fin (Nsz n))).bind (rKernel x))
          ((PMF.uniformOfFintype (Fin (Nsz n))).bind fun r =>
            (evalPermPairInsert F (empiricalPMF (K r).1) (empiricalPMF (K r).2) v).map emb) ≤
          ((m n * ℓ n + m n * (m n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (width n) :=
        tvDist_bind_right_le _ _ _ (by positivity) fun r _ => by
          simpa only [rKernel, hv_ofFn] using hinsert_tv (K r).1 (K r).2 v
      calc tvDist _ _ ≤ tvDist _ _ + tvDist _ _ := tvDist_triangle _ _ _
        _ ≤ (Nsz n : ℝ) / (2 : ℝ) ^ (width n) +
            ((m n * ℓ n + m n * (m n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (width n) := add_le_add h1 h2
        _ = (serr n : ℝ) / (2 : ℝ) ^ (width n) := by
            dsimp only [serr]; rw [← add_div]; push_cast; ring
    have hideal_dist : tvDist idealN idealR ≤
        min (Real.sqrt (t n * Real.log 2 / ((m n : ℝ) + 1)))
          (1 - (2 : ℝ) ^ (-(2 * t n / ((m n : ℝ) + 1)) - 1)) +
          2 * (m n : ℝ) / (ℓ n : ℝ) + 1 / (4 * ((n + 1 : ℕ) : ℝ) ^ c) := by
      rw [tvDist_comm]
      refine (tvDist_map_le _ _ emb).trans ?_
      exact (tvDist_uniform_bind_le _ _).trans (hK0_bound v hv_S₀)
    calc tvDist (N_samp.dist n) (R_out.dist n x)
        ≤ tvDist (N_samp.dist n) idealN + tvDist idealN (R_out.dist n x) := tvDist_triangle _ _ _
      _ ≤ tvDist (N_samp.dist n) idealN +
          (tvDist idealN idealR + tvDist idealR (R_out.dist n x)) :=
          add_le_add le_rfl (tvDist_triangle _ _ _)
      _ = tvDist (N_samp.dist n) idealN + tvDist idealN idealR +
          tvDist (R_out.dist n x) idealR := by rw [tvDist_comm idealR]; ring
      _ ≤ _ := by linarith
  -- Part 4: For every `x ∈ yesSlice L n`, bound `tvDist (Y_samp.dist n) (R_out.dist n x)`.
  · intro x hx
    let v : BitString n := BitString.ofList n x
    have hv_ofFn : List.ofFn v = x := BitString.ofFn_ofList hx.2
    have hv_S₁ : v ∈ S₁ n := by simpa [S₁, hv_ofFn] using hx.1
    let idealY : PMF (List Bool) :=
      ((PMF.uniformOfFintype (Fin (Nsz n))).bind fun r =>
        evalPermPair F (empiricalPMF (K r).2) (empiricalPMF (K r).1)).map emb
    let idealR : PMF (List Bool) :=
      ((PMF.uniformOfFintype (Fin (Nsz n))).bind fun r =>
        evalPermPairInsert F (empiricalPMF (K r).2) (empiricalPMF (K r).1) v).map emb
    have hY_ideal : tvDist (Y_samp.dist n) idealY ≤ (serr n : ℝ) / (2 : ℝ) ^ (width n) := by
      rw [hY_eq]
      have hid : idealY = (PMF.uniformOfFintype (Fin (Nsz n))).bind fun r =>
          (evalPermPair F (empiricalPMF (K r).2) (empiricalPMF (K r).1)).map emb :=
        PMF.map_bind _ _ _
      rw [hid]
      have h1 : tvDist (rDist.bind yKernel)
          ((PMF.uniformOfFintype (Fin (Nsz n))).bind yKernel) ≤
          (Nsz n : ℝ) / (2 : ℝ) ^ (width n) :=
        (tvDist_bind_left_le _ _ _).trans (tvDist_sampleModNat_fin_le (width n) (Nsz n))
      have h2 : tvDist ((PMF.uniformOfFintype (Fin (Nsz n))).bind yKernel)
          ((PMF.uniformOfFintype (Fin (Nsz n))).bind fun r =>
            (evalPermPair F (empiricalPMF (K r).2) (empiricalPMF (K r).1)).map emb) ≤
          ((m n * ℓ n + m n * (m n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (width n) :=
        tvDist_bind_right_le _ _ _ (by positivity) fun r _ => hpair_tv (K r).2 (K r).1
      calc tvDist _ _ ≤ tvDist _ _ + tvDist _ _ := tvDist_triangle _ _ _
        _ ≤ (Nsz n : ℝ) / (2 : ℝ) ^ (width n) +
            ((m n * ℓ n + m n * (m n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (width n) := add_le_add h1 h2
        _ = (serr n : ℝ) / (2 : ℝ) ^ (width n) := by
            dsimp only [serr]; rw [← add_div]; push_cast; ring
    have hR_ideal : tvDist (R_out.dist n x) idealR ≤ (serr n : ℝ) / (2 : ℝ) ^ (width n) := by
      rw [hR_eq x]
      have hid : idealR = (PMF.uniformOfFintype (Fin (Nsz n))).bind fun r =>
          (evalPermPairInsert F (empiricalPMF (K r).1) (empiricalPMF (K r).2) v).map emb := by
        dsimp only [idealR]
        rw [PMF.map_bind]
        refine congrArg (PMF.bind _) (funext fun r => ?_)
        rw [hinsert_symm]
      rw [hid]
      have h1 : tvDist (rDist.bind (rKernel x))
          ((PMF.uniformOfFintype (Fin (Nsz n))).bind (rKernel x)) ≤
          (Nsz n : ℝ) / (2 : ℝ) ^ (width n) :=
        (tvDist_bind_left_le _ _ _).trans (tvDist_sampleModNat_fin_le (width n) (Nsz n))
      have h2 : tvDist ((PMF.uniformOfFintype (Fin (Nsz n))).bind (rKernel x))
          ((PMF.uniformOfFintype (Fin (Nsz n))).bind fun r =>
            (evalPermPairInsert F (empiricalPMF (K r).1) (empiricalPMF (K r).2) v).map emb) ≤
          ((m n * ℓ n + m n * (m n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (width n) :=
        tvDist_bind_right_le _ _ _ (by positivity) fun r _ => by
          simpa only [rKernel, hv_ofFn] using hinsert_tv (K r).1 (K r).2 v
      calc tvDist _ _ ≤ tvDist _ _ + tvDist _ _ := tvDist_triangle _ _ _
        _ ≤ (Nsz n : ℝ) / (2 : ℝ) ^ (width n) +
            ((m n * ℓ n + m n * (m n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (width n) := add_le_add h1 h2
        _ = (serr n : ℝ) / (2 : ℝ) ^ (width n) := by
            dsimp only [serr]; rw [← add_div]; push_cast; ring
    have hideal_dist : tvDist idealY idealR ≤
        min (Real.sqrt (t n * Real.log 2 / ((m n : ℝ) + 1)))
          (1 - (2 : ℝ) ^ (-(2 * t n / ((m n : ℝ) + 1)) - 1)) +
          2 * (m n : ℝ) / (ℓ n : ℝ) + 1 / (4 * ((n + 1 : ℕ) : ℝ) ^ c) := by
      rw [tvDist_comm]
      refine (tvDist_map_le _ _ emb).trans ?_
      exact (tvDist_uniform_bind_le _ _).trans (hK1_bound v hv_S₁)
    calc tvDist (Y_samp.dist n) (R_out.dist n x)
        ≤ tvDist (Y_samp.dist n) idealY + tvDist idealY (R_out.dist n x) := tvDist_triangle _ _ _
      _ ≤ tvDist (Y_samp.dist n) idealY +
          (tvDist idealY idealR + tvDist idealR (R_out.dist n x)) :=
          add_le_add le_rfl (tvDist_triangle _ _ _)
      _ = tvDist (Y_samp.dist n) idealY + tvDist idealY idealR +
          tvDist (R_out.dist n x) idealR := by rw [tvDist_comm idealR]; ring
      _ ≤ _ := by linarith

/-- **Lemma 35 (repaired denominator `m + 1`, odd `m = 2k + 1`)**: Follows directly from
`lemma35_sharp` (see `README.md` `## Formalization Notes` and `proposition37_literal_false` for the
counterexample refuting the literal printed `m + 2` denominator typo in Proposition 37 / Lemma 35).
-/
theorem lemma35 {m : ℕ → ℕ} (hm_poly : PolynomiallyBounded m)
    (hm_odd : ∀ᶠ n in atTop, Odd (m n))
    {t ε : ℕ → ℝ} (hε_nn : ∀ᶠ n in atTop, 0 ≤ ε n)
    {L L' : BitPromiseProblem} {R : NonuniformAlgorithm}
    (hR_red : IsFReductionWithError R m (majFamily m) L L' ε)
    (hR_loss : IsLossyFReduction R m t)
    (hno_ne : ∀ᶠ n in atTop, (noSlice L n).Nonempty)
    (hyes_ne : ∀ᶠ n in atTop, (yesSlice L n).Nonempty)
    (c : ℕ) :
    ∃ (Y N : NonuniformSampler) (R_out : NonuniformAlgorithm),
      ∀ᶠ n in atTop,
        ((N.dist n).toOuterMeasure L'.noᶜ).toReal ≤ ε n ∧
        ((Y.dist n).toOuterMeasure L'.yesᶜ).toReal ≤ ε n ∧
        (∀ x ∈ noSlice L n, tvDist (N.dist n) (R_out.dist n x) ≤
          min (Real.sqrt ((t n + 1) * Real.log 2 / ((m n : ℝ) + 1)))
            (1 - (2 : ℝ) ^ (-(2 * t n / ((m n : ℝ) + 1)) - 3)) + 1 / (n : ℝ) ^ c) ∧
        (∀ x ∈ yesSlice L n, tvDist (Y.dist n) (R_out.dist n x) ≤
          min (Real.sqrt ((t n + 1) * Real.log 2 / ((m n : ℝ) + 1)))
            (1 - (2 : ℝ) ^ (-(2 * t n / ((m n : ℝ) + 1)) - 3)) + 1 / (n : ℝ) ^ c) := by
  obtain ⟨Y, N, R_out, hspec⟩ := lemma35_sharp hm_poly hm_odd hε_nn hR_red hR_loss hno_ne hyes_ne c
  refine ⟨Y, N, R_out, ?_⟩
  filter_upwards [hspec] with n ⟨hN, hY, htvN, htvY⟩
  have hmono :
      min (Real.sqrt (t n * Real.log 2 / ((m n : ℝ) + 1)))
        (1 - (2 : ℝ) ^ (-(2 * t n / ((m n : ℝ) + 1)) - 1)) ≤
      min (Real.sqrt ((t n + 1) * Real.log 2 / ((m n : ℝ) + 1)))
        (1 - (2 : ℝ) ^ (-(2 * t n / ((m n : ℝ) + 1)) - 3)) := by
    refine min_le_min ?_ ?_
    · refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg (by norm_num)))
        (by positivity))
    · apply sub_le_sub_left
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  exact ⟨hN, hY, fun x hx => (htvN x hx).trans (by linarith),
    fun x hx => (htvY x hx).trans (by linarith)⟩

end Papers.lipics_itcs_2020_81
