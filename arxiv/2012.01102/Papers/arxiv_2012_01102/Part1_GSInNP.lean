module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Acclavio, Ross Horne, Lutz
   Straßburger, "An Analytic Propositional Proof System on Graphs", arXiv:2012.01102,
   https://arxiv.org/abs/2012.01102, DOI: https://doi.org/10.46298/lmcs-18(4:1)2022. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_01102.Part1_GSInNPComplete
public import PaperLib.Computability.Complexity.PolynomialTime.BinaryNatList
import PaperLib.Computability.Complexity.BinaryArith.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Basic.Finite.Sum

/-!
# Polynomial-Time Verification and NP Membership of `GS` Provability

Proves that the `GS` proof certificate verifier `verifyGSProof` is computable in polynomial time
(`computableInPolyTime_verifyGSProof`), lifts it to binary witness bit-strings via
`decodeBinaryNatList` (`computableInPolyTime_verifyGSProofBits`), and combines soundness
(`verifyGSProof_sound`) and completeness (`verifyGSProof_complete`) to establish that `GS`
provability is in NP (`gsProves_inNP`, matching `obs:cook-reckhow` and the NP upper bound of
`cor:NP`). Uses only standard Lean axioms.
-/

namespace Papers.arxiv_2012_01102

open Computability

public section

/-! ### 1. Polymorphic Polynomial-Time Combinators for Certificate Accessors -/

section PolyHelpers
variable {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma plift [Finite αΓ] {f : α → β} (hf : ComputableInPolyTime ea eb f) :
    ComputableInPolyTime (encodeProdList ea unaryUnit) eb (fun p : α × ℕ ↦ f p.1) :=
  (computableInPolyTime_fst ea unaryUnit).comp hf

private lemma pvar [Finite αΓ] :
    ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (Prod.snd : α × ℕ → ℕ) :=
  computableInPolyTime_snd ea unaryUnit

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma pbeq {f g : α → Bool} (hf : ComputableInPolyTime ea encodeBool f)
    (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.beq_bool hg).of_eq fun x ↦ by cases f x <;> cases g x <;> rfl

private lemma pgetB {f : α → List Bool} {i : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hi : ComputableInPolyTime ea unaryUnit i) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (i x) false) :=
  (hf.prodMk hi).comp computableInPolyTime_list_getD

private lemma pgetBin {L : α → List ℕ} {i : α → ℕ}
    (hL : ComputableInPolyTime ea encodeBinaryNatList L)
    (hi : ComputableInPolyTime ea unaryUnit i) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ (L x).getD (i x) 0) :=
  (hL.prodMk hi).comp computableInPolyTime_binaryNatList_getD

private lemma pminU {a b : α → ℕ}
    (ha : ComputableInPolyTime ea encodeBinaryNat a)
    (hb : ComputableInPolyTime ea unaryUnit b) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ min (a x) (b x)) :=
  (ha.prodMk hb).comp computableInPolyTime_binaryNat_min_unary

private lemma pbinEq {a b : α → ℕ}
    (ha : ComputableInPolyTime ea encodeBinaryNat a)
    (hb : ComputableInPolyTime ea encodeBinaryNat b) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (a x = b x)) :=
  (ha.prodMk hb).comp computableInPolyTime_binaryNat_eq

private lemma pbinEq1 [Finite αΓ] {a : α → ℕ}
    (ha : ComputableInPolyTime ea encodeBinaryNat a) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (a x = 1)) :=
  pbinEq ha (pconst 1)

private lemma pgStride [Finite αΓ] {N : α → ℕ} (hN : ComputableInPolyTime ea unaryUnit N) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ gStride (N x)) :=
  (padd (padd (pconst 1) hN) (pmul hN hN)).of_eq fun x ↦ (gStride_def (N x)).symm

private lemma pwStride [Finite αΓ] {N : α → ℕ} (hN : ComputableInPolyTime ea unaryUnit N) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ wStride (N x)) :=
  (padd (padd (pconst 3) (pmul (pconst 2) hN)) (pmul hN hN)).of_eq fun x ↦ (wStride_def (N x)).symm

private lemma pgBase [Finite αΓ] {N t : α → ℕ}
    (hN : ComputableInPolyTime ea unaryUnit N) (ht : ComputableInPolyTime ea unaryUnit t) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ gBase (N x) (t x)) :=
  (padd (pconst 1) (pmul ht (pgStride hN))).of_eq fun x ↦ (gBase_def (N x) (t x)).symm

private lemma pwBase [Finite αΓ] {N k t : α → ℕ}
    (hN : ComputableInPolyTime ea unaryUnit N) (hk : ComputableInPolyTime ea unaryUnit k)
    (ht : ComputableInPolyTime ea unaryUnit t) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ wBase (N x) (k x) (t x)) :=
  (padd (padd (pconst 1) (pmul (padd hk (pconst 1)) (pgStride hN)))
    (pmul ht (pwStride hN))).of_eq fun x ↦ (wBase_def (N x) (k x) (t x)).symm

private lemma pblockCard [Finite αΓ] {W : α → List ℕ} {N t : α → ℕ}
    (hW : ComputableInPolyTime ea encodeBinaryNatList W)
    (hN : ComputableInPolyTime ea unaryUnit N) (ht : ComputableInPolyTime ea unaryUnit t) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ blockCard (W x) (N x) (t x)) :=
  (pminU (pgetBin hW (pgBase hN ht)) (padd hN (pconst 1))).of_eq fun x ↦
    (blockCard_def (W x) (N x) (t x)).symm

private lemma pblockLbl [Finite αΓ] {W : α → List ℕ} {N t v : α → ℕ}
    (hW : ComputableInPolyTime ea encodeBinaryNatList W)
    (hN : ComputableInPolyTime ea unaryUnit N) (ht : ComputableInPolyTime ea unaryUnit t)
    (hv : ComputableInPolyTime ea unaryUnit v) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ blockLbl (W x) (N x) (t x) (v x)) :=
  (pgetBin hW (padd (padd (pgBase hN ht) (pconst 1)) hv)).of_eq fun x ↦
    (blockLbl_def (W x) (N x) (t x) (v x)).symm

private lemma pblockAdj [Finite αΓ] {W : α → List ℕ} {N t u v : α → ℕ}
    (hW : ComputableInPolyTime ea encodeBinaryNatList W)
    (hN : ComputableInPolyTime ea unaryUnit N) (ht : ComputableInPolyTime ea unaryUnit t)
    (hu : ComputableInPolyTime ea unaryUnit u) (hv : ComputableInPolyTime ea unaryUnit v) :
    ComputableInPolyTime ea encodeBool (fun x ↦ blockAdj (W x) (N x) (t x) (u x) (v x)) :=
  (pbinEq1 (pgetBin hW (padd (padd (padd (padd (pgBase hN ht) (pconst 1)) hN)
    (pmul hu hN)) hv))).of_eq fun x ↦ (blockAdj_def (W x) (N x) (t x) (u x) (v x)).symm

private lemma pstepP1 [Finite αΓ] {W : α → List ℕ} {N b : α → ℕ}
    (hW : ComputableInPolyTime ea encodeBinaryNatList W)
    (hN : ComputableInPolyTime ea unaryUnit N) (hb : ComputableInPolyTime ea unaryUnit b) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ stepP1 (W x) (N x) (b x)) :=
  (pminU (pgetBin hW (padd hb (pconst 1))) (padd hN (pconst 1))).of_eq fun x ↦
    (stepP1_def (W x) (N x) (b x)).symm

private lemma pstepP2 [Finite αΓ] {W : α → List ℕ} {N b : α → ℕ}
    (hW : ComputableInPolyTime ea encodeBinaryNatList W)
    (hN : ComputableInPolyTime ea unaryUnit N) (hb : ComputableInPolyTime ea unaryUnit b) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ stepP2 (W x) (N x) (b x)) :=
  (pminU (pgetBin hW (padd hb (pconst 2))) (padd hN (pconst 1))).of_eq fun x ↦
    (stepP2_def (W x) (N x) (b x)).symm

private lemma pstepMap [Finite αΓ] {W : α → List ℕ} {N b u : α → ℕ}
    (hW : ComputableInPolyTime ea encodeBinaryNatList W)
    (hN : ComputableInPolyTime ea unaryUnit N) (hb : ComputableInPolyTime ea unaryUnit b)
    (hu : ComputableInPolyTime ea unaryUnit u) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ stepMap (W x) (N x) (b x) (u x)) :=
  (pminU (pgetBin hW (padd (padd hb (pconst 3)) hu)) (padd hN (pconst 1))).of_eq fun x ↦
    (stepMap_def (W x) (N x) (b x) (u x)).symm

private lemma pstepRole [Finite αΓ] {W : α → List ℕ} {N b u : α → ℕ}
    (hW : ComputableInPolyTime ea encodeBinaryNatList W)
    (hN : ComputableInPolyTime ea unaryUnit N) (hb : ComputableInPolyTime ea unaryUnit b)
    (hu : ComputableInPolyTime ea unaryUnit u) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ stepRole (W x) (N x) (b x) (u x)) :=
  (pminU (pgetBin hW (padd (padd (padd hb (pconst 3)) hN) hu))
    (padd (pmul (pconst 2) hN) (pconst 1))).of_eq fun x ↦
    (stepRole_def (W x) (N x) (b x) (u x)).symm

private lemma pstepPAdj [Finite αΓ] {W : α → List ℕ} {N b i j : α → ℕ}
    (hW : ComputableInPolyTime ea encodeBinaryNatList W)
    (hN : ComputableInPolyTime ea unaryUnit N) (hb : ComputableInPolyTime ea unaryUnit b)
    (hi : ComputableInPolyTime ea unaryUnit i) (hj : ComputableInPolyTime ea unaryUnit j) :
    ComputableInPolyTime ea encodeBool (fun x ↦ stepPAdj (W x) (N x) (b x) (i x) (j x)) :=
  (pbinEq1 (pgetBin hW (padd (padd (padd (padd hb (pconst 3)) (pmul (pconst 2) hN))
    (pmul hi hN)) hj))).of_eq fun x ↦ (stepPAdj_def (W x) (N x) (b x) (i x) (j x)).symm

private lemma pisDualNatB [Finite αΓ] {x y : α → ℕ}
    (hx : ComputableInPolyTime ea encodeBinaryNat x)
    (hy : ComputableInPolyTime ea encodeBinaryNat y) :
    ComputableInPolyTime ea encodeBool (fun a ↦ isDualNatB (x a) (y a)) := by
  have hxMod := hx.comp computableInPolyTime_modTwo_binary
  have hx1 := (hx.prodMk (pconst 1)).comp computableInPolyTime_add_binary
  have hy1 := (hy.prodMk (pconst 1)).comp computableInPolyTime_add_binary
  exact (((hxMod.not.and (pbinEq hy hx1)).or (hxMod.and (pbinEq hx hy1)))).of_eq fun a ↦
    (isDualNatB_def (x a) (y a)).symm

private lemma pssdrExpectedAdj [Finite αΓ] {W : α → List ℕ} {N t b x y : α → ℕ}
    (hW : ComputableInPolyTime ea encodeBinaryNatList W)
    (hN : ComputableInPolyTime ea unaryUnit N) (ht : ComputableInPolyTime ea unaryUnit t)
    (hb : ComputableInPolyTime ea unaryUnit b) (hx : ComputableInPolyTime ea unaryUnit x)
    (hy : ComputableInPolyTime ea unaryUnit y) :
    ComputableInPolyTime ea encodeBool
      (fun a ↦ ssdrExpectedAdj (W a) (N a) (t a) (b a) (x a) (y a)) := by
  have hrx := pstepRole hW hN hb hx
  have hry := pstepRole hW hN hb hy
  have hcond := ((peq hrx (pconst 1)).and (peq hry (pconst 2))).or
    ((peq hrx (pconst 2)).and (peq hry (pconst 1)))
  exact (hcond.ite (pconst false) (pblockAdj hW hN ht hx hy)).of_eq fun a ↦
    (ssdrExpectedAdj_def (W a) (N a) (t a) (b a) (x a) (y a)).symm

private lemma ppdrIdx [Finite αΓ] {m r : α → ℕ}
    (hm : ComputableInPolyTime ea unaryUnit m) (hr : ComputableInPolyTime ea unaryUnit r) :
    ComputableInPolyTime ea unaryUnit (fun a ↦ pdrIdx (m a) (r a)) :=
  ((ple hr hm).ite (psub hr (pconst 1)) (psub hr (padd (pconst 1) hm))).of_eq fun a ↦ by
    rw [pdrIdx_def]; simp

private lemma ppdrExpectedAdj [Finite αΓ] {W : α → List ℕ} {N t b m x y : α → ℕ}
    (hW : ComputableInPolyTime ea encodeBinaryNatList W)
    (hN : ComputableInPolyTime ea unaryUnit N) (ht : ComputableInPolyTime ea unaryUnit t)
    (hb : ComputableInPolyTime ea unaryUnit b) (hm : ComputableInPolyTime ea unaryUnit m)
    (hx : ComputableInPolyTime ea unaryUnit x) (hy : ComputableInPolyTime ea unaryUnit y) :
    ComputableInPolyTime ea encodeBool
      (fun a ↦ pdrExpectedAdj (W a) (N a) (t a) (b a) (m a) (x a) (y a)) := by
  have hrx := pstepRole hW hN hb hx
  have hry := pstepRole hW hN hb hy
  have hc1 := ((peq hrx (pconst 0)).or (peq hry (pconst 0))).or (peq hrx hry)
  have hmx := plt hm hrx
  have hmy := plt hm hry
  have hc2 := (pbeq hmx hmy).not
  have hc3 := hmx.not
  have hpadj := pstepPAdj hW hN hb (ppdrIdx hm hrx) (ppdrIdx hm hry)
  exact (hc1.ite (pblockAdj hW hN ht hx hy)
    (hc2.ite (pconst false) (hc3.ite hpadj.not hpadj))).of_eq fun a ↦
    (pdrExpectedAdj_def (W a) (N a) (t a) (b a) (m a) (x a) (y a)).symm

/-! ### 2. Polynomial-Time Primality Checker `isPrimeB` -/

private lemma pprimeClosureInit [Finite αΓ] {m u v : α → ℕ}
    (hm : ComputableInPolyTime ea unaryUnit m)
    (hu : ComputableInPolyTime ea unaryUnit u) (hv : ComputableInPolyTime ea unaryUnit v) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ primeClosureInit (m a) (u a) (v a)) :=
  (hm.build_bool_list ((peq pvar (plift hu)).or (peq pvar (plift hv)))).of_eq fun a ↦
    (primeClosureInit_def (m a) (u a) (v a)).symm

private lemma pprimeClosureStep [Finite αΓ] {W : α → List ℕ} {N b m : α → ℕ}
    {mask : α → List Bool}
    (hW : ComputableInPolyTime ea encodeBinaryNatList W)
    (hN : ComputableInPolyTime ea unaryUnit N) (hb : ComputableInPolyTime ea unaryUnit b)
    (hm : ComputableInPolyTime ea unaryUnit m)
    (hmask : ComputableInPolyTime ea (id : List Bool → List Bool) mask) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ primeClosureStep (stepPAdj (W a) (N a) (b a)) (m a) (mask a)) := by
  have hW1 := plift hW; have hN1 := plift hN; have hb1 := plift hb
  have hm1 := plift hm; have hmk1 := plift hmask; have hw1 := pvar (ea := ea)
  have hW2 := plift hW1; have hN2 := plift hN1; have hb2 := plift hb1
  have hm2 := plift hm1; have hmk2 := plift hmk1; have hw2 := plift hw1
  have hx2 := pvar (ea := encodeProdList ea unaryUnit)
  have hW3 := plift hW2; have hN3 := plift hN2; have hb3 := plift hb2
  have hmk3 := plift hmk2; have hw3 := plift hw2; have hx3 := plift hx2
  have hy3 := pvar (ea := encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
  have hinner3 := ((pgetB hmk3 hx3).and (pgetB hmk3 hy3)).and
    (pbeq (pstepPAdj hW3 hN3 hb3 hw3 hx3) (pstepPAdj hW3 hN3 hb3 hw3 hy3)).not
  have hinner2 := hm2.exists_lt hinner3
  have hinner1 := (pgetB hmk1 hw1).or (hm1.exists_lt hinner2)
  exact (hm.build_bool_list hinner1).of_eq fun a ↦
    (primeClosureStep_def (stepPAdj (W a) (N a) (b a)) (m a) (mask a)).symm

private lemma pprimeClosure [Finite αΓ] {W : α → List ℕ} {N b m u v : α → ℕ}
    (hW : ComputableInPolyTime ea encodeBinaryNatList W)
    (hN : ComputableInPolyTime ea unaryUnit N) (hb : ComputableInPolyTime ea unaryUnit b)
    (hm : ComputableInPolyTime ea unaryUnit m)
    (hu : ComputableInPolyTime ea unaryUnit u) (hv : ComputableInPolyTime ea unaryUnit v) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ primeClosure (stepPAdj (W a) (N a) (b a)) (m a) (u a) (v a)) := by
  let init : α → List Bool := fun a ↦ primeClosureInit (m a) (u a) (v a)
  let step : (α × ℕ) × List Bool → List Bool := fun q ↦
    primeClosureStep (stepPAdj (W q.1.1) (N q.1.1) (b q.1.1)) (m q.1.1) q.2
  have hinit : ComputableInPolyTime ea (id : List Bool → List Bool) init :=
    pprimeClosureInit hm hu hv
  have hstep : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool) step :=
    pprimeClosureStep (pfst.comp (plift hW)) (pfst.comp (plift hN))
      (pfst.comp (plift hb)) (pfst.comp (plift hm)) psnd
  have hinv : ∀ a j, iterUnary step init a j =
      (primeClosureStep (stepPAdj (W a) (N a) (b a)) (m a))^[j]
        (primeClosureInit (m a) (u a) (v a)) := fun a j ↦ by
    induction j with
    | zero => rw [iterUnary_zero, Function.iterate_zero_apply]
    | succ j ih => rw [iterUnary_succ, Function.iterate_succ_apply', ← ih]
  have hlen : ∀ a j, (iterUnary step init a j).length = m a := fun a j ↦ by
    cases j with
    | zero => rw [iterUnary_zero]; dsimp only [init]; rw [primeClosureInit_def]; simp
    | succ j => rw [iterUnary_succ]; dsimp only [step]; rw [primeClosureStep_def]; simp
  obtain ⟨B, hB⟩ := hm.exists_output_length_poly
  have hiter := hm.iterate_unary hinit hstep B fun a j _ ↦ by
    rw [hlen a j]
    simpa [length_unaryUnit] using hB a
  exact hiter.of_eq fun a ↦ by rw [hinv a (m a), ← primeClosure_def]

private lemma pisPrimeB [Finite αΓ] {W : α → List ℕ} {N b m : α → ℕ}
    (hW : ComputableInPolyTime ea encodeBinaryNatList W)
    (hN : ComputableInPolyTime ea unaryUnit N) (hb : ComputableInPolyTime ea unaryUnit b)
    (hm : ComputableInPolyTime ea unaryUnit m) :
    ComputableInPolyTime ea encodeBool (fun a ↦ isPrimeB (stepPAdj (W a) (N a) (b a)) (m a)) := by
  have hW1 := plift hW; have hN1 := plift hN; have hb1 := plift hb
  have hm1 := plift hm; have hu1 := pvar (ea := ea)
  have hW2 := plift hW1; have hN2 := plift hN1; have hb2 := plift hb1
  have hm2 := plift hm1; have hu2 := plift hu1
  have hv2 := pvar (ea := encodeProdList ea unaryUnit)
  have hcl3 := pprimeClosure (plift hW2) (plift hN2) (plift hb2)
    (plift hm2) (plift hu2) (plift hv2)
  have hw3 := pvar (ea := encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
  have hallW := hm2.forall_lt (pgetB hcl3 hw3)
  have hallV := hm1.forall_lt ((peq hu2 hv2).or hallW)
  exact (hm.forall_lt hallV).of_eq fun a ↦ (isPrimeB_def (stepPAdj (W a) (N a) (b a)) (m a)).symm

/-! ### 3. Polynomial-Time Step and Graph-Block Verifiers -/

private lemma pverifyGraphBlockB [Finite αΓ] {W : α → List ℕ} {N t : α → ℕ}
    (hW : ComputableInPolyTime ea encodeBinaryNatList W)
    (hN : ComputableInPolyTime ea unaryUnit N) (ht : ComputableInPolyTime ea unaryUnit t) :
    ComputableInPolyTime ea encodeBool (fun a ↦ verifyGraphBlockB (W a) (N a) (t a)) := by
  have hn := pblockCard hW hN ht
  have hW1 := plift hW; have hN1 := plift hN; have ht1 := plift ht
  have hn1 := plift hn; have hu1 := pvar (ea := ea)
  have hirr := hn.forall_lt (pblockAdj hW1 hN1 ht1 hu1 hu1).not
  have hW2 := plift hW1; have hN2 := plift hN1; have ht2 := plift ht1
  have hu2 := plift hu1; have hv2 := pvar (ea := encodeProdList ea unaryUnit)
  have hsym := hn.forall_lt (hn1.forall_lt
    (pbeq (pblockAdj hW2 hN2 ht2 hu2 hv2) (pblockAdj hW2 hN2 ht2 hv2 hu2)))
  exact (((ple hn hN).and hirr).and hsym).of_eq fun a ↦
    (verifyGraphBlockB_def (W a) (N a) (t a)).symm

private lemma pverifyFinalGraphB [Finite αΓ] {G W : α → List ℕ} {N k : α → ℕ}
    (hG : ComputableInPolyTime ea encodeBinaryNatList G)
    (hW : ComputableInPolyTime ea encodeBinaryNatList W)
    (hN : ComputableInPolyTime ea unaryUnit N) (hk : ComputableInPolyTime ea unaryUnit k) :
    ComputableInPolyTime ea encodeBool
      (fun a ↦ verifyFinalGraphB (G a) (W a) (N a) (k a)) := by
  have hG1 := plift hG; have hW1 := plift hW
  have hN1 := plift hN; have hk1 := plift hk
  have hv1 := pvar (ea := ea)
  have hlbl := hN.forall_lt
    (pbinEq (pblockLbl hW1 hN1 hk1 hv1) (pgetBin hG1 (padd (pconst 1) hv1)))
  have hG2 := plift hG1; have hW2 := plift hW1
  have hN2 := plift hN1; have hk2 := plift hk1
  have hu2 := plift hv1; have hv2 := pvar (ea := encodeProdList ea unaryUnit)
  have hGadj := pbinEq1 (pgetBin hG2 (padd (padd (padd (pconst 1) hN2) (pmul hu2 hN2)) hv2))
  have hadj := hN.forall_lt (hN1.forall_lt (pbeq (pblockAdj hW2 hN2 hk2 hu2 hv2) hGadj))
  exact (((peq (pblockCard hW hN hk) hN).and hlbl).and hadj).of_eq fun a ↦
    (verifyFinalGraphB_def (G a) (W a) (N a) (k a)).symm

private lemma pverifyAidrB [Finite αΓ] {W : α → List ℕ} {N t b : α → ℕ}
    (hW : ComputableInPolyTime ea encodeBinaryNatList W)
    (hN : ComputableInPolyTime ea unaryUnit N) (ht : ComputableInPolyTime ea unaryUnit t)
    (hb : ComputableInPolyTime ea unaryUnit b) :
    ComputableInPolyTime ea encodeBool (fun a ↦ verifyAidrB (W a) (N a) (t a) (b a)) := by
  have ht' := padd ht (pconst 1)
  have hn1 := pblockCard hW hN ht
  have hn2 := pblockCard hW hN ht'
  have hu := pstepP1 hW hN hb
  have hv := pstepP2 hW hN hb
  have hW1 := plift hW; have hN1 := plift hN; have ht1 := plift ht
  have ht1' := plift ht'; have hb1 := plift hb
  have hn1_1 := plift hn1; have hn2_1 := plift hn2
  have hu1 := plift hu; have hv1 := plift hv
  have hx1 := pvar (ea := ea)
  have hfx1 := pstepMap hW1 hN1 hb1 hx1
  have hW2 := plift hW1; have hN2 := plift hN1; have ht2 := plift ht1
  have ht2' := plift ht1'; have hb2 := plift hb1
  have hx2 := plift hx1; have hy2 := pvar (ea := encodeProdList ea unaryUnit)
  have hfx2 := pstepMap hW2 hN2 hb2 hx2
  have hfy2 := pstepMap hW2 hN2 hb2 hy2
  have c1 := (((peq hn2 (padd hn1 (pconst 2))).and (plt hu hn2)).and (plt hv hn2)).and
    (peq hu hv).not
  have c2 := hn1.forall_lt (((plt hfx1 hn2_1).and (peq hfx1 hu1).not).and (peq hfx1 hv1).not)
  have c3 := hn1.forall_lt (hn1_1.forall_lt ((peq hx2 hy2).or (peq hfx2 hfy2).not))
  have c4 := hn1.forall_lt (pbinEq (pblockLbl hW1 hN1 ht1' hfx1) (pblockLbl hW1 hN1 ht1 hx1))
  have c5 := pisDualNatB (pblockLbl hW hN ht' hu) (pblockLbl hW hN ht' hv)
  have c6 := hn1.forall_lt (hn1_1.forall_lt
    (pbeq (pblockAdj hW2 hN2 ht2' hfx2 hfy2) (pblockAdj hW2 hN2 ht2 hx2 hy2)))
  have c7 := (pblockAdj hW hN ht' hu hv).not
  have c8 := hn1.forall_lt
    (pbeq (pblockAdj hW1 hN1 ht1' hfx1 hu1) (pblockAdj hW1 hN1 ht1' hfx1 hv1))
  exact (((((((c1.and c2).and c3).and c4).and c5).and c6).and c7).and c8).of_eq fun a ↦
    (verifyAidrB_def (W a) (N a) (t a) (b a)).symm

private lemma pverifySsdrB [Finite αΓ] {W : α → List ℕ} {N t b : α → ℕ}
    (hW : ComputableInPolyTime ea encodeBinaryNatList W)
    (hN : ComputableInPolyTime ea unaryUnit N) (ht : ComputableInPolyTime ea unaryUnit t)
    (hb : ComputableInPolyTime ea unaryUnit b) :
    ComputableInPolyTime ea encodeBool (fun a ↦ verifySsdrB (W a) (N a) (t a) (b a)) := by
  have ht' := padd ht (pconst 1)
  have hn1 := pblockCard hW hN ht; have hn2 := pblockCard hW hN ht'
  have hW1 := plift hW; have hN1 := plift hN; have ht1 := plift ht
  have ht1' := plift ht'; have hb1 := plift hb; have hn1_1 := plift hn1
  have hx1 := pvar (ea := ea)
  have hmx1 := pstepMap hW1 hN1 hb1 hx1; have hrx1 := pstepRole hW1 hN1 hb1 hx1
  have hW2 := plift hW1; have hN2 := plift hN1; have ht2 := plift ht1
  have ht2' := plift ht1'; have hb2 := plift hb1; have hn1_2 := plift hn1_1
  have hx2 := plift hx1; have hy2 := pvar (ea := encodeProdList ea unaryUnit)
  have hmx2 := pstepMap hW2 hN2 hb2 hx2; have hmy2 := pstepMap hW2 hN2 hb2 hy2
  have hry2 := pstepRole hW2 hN2 hb2 hy2
  have hW3 := plift hW2; have hN3 := plift hN2; have ht3 := plift ht2
  have hb3 := plift hb2; have hx3 := plift hx2; have hy3 := plift hy2
  have hz3 := pvar (ea := encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
  have hrz3 := pstepRole hW3 hN3 hb3 hz3
  have c1 := peq hn1 hn2
  have c2 := hn1.forall_lt (plt hmx1 hn1_1)
  have c3 := hn1.forall_lt (hn1_1.forall_lt ((peq hx2 hy2).or (peq hmx2 hmy2).not))
  have c4 := hn1.forall_lt (plt hrx1 (pconst 3))
  have c5 := hn1.exists_lt (peq hrx1 (pconst 2))
  have c6 := hn1.exists_lt ((peq hrx1 (pconst 1)).and
    (hn1_1.forall_lt ((peq hry2 (pconst 2)).not.or (pblockAdj hW2 hN2 ht2 hx2 hy2))))
  have c7 := hn1.forall_lt ((peq hrx1 (pconst 1)).not.or
    (hn1_1.forall_lt ((peq hry2 (pconst 2)).not.or
      (hn1_2.forall_lt ((peq hrz3 (pconst 2)).not.or
        (pbeq (pblockAdj hW3 hN3 ht3 hx3 hy3) (pblockAdj hW3 hN3 ht3 hx3 hz3)))))))
  have c8 := hn1.forall_lt ((peq hrx1 (pconst 0)).not.or
    (hn1_1.forall_lt ((peq hry2 (pconst 0)).or
      (hn1_2.forall_lt ((peq hrz3 (pconst 0)).or
        (pbeq (pblockAdj hW3 hN3 ht3 hx3 hy3) (pblockAdj hW3 hN3 ht3 hx3 hz3)))))))
  have c9 := hn1.forall_lt (pbinEq (pblockLbl hW1 hN1 ht1' hmx1) (pblockLbl hW1 hN1 ht1 hx1))
  have c10 := hn1.forall_lt (hn1_1.forall_lt
    (pbeq (pblockAdj hW2 hN2 ht2' hmx2 hmy2) (pssdrExpectedAdj hW2 hN2 ht2 hb2 hx2 hy2)))
  exact (((((((((c1.and c2).and c3).and c4).and c5).and c6).and c7).and c8).and c9).and c10).of_eq
    fun a ↦ (verifySsdrB_def (W a) (N a) (t a) (b a)).symm

private lemma pverifyPdrB_part1 [Finite αΓ] {W : α → List ℕ} {N t b : α → ℕ}
    (hW : ComputableInPolyTime ea encodeBinaryNatList W)
    (hN : ComputableInPolyTime ea unaryUnit N) (ht : ComputableInPolyTime ea unaryUnit t)
    (hb : ComputableInPolyTime ea unaryUnit b) :
    ComputableInPolyTime ea encodeBool (fun a ↦
      let n₁ := blockCard (W a) (N a) (t a)
      let n₂ := blockCard (W a) (N a) (t a + 1)
      let m := stepP1 (W a) (N a) (b a)
      decide (n₁ = n₂) && decide (4 ≤ m) && decide (m ≤ n₁) &&
        ((List.range m).all fun i ↦ !(stepPAdj (W a) (N a) (b a) i i)) &&
        ((List.range m).all fun i ↦ (List.range m).all fun j ↦
          decide (stepPAdj (W a) (N a) (b a) i j = stepPAdj (W a) (N a) (b a) j i)) &&
        isPrimeB (stepPAdj (W a) (N a) (b a)) m &&
        ((List.range n₁).all fun x ↦ decide (stepMap (W a) (N a) (b a) x < n₁)) &&
        ((List.range n₁).all fun x ↦ (List.range n₁).all fun y ↦
          decide (x = y) || !(decide (stepMap (W a) (N a) (b a) x =
            stepMap (W a) (N a) (b a) y)))) := by
  have ht' := padd ht (pconst 1)
  have hn1 := pblockCard hW hN ht; have hn2 := pblockCard hW hN ht'
  have hm := pstepP1 hW hN hb
  have hW1 := plift hW; have hN1 := plift hN; have hb1 := plift hb
  have hn1_1 := plift hn1; have hm1 := plift hm
  have hx1 := pvar (ea := ea)
  have hW2 := plift hW1; have hN2 := plift hN1; have hb2 := plift hb1
  have hx2 := plift hx1; have hy2 := pvar (ea := encodeProdList ea unaryUnit)
  have c1 := ((peq hn1 hn2).and (ple (pconst 4) hm)).and (ple hm hn1)
  have c2 := hm.forall_lt (pstepPAdj hW1 hN1 hb1 hx1 hx1).not
  have c3 := hm.forall_lt (hm1.forall_lt
    (pbeq (pstepPAdj hW2 hN2 hb2 hx2 hy2) (pstepPAdj hW2 hN2 hb2 hy2 hx2)))
  have c4 := pisPrimeB hW hN hb hm
  have c5 := hn1.forall_lt (plt (pstepMap hW1 hN1 hb1 hx1) hn1_1)
  have c6 := hn1.forall_lt (hn1_1.forall_lt
    ((peq hx2 hy2).or (peq (pstepMap hW2 hN2 hb2 hx2) (pstepMap hW2 hN2 hb2 hy2)).not))
  exact (((((c1.and c2).and c3).and c4).and c5).and c6)

private lemma pverifyPdrB [Finite αΓ] {W : α → List ℕ} {N t b : α → ℕ}
    (hW : ComputableInPolyTime ea encodeBinaryNatList W)
    (hN : ComputableInPolyTime ea unaryUnit N) (ht : ComputableInPolyTime ea unaryUnit t)
    (hb : ComputableInPolyTime ea unaryUnit b) :
    ComputableInPolyTime ea encodeBool (fun a ↦ verifyPdrB (W a) (N a) (t a) (b a)) := by
  have ht' := padd ht (pconst 1)
  have hn1 := pblockCard hW hN ht; have hm := pstepP1 hW hN hb
  have hW1 := plift hW; have hN1 := plift hN; have ht1 := plift ht
  have ht1' := plift ht'; have hb1 := plift hb
  have hn1_1 := plift hn1; have hm1 := plift hm
  have hx1 := pvar (ea := ea)
  have hmx1 := pstepMap hW1 hN1 hb1 hx1; have hrx1 := pstepRole hW1 hN1 hb1 hx1
  have hW2 := plift hW1; have hN2 := plift hN1; have ht2 := plift ht1
  have ht2' := plift ht1'; have hb2 := plift hb1
  have hn1_2 := plift hn1_1; have hm2 := plift hm1
  have hx2 := plift hx1; have hy2 := pvar (ea := encodeProdList ea unaryUnit)
  have hmx2 := pstepMap hW2 hN2 hb2 hx2; have hmy2 := pstepMap hW2 hN2 hb2 hy2
  have hrx2 := pstepRole hW2 hN2 hb2 hx2; have hry2 := pstepRole hW2 hN2 hb2 hy2
  have hW3 := plift hW2; have hN3 := plift hN2; have ht3 := plift ht2
  have hb3 := plift hb2; have hx3 := plift hx2; have hy3 := plift hy2
  have hz3 := pvar (ea := encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
  have hrz3 := pstepRole hW3 hN3 hb3 hz3
  have p1 := pverifyPdrB_part1 hW hN ht hb
  have c7 := hn1.forall_lt (plt hrx1 (padd (pconst 1) (pmul (pconst 2) hm1)))
  have c8 := hm.forall_lt (hn1_1.exists_lt (peq hry2 (padd (pconst 1) hx2)))
  have c9 := hn1.forall_lt ((peq hrx1 (pconst 0)).not.or
    (hn1_1.forall_lt ((peq hry2 (pconst 0)).or
      (hn1_2.forall_lt ((peq hrz3 (pconst 0)).or
        (pbeq (pblockAdj hW3 hN3 ht3 hx3 hy3) (pblockAdj hW3 hN3 ht3 hx3 hz3)))))))
  have c10 := hn1.forall_lt (pbinEq (pblockLbl hW1 hN1 ht1' hmx1) (pblockLbl hW1 hN1 ht1 hx1))
  have hidxEq2 := peq (ppdrIdx hm2 hrx2) (ppdrIdx hm2 hry2)
  have hsideEq2 := pbeq (plt hm2 hrx2) (plt hm2 hry2)
  have hadj2 := pblockAdj hW2 hN2 ht2 hx2 hy2
  have c11 := hn1.forall_lt ((peq hrx1 (pconst 0)).or
    (hn1_1.forall_lt ((peq hry2 (pconst 0)).or
      ((hidxEq2.or hadj2).and ((hidxEq2.not.or hsideEq2).or hadj2.not)))))
  have c12 := hn1.forall_lt (hn1_1.forall_lt
    (pbeq (pblockAdj hW2 hN2 ht2' hmx2 hmy2) (ppdrExpectedAdj hW2 hN2 ht2 hb2 hm2 hx2 hy2)))
  exact ((((((p1.and c7).and c8).and c9).and c10).and c11).and c12).of_eq fun a ↦
    (verifyPdrB_def (W a) (N a) (t a) (b a)).symm

private lemma pverifyStepB [Finite αΓ] {W : α → List ℕ} {N k t : α → ℕ}
    (hW : ComputableInPolyTime ea encodeBinaryNatList W)
    (hN : ComputableInPolyTime ea unaryUnit N) (hk : ComputableInPolyTime ea unaryUnit k)
    (ht : ComputableInPolyTime ea unaryUnit t) :
    ComputableInPolyTime ea encodeBool (fun a ↦ verifyStepB (W a) (N a) (k a) (t a)) := by
  have hb := pwBase hN hk ht
  have htag := pminU (pgetBin hW hb) (pconst 3)
  exact ((peq htag (pconst 0)).ite (pverifyAidrB hW hN ht hb)
    ((peq htag (pconst 1)).ite (pverifySsdrB hW hN ht hb)
      ((peq htag (pconst 2)).ite (pverifyPdrB hW hN ht hb) (pconst false)))).of_eq fun a ↦ by
    rw [verifyStepB_def]; simp

end PolyHelpers

/-! ### 4. Polynomial-Time Verifier and NP Membership of `GS` Provability -/

/-- The `GS` proof certificate verifier `verifyGSProof` is computable in polynomial time under
`encodeBinaryNatList` for both the target graph and the proof certificate. -/
public theorem computableInPolyTime_verifyGSProof :
    ComputableInPolyTime
      (encodeProdList encodeBinaryNatList encodeBinaryNatList)
      encodeBool
      (fun p ↦ verifyGSProof p.1 p.2) := by
  let e := encodeProdList encodeBinaryNatList encodeBinaryNatList
  have hG : ComputableInPolyTime e encodeBinaryNatList Prod.fst := pfst
  have hW : ComputableInPolyTime e encodeBinaryNatList Prod.snd := psnd
  have hN := pminU (pgetBin hG (pconst 0)) (hG.comp computableInPolyTime_binaryNatList_length)
  have hk := pminU (pgetBin hW (pconst 0)) (hW.comp computableInPolyTime_binaryNatList_length)
  have hBlocks := (padd hk (pconst 1)).forall_lt
    (pverifyGraphBlockB (pfst.comp hW) (pfst.comp hN) psnd)
  have hSteps := hk.forall_lt
    (pverifyStepB (pfst.comp hW) (pfst.comp hN) (pfst.comp hk) psnd)
  have hBody := (((ple (pconst 1) hk).and hBlocks).and
    (peq (pblockCard hW hN (pconst 0)) (pconst 0))).and
    (pverifyFinalGraphB hG hW hN hk) |>.and hSteps
  exact ((peq hN (pconst 0)).ite (pconst true) hBody).of_eq fun ⟨gList, wList⟩ ↦ by
    rw [verifyGSProof_def]; simp

/-- Binary-witness verifier for `GS` provability on `Graph × List Bool`. -/
public noncomputable def verifyGSProofBits (p : Graph × List Bool) : Bool :=
  verifyGSProof (graphToNatList p.1) (decodeBinaryNatList p.2)

public theorem verifyGSProofBits_def (p : Graph × List Bool) :
    verifyGSProofBits p = verifyGSProof (graphToNatList p.1) (decodeBinaryNatList p.2) := by rfl

/-- The binary-witness verifier `verifyGSProofBits` is computable in polynomial time under
`encodeGraph` and raw binary witness strings. -/
public theorem computableInPolyTime_verifyGSProofBits :
    ComputableInPolyTime
      (encodeProdList encodeGraph (id : List Bool → List Bool))
      encodeBool
      verifyGSProofBits := by
  have hG : ComputableInPolyTime encodeGraph encodeBinaryNatList graphToNatList := by
    rcases computableInPolyTime_iff.mp (computableInPolyTime_id encodeBinaryNatList) with ⟨M⟩
    exact computableInPolyTime_iff.mpr
      ⟨{ M with outputsFun :=
        fun G ↦ by simpa [encodeGraph_def] using M.outputsFun (graphToNatList G) }⟩
  have hPair : ComputableInPolyTime
      (encodeProdList encodeGraph (id : List Bool → List Bool))
      (encodeProdList encodeBinaryNatList encodeBinaryNatList)
      (fun p ↦ (graphToNatList p.1, decodeBinaryNatList p.2)) :=
    (pfst.comp hG).prodMk (psnd.comp computableInPolyTime_decodeBinaryNatList)
  exact (hPair.comp computableInPolyTime_verifyGSProof).of_eq fun p ↦ (verifyGSProofBits_def p).symm

/-- Observation `obs:cook-reckhow` and NP upper bound of Corollary `cor:NP`: provability in the
cut-free graphical proof system `GS = {ai↓, ss↓, p↓}` belongs to NP under the canonical faithful
binary graph encoding `encodeGraph`. -/
public theorem gsProves_inNP :
    Computability.InNP encodeGraph {G : Graph | Proves GS G} := by
  rw [inNP_iff]
  refine ⟨gsWitnessBoundPoly, verifyGSProofBits, computableInPolyTime_verifyGSProofBits, fun G ↦ ?_⟩
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hP
    obtain ⟨wList, hv, hlen⟩ := verifyGSProof_complete G hP
    refine ⟨encodeBinaryNatList wList, hlen, ?_⟩
    rw [verifyGSProofBits_def, decodeBinaryNatList_encodeBinaryNatList]
    exact hv
  · rintro ⟨w, _, hv⟩
    rw [verifyGSProofBits_def] at hv
    exact verifyGSProof_sound G (decodeBinaryNatList w) hv

end

end Papers.arxiv_2012_01102
