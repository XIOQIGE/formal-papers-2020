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

public import Papers.arxiv_2012_01102.Part1_MLLHardnessSound
public import PaperLib.Computability.Complexity.KarpReduction.Basic
import PaperLib.Computability.CountingComplexity.Basic
import PaperLib.Computability.CountingComplexity.ParsimoniousCookLevin
import PaperLib.Computability.CountingComplexity.ParsimoniousSAT
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.BinaryNat
import PaperLib.Computability.Complexity.BinaryArith.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Computability and NP-Hardness of `MLL-` and `{ai↓, s}`

Proves that the two-bucket `OneInThreeSAT`-to-`MLL-` reduction `oneInThreeToMLL` is computable in
polynomial time (`computableInPolyTime_oneInThreeToMLL`), deduces NP-hardness of unit-free `MLL-`
provability (`mllProves_isNPHard`) via the Cook–Levin pipeline through `CircuitSAT` and
`OneInThreeSAT`, and transfers NP-hardness along the polynomial-time cograph translation
`MLLFormula.toGraph` to `{ai↓, s}` provability on graphs (`aidr_swir_proves_isNPHard`, supporting
Section 8 Corollaries `cor:MLL` and `cor:NP` of Acclavio–Horne–Straßburger), using only standard
Lean axioms.
-/

namespace Papers.arxiv_2012_01102

open Computability

public section

/-! ### 1. Raw Bit-List Encoding Helpers for `encodeBinaryNatList` and `parFold` -/

private lemma encodeBinaryNatList_append_local (ds₁ ds₂ : List ℕ) :
    encodeBinaryNatList (ds₁ ++ ds₂) = encodeBinaryNatList ds₁ ++ encodeBinaryNatList ds₂ := by
  simp only [encodeBinaryNatList_def, List.flatMap_append]

private lemma encodeBinaryNatList_flatMap_local {α : Type*} (L : List α) (f : α → List ℕ) :
    encodeBinaryNatList (L.flatMap f) = L.flatMap fun x ↦ encodeBinaryNatList (f x) := by
  induction L with
  | nil => simp [encodeBinaryNatList_nil]
  | cons a t ih =>
    rw [List.flatMap_cons, List.flatMap_cons, encodeBinaryNatList_append_local, ih]

private lemma mllFormulaToNatList_atom (a : Atom) :
    mllFormulaToNatList (.atom a) = [atomToNat a + 2] :=
  congrFun mllFormulaToNatList_def (.atom a)

private lemma mllFormulaToNatList_par (φ ψ : MLLFormula) :
    mllFormulaToNatList (.par φ ψ) = 0 :: (mllFormulaToNatList φ ++ mllFormulaToNatList ψ) :=
  congrFun mllFormulaToNatList_def (.par φ ψ)

private lemma mllFormulaToNatList_tens (φ ψ : MLLFormula) :
    mllFormulaToNatList (.tens φ ψ) = 1 :: (mllFormulaToNatList φ ++ mllFormulaToNatList ψ) :=
  congrFun mllFormulaToNatList_def (.tens φ ψ)

private lemma parFold_singleton_eq (φ : MLLFormula) : parFold [φ] = φ := rfl

private lemma parFold_cons_cons_eq (φ ψ : MLLFormula) (rest : List MLLFormula) :
    parFold (φ :: ψ :: rest) = .par φ (parFold (ψ :: rest)) := rfl

private lemma bucketTAtoms_eq (n m : ℕ) : bucketTAtoms n m = List.range (n + m) := rfl

private lemma bucketFAtoms_eq (n m : ℕ) :
    bucketFAtoms n m = List.range (n + m) ++ (List.range m).map (n + ·) := rfl

private lemma bucketT_eq (n m : ℕ) :
    bucketT n m = parFold ((bucketTAtoms n m).map fun a ↦ .atom (.neg a)) := rfl

private lemma bucketF_eq (n m : ℕ) :
    bucketF n m = parFold ((bucketFAtoms n m).map fun a ↦ .atom (.neg a)) := rfl

private lemma chainBase_eq (n m v : ℕ) (pol : Bool) :
    chainBase n m v pol = n + m + (2 * v + cond pol 0 1) * (1 + 3 * m) := rfl

private lemma litClauseAtoms_eq (Ψ : OneInThreeSATInstance) (v : ℕ) (pol : Bool) (c : ℕ) :
    litClauseAtoms Ψ v pol c =
      (if oneInThreeLit1Var Ψ c = v ∧ oneInThreeLit1Pol Ψ c = pol then [Ψ.numVars + c] else []) ++
      (if oneInThreeLit2Var Ψ c = v ∧ oneInThreeLit2Pol Ψ c = pol then [Ψ.numVars + c] else []) ++
      (if oneInThreeLit3Var Ψ c = v ∧ oneInThreeLit3Pol Ψ c = pol then [Ψ.numVars + c] else []) :=
  rfl

private lemma itemBaseAtoms_eq (Ψ : OneInThreeSATInstance) (v : ℕ) (pol : Bool) :
    itemBaseAtoms Ψ v pol = v :: (List.range Ψ.clauses.length).flatMap (litClauseAtoms Ψ v pol) :=
  rfl

private lemma chainPiece_eq (bs : List ℕ) (base r : ℕ) :
    chainPiece bs base r =
      let b := bs.getD r 0
      if bs.length ≤ 1 then .atom (.pos b)
      else if r = 0 then .tens (.atom (.pos b)) (.atom (.pos base))
      else if r + 1 < bs.length then
        .tens (.atom (.neg (base + (r - 1)))) (.tens (.atom (.pos b)) (.atom (.pos (base + r))))
      else .tens (.atom (.neg (base + (bs.length - 2)))) (.atom (.pos b)) := rfl

private lemma chainPieces_eq (bs : List ℕ) (base : ℕ) :
    chainPieces bs base = (List.range bs.length).map (chainPiece bs base) := rfl

private lemma litItemFormula_eq (Ψ : OneInThreeSATInstance) (v : ℕ) (pol : Bool) :
    litItemFormula Ψ v pol =
      parFold (chainPieces (itemBaseAtoms Ψ v pol) (chainBase Ψ.numVars Ψ.clauses.length v pol)) :=
  rfl

private lemma allLitItemsFormula_eq (Ψ : OneInThreeSATInstance) :
    allLitItemsFormula Ψ =
      parFold ((List.range (2 * Ψ.numVars)).map fun s ↦
        litItemFormula Ψ (s / 2) (decide (s % 2 = 0))) := rfl

private lemma mllFormulaToNatList_parFold {L : List MLLFormula} (hL : L ≠ []) :
    mllFormulaToNatList (parFold L) =
      (List.range L.length).flatMap fun i ↦
        (if i + 1 < L.length then [0] else []) ++
          mllFormulaToNatList (L.getD i (.atom (.pos 0))) := by
  induction L with
  | nil => exact absurd rfl hL
  | cons φ rest ih =>
    cases rest with
    | nil =>
      simp [parFold_singleton_eq]
    | cons ψ rest' =>
      have hne : ψ :: rest' ≠ [] := List.cons_ne_nil _ _
      have ih' := ih hne
      rw [parFold_cons_cons_eq, mllFormulaToNatList_par, ih']
      conv_rhs =>
        rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp only [List.length_cons, List.getD_cons_zero, Nat.zero_add,
        Nat.lt_add_left_iff_pos, Nat.succ_pos, ↓reduceIte, List.cons_append]
      congr 1; congr 1
      refine List.flatMap_congr fun i _ ↦ ?_
      simp

private lemma encodeMLLFormula_parFold_range {n : ℕ} (hn : 0 < n) (f : ℕ → MLLFormula) :
    encodeMLLFormula (parFold ((List.range n).map f)) =
      (List.range n).flatMap fun i ↦
        (if i + 1 < n then encodeBinaryNatList [0] else []) ++ encodeMLLFormula (f i) := by
  have hne : (List.range n).map f ≠ [] := by simp; omega
  rw [encodeMLLFormula_def, mllFormulaToNatList_parFold hne, List.length_map, List.length_range,
    encodeBinaryNatList_flatMap_local]
  refine List.flatMap_congr fun i hi ↦ ?_
  have hilt : i < n := List.mem_range.mp hi
  rw [encodeBinaryNatList_append_local, encodeMLLFormula_def]
  have hget : ((List.range n).map f).getD i (.atom (.pos 0)) = f i := by
    rw [List.getD_eq_getElem (hn := by simp [hilt]), List.getElem_map, List.getElem_range]
  rw [hget]
  by_cases hlt : i + 1 < n
  · simp [hlt]
  · simp [hlt, encodeBinaryNatList_nil]

private lemma computableInPolyTime_toRaw {α : Type} (ea : α → List Bool) :
    ComputableInPolyTime ea (id : List Bool → List Bool) ea := by
  rcases computableInPolyTime_iff.mp (computableInPolyTime_id ea) with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun x ↦ M.outputsFun x }⟩

private lemma computableInPolyTime_ofRaw {α β αΓ : Type} {ea : α → List αΓ}
    {eb : β → List Bool} {f : α → β}
    (h : ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ eb (f x))) :
    ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp h with ⟨M⟩
  exact computableInPolyTime_iff.mpr ⟨{ M with outputsFun := fun x ↦ M.outputsFun x }⟩

private lemma computableInPolyTime_singleton_bin :
    ComputableInPolyTime encodeBinaryNat (id : List Bool → List Bool)
      (fun d ↦ encodeBinaryNatList [d]) := by
  have hlist : ComputableInPolyTime encodeBinaryNat encodeBinaryNatList (fun d ↦ [d]) :=
    ((computableInPolyTime_const encodeBinaryNat unaryUnit 1).build_binaryNatList
      (computableInPolyTime_fst encodeBinaryNat unaryUnit)).of_eq fun d ↦ by simp
  exact hlist.comp (computableInPolyTime_toRaw encodeBinaryNatList)

private lemma computableInPolyTime_singleton_unary :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool)
      (fun d ↦ encodeBinaryNatList [d]) :=
  computableInPolyTime_unaryUnit_to_binaryNat.comp computableInPolyTime_singleton_bin

private lemma computableInPolyTime_bool_eq {α αΓ : Type} {ea : α → List αΓ}
    {f g : α → Bool} (hf : ComputableInPolyTime ea encodeBool f)
    (hg : ComputableInPolyTime ea encodeBool g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  ((hf.and hg).or (hf.not.and hg.not)).of_eq fun x ↦ by cases f x <;> cases g x <;> rfl

/-! ### 2. Polynomial-Time Construction of Buckets, Base-Atom Lists, and Chains -/

private lemma computableInPolyTime_bucketT_raw :
    ComputableInPolyTime encodeOneInThreeSAT (id : List Bool → List Bool)
      (fun Ψ ↦ (List.range (Ψ.numVars + Ψ.clauses.length)).flatMap fun a ↦
        (if a + 1 < Ψ.numVars + Ψ.clauses.length then encodeBinaryNatList [0] else []) ++
          encodeBinaryNatList [2 * a + 3]) := by
  let e := encodeOneInThreeSAT
  let eP := encodeProdList e unaryUnit
  have hnm : ComputableInPolyTime e unaryUnit (fun Ψ ↦ Ψ.numVars + Ψ.clauses.length) :=
    (computableInPolyTime_numVars_oneInThreeSAT.prodMk
      computableInPolyTime_numClauses_oneInThreeSAT).comp computableInPolyTime_add_unary
  have hnmP : ComputableInPolyTime eP unaryUnit (fun p ↦ p.1.numVars + p.1.clauses.length) :=
    (computableInPolyTime_fst e unaryUnit).comp hnm
  have ha : ComputableInPolyTime eP unaryUnit Prod.snd := computableInPolyTime_snd e unaryUnit
  have ha1 : ComputableInPolyTime eP unaryUnit (fun p ↦ p.2 + 1) :=
    (ha.prodMk (computableInPolyTime_const eP unaryUnit 1)).comp computableInPolyTime_add_unary
  have hlt : ComputableInPolyTime eP encodeBool
      (fun p ↦ decide (p.2 + 1 < p.1.numVars + p.1.clauses.length)) :=
    (ha1.prodMk hnmP).comp computableInPolyTime_lt_unary
  have hpre : ComputableInPolyTime eP (id : List Bool → List Bool)
      (fun p ↦ if p.2 + 1 < p.1.numVars + p.1.clauses.length then
        encodeBinaryNatList [0] else []) :=
    (hlt.ite (computableInPolyTime_const eP (id : List Bool → List Bool) (encodeBinaryNatList [0]))
      (computableInPolyTime_const eP (id : List Bool → List Bool) [])).of_eq fun p ↦ by simp
  have htok : ComputableInPolyTime eP unaryUnit (fun p ↦ 2 * p.2 + 3) :=
    ((((computableInPolyTime_const eP unaryUnit 2).prodMk ha).comp
      computableInPolyTime_mul_unary).prodMk
      (computableInPolyTime_const eP unaryUnit 3)).comp computableInPolyTime_add_unary
  have hatom : ComputableInPolyTime eP (id : List Bool → List Bool)
      (fun p ↦ encodeBinaryNatList [2 * p.2 + 3]) :=
    htok.comp computableInPolyTime_singleton_unary
  exact hnm.build_flatMap_bool ((hpre.prodMk hatom).comp computableInPolyTime_list_append)

private lemma bucketF_encode_eq {n m : ℕ} (hn : 0 < n) :
    encodeMLLFormula (bucketF n m) =
      (List.range (n + 2 * m)).flatMap fun k ↦
        (if k + 1 < n + 2 * m then encodeBinaryNatList [0] else []) ++
          encodeBinaryNatList [2 * (if k < n + m then k else k - m) + 3] := by
  have hlist : bucketFAtoms n m =
      (List.range (n + 2 * m)).map fun k ↦ if k < n + m then k else k - m := by
    rw [bucketFAtoms_eq]
    refine List.ext_getElem (by simp; omega) fun k hk _ ↦ ?_
    have hklt : k < n + 2 * m := by simp at hk; omega
    rw [List.getElem_map, List.getElem_range]
    by_cases hlt : k < n + m
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_range]
      simp [hlt]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_range, List.getElem_map, List.getElem_range, hlt, ↓reduceIte]
      omega
  rw [bucketF_eq, hlist, List.map_map]
  rw [encodeMLLFormula_parFold_range (by omega)]
  refine List.flatMap_congr fun k _ ↦ ?_
  simp [Function.comp_apply, encodeMLLFormula_def, mllFormulaToNatList_atom, atomToNat_neg]

private lemma computableInPolyTime_bucketF_raw :
    ComputableInPolyTime encodeOneInThreeSAT (id : List Bool → List Bool)
      (fun Ψ ↦ (List.range (Ψ.numVars + 2 * Ψ.clauses.length)).flatMap fun k ↦
        (if k + 1 < Ψ.numVars + 2 * Ψ.clauses.length then encodeBinaryNatList [0] else []) ++
          encodeBinaryNatList
            [2 * (if k < Ψ.numVars + Ψ.clauses.length then k else k - Ψ.clauses.length) + 3]) := by
  let e := encodeOneInThreeSAT
  let eP := encodeProdList e unaryUnit
  have hn : ComputableInPolyTime e unaryUnit (fun Ψ ↦ Ψ.numVars) :=
    computableInPolyTime_numVars_oneInThreeSAT
  have hm : ComputableInPolyTime e unaryUnit (fun Ψ ↦ Ψ.clauses.length) :=
    computableInPolyTime_numClauses_oneInThreeSAT
  have h2m : ComputableInPolyTime e unaryUnit (fun Ψ ↦ 2 * Ψ.clauses.length) :=
    ((computableInPolyTime_const e unaryUnit 2).prodMk hm).comp computableInPolyTime_mul_unary
  have hn2m : ComputableInPolyTime e unaryUnit (fun Ψ ↦ Ψ.numVars + 2 * Ψ.clauses.length) :=
    (hn.prodMk h2m).comp computableInPolyTime_add_unary
  have hnmP : ComputableInPolyTime eP unaryUnit (fun p ↦ p.1.numVars + p.1.clauses.length) :=
    (computableInPolyTime_fst e unaryUnit).comp
      ((hn.prodMk hm).comp computableInPolyTime_add_unary)
  have hmP : ComputableInPolyTime eP unaryUnit (fun p ↦ p.1.clauses.length) :=
    (computableInPolyTime_fst e unaryUnit).comp hm
  have hn2mP : ComputableInPolyTime eP unaryUnit
      (fun p ↦ p.1.numVars + 2 * p.1.clauses.length) :=
    (computableInPolyTime_fst e unaryUnit).comp hn2m
  have hk : ComputableInPolyTime eP unaryUnit Prod.snd := computableInPolyTime_snd e unaryUnit
  have hk1 : ComputableInPolyTime eP unaryUnit (fun p ↦ p.2 + 1) :=
    (hk.prodMk (computableInPolyTime_const eP unaryUnit 1)).comp computableInPolyTime_add_unary
  have hlt1 : ComputableInPolyTime eP encodeBool
      (fun p ↦ decide (p.2 + 1 < p.1.numVars + 2 * p.1.clauses.length)) :=
    (hk1.prodMk hn2mP).comp computableInPolyTime_lt_unary
  have hpre : ComputableInPolyTime eP (id : List Bool → List Bool)
      (fun p ↦ if p.2 + 1 < p.1.numVars + 2 * p.1.clauses.length then
        encodeBinaryNatList [0] else []) :=
    (hlt1.ite
      (computableInPolyTime_const eP (id : List Bool → List Bool) (encodeBinaryNatList [0]))
      (computableInPolyTime_const eP (id : List Bool → List Bool) [])).of_eq fun p ↦ by simp
  have hlt2 : ComputableInPolyTime eP encodeBool
      (fun p ↦ decide (p.2 < p.1.numVars + p.1.clauses.length)) :=
    (hk.prodMk hnmP).comp computableInPolyTime_lt_unary
  have hkm : ComputableInPolyTime eP unaryUnit (fun p ↦ p.2 - p.1.clauses.length) :=
    (hk.prodMk hmP).comp computableInPolyTime_sub_unary
  have hbase : ComputableInPolyTime eP unaryUnit
      (fun p ↦ if p.2 < p.1.numVars + p.1.clauses.length then p.2 else p.2 - p.1.clauses.length) :=
    (hlt2.ite hk hkm).of_eq fun p ↦ by simp
  have htok : ComputableInPolyTime eP unaryUnit
      (fun p ↦ 2 * (if p.2 < p.1.numVars + p.1.clauses.length then p.2
        else p.2 - p.1.clauses.length) + 3) :=
    ((((computableInPolyTime_const eP unaryUnit 2).prodMk hbase).comp
      computableInPolyTime_mul_unary).prodMk
      (computableInPolyTime_const eP unaryUnit 3)).comp computableInPolyTime_add_unary
  have hatom : ComputableInPolyTime eP (id : List Bool → List Bool)
      (fun p ↦ encodeBinaryNatList
        [2 * (if p.2 < p.1.numVars + p.1.clauses.length then p.2
          else p.2 - p.1.clauses.length) + 3]) :=
    htok.comp computableInPolyTime_singleton_unary
  exact hn2m.build_flatMap_bool ((hpre.prodMk hatom).comp computableInPolyTime_list_append)

private lemma computableInPolyTime_itemBaseAtoms :
    ComputableInPolyTime (encodeProdList encodeOneInThreeSAT unaryUnit) encodeBinaryNatList
      (fun p : OneInThreeSATInstance × ℕ ↦
        itemBaseAtoms p.1 (p.2 / 2) (decide (p.2 % 2 = 0))) := by
  let e := encodeOneInThreeSAT
  let eS := encodeProdList e unaryUnit
  let eSC := encodeProdList eS unaryUnit
  have hΨS : ComputableInPolyTime eS e Prod.fst := computableInPolyTime_fst e unaryUnit
  have hsS : ComputableInPolyTime eS unaryUnit Prod.snd := computableInPolyTime_snd e unaryUnit
  have hvS : ComputableInPolyTime eS unaryUnit (fun p ↦ p.2 / 2) :=
    (hsS.prodMk (computableInPolyTime_const eS unaryUnit 2)).comp computableInPolyTime_div_unary
  have hhead : ComputableInPolyTime eS (id : List Bool → List Bool)
      (fun p ↦ encodeBinaryNatList [p.2 / 2]) :=
    hvS.comp computableInPolyTime_singleton_unary
  have hmS : ComputableInPolyTime eS unaryUnit (fun p ↦ p.1.clauses.length) :=
    hΨS.comp computableInPolyTime_numClauses_oneInThreeSAT
  have hSC1 : ComputableInPolyTime eSC eS Prod.fst := computableInPolyTime_fst eS unaryUnit
  have hc : ComputableInPolyTime eSC unaryUnit Prod.snd := computableInPolyTime_snd eS unaryUnit
  have hΨ : ComputableInPolyTime eSC e (fun q ↦ q.1.1) := hSC1.comp hΨS
  have hs : ComputableInPolyTime eSC unaryUnit (fun q ↦ q.1.2) := hSC1.comp hsS
  have hv : ComputableInPolyTime eSC unaryUnit (fun q ↦ q.1.2 / 2) :=
    (hs.prodMk (computableInPolyTime_const eSC unaryUnit 2)).comp computableInPolyTime_div_unary
  have hpol : ComputableInPolyTime eSC encodeBool (fun q ↦ decide (q.1.2 % 2 = 0)) :=
    (((hs.prodMk (computableInPolyTime_const eSC unaryUnit 2)).comp
      computableInPolyTime_mod_unary).prodMk
      (computableInPolyTime_const eSC unaryUnit 0)).comp computableInPolyTime_eq_unary
  have hclTok : ComputableInPolyTime eSC (id : List Bool → List Bool)
      (fun q ↦ encodeBinaryNatList [q.1.1.numVars + q.2]) :=
    (((hΨ.comp computableInPolyTime_numVars_oneInThreeSAT).prodMk hc).comp
      computableInPolyTime_add_unary).comp computableInPolyTime_singleton_unary
  have hnil : ComputableInPolyTime eSC (id : List Bool → List Bool) (fun _ ↦ []) :=
    computableInPolyTime_const eSC (id : List Bool → List Bool) []
  have hΨc := hΨ.prodMk hc
  have hm1 : ComputableInPolyTime eSC encodeBool
      (fun q ↦ decide (oneInThreeLit1Var q.1.1 q.2 = q.1.2 / 2) &&
        decide (oneInThreeLit1Pol q.1.1 q.2 = decide (q.1.2 % 2 = 0))) :=
    (((hΨc.comp computableInPolyTime_oneInThreeLit1Var).prodMk hv).comp
      computableInPolyTime_eq_unary).and
      (computableInPolyTime_bool_eq (hΨc.comp computableInPolyTime_oneInThreeLit1Pol) hpol)
  have hm2 : ComputableInPolyTime eSC encodeBool
      (fun q ↦ decide (oneInThreeLit2Var q.1.1 q.2 = q.1.2 / 2) &&
        decide (oneInThreeLit2Pol q.1.1 q.2 = decide (q.1.2 % 2 = 0))) :=
    (((hΨc.comp computableInPolyTime_oneInThreeLit2Var).prodMk hv).comp
      computableInPolyTime_eq_unary).and
      (computableInPolyTime_bool_eq (hΨc.comp computableInPolyTime_oneInThreeLit2Pol) hpol)
  have hm3 : ComputableInPolyTime eSC encodeBool
      (fun q ↦ decide (oneInThreeLit3Var q.1.1 q.2 = q.1.2 / 2) &&
        decide (oneInThreeLit3Pol q.1.1 q.2 = decide (q.1.2 % 2 = 0))) :=
    (((hΨc.comp computableInPolyTime_oneInThreeLit3Var).prodMk hv).comp
      computableInPolyTime_eq_unary).and
      (computableInPolyTime_bool_eq (hΨc.comp computableInPolyTime_oneInThreeLit3Pol) hpol)
  have hpiece12 : ComputableInPolyTime eSC (id : List Bool → List Bool)
      (fun q ↦
        (if decide (oneInThreeLit1Var q.1.1 q.2 = q.1.2 / 2) &&
            decide (oneInThreeLit1Pol q.1.1 q.2 = decide (q.1.2 % 2 = 0))
          then encodeBinaryNatList [q.1.1.numVars + q.2] else []) ++
        (if decide (oneInThreeLit2Var q.1.1 q.2 = q.1.2 / 2) &&
            decide (oneInThreeLit2Pol q.1.1 q.2 = decide (q.1.2 % 2 = 0))
          then encodeBinaryNatList [q.1.1.numVars + q.2] else [])) :=
    ((hm1.ite hclTok hnil).prodMk (hm2.ite hclTok hnil)).comp computableInPolyTime_list_append
  have hclauseRaw : ComputableInPolyTime eSC (id : List Bool → List Bool)
      (fun q ↦ encodeBinaryNatList (litClauseAtoms q.1.1 (q.1.2 / 2) (decide (q.1.2 % 2 =
        0)) q.2)) :=
    ((hpiece12.prodMk (hm3.ite hclTok hnil)).comp computableInPolyTime_list_append).of_eq fun q ↦ by
      rw [litClauseAtoms_eq, encodeBinaryNatList_append_local, encodeBinaryNatList_append_local]
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
      congr 1
      · split_ifs <;> simp [encodeBinaryNatList_nil]
      · split_ifs <;> simp [encodeBinaryNatList_nil]
  have htail : ComputableInPolyTime eS (id : List Bool → List Bool)
      (fun p ↦ (List.range p.1.clauses.length).flatMap fun c ↦
        encodeBinaryNatList (litClauseAtoms p.1 (p.2 / 2) (decide (p.2 % 2 = 0)) c)) :=
    hmS.build_flatMap_bool hclauseRaw
  refine computableInPolyTime_ofRaw
    (((hhead.prodMk htail).comp computableInPolyTime_list_append).of_eq fun p ↦ ?_)
  rw [itemBaseAtoms_eq, ← List.singleton_append, encodeBinaryNatList_append_local,
    encodeBinaryNatList_flatMap_local]
  rfl

private lemma chainBase_of_slot_poly (n m s : ℕ) :
    chainBase n m (s / 2) (decide (s % 2 = 0)) = n + m + s * (1 + 3 * m) := by
  rw [chainBase_eq]
  have h : 2 * (s / 2) + cond (decide (s % 2 = 0)) 0 1 = s := by
    by_cases hs : s % 2 = 0 <;> simp [hs] <;> omega
  rw [h]

private lemma computableInPolyTime_chainPiece_raw :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeOneInThreeSAT unaryUnit) unaryUnit)
      (id : List Bool → List Bool)
      (fun q : (OneInThreeSATInstance × ℕ) × ℕ ↦
        encodeMLLFormula
          (chainPiece (itemBaseAtoms q.1.1 (q.1.2 / 2) (decide (q.1.2 % 2 = 0)))
            (chainBase q.1.1.numVars q.1.1.clauses.length (q.1.2 / 2) (decide (q.1.2 % 2 = 0)))
            q.2)) := by
  let e := encodeOneInThreeSAT
  let eS := encodeProdList e unaryUnit
  let eSR := encodeProdList eS unaryUnit
  have hSR1 : ComputableInPolyTime eSR eS Prod.fst := computableInPolyTime_fst eS unaryUnit
  have hr : ComputableInPolyTime eSR unaryUnit Prod.snd := computableInPolyTime_snd eS unaryUnit
  have hΨ : ComputableInPolyTime eSR e (fun q ↦ q.1.1) :=
    hSR1.comp (computableInPolyTime_fst e unaryUnit)
  have hs : ComputableInPolyTime eSR unaryUnit (fun q ↦ q.1.2) :=
    hSR1.comp (computableInPolyTime_snd e unaryUnit)
  have hn : ComputableInPolyTime eSR unaryUnit (fun q ↦ q.1.1.numVars) :=
    hΨ.comp computableInPolyTime_numVars_oneInThreeSAT
  have hm : ComputableInPolyTime eSR unaryUnit (fun q ↦ q.1.1.clauses.length) :=
    hΨ.comp computableInPolyTime_numClauses_oneInThreeSAT
  have hbs : ComputableInPolyTime eSR encodeBinaryNatList
      (fun q ↦ itemBaseAtoms q.1.1 (q.1.2 / 2) (decide (q.1.2 % 2 = 0))) :=
    hSR1.comp computableInPolyTime_itemBaseAtoms
  have hlen : ComputableInPolyTime eSR unaryUnit
      (fun q ↦ (itemBaseAtoms q.1.1 (q.1.2 / 2) (decide (q.1.2 % 2 = 0))).length) :=
    hbs.comp computableInPolyTime_length_binaryNatList
  have hb : ComputableInPolyTime eSR encodeBinaryNat
      (fun q ↦ (itemBaseAtoms q.1.1 (q.1.2 / 2) (decide (q.1.2 % 2 = 0))).getD q.2 0) :=
    (hbs.prodMk hr).comp computableInPolyTime_getD_binaryNatList
  have hbTok : ComputableInPolyTime eSR (id : List Bool → List Bool)
      (fun q ↦ encodeBinaryNatList
        [2 * (itemBaseAtoms q.1.1 (q.1.2 / 2) (decide (q.1.2 % 2 = 0))).getD q.2 0 + 2]) :=
    ((((hb.prodMk hb).comp computableInPolyTime_add_binary).prodMk
      (computableInPolyTime_const eSR encodeBinaryNat 2)).comp
      computableInPolyTime_add_binary).comp computableInPolyTime_singleton_bin |>.of_eq fun q ↦ by
      simp only [Function.comp_apply]
      congr 1; congr 1; omega
  have hbase : ComputableInPolyTime eSR unaryUnit
      (fun q ↦ q.1.1.numVars + q.1.1.clauses.length +
        q.1.2 * (1 + 3 * q.1.1.clauses.length)) := by
    have hnm := (hn.prodMk hm).comp computableInPolyTime_add_unary
    have h3m := ((computableInPolyTime_const eSR unaryUnit 3).prodMk hm).comp
      computableInPolyTime_mul_unary
    have h13m := ((computableInPolyTime_const eSR unaryUnit 1).prodMk h3m).comp
      computableInPolyTime_add_unary
    exact (hnm.prodMk ((hs.prodMk h13m).comp computableInPolyTime_mul_unary)).comp
      computableInPolyTime_add_unary
  have hposU : ∀ {f : (OneInThreeSATInstance × ℕ) × ℕ → ℕ},
      ComputableInPolyTime eSR unaryUnit f →
      ComputableInPolyTime eSR (id : List Bool → List Bool)
        (fun q ↦ encodeBinaryNatList [2 * f q + 2]) := fun hf ↦
    ((((computableInPolyTime_const eSR unaryUnit 2).prodMk hf).comp
      computableInPolyTime_mul_unary).prodMk
      (computableInPolyTime_const eSR unaryUnit 2)).comp
      computableInPolyTime_add_unary |>.comp computableInPolyTime_singleton_unary
  have hnegU : ∀ {f : (OneInThreeSATInstance × ℕ) × ℕ → ℕ},
      ComputableInPolyTime eSR unaryUnit f →
      ComputableInPolyTime eSR (id : List Bool → List Bool)
        (fun q ↦ encodeBinaryNatList [2 * f q + 3]) := fun hf ↦
    ((((computableInPolyTime_const eSR unaryUnit 2).prodMk hf).comp
      computableInPolyTime_mul_unary).prodMk
      (computableInPolyTime_const eSR unaryUnit 3)).comp
      computableInPolyTime_add_unary |>.comp computableInPolyTime_singleton_unary
  have htens : ComputableInPolyTime eSR (id : List Bool → List Bool)
      (fun _ ↦ encodeBinaryNatList [1]) :=
    computableInPolyTime_const eSR (id : List Bool → List Bool) (encodeBinaryNatList [1])
  have hcat : ∀ {f g : (OneInThreeSATInstance × ℕ) × ℕ → List Bool},
      ComputableInPolyTime eSR (id : List Bool → List Bool) f →
      ComputableInPolyTime eSR (id : List Bool → List Bool) g →
      ComputableInPolyTime eSR (id : List Bool → List Bool) (fun q ↦ f q ++ g q) :=
    fun hf hg ↦ (hf.prodMk hg).comp computableInPolyTime_list_append
  have hbase_r1 := (hbase.prodMk
    ((hr.prodMk (computableInPolyTime_const eSR unaryUnit 1)).comp
      computableInPolyTime_sub_unary)).comp computableInPolyTime_add_unary
  have hbase_r := (hbase.prodMk hr).comp computableInPolyTime_add_unary
  have hbase_l2 := (hbase.prodMk
    ((hlen.prodMk (computableInPolyTime_const eSR unaryUnit 2)).comp
      computableInPolyTime_sub_unary)).comp computableInPolyTime_add_unary
  have hbr0 := hcat (hcat htens hbTok) (hposU hbase)
  have hbrmid := hcat (hcat (hcat (hcat htens (hnegU hbase_r1)) htens) hbTok) (hposU hbase_r)
  have hbrlast := hcat (hcat htens (hnegU hbase_l2)) hbTok
  have hc1 : ComputableInPolyTime eSR encodeBool
      (fun q ↦ decide ((itemBaseAtoms q.1.1 (q.1.2 / 2) (decide (q.1.2 % 2 = 0))).length ≤ 1)) :=
    (hlen.prodMk (computableInPolyTime_const eSR unaryUnit 1)).comp computableInPolyTime_le_unary
  have hc2 : ComputableInPolyTime eSR encodeBool (fun q ↦ decide (q.2 = 0)) :=
    (hr.prodMk (computableInPolyTime_const eSR unaryUnit 0)).comp computableInPolyTime_eq_unary
  have hc3 : ComputableInPolyTime eSR encodeBool
      (fun q ↦ decide (q.2 + 1 <
        (itemBaseAtoms q.1.1 (q.1.2 / 2) (decide (q.1.2 % 2 = 0))).length)) :=
    (((hr.prodMk (computableInPolyTime_const eSR unaryUnit 1)).comp
      computableInPolyTime_add_unary).prodMk hlen).comp computableInPolyTime_lt_unary
  refine (hc1.ite hbTok (hc2.ite hbr0 (hc3.ite hbrmid hbrlast))).of_eq fun q ↦ ?_
  rw [chainBase_of_slot_poly, chainPiece_eq]
  simp only [decide_eq_true_eq]
  split_ifs <;>
    simp [encodeMLLFormula_def, mllFormulaToNatList_atom, mllFormulaToNatList_tens,
      atomToNat_pos, atomToNat_neg, encodeBinaryNatList_def, List.append_assoc]

private lemma computableInPolyTime_litItemFormula_raw :
    ComputableInPolyTime (encodeProdList encodeOneInThreeSAT unaryUnit)
      (id : List Bool → List Bool)
      (fun p : OneInThreeSATInstance × ℕ ↦
        encodeMLLFormula (litItemFormula p.1 (p.2 / 2) (decide (p.2 % 2 = 0)))) := by
  let e := encodeOneInThreeSAT
  let eS := encodeProdList e unaryUnit
  let eSR := encodeProdList eS unaryUnit
  have hlenS : ComputableInPolyTime eS unaryUnit
      (fun p ↦ (itemBaseAtoms p.1 (p.2 / 2) (decide (p.2 % 2 = 0))).length) :=
    computableInPolyTime_itemBaseAtoms.comp computableInPolyTime_length_binaryNatList
  have hlenSR : ComputableInPolyTime eSR unaryUnit
      (fun q ↦ (itemBaseAtoms q.1.1 (q.1.2 / 2) (decide (q.1.2 % 2 = 0))).length) :=
    (computableInPolyTime_fst eS unaryUnit).comp hlenS
  have hr : ComputableInPolyTime eSR unaryUnit Prod.snd := computableInPolyTime_snd eS unaryUnit
  have hr1 : ComputableInPolyTime eSR unaryUnit (fun q ↦ q.2 + 1) :=
    (hr.prodMk (computableInPolyTime_const eSR unaryUnit 1)).comp computableInPolyTime_add_unary
  have hlt : ComputableInPolyTime eSR encodeBool
      (fun q ↦ decide (q.2 + 1 <
        (itemBaseAtoms q.1.1 (q.1.2 / 2) (decide (q.1.2 % 2 = 0))).length)) :=
    (hr1.prodMk hlenSR).comp computableInPolyTime_lt_unary
  have hpre : ComputableInPolyTime eSR (id : List Bool → List Bool)
      (fun q ↦ if q.2 + 1 < (itemBaseAtoms q.1.1 (q.1.2 / 2) (decide (q.1.2 % 2 = 0))).length
        then encodeBinaryNatList [0] else []) :=
    (hlt.ite (computableInPolyTime_const eSR (id : List Bool → List Bool) (encodeBinaryNatList [0]))
      (computableInPolyTime_const eSR (id : List Bool → List Bool) [])).of_eq fun q ↦ by simp
  refine (hlenS.build_flatMap_bool
    ((hpre.prodMk computableInPolyTime_chainPiece_raw).comp
      computableInPolyTime_list_append)).of_eq fun p ↦ ?_
  rw [litItemFormula_eq, chainPieces_eq]
  have hpos : 0 < (itemBaseAtoms p.1 (p.2 / 2) (decide (p.2 % 2 = 0))).length := by
    simp [itemBaseAtoms_eq]
  rw [encodeMLLFormula_parFold_range hpos]
  rfl

private lemma computableInPolyTime_allLitItems_raw :
    ComputableInPolyTime encodeOneInThreeSAT (id : List Bool → List Bool)
      (fun Ψ ↦ (List.range (2 * Ψ.numVars)).flatMap fun s ↦
        (if s + 1 < 2 * Ψ.numVars then encodeBinaryNatList [0] else []) ++
          encodeMLLFormula (litItemFormula Ψ (s / 2) (decide (s % 2 = 0)))) := by
  let e := encodeOneInThreeSAT
  let eS := encodeProdList e unaryUnit
  have h2n : ComputableInPolyTime e unaryUnit (fun Ψ ↦ 2 * Ψ.numVars) :=
    ((computableInPolyTime_const e unaryUnit 2).prodMk
      computableInPolyTime_numVars_oneInThreeSAT).comp computableInPolyTime_mul_unary
  have h2nS : ComputableInPolyTime eS unaryUnit (fun p ↦ 2 * p.1.numVars) :=
    (computableInPolyTime_fst e unaryUnit).comp h2n
  have hs : ComputableInPolyTime eS unaryUnit Prod.snd := computableInPolyTime_snd e unaryUnit
  have hs1 : ComputableInPolyTime eS unaryUnit (fun p ↦ p.2 + 1) :=
    (hs.prodMk (computableInPolyTime_const eS unaryUnit 1)).comp computableInPolyTime_add_unary
  have hlt : ComputableInPolyTime eS encodeBool (fun p ↦ decide (p.2 + 1 < 2 * p.1.numVars)) :=
    (hs1.prodMk h2nS).comp computableInPolyTime_lt_unary
  have hpre : ComputableInPolyTime eS (id : List Bool → List Bool)
      (fun p ↦ if p.2 + 1 < 2 * p.1.numVars then encodeBinaryNatList [0] else []) :=
    (hlt.ite (computableInPolyTime_const eS (id : List Bool → List Bool) (encodeBinaryNatList [0]))
      (computableInPolyTime_const eS (id : List Bool → List Bool) [])).of_eq fun p ↦ by simp
  exact h2n.build_flatMap_bool
    ((hpre.prodMk computableInPolyTime_litItemFormula_raw).comp computableInPolyTime_list_append)

/-- The two-bucket reduction `oneInThreeToMLL` is computable in polynomial time under the canonical
encodings `encodeOneInThreeSAT` and `encodeMLLFormula`. -/
public theorem computableInPolyTime_oneInThreeToMLL :
    ComputableInPolyTime encodeOneInThreeSAT encodeMLLFormula oneInThreeToMLL := by
  let e := encodeOneInThreeSAT
  have hcat : ∀ {f g : OneInThreeSATInstance → List Bool},
      ComputableInPolyTime e (id : List Bool → List Bool) f →
      ComputableInPolyTime e (id : List Bool → List Bool) g →
      ComputableInPolyTime e (id : List Bool → List Bool) (fun Ψ ↦ f Ψ ++ g Ψ) :=
    fun hf hg ↦ (hf.prodMk hg).comp computableInPolyTime_list_append
  have hn0 : ComputableInPolyTime e encodeBool (fun Ψ ↦ decide (Ψ.numVars = 0)) :=
    (computableInPolyTime_numVars_oneInThreeSAT.prodMk
      (computableInPolyTime_const e unaryUnit 0)).comp computableInPolyTime_eq_unary
  have hm0 : ComputableInPolyTime e encodeBool (fun Ψ ↦ decide (Ψ.clauses.length = 0)) :=
    (computableInPolyTime_numClauses_oneInThreeSAT.prodMk
      (computableInPolyTime_const e unaryUnit 0)).comp computableInPolyTime_eq_unary
  have hzero : ComputableInPolyTime e (id : List Bool → List Bool)
      (fun Ψ ↦ if Ψ.clauses.length = 0 then encodeBinaryNatList [0, 3, 2]
        else encodeBinaryNatList [2]) :=
    (hm0.ite
      (computableInPolyTime_const e (id : List Bool → List Bool) (encodeBinaryNatList [0, 3, 2]))
      (computableInPolyTime_const e (id : List Bool → List Bool)
        (encodeBinaryNatList [2]))).of_eq fun Ψ ↦ by simp
  have hhdr : ComputableInPolyTime e (id : List Bool → List Bool)
      (fun _ ↦ encodeBinaryNatList [0, 1]) :=
    computableInPolyTime_const e (id : List Bool → List Bool) (encodeBinaryNatList [0, 1])
  have hmain := hcat (hcat (hcat hhdr computableInPolyTime_bucketT_raw)
    computableInPolyTime_bucketF_raw) computableInPolyTime_allLitItems_raw
  refine computableInPolyTime_ofRaw ((hn0.ite hzero hmain).of_eq fun Ψ ↦ ?_)
  rw [oneInThreeToMLL_def]
  by_cases h0 : Ψ.numVars = 0
  · simp only [h0, decide_true, ↓reduceIte]
    by_cases hm : Ψ.clauses.length = 0
    · simp [hm, encodeMLLFormula_def, mllFormulaToNatList_par, mllFormulaToNatList_atom,
        atomToNat_neg, atomToNat_pos]
    · simp [hm, encodeMLLFormula_def, mllFormulaToNatList_atom, atomToNat_pos]
  · have hn_pos : 0 < Ψ.numVars := Nat.pos_of_ne_zero h0
    simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hBT : encodeMLLFormula (bucketT Ψ.numVars Ψ.clauses.length) =
        (List.range (Ψ.numVars + Ψ.clauses.length)).flatMap fun a ↦
          (if a + 1 < Ψ.numVars + Ψ.clauses.length then encodeBinaryNatList [0] else []) ++
            encodeBinaryNatList [2 * a + 3] := by
      rw [bucketT_eq, bucketTAtoms_eq, encodeMLLFormula_parFold_range (by omega)]
      refine List.flatMap_congr fun a _ ↦ ?_
      simp [encodeMLLFormula_def, mllFormulaToNatList_atom, atomToNat_neg]
    have hBF := bucketF_encode_eq (m := Ψ.clauses.length) hn_pos
    have hItems : encodeMLLFormula (allLitItemsFormula Ψ) =
        (List.range (2 * Ψ.numVars)).flatMap fun s ↦
          (if s + 1 < 2 * Ψ.numVars then encodeBinaryNatList [0] else []) ++
            encodeMLLFormula (litItemFormula Ψ (s / 2) (decide (s % 2 = 0))) := by
      rw [allLitItemsFormula_eq, encodeMLLFormula_parFold_range (by omega)]
    rw [encodeMLLFormula_def, mllFormulaToNatList_par, mllFormulaToNatList_tens]
    have hcons :
        0 :: ((1 :: (mllFormulaToNatList (bucketT Ψ.numVars Ψ.clauses.length) ++
            mllFormulaToNatList (bucketF Ψ.numVars Ψ.clauses.length))) ++
          mllFormulaToNatList (allLitItemsFormula Ψ)) =
        [0, 1] ++ mllFormulaToNatList (bucketT Ψ.numVars Ψ.clauses.length) ++
          mllFormulaToNatList (bucketF Ψ.numVars Ψ.clauses.length) ++
          mllFormulaToNatList (allLitItemsFormula Ψ) := by
      simp [List.append_assoc]
    rw [hcons, encodeBinaryNatList_append_local, encodeBinaryNatList_append_local,
      encodeBinaryNatList_append_local, ← encodeMLLFormula_def, ← encodeMLLFormula_def,
      ← encodeMLLFormula_def, hBT, hBF, hItems]

/-! ### 3. NP-Hardness of `MLL-` and `{aid↓, swi↓}` Provability -/

/-- `OneInThreeSAT` reduces in polynomial time to unit-free `MLL-` provability. -/
public theorem polyTimeManyOneReducible_oneInThree_mll :
    PolyTimeManyOneReducible encodeOneInThreeSAT encodeMLLFormula
      {Ψ : OneInThreeSATInstance | 0 < countOneInThreeSAT Ψ}
      {φ : MLLFormula | MLLProves {φ}} :=
  polyTimeManyOneReducible_iff.mpr
    ⟨oneInThreeToMLL, computableInPolyTime_oneInThreeToMLL, fun Ψ ↦
      (mllProves_oneInThreeToMLL_iff (Ψ := Ψ)).symm⟩

/-- Unit-free multiplicative linear logic with mix (`MLL-`) is NP-hard under `encodeMLLFormula`. -/
public theorem mllProves_isNPHard :
    IsNPHard encodeMLLFormula {φ : MLLFormula | MLLProves {φ}} := by
  rw [isNPHard_iff]
  intro L' hL'
  obtain ⟨f, hfSharp, hfPos⟩ := inNP_iff_exists_inSharpP_pos.mp hL'
  obtain ⟨r₁, hr₁Poly, hr₁Eq⟩ :=
    parsimoniousReducible_iff.mp (inSharpP_parsimoniousReducible_circuitSAT hfSharp)
  have h1 : PolyTimeManyOneReducible encodeMLLFormula encodeOneInThreeSAT L'
      {Ψ : OneInThreeSATInstance | 0 < countOneInThreeSAT Ψ} := by
    refine polyTimeManyOneReducible_iff.mpr
      ⟨circuitSATToOneInThreeSAT ∘ r₁, hr₁Poly.comp computableInPolyTime_circuitSATToOneInThreeSAT,
        fun φ ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, Function.comp_apply,
      countOneInThreeSAT_circuitSATToOneInThreeSAT, ← hr₁Eq φ]
    exact hfPos φ
  exact h1.trans polyTimeManyOneReducible_oneInThree_mll

/-- Unit-free `MLL-` provability reduces in polynomial time to `{ai↓, s}` provability on
graphs via `MLLFormula.toGraph`. -/
public theorem polyTimeManyOneReducible_mll_aidr_swir :
    PolyTimeManyOneReducible encodeMLLFormula encodeGraph
      {φ : MLLFormula | MLLProves {φ}}
      {G : Graph | Proves {aidr, swir} G} :=
  polyTimeManyOneReducible_iff.mpr
    ⟨MLLFormula.toGraph, computableInPolyTime_mllToGraph, fun φ ↦ mllProves_iff_aidr_swir φ⟩

/-- NP-hardness of `{ai↓, s}` (used for Corollary `cor:NP`): Provability in the graphical system
`{ai↓, s}` is NP-hard under the canonical faithful binary graph encoding `encodeGraph`. -/
public theorem aidr_swir_proves_isNPHard :
    IsNPHard encodeGraph {G : Graph | Proves {aidr, swir} G} := by
  rw [isNPHard_iff]
  intro L' hL'
  obtain ⟨f, hfSharp, hfPos⟩ := inNP_iff_exists_inSharpP_pos.mp hL'
  obtain ⟨r₁, hr₁Poly, hr₁Eq⟩ :=
    parsimoniousReducible_iff.mp (inSharpP_parsimoniousReducible_circuitSAT hfSharp)
  have h1 : PolyTimeManyOneReducible encodeGraph encodeOneInThreeSAT L'
      {Ψ : OneInThreeSATInstance | 0 < countOneInThreeSAT Ψ} := by
    refine polyTimeManyOneReducible_iff.mpr
      ⟨circuitSATToOneInThreeSAT ∘ r₁, hr₁Poly.comp computableInPolyTime_circuitSATToOneInThreeSAT,
        fun G ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, Function.comp_apply,
      countOneInThreeSAT_circuitSATToOneInThreeSAT, ← hr₁Eq G]
    exact hfPos G
  exact (h1.trans polyTimeManyOneReducible_oneInThree_mll).trans
    polyTimeManyOneReducible_mll_aidr_swir

end

end Papers.arxiv_2012_01102
