module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Titus Dose and Christian Glaßer,
   "NP-Completeness, Proof Systems, and Disjoint NP-Pairs", lipics-stacs-2020-9, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2020.9. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2020_9.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Complexity.Classes.Oracle.Function
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.PolyTime
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Complexity.Problems.TQBF.QuantifierFree
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.List.TakeQuantifiers
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Logics.Propositional.CNF.PolyTime

/-!
# Proof Systems, Completeness, and Canonical Disjoint NP-Pairs

This module establishes the foundational complexity-theoretic and proof-system results used
throughout Dose and Glaßer (STACS 2020):

* Polynomial-time computability of the binary-word propositional formula connectives
  (`padBot`, `padTop`, `decodeBoolFormula`, `negWord`, `orWord`, `andNegWord`).
* `BoolSAT` is `≤_{m,li}^p`-complete for `NP` (`BoolSAT_npCompleteLengthIncreasing`),
  `BoolTAUT` is `≤_m^p`-complete for `coNP` (`BoolTAUT_coNPComplete`), and `hardSet f q ∈ coNP`
  (`hardSet_mem_coNP`).
* Closure of `P^O`, `NP^O`, `coNP^O`, and `FP^O` under relativized reductions, bounded-length
  witnesses, branching, and unions.
* **Proposition 3** (`exists_pOptimal_of_reducible`, `exists_optimal_of_reducible`):
  closure of (`P^O`-)optimal proof systems downwards under `≤_m^{p,O}`-reductions.
* **Corollary 4** (`forall_coNP_has_pOptimal_of_complete`, `forall_coNP_has_optimal_of_complete`):
  all nonempty sets in `coNP^O` have (`P^O`-)optimal proof systems as soon as one `coNP^O`-complete
  set does.
* **Equation (1)** (`hasCompleteDisjNPWithOracle_of_hasOptimalPPSWithOracle`, Razborov's canonical
  pair construction, relativized): `H_opps^O → H_cpair^O`.
-/

public section

namespace Papers.lipics_stacs_2020_9

open Cslib Cslib.Complexity Cslib.Logic.PL Turing Turing.MultiTapeTM Probability

/-! ### Polynomial-time computability of propositional formula operations -/

private theorem tokens_padBot_flatMap (n : ℕ) :
    (padBot n).tokens =
      (List.replicate n true).flatMap (fun _ => [(QBF.Kind.and, 0), (QBF.Kind.bot, 0)]) ++
        [(QBF.Kind.bot, 0)] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [padBot_succ, QBF.tokens, List.replicate_succ, List.flatMap_cons, List.cons_append,
      List.nil_append, ih]

private theorem tokens_padTop_flatMap (φ : QBF ℕ) (n : ℕ) :
    (padTop φ n).tokens =
      (List.replicate n true).flatMap (fun _ => [(QBF.Kind.and, 0), (QBF.Kind.top, 0)]) ++
        φ.tokens := by
  induction n with
  | zero => simp [padTop_zero]
  | succ n ih =>
    simp only [padTop_succ, QBF.tokens, List.replicate_succ, List.flatMap_cons, List.cons_append,
      List.nil_append, ih]

/-- `padBot` is computable in polynomial time from unary natural numbers. -/
theorem computableInPolyTime_padBot : ComputableInPolyTime padBot encUnary encQBF := by
  refine TQBF.computableInPolyTime_of_tokens (l := fun n =>
      (List.replicate n true).flatMap (fun _ => [(QBF.Kind.and, 0), (QBF.Kind.bot, 0)]) ++
        [(QBF.Kind.bot, 0)]) ?_ tokens_padBot_flatMap
  have hrep : ComputableInPolyTime (fun n : ℕ => List.replicate n true) encUnary encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  fun_prop

/-- `padTop` is computable in polynomial time. -/
theorem computableInPolyTime_padTop :
    ComputableInPolyTime (fun p : QBF ℕ × ℕ => padTop p.1 p.2)
      (encPair encQBF encUnary) encQBF := by
  refine TQBF.computableInPolyTime_of_tokens (l := fun p : QBF ℕ × ℕ =>
      (List.replicate p.2 true).flatMap (fun _ => [(QBF.Kind.and, 0), (QBF.Kind.top, 0)]) ++
        p.1.tokens) ?_ (fun p => tokens_padTop_flatMap p.1 p.2)
  have hrep : ComputableInPolyTime (fun p : QBF ℕ × ℕ => List.replicate p.2 true)
      (encPair encQBF encUnary) encBits :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (fun n : ℕ => List.replicate n true) encUnary encBits).comp
        (ComputableInPolyTime.snd encQBF encUnary)
  fun_prop

/-- `isBoolFormulaWord` is computable in polynomial time. -/
theorem computableInPolyTime_isBoolFormulaWord :
    ComputableInPolyTime isBoolFormulaWord encBits encBool := by
  have heq : isBoolFormulaWord = fun w =>
      TQBF.isCode w && decide (TQBF.decodeQBF w).QuantifierFree :=
    funext isBoolFormulaWord_eq
  rw [heq]
  exact ComputableInPolyTime.bool_and' TQBF.isCode_pt
    (computableInPolyTime_decide_quantifierFree.comp TQBF.decodeQBF_pt)

/-- `decodeBoolFormula` is computable in polynomial time. -/
theorem computableInPolyTime_decodeBoolFormula :
    ComputableInPolyTime decodeBoolFormula encBits encQBF := by
  have heq : decodeBoolFormula = fun w =>
      if isBoolFormulaWord w then TQBF.decodeQBF w else padBot w.length :=
    funext decodeBoolFormula_eq
  rw [heq]
  exact computableInPolyTime_isBoolFormulaWord.ite' TQBF.decodeQBF_pt
    (computableInPolyTime_padBot.comp ComputableInPolyTime.length_bits)

/-- `negWord` is computable in polynomial time. -/
theorem computableInPolyTime_negWord : ComputableInPolyTime negWord encBits encBits := by
  have h : ComputableInPolyTime (fun w => (decodeBoolFormula w).not) encBits encQBF :=
    TQBF.computableInPolyTime_not computableInPolyTime_decodeBoolFormula
  exact h.of_enc_eq fun _ => rfl

/-- `orWord` is computable in polynomial time. -/
theorem computableInPolyTime_orWord :
    ComputableInPolyTime (fun p : List Bool × List Bool => orWord p.1 p.2)
      (encPair encBits encBits) encBits := by
  have h1 : ComputableInPolyTime (fun p : List Bool × List Bool => decodeBoolFormula p.1)
      (encPair encBits encBits) encQBF :=
    computableInPolyTime_decodeBoolFormula.comp (ComputableInPolyTime.fst encBits encBits)
  have h2 : ComputableInPolyTime (fun p : List Bool × List Bool => decodeBoolFormula p.2)
      (encPair encBits encBits) encQBF :=
    computableInPolyTime_decodeBoolFormula.comp (ComputableInPolyTime.snd encBits encBits)
  have h := TQBF.computableInPolyTime_or h1 h2
  exact h.of_enc_eq fun _ => rfl

/-- `andNegWord` is computable in polynomial time. -/
theorem computableInPolyTime_andNegWord : ComputableInPolyTime andNegWord encBits encBits := by
  have h := TQBF.computableInPolyTime_and computableInPolyTime_decodeBoolFormula
    (TQBF.computableInPolyTime_not computableInPolyTime_decodeBoolFormula)
  exact h.of_enc_eq fun _ => rfl

/-! ### Completeness of `BoolSAT`, `BoolTAUT`, and membership of `hardSet` -/

/-- `BoolSAT` belongs to `NP`. -/
theorem BoolSAT_mem_NP : BoolSAT ∈ NP encBits := by
  have hred : PolyTimeReducible encBits encQBF BoolSAT TAUTOLOGYᶜ := by
    refine ⟨fun w => (decodeBoolFormula w).not,
      TQBF.computableInPolyTime_not computableInPolyTime_decodeBoolFormula, fun w => ?_⟩
    rw [mem_BoolSAT_iff, Set.mem_compl_iff, mem_TAUTOLOGY]
    have hqf : (decodeBoolFormula w).not.QuantifierFree :=
      QBF.quantifierFree_not.mpr (quantifierFree_decodeBoolFormula w)
    simp only [hqf, true_and, QBF.eval_not, Bool.not_eq_true', not_forall, Bool.not_eq_false]
  exact hred.mem_NP (mem_coNP.mp TAUTOLOGY_mem_coNP)

/-- `BoolSAT` is `≤_{m,li}^p`-complete for `NP`. -/
theorem BoolSAT_npCompleteLengthIncreasing : NPCompleteLengthIncreasing encBits BoolSAT := by
  refine ⟨BoolSAT_mem_NP, fun α enc L hL => ?_⟩
  obtain ⟨f, hf, hmem⟩ := CookLevin.SAT_npComplete.2 enc L hL
  refine ⟨fun a => encQBF (padTop (QBF.ofCNF (f a)) (enc a).length), ?_, ?_, ?_⟩
  · have hqbf : ComputableInPolyTime (fun a => QBF.ofCNF (f a)) enc encQBF := by
      have hof : ComputableInPolyTime (QBF.ofCNF (V := ℕ)) encCNF encQBF := by
        unfold encCNF
        fun_prop
      exact hof.comp hf
    have hpad : ComputableInPolyTime (fun a => padTop (QBF.ofCNF (f a)) (enc a).length)
        enc encQBF :=
      computableInPolyTime_padTop.comp (hqbf.prod (ComputableInPolyTime.encoding_length enc))
    exact hpad.of_enc_eq fun _ => rfl
  · intro a
    have h1 := length_encQBF_add_le_padTop (QBF.ofCNF (f a)) (enc a).length
    have hpos : 0 < (encQBF (QBF.ofCNF (f a))).length := by
      have hne : (QBF.ofCNF (f a)).tokens ≠ [] := by
        cases hfa : f a with
        | nil => simp [QBF.ofCNF, QBF.tokens]
        | cons c cs => simp [QBF.ofCNF, QBF.tokens]
      have htl : 0 < (QBF.ofCNF (f a)).tokens.length := List.length_pos_of_ne_nil hne
      exact htl.trans_le (by rw [encQBF_apply]; exact length_le_length_encList _ _)
    simp only [encBits_apply]
    omega
  · intro a
    rw [hmem a]
    have hqf : (padTop (QBF.ofCNF (f a)) (enc a).length).QuantifierFree :=
      quantifierFree_padTop (QBF.quantifierFree_ofCNF _) _
    rw [mem_BoolSAT_iff, decodeBoolFormula_encQBF hqf]
    simp only [eval_padTop, mem_SAT, CNF.Satisfiable, QBF.eval_ofCNF]

/-- `BoolSAT` is `≤_m^p`-complete for `NP`. -/
theorem BoolSAT_npComplete : NPComplete encBits BoolSAT :=
  ⟨BoolSAT_mem_NP, fun _ enc L hL =>
    (BoolSAT_npCompleteLengthIncreasing.2 enc L hL).polyTimeReducible⟩

/-- `BoolTAUT` belongs to `coNP`. -/
theorem BoolTAUT_mem_coNP : BoolTAUT ∈ coNP encBits := by
  have hred : PolyTimeReducible encBits encQBF BoolTAUT TAUTOLOGY := by
    refine ⟨fun w => if isBoolFormulaWord w then TQBF.decodeQBF w else QBF.bot,
      computableInPolyTime_isBoolFormulaWord.ite' TQBF.decodeQBF_pt
        (ComputableInPolyTime.const QBF.bot), fun w => ?_⟩
    by_cases hv : isBoolFormulaWord w = true
    · simp only [hv, ↓reduceIte]
      have hv' := hv
      simp only [isBoolFormulaWord_eq, Bool.and_eq_true, decide_eq_true_eq] at hv'
      obtain ⟨φ, rfl⟩ := (TQBF.isCode_iff w).mp hv'.1
      rw [TQBF.decodeQBF_encQBF]
      constructor
      · rintro ⟨ψ, hψ, heq⟩
        exact encQBF.injective heq ▸ hψ
      · intro hφ
        exact ⟨φ, hφ, rfl⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro ⟨φ, hφ, rfl⟩
        rw [mem_TAUTOLOGY] at hφ
        have hcode : TQBF.isCode (encQBF φ) = true := (TQBF.isCode_iff _).mpr ⟨φ, rfl⟩
        have htrue : isBoolFormulaWord (encQBF φ) = true := by
          simp [isBoolFormulaWord_eq, hcode, TQBF.decodeQBF_encQBF, hφ.1]
        exact absurd htrue hv
      · intro hbot
        rw [mem_TAUTOLOGY] at hbot
        exact absurd (hbot.2 fun _ => false) Bool.false_ne_true
  exact mem_coNP.mpr (hred.compl.mem_NP (mem_coNP.mp TAUTOLOGY_mem_coNP))

/-- `BoolTAUT` is `≤_m^p`-complete for `coNP`. -/
theorem BoolTAUT_coNPComplete : coNPComplete encBits BoolTAUT := by
  refine ⟨BoolTAUT_mem_coNP, fun α enc L hL => ?_⟩
  have hred : PolyTimeReducible encQBF encBits TAUTOLOGY BoolTAUT :=
    ⟨encQBF, ComputableInPolyTime.of_eq fun _ => rfl, fun φ =>
      ⟨fun h => ⟨φ, h, rfl⟩, fun ⟨ψ, hψ, heq⟩ => encQBF.injective heq ▸ hψ⟩⟩
  exact (TAUTOLOGY_coNPComplete.2 enc L hL).trans hred

/-- `NP = coNP` on binary words iff `BoolTAUT` has a polynomially bounded proof system. -/
theorem NP_eq_coNP_iff_exists_polynomiallyBounded_BoolTAUT :
    NP encBits = coNP encBits ↔
      ∃ P : ProofSystem encBits BoolTAUT, P.PolynomiallyBounded := by
  have hsub := ProofSystem.coNP_subset_NP_iff_exists_polynomiallyBounded
    BoolTAUT_coNPComplete Decoder.bits ⟨encQBF .top, .top, by rw [mem_TAUTOLOGY]; simp, rfl⟩
  constructor
  · intro heq
    exact hsub.mp fun enc L hL => by
      obtain ⟨f, hf, hmem⟩ := BoolTAUT_coNPComplete.2 enc L hL
      have hbt : BoolTAUT ∈ NP encBits := heq ▸ BoolTAUT_mem_coNP
      exact PolyTimeReducible.mem_NP ⟨f, hf, hmem⟩ hbt
  · intro hpb
    have hco : ∀ {α : Type} {enc : α ↪ List Bool}, coNP enc ⊆ NP enc :=
      fun {_} {enc} => hsub.mpr hpb enc
    refine Set.Subset.antisymm (fun L hL => ?_) hco
    rw [mem_coNP]
    exact hco (by rwa [mem_coNP, compl_compl])

/-- Union of two `NP` sets is in `NP`. -/
theorem NP_union {α : Type} {enc : α ↪ List Bool} {A B : Set α}
    (hA : A ∈ NP enc) (hB : B ∈ NP enc) : A ∪ B ∈ NP enc := by
  obtain ⟨pA, VA, hVA, hLA⟩ := hA
  obtain ⟨pB, VB, hVB, hLB⟩ := hB
  refine ⟨pA + pB + 1, fun aw =>
      match aw.2 with
      | [] => false
      | false :: w => VA (aw.1, w.take (pA.eval (enc aw.1).length))
      | true :: w => VB (aw.1, w.take (pB.eval (enc aw.1).length)), ?_, fun a => ?_⟩
  · have hhead : ComputableInPolyTime (fun aw : α × List Bool => aw.2.headD false)
        (encPair enc encBits) encBool := by fun_prop
    have hne : ComputableInPolyTime (fun aw : α × List Bool => decide (aw.2 ≠ []))
        (encPair enc encBits) encBool := by fun_prop
    have htail : ComputableInPolyTime (fun aw : α × List Bool => aw.2.tail)
        (encPair enc encBits) encBits := by fun_prop
    have hpA : ComputableInPolyTime (fun aw : α × List Bool => pA.eval (enc aw.1).length)
        (encPair enc encBits) encUnary :=
      (ComputableInPolyTime.unary_eval pA).comp
        ((ComputableInPolyTime.encoding_length enc).comp (ComputableInPolyTime.fst enc encBits))
    have hpB : ComputableInPolyTime (fun aw : α × List Bool => pB.eval (enc aw.1).length)
        (encPair enc encBits) encUnary :=
      (ComputableInPolyTime.unary_eval pB).comp
        ((ComputableInPolyTime.encoding_length enc).comp (ComputableInPolyTime.fst enc encBits))
    have hVA' : ComputableInPolyTime
        (fun aw : α × List Bool => VA (aw.1, aw.2.tail.take (pA.eval (enc aw.1).length)))
        (encPair enc encBits) encBool :=
      hVA.comp ((ComputableInPolyTime.fst enc encBits).prod
        (by fun_prop : ComputableInPolyTime
          (fun aw : α × List Bool => aw.2.tail.take (pA.eval (enc aw.1).length))
          (encPair enc encBits) encBits))
    have hVB' : ComputableInPolyTime
        (fun aw : α × List Bool => VB (aw.1, aw.2.tail.take (pB.eval (enc aw.1).length)))
        (encPair enc encBits) encBool :=
      hVB.comp ((ComputableInPolyTime.fst enc encBits).prod
        (by fun_prop : ComputableInPolyTime
          (fun aw : α × List Bool => aw.2.tail.take (pB.eval (enc aw.1).length))
          (encPair enc encBits) encBits))
    have hcomb := hne.ite' (hhead.ite' hVB' hVA') (ComputableInPolyTime.const false)
    refine hcomb.of_enc_eq fun ⟨a, w⟩ => congrArg encBool ?_
    cases w with
    | nil => simp
    | cons b ws => cases b <;> simp
  · constructor
    · rintro (ha | hb)
      · obtain ⟨w, hw, hVw⟩ := (hLA a).mp ha
        refine ⟨false :: (w ++ List.replicate (pB.eval (enc a).length) false), by
          simp [hw, Polynomial.eval_add], ?_⟩
        simp [List.take_left' hw, hVw]
      · obtain ⟨w, hw, hVw⟩ := (hLB a).mp hb
        refine ⟨true :: (w ++ List.replicate (pA.eval (enc a).length) false), by
          simp [hw, Polynomial.eval_add]; omega, ?_⟩
        simp [List.take_left' hw, hVw]
    · rintro ⟨w, hlen, hVw⟩
      cases w with
      | nil => simp at hVw
      | cons b ws =>
        cases b
        · left
          refine (hLA a).mpr ⟨ws.take (pA.eval (enc a).length), ?_, hVw⟩
          simp only [List.length_take]
          simp only [List.length_cons, Polynomial.eval_add, Polynomial.eval_one] at hlen
          omega
        · right
          refine (hLB a).mpr ⟨ws.take (pB.eval (enc a).length), ?_, hVw⟩
          simp only [List.length_take]
          simp only [List.length_cons, Polynomial.eval_add, Polynomial.eval_one] at hlen
          omega

/-- For any `L ∈ coNP enc`, proof system `f` for `L`, and polynomial `q`, the set `hardSet f q`
of `q`-hard words belongs to `coNP enc` (Section 2). -/
theorem hardSet_mem_coNP {α : Type} {enc : α ↪ List Bool} {L : Set α}
    (hL : L ∈ coNP enc) (f : ProofSystem enc L) (q : Polynomial ℕ) :
    hardSet f q ∈ coNP enc := by
  classical
  rw [mem_coNP]
  have hcompl : (hardSet f q)ᶜ =
      Lᶜ ∪ {y | ∃ x : List Bool, x.length ≤ q.eval (enc y).length ∧ f x = y} := by
    ext y
    simp only [Set.mem_compl_iff, mem_hardSet, not_and, not_forall, not_not, Set.mem_union,
      Set.mem_ofPred_eq]
    by_cases hy : y ∈ L
    · simp [hy]
    · simp [hy]
  rw [hcompl]
  refine NP_union (mem_coNP.mp hL) ?_
  have hlen : ComputableInPolyTime
      (fun p : α × List Bool => decide (p.2.length ≤ q.eval (enc p.1).length))
      (encPair enc encBits) encBool :=
    ComputableInPolyTime.unary_le.comp
      ((ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd enc encBits)).prod
        ((ComputableInPolyTime.unary_eval q).comp
          ((ComputableInPolyTime.encoding_length enc).comp
            (ComputableInPolyTime.fst enc encBits))))
  have heq : ComputableInPolyTime (fun p : α × List Bool => decide (f p.2 = p.1))
      (encPair enc encBits) encBool :=
    ComputableInPolyTime.decide_eq' (f.computable.comp (ComputableInPolyTime.snd enc encBits))
      (ComputableInPolyTime.fst enc encBits)
  have hcheck := ComputableInPolyTime.bool_and' hlen heq
  refine mem_NP_of_check (p := q) Decoder.bits hcheck ?_ ?_
  · intro a w hw
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    exact ⟨w, hw.1, hw.2⟩
  · rintro a ⟨w, hwl, hfw⟩
    exact ⟨w, by simp [hwl, hfw], hwl⟩

/-! ### Relativized polynomial-time combinators and closure properties -/

section OracleCombinators

variable {O : Set (List Bool)} {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}

/-- Constant functions are computable in polynomial time relative to any oracle. -/
theorem oracle_const (b : β) : ComputableInPolyTimeWithOracle O (fun _ : α => b) encA encB :=
  (ComputableInPolyTime.const b).computableInPolyTimeWithOracle O

/-- Branching on an oracle-computable Boolean condition is in `FP^O`. -/
theorem oracle_ite {c : α → Bool} {f g : α → β}
    (hc : ComputableInPolyTimeWithOracle O c encA encBool)
    (hf : ComputableInPolyTimeWithOracle O f encA encB)
    (hg : ComputableInPolyTimeWithOracle O g encA encB) :
    ComputableInPolyTimeWithOracle O (fun a => if c a then f a else g a) encA encB := by
  have hsel : ComputableInPolyTime (fun p : Bool × (β × β) => if p.1 then p.2.1 else p.2.2)
      (encPair encBool (encPair encB encB)) encB :=
    (ComputableInPolyTime.fst encBool _).ite'
      ((ComputableInPolyTime.fst encB encB).comp (ComputableInPolyTime.snd encBool _))
      ((ComputableInPolyTime.snd encB encB).comp (ComputableInPolyTime.snd encBool _))
  exact (hc.prod (hf.prod hg)).map hsel

/-- Deciding equality of two `FP^O`-computable values is in `FP^O`. -/
theorem oracle_decide_eq [DecidableEq β] {f g : α → β}
    (hf : ComputableInPolyTimeWithOracle O f encA encB)
    (hg : ComputableInPolyTimeWithOracle O g encA encB) :
    ComputableInPolyTimeWithOracle O (fun a => decide (f a = g a)) encA encBool :=
  (hf.prod hg).map (ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.fst encB encB) (ComputableInPolyTime.snd encB encB))

/-- `Bool.and` of two `FP^O` predicates is in `FP^O`. -/
theorem oracle_bool_and {f g : α → Bool}
    (hf : ComputableInPolyTimeWithOracle O f encA encBool)
    (hg : ComputableInPolyTimeWithOracle O g encA encBool) :
    ComputableInPolyTimeWithOracle O (fun a => f a && g a) encA encBool :=
  (hf.prod hg).map (ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.fst encBool encBool) (ComputableInPolyTime.snd encBool encBool))

/-- `Bool.not` of an `FP^O` predicate is in `FP^O`. -/
theorem oracle_bool_not {f : α → Bool}
    (hf : ComputableInPolyTimeWithOracle O f encA encBool) :
    ComputableInPolyTimeWithOracle O (fun a => !f a) encA encBool :=
  hf.map (by fun_prop)

/-- Equality of outputs implies `ComputableInPolyTimeWithOracle`. -/
theorem oracle_of_eq {f g : α → β}
    (hf : ComputableInPolyTimeWithOracle O f encA encB) (h : ∀ a, f a = g a) :
    ComputableInPolyTimeWithOracle O g encA encB := by
  have heq : f = g := funext h
  rwa [← heq]

/-- Polynomial upper bound on encoded output length of an `FP^O` function. -/
theorem oracle_exists_polynomial_eval_length_le {f : α → β}
    (hf : ComputableInPolyTimeWithOracle O f encA encB) (p : Polynomial ℕ) :
    ∃ q : Polynomial ℕ, ∀ a, p.eval (encB (f a)).length ≤ q.eval (encA a).length := by
  obtain ⟨c, d, hle⟩ := hf.polyBounded_length.exists_le
  refine ⟨p.comp (Polynomial.C c * (Polynomial.X + 1) ^ d), fun a => ?_⟩
  rw [Polynomial.eval_comp]
  exact p.eval_mono (by simpa using hle a)

end OracleCombinators

/-- Relativized polynomial-time many-one reductions compose. -/
theorem PolyTimeReducibleWithOracle.trans {O : Set (List Bool)} {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {A : Set α} {B : Set β} {C : Set γ}
    (hAB : PolyTimeReducibleWithOracle O encA encB A B)
    (hBC : PolyTimeReducibleWithOracle O encB encC B C) :
    PolyTimeReducibleWithOracle O encA encC A C := by
  obtain ⟨f, hf, hfab⟩ := hAB
  obtain ⟨g, hg, hgbc⟩ := hBC
  exact ⟨g ∘ f, hg.comp hf, fun a => (hfab a).trans (hgbc (f a))⟩

/-- `P^O` is closed under `≤_m^{p,O}`-reductions. -/
theorem PolyTimeReducibleWithOracle.mem_PWithOracle {O : Set (List Bool)} {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    (hAB : PolyTimeReducibleWithOracle O encA encB A B) (hB : B ∈ PWithOracle O encB) :
    A ∈ PWithOracle O encA := by
  obtain ⟨r, hr, hmem⟩ := hAB
  obtain ⟨f, hf, hfB⟩ := hB
  exact ⟨fun a => f (r a), hf.comp hr, fun a => (hmem a).trans (hfB (r a))⟩

/-- `NP^O` is closed under `≤_m^{p,O}`-reductions. -/
theorem PolyTimeReducibleWithOracle.mem_NPWithOracle {O : Set (List Bool)} {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    (hAB : PolyTimeReducibleWithOracle O encA encB A B) (hB : B ∈ NPWithOracle O encB) :
    A ∈ NPWithOracle O encA := by
  obtain ⟨g, hg, hmem⟩ := hAB
  obtain ⟨p, V, hV, hLB⟩ := hB
  obtain ⟨q, hpq⟩ := oracle_exists_polynomial_eval_length_le hg p
  have hg' : ComputableInPolyTimeWithOracle O (fun aw : α × List Bool => g aw.1)
      (encPair encA encBits) encB :=
    hg.preprocess (ComputableInPolyTime.fst encA encBits)
  have hlen : ComputableInPolyTimeWithOracle O
      (fun aw : α × List Bool => p.eval (encB (g aw.1)).length)
      (encPair encA encBits) encUnary :=
    hg'.map ((ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.encoding_length encB))
  have htake : ComputableInPolyTimeWithOracle O
      (fun aw : α × List Bool => aw.2.take (p.eval (encB (g aw.1)).length))
      (encPair encA encBits) encBits :=
    (((ComputableInPolyTime.snd encA encBits).computableInPolyTimeWithOracle O).prod hlen).map
      (g := fun q : List Bool × ℕ => q.1.take q.2) (by fun_prop)
  refine ⟨q, fun aw => V (g aw.1, aw.2.take (p.eval (encB (g aw.1)).length)),
    hV.comp (hg'.prod htake), fun a => ?_⟩
  rw [hmem a, hLB (g a)]
  exact (List.exists_length_eq_take_iff (P := fun w => V (g a, w) = true) (hpq a)).symm

/-- `coNP^O` is closed under `≤_m^{p,O}`-reductions. -/
theorem PolyTimeReducibleWithOracle.mem_coNPWithOracle {O : Set (List Bool)} {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    (hAB : PolyTimeReducibleWithOracle O encA encB A B) (hB : B ∈ coNPWithOracle O encB) :
    A ∈ coNPWithOracle O encA :=
  hAB.compl.mem_NPWithOracle hB

/-- `NP^O` membership from an `FP^O` verifier checking witnesses of length at most `p(|enc a|)`. -/
theorem mem_NPWithOracle_of_bounded_witness {O : Set (List Bool)} {α : Type}
    {enc : α ↪ List Bool} {L : Set α} {p : Polynomial ℕ} {V : α × List Bool → Bool}
    (hV : ComputableInPolyTimeWithOracle O V (encPair enc encBits) encBool)
    (hL : ∀ a, a ∈ L ↔ ∃ w : List Bool, w.length ≤ p.eval (enc a).length ∧ V (a, w) = true) :
    L ∈ NPWithOracle O enc := by
  let q : Polynomial ℕ := Polynomial.C 2 * p + Polynomial.C 2
  have hq : ∀ n, q.eval n = 2 * p.eval n + 2 := fun n => by
    simp [q, Polynomial.eval_add, Polynomial.eval_mul]
  let V' : α × List Bool → Bool := fun au =>
    decide ((unframe au.2).length ≤ p.eval (enc au.1).length) && V (au.1, unframe au.2)
  have hV' : ComputableInPolyTimeWithOracle O V' (encPair enc encBits) encBool := by
    have hunf : ComputableInPolyTime (fun au : α × List Bool => unframe au.2)
        (encPair enc encBits) encBits :=
      ComputableInPolyTime.unframe.comp (ComputableInPolyTime.snd enc encBits)
    have hle : ComputableInPolyTime
        (fun au : α × List Bool => decide ((unframe au.2).length ≤ p.eval (enc au.1).length))
        (encPair enc encBits) encBool :=
      ComputableInPolyTime.unary_le.comp
        ((ComputableInPolyTime.length_bits.comp hunf).prod
          ((ComputableInPolyTime.unary_eval p).comp
            ((ComputableInPolyTime.encoding_length enc).comp
              (ComputableInPolyTime.fst enc encBits))))
    exact oracle_bool_and (hle.computableInPolyTimeWithOracle O)
      (hV.preprocess ((ComputableInPolyTime.fst enc encBits).prod hunf))
  refine ⟨q, V', hV', fun a => ?_⟩
  rw [hL a]
  constructor
  · rintro ⟨w, hw, hVw⟩
    have hfl : (frame w).length = 2 * w.length + 1 := by
      simp [frame, List.length_flatMap]
      omega
    have hle_q : (frame w).length ≤ q.eval (enc a).length := by
      rw [hfl, hq]
      omega
    refine ⟨frame w ++ List.replicate (q.eval (enc a).length - (frame w).length) false, by
      simp only [List.length_append, List.length_replicate]; omega, ?_⟩
    simp [V', unframe_frame_append, hw, hVw]
  · rintro ⟨u, -, hVu⟩
    simp only [V', Bool.and_eq_true, decide_eq_true_eq] at hVu
    exact ⟨unframe u, hVu.1, hVu.2⟩

/-- Union of two `NP^O` sets is in `NP^O`. -/
theorem NPWithOracle_union {O : Set (List Bool)} {α : Type} {enc : α ↪ List Bool} {A B : Set α}
    (hA : A ∈ NPWithOracle O enc) (hB : B ∈ NPWithOracle O enc) :
    A ∪ B ∈ NPWithOracle O enc := by
  obtain ⟨pA, VA, hVA, hLA⟩ := hA
  obtain ⟨pB, VB, hVB, hLB⟩ := hB
  refine mem_NPWithOracle_of_bounded_witness (p := pA + pB + 1)
    (V := fun aw =>
      match aw.2 with
      | [] => false
      | false :: w => decide (w.length = pA.eval (enc aw.1).length) && VA (aw.1, w)
      | true :: w => decide (w.length = pB.eval (enc aw.1).length) && VB (aw.1, w)) ?_ fun a => ?_
  · have hne : ComputableInPolyTimeWithOracle O (fun aw : α × List Bool => decide (aw.2 ≠ []))
        (encPair enc encBits) encBool :=
      (by fun_prop : ComputableInPolyTime (fun aw : α × List Bool => decide (aw.2 ≠ []))
        (encPair enc encBits) encBool).computableInPolyTimeWithOracle O
    have hhead : ComputableInPolyTimeWithOracle O (fun aw : α × List Bool => aw.2.headD false)
        (encPair enc encBits) encBool :=
      (by fun_prop : ComputableInPolyTime (fun aw : α × List Bool => aw.2.headD false)
        (encPair enc encBits) encBool).computableInPolyTimeWithOracle O
    have htail : ComputableInPolyTime (fun aw : α × List Bool => aw.2.tail)
        (encPair enc encBits) encBits := by fun_prop
    have hlenA : ComputableInPolyTimeWithOracle O
        (fun aw : α × List Bool => decide (aw.2.tail.length = pA.eval (enc aw.1).length))
        (encPair enc encBits) encBool :=
      (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.length_bits.comp htail)
        ((ComputableInPolyTime.unary_eval pA).comp
          ((ComputableInPolyTime.encoding_length enc).comp
            (ComputableInPolyTime.fst enc encBits)))).computableInPolyTimeWithOracle O
    have hlenB : ComputableInPolyTimeWithOracle O
        (fun aw : α × List Bool => decide (aw.2.tail.length = pB.eval (enc aw.1).length))
        (encPair enc encBits) encBool :=
      (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.length_bits.comp htail)
        ((ComputableInPolyTime.unary_eval pB).comp
          ((ComputableInPolyTime.encoding_length enc).comp
            (ComputableInPolyTime.fst enc encBits)))).computableInPolyTimeWithOracle O
    have hVA' := hVA.preprocess ((ComputableInPolyTime.fst enc encBits).prod htail)
    have hVB' := hVB.preprocess ((ComputableInPolyTime.fst enc encBits).prod htail)
    refine oracle_of_eq (oracle_ite hne (oracle_ite hhead
      (oracle_bool_and hlenB hVB') (oracle_bool_and hlenA hVA'))
      (oracle_const false)) fun ⟨a, w⟩ => ?_
    cases w with
    | nil => simp
    | cons b ws => cases b <;> simp <;> rfl
  · constructor
    · rintro (ha | hb)
      · obtain ⟨w, hw, hVw⟩ := (hLA a).mp ha
        refine ⟨false :: w, ?_, by simp [hw, hVw]⟩
        simp only [List.length_cons, Polynomial.eval_add, Polynomial.eval_one]
        omega
      · obtain ⟨w, hw, hVw⟩ := (hLB a).mp hb
        refine ⟨true :: w, ?_, by simp [hw, hVw]⟩
        simp only [List.length_cons, Polynomial.eval_add, Polynomial.eval_one]
        omega
    · rintro ⟨w, -, hVw⟩
      cases w with
      | nil => simp at hVw
      | cons b ws =>
        cases b
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hVw
          exact Or.inl ((hLA a).mpr ⟨ws, hVw.1, hVw.2⟩)
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hVw
          exact Or.inr ((hLB a).mpr ⟨ws, hVw.1, hVw.2⟩)

/-! ### Proposition 3 and Corollary 4: Transfer of optimal and `P^O`-optimal proof systems -/

section Proposition3

variable {O : Set (List Bool)} {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
  {A : Set α} {B : Set β}

/-- Auxiliary proof system for `B` pulled back from a proof system `g` for `A` along a reduction
`r : B ≤_m^{p,O} A`, using a total polynomial-time decoder `D : Decoder encB` and a default
element `b₀ ∈ B`. -/
private noncomputable def pullbackProofSystem (D : Decoder encB)
    (g : ProofSystemWithOracle O encA A) {r : β → α}
    (hr : ComputableInPolyTimeWithOracle O r encB encA)
    (hmem : ∀ b, b ∈ B ↔ r b ∈ A) {b₀ : β} (hb₀ : b₀ ∈ B) :
    ProofSystemWithOracle O encB B where
  toFun z :=
    let _ := Classical.decEq α
    if g.toFun (dropFrame z) = r (D.decode (unframe z)) then D.decode (unframe z) else b₀
  computable := by
    classical
    obtain ⟨_, _, hD⟩ := D.computable
    have hb : ComputableInPolyTime (fun z => D.decode (unframe z)) encBits encB :=
      hD.computableInPolyTime.comp ComputableInPolyTime.unframe
    have hgy : ComputableInPolyTimeWithOracle O (fun z => g.toFun (dropFrame z)) encBits encA :=
      g.computable.preprocess ComputableInPolyTime.dropFrame
    have hrb : ComputableInPolyTimeWithOracle O (fun z => r (D.decode (unframe z))) encBits encA :=
      hr.preprocess hb
    exact oracle_of_eq (oracle_ite (oracle_decide_eq hgy hrb)
      (hb.computableInPolyTimeWithOracle O) (oracle_const b₀)) fun z => by simp
  range_eq := by
    classical
    refine Set.Subset.antisymm ?_ fun b hb => ?_
    · rintro _ ⟨z, rfl⟩
      dsimp only
      split_ifs with h
      · exact (hmem _).mpr (h ▸ g.mem (dropFrame z))
      · exact hb₀
    · obtain ⟨y, hy⟩ := g.exists_eq ((hmem b).mp hb)
      refine ⟨frame (encB b) ++ y, ?_⟩
      simp [unframe_frame_append, dropFrame_frame_append, D.decode_enc, hy]

/-- Auxiliary proof system for `A` combining `g` with `r ∘ f` on tagged inputs. -/
private def taggedProofSystem (g : ProofSystemWithOracle O encA A)
    (f : ProofSystemWithOracle O encB B) {r : β → α}
    (hr : ComputableInPolyTimeWithOracle O r encB encA)
    (hmem : ∀ b, b ∈ B ↔ r b ∈ A) :
    ProofSystemWithOracle O encA A where
  toFun z :=
    match z with
    | false :: w => r (f.toFun w)
    | true :: w => g.toFun w
    | [] => g.toFun []
  computable := by
    have hnil : ComputableInPolyTimeWithOracle O (fun z : List Bool => decide (z = []))
        encBits encBool :=
      (by fun_prop : ComputableInPolyTime (fun z : List Bool => decide (z = []))
        encBits encBool).computableInPolyTimeWithOracle O
    have hhead : ComputableInPolyTimeWithOracle O (fun z : List Bool => z.headD true)
        encBits encBool :=
      (by fun_prop : ComputableInPolyTime (fun z : List Bool => z.headD true)
        encBits encBool).computableInPolyTimeWithOracle O
    have htail : ComputableInPolyTime (fun z : List Bool => z.tail) encBits encBits := by fun_prop
    have hrf : ComputableInPolyTimeWithOracle O (fun z : List Bool => r (f.toFun z.tail))
        encBits encA :=
      (hr.comp f.computable).preprocess htail
    have hg : ComputableInPolyTimeWithOracle O (fun z : List Bool => g.toFun z.tail)
        encBits encA :=
      g.computable.preprocess htail
    refine oracle_of_eq (oracle_ite hnil (oracle_const (g.toFun []))
      (oracle_ite hhead hg hrf)) fun z => ?_
    cases z with
    | nil => simp
    | cons b w => cases b <;> simp
  range_eq := by
    refine Set.Subset.antisymm ?_ fun a ha => ?_
    · rintro _ ⟨z, rfl⟩
      cases z with
      | nil => exact g.mem []
      | cons b w =>
        cases b
        · exact (hmem _).mp (f.mem w)
        · exact g.mem w
    · obtain ⟨y, hy⟩ := g.exists_eq ha
      exact ⟨true :: y, hy⟩

/-- **Proposition 3 (p-optimal part, relativized)** (Krajíček–Pudlák / Köbler–Messner–Torán):
if `A` has a `P^O`-optimal proof system, `B ≠ ∅`, `encB` has a polynomial-time decoder, and
`B ≤_m^{p,O} A`, then `B` has a `P^O`-optimal proof system. -/
theorem exists_pOptimal_of_reducible (D : Decoder encB)
    (hA : HasPOptimalProofSystem O encA A) (hB : B.Nonempty)
    (hBA : PolyTimeReducibleWithOracle O encB encA B A) :
    HasPOptimalProofSystem O encB B := by
  obtain ⟨g, hg⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  obtain ⟨r, hr, hmem⟩ := hBA
  refine ⟨pullbackProofSystem D g hr hmem hb₀, fun f => ?_⟩
  let f' := taggedProofSystem g f hr hmem
  obtain ⟨t, ht, htf'⟩ := hg f'
  have hcons : ComputableInPolyTime (fun w : List Bool => false :: w) encBits encBits := by fun_prop
  have hframe : ComputableInPolyTimeWithOracle O (fun w => frame (encB (f.toFun w)))
      encBits encBits :=
    f.computable.map (ComputableInPolyTime.frame.comp (ComputableInPolyTime.of_eq fun _ => rfl))
  have htB : ComputableInPolyTimeWithOracle O
      (fun w => frame (encB (f.toFun w)) ++ t (false :: w)) encBits encBits :=
    (hframe.prod (ht.preprocess hcons)).map (g := fun q : List Bool × List Bool => q.1 ++ q.2)
      (by fun_prop)
  refine ⟨fun w => frame (encB (f.toFun w)) ++ t (false :: w), htB, fun w => ?_⟩
  have hgt : g.toFun (t (false :: w)) = r (f.toFun w) := htf' (false :: w)
  simp [pullbackProofSystem, unframe_frame_append, dropFrame_frame_append, D.decode_enc, hgt]

/-- **Proposition 3 (optimal part, relativized)**:
if `A` has an optimal proof system, `B ≠ ∅`, `encB` has a polynomial-time decoder, and
`B ≤_m^{p,O} A`, then `B` has an optimal proof system. -/
theorem exists_optimal_of_reducible (D : Decoder encB)
    (hA : HasOptimalProofSystem O encA A) (hB : B.Nonempty)
    (hBA : PolyTimeReducibleWithOracle O encB encA B A) :
    HasOptimalProofSystem O encB B := by
  obtain ⟨g, hg⟩ := hA
  obtain ⟨b₀, hb₀⟩ := hB
  obtain ⟨r, hr, hmem⟩ := hBA
  refine ⟨pullbackProofSystem D g hr hmem hb₀, fun f => ?_⟩
  let f' := taggedProofSystem g f hr hmem
  obtain ⟨p, hp⟩ := hg f'
  obtain ⟨c, d, hflen⟩ := f.computable.polyBounded_length.exists_le
  let q : Polynomial ℕ :=
    Polynomial.C (2 * c) * (Polynomial.X + 1) ^ d + Polynomial.C 1 + p.comp (Polynomial.X + 1)
  refine ⟨q, fun w => ?_⟩
  obtain ⟨y, hy, hylen⟩ := hp (false :: w)
  have hgt : g.toFun y = r (f.toFun w) := hy
  refine ⟨frame (encB (f.toFun w)) ++ y, ?_, ?_⟩
  · simp [pullbackProofSystem, unframe_frame_append, dropFrame_frame_append, D.decode_enc, hgt]
  · have hfl : (frame (encB (f.toFun w))).length = 2 * (encB (f.toFun w)).length + 1 := by
      simp [frame, List.length_flatMap]
      omega
    have hfb := hflen w
    simp only [encBits_apply] at hfb
    have h2c : 2 * (c * (w.length + 1) ^ d) = 2 * c * (w.length + 1) ^ d := by ring
    simp only [List.length_append, hfl, q, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      Polynomial.eval_comp]
    simp only [List.length_cons] at hylen
    omega

/-- **Corollary 4 (p-optimal part, relativized)**: if some `coNP^O`-complete set has a
`P^O`-optimal proof system, then every nonempty set in `coNP^O` (with a polynomial-time decoder)
has a `P^O`-optimal proof system. -/
theorem forall_coNP_has_pOptimal_of_complete {O : Set (List Bool)}
    (h : HasPOptimalPPSWithOracle O) {β : Type} {encB : β ↪ List Bool} (D : Decoder encB)
    {B : Set β} (hBne : B.Nonempty) (hB : B ∈ coNPWithOracle O encB) :
    HasPOptimalProofSystem O encB B := by
  obtain ⟨A, hAcomp, hAopt⟩ := h
  exact exists_pOptimal_of_reducible D hAopt hBne (hAcomp.2 encB B hB)

/-- **Corollary 4 (optimal part, relativized)**: if `H_opps^O` holds, then every nonempty set in
`coNP^O` (with a polynomial-time decoder) has an optimal proof system. -/
theorem forall_coNP_has_optimal_of_complete {O : Set (List Bool)}
    (h : HasOptimalPPSWithOracle O) {β : Type} {encB : β ↪ List Bool} (D : Decoder encB)
    {B : Set β} (hBne : B.Nonempty) (hB : B ∈ coNPWithOracle O encB) :
    HasOptimalProofSystem O encB B := by
  obtain ⟨A, hAcomp, hAopt⟩ := h
  exact exists_optimal_of_reducible D hAopt hBne (hAcomp.2 encB B hB)

end Proposition3

/-! ### Equation (1): Razborov's canonical disjoint NP-pair (`H_opps^O → H_cpair^O`) -/

section CanonicalPair

variable {O : Set (List Bool)} {A : Set (List Bool)}

/-- The canonical disjoint `NP^O`-pair `(A_f, B_f)` of a proof system `f` for `A`
(Razborov 1994, Equation (1)):
* `yes`: encoded pairs `(x, 1^m)` where `x` has an `f`-proof of length at most `m`;
* `no`: encoded pairs `(x, 1^m)` where `x ∉ A`. -/
def canonicalPair (f : ProofSystemWithOracle O encBits A) : PromiseProblem (List Bool) where
  yes := {z | ∃ (x : List Bool) (m : ℕ), z = encPair encBits encUnary (x, m) ∧
    ∃ w : List Bool, w.length ≤ m ∧ f.toFun w = x}
  no := {z | ∃ (x : List Bool) (m : ℕ), z = encPair encBits encUnary (x, m) ∧ x ∉ A}
  disjoint := by
    rw [Set.disjoint_left]
    rintro z ⟨x, m, rfl, w, -, rfl⟩ ⟨x', m', heq, hx'⟩
    have hpair := (encPair encBits encUnary).injective heq
    have hx : f.toFun w = x' := congrArg Prod.fst hpair
    exact hx' (hx ▸ f.mem w)

/-- Recognizer for valid `encPair encBits encUnary (x, m)` encodings. -/
private def isPairBitsUnary (z : List Bool) : Bool :=
  decide (encPair encBits encUnary (unframe z, (dropFrame z).length) = z)

private theorem isPairBitsUnary_iff (z : List Bool) :
    isPairBitsUnary z = true ↔
      ∃ (x : List Bool) (m : ℕ), z = encPair encBits encUnary (x, m) := by
  unfold isPairBitsUnary
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨unframe z, (dropFrame z).length, h.symm⟩
  · rintro ⟨x, m, rfl⟩
    simp [encPair_apply, unframe_frame_append, dropFrame_frame_append, encUnary_apply]

private theorem computableInPolyTime_isPairBitsUnary :
    ComputableInPolyTime isPairBitsUnary encBits encBool := by
  unfold isPairBitsUnary
  have henc : ComputableInPolyTime
      (fun z : List Bool => encPair encBits encUnary (unframe z, (dropFrame z).length))
      encBits encBits :=
    (ComputableInPolyTime.of_eq fun _ => rfl :
      ComputableInPolyTime (encPair encBits encUnary) (encPair encBits encUnary) encBits).comp
        (ComputableInPolyTime.unframe.prod
          (ComputableInPolyTime.length_bits.comp ComputableInPolyTime.dropFrame))
  exact ComputableInPolyTime.decide_eq' henc ComputableInPolyTime.id'

/-- When `A ∈ coNP^O`, the canonical pair of any proof system `f` for `A` belongs to
`DisjNP^O`. -/
theorem canonicalPair_mem_DisjNPWithOracle (hA : A ∈ coNPWithOracle O encBits)
    (f : ProofSystemWithOracle O encBits A) :
    canonicalPair f ∈ DisjNPWithOracle O encBits := by
  constructor
  · -- `yes ∈ NP^O`
    refine mem_NPWithOracle_of_bounded_witness (p := Polynomial.X)
      (V := fun zw => isPairBitsUnary zw.1 &&
        decide (zw.2.length ≤ (dropFrame zw.1).length) &&
        decide (f.toFun zw.2 = unframe zw.1)) ?_ fun z => ?_
    · have h1 : ComputableInPolyTimeWithOracle O (fun zw : List Bool × List Bool =>
          isPairBitsUnary zw.1) (encPair encBits encBits) encBool :=
        (computableInPolyTime_isPairBitsUnary.comp
          (ComputableInPolyTime.fst encBits encBits)).computableInPolyTimeWithOracle O
      have h2 : ComputableInPolyTimeWithOracle O (fun zw : List Bool × List Bool =>
          decide (zw.2.length ≤ (dropFrame zw.1).length)) (encPair encBits encBits) encBool :=
        (ComputableInPolyTime.unary_le.comp
          ((ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encBits encBits)).prod
            (ComputableInPolyTime.length_bits.comp
              (ComputableInPolyTime.dropFrame.comp
                (ComputableInPolyTime.fst encBits encBits))))).computableInPolyTimeWithOracle O
      have h3 : ComputableInPolyTimeWithOracle O (fun zw : List Bool × List Bool =>
          decide (f.toFun zw.2 = unframe zw.1)) (encPair encBits encBits) encBool :=
        oracle_decide_eq (f.computable.preprocess (ComputableInPolyTime.snd encBits encBits))
          ((ComputableInPolyTime.unframe.comp
            (ComputableInPolyTime.fst encBits encBits)).computableInPolyTimeWithOracle O)
      exact oracle_bool_and (oracle_bool_and h1 h2) h3
    · simp only [canonicalPair, Set.mem_ofPred_eq, Bool.and_eq_true, decide_eq_true_eq,
        encBits_apply, Polynomial.eval_X]
      constructor
      · rintro ⟨x, m, rfl, w, hwm, hfw⟩
        have hvalid : isPairBitsUnary (encPair encBits encUnary (x, m)) = true :=
          (isPairBitsUnary_iff _).mpr ⟨x, m, rfl⟩
        have hdrop : (dropFrame (encPair encBits encUnary (x, m))).length = m := by
          simp [encPair_apply, dropFrame_frame_append, encUnary_apply]
        have hunf : unframe (encPair encBits encUnary (x, m)) = x := by
          simp [encPair_apply, unframe_frame_append]
        have hml : m ≤ (encPair encBits encUnary (x, m)).length := by
          simp [encPair_apply, encUnary_apply]
        exact ⟨w, hwm.trans hml, ⟨hvalid, by rwa [hdrop]⟩, by rwa [hunf]⟩
      · rintro ⟨w, -, ⟨hvalid, hwm⟩, hfw⟩
        obtain ⟨x, m, rfl⟩ := (isPairBitsUnary_iff z).mp hvalid
        simp only [encPair_apply, encBits_apply, encUnary_apply, dropFrame_frame_append,
          unframe_frame_append, List.length_replicate] at hwm hfw
        exact ⟨x, m, rfl, w, hwm, hfw⟩
  · -- `no ∈ NP^O`
    obtain ⟨pA, VA, hVA, hLA⟩ := mem_coNPWithOracle.mp hA
    have hset : (canonicalPair f).no = {z | isPairBitsUnary z = true ∧ unframe z ∈ Aᶜ} := by
      ext z
      simp only [canonicalPair, Set.mem_ofPred_eq, Set.mem_compl_iff]
      constructor
      · rintro ⟨x, m, rfl, hx⟩
        refine ⟨(isPairBitsUnary_iff _).mpr ⟨x, m, rfl⟩, ?_⟩
        simpa [encPair_apply, unframe_frame_append] using hx
      · rintro ⟨hvalid, hmem⟩
        obtain ⟨x, m, rfl⟩ := (isPairBitsUnary_iff z).mp hvalid
        simp only [encPair_apply, encBits_apply, unframe_frame_append] at hmem
        exact ⟨x, m, rfl, hmem⟩
    rw [hset]
    refine mem_NPWithOracle_of_bounded_witness (p := pA)
      (V := fun zw => isPairBitsUnary zw.1 &&
        decide (zw.2.length = pA.eval (unframe zw.1).length) && VA (unframe zw.1, zw.2)) ?_
      fun z => ?_
    · have h1 : ComputableInPolyTimeWithOracle O (fun zw : List Bool × List Bool =>
          isPairBitsUnary zw.1) (encPair encBits encBits) encBool :=
        (computableInPolyTime_isPairBitsUnary.comp
          (ComputableInPolyTime.fst encBits encBits)).computableInPolyTimeWithOracle O
      have hunf : ComputableInPolyTime (fun zw : List Bool × List Bool => unframe zw.1)
          (encPair encBits encBits) encBits :=
        ComputableInPolyTime.unframe.comp (ComputableInPolyTime.fst encBits encBits)
      have h2 : ComputableInPolyTimeWithOracle O (fun zw : List Bool × List Bool =>
          decide (zw.2.length = pA.eval (unframe zw.1).length))
          (encPair encBits encBits) encBool :=
        (ComputableInPolyTime.decide_eq'
          (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encBits encBits))
          ((ComputableInPolyTime.unary_eval pA).comp
            (ComputableInPolyTime.length_bits.comp hunf))).computableInPolyTimeWithOracle O
      exact oracle_bool_and (oracle_bool_and h1 h2)
        (hVA.preprocess (hunf.prod (ComputableInPolyTime.snd encBits encBits)))
    · simp only [Set.mem_ofPred_eq, Bool.and_eq_true, decide_eq_true_eq, encBits_apply]
      constructor
      · rintro ⟨hvalid, hAc⟩
        obtain ⟨w, hw, hVw⟩ := (hLA (unframe z)).mp hAc
        have hunf_le : (unframe z).length ≤ z.length := by
          obtain ⟨x, m, rfl⟩ := (isPairBitsUnary_iff z).mp hvalid
          have hfl : (frame x).length = 2 * x.length + 1 := by
            simp [frame, List.length_flatMap]; omega
          simp only [encPair_apply, encBits_apply, unframe_frame_append, List.length_append, hfl]
          omega
        exact ⟨w, hw.le.trans (pA.eval_mono hunf_le), ⟨hvalid, hw⟩, hVw⟩
      · rintro ⟨w, -, ⟨hvalid, hw⟩, hVw⟩
        exact ⟨hvalid, (hLA (unframe z)).mpr ⟨w, hw, hVw⟩⟩

/-- **Equation (1) (Razborov, relativized)**: if a `coNP^O`-complete set `A` has an optimal
proof system `f`, then the canonical pair `canonicalPair f` is `≤_m^{pp,O}`-complete for
`DisjNP^O`. Hence `H_opps^O → H_cpair^O`. -/
theorem canonicalPair_disjNPComplete (hAcomp : coNPCompleteWithOracle O encBits A)
    {f : ProofSystemWithOracle O encBits A} (hf : f.IsOptimal) :
    DisjNPCompleteWithOracle O encBits (canonicalPair f) := by
  refine ⟨canonicalPair_mem_DisjNPWithOracle hAcomp.1 f, fun P hP => ?_⟩
  obtain ⟨hPyes, hPno⟩ := hP
  have hPno_coNP : P.noᶜ ∈ coNPWithOracle O encBits := by
    rw [mem_coNPWithOracle, compl_compl]
    exact hPno
  obtain ⟨r, hr, hrmem⟩ := hAcomp.2 encBits P.noᶜ hPno_coNP
  obtain ⟨pX, VX, hVX, hLX⟩ := hPyes
  -- Build a proof system `g` for `A` that proves `r x` using an `NP^O`-witness for `x ∈ P.yes`,
  -- and falls back to `f` on `true :: w`.
  let gFun : List Bool → List Bool := fun z =>
    match z with
    | false :: u =>
      if decide ((dropFrame u).length = pX.eval (unframe u).length) &&
          VX (unframe u, dropFrame u) then
        r (unframe u)
      else
        f.toFun []
    | true :: w => f.toFun w
    | [] => f.toFun []
  have hgComp : ComputableInPolyTimeWithOracle O gFun encBits encBits := by
    have hnil : ComputableInPolyTimeWithOracle O (fun z : List Bool => decide (z = []))
        encBits encBool :=
      (by fun_prop : ComputableInPolyTime (fun z : List Bool => decide (z = []))
        encBits encBool).computableInPolyTimeWithOracle O
    have hhead : ComputableInPolyTimeWithOracle O (fun z : List Bool => z.headD true)
        encBits encBool :=
      (by fun_prop : ComputableInPolyTime (fun z : List Bool => z.headD true)
        encBits encBool).computableInPolyTimeWithOracle O
    have htail : ComputableInPolyTime (fun z : List Bool => z.tail) encBits encBits := by fun_prop
    have hunf : ComputableInPolyTime (fun z : List Bool => unframe z.tail) encBits encBits :=
      ComputableInPolyTime.unframe.comp htail
    have hdrop : ComputableInPolyTime (fun z : List Bool => dropFrame z.tail) encBits encBits :=
      ComputableInPolyTime.dropFrame.comp htail
    have hlen : ComputableInPolyTimeWithOracle O
        (fun z : List Bool => decide ((dropFrame z.tail).length = pX.eval (unframe z.tail).length))
        encBits encBool :=
      (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.length_bits.comp hdrop)
        ((ComputableInPolyTime.unary_eval pX).comp
          (ComputableInPolyTime.length_bits.comp hunf))).computableInPolyTimeWithOracle O
    have hcond := oracle_bool_and hlen (hVX.preprocess (hunf.prod hdrop))
    have hfalseBranch := oracle_ite hcond (hr.preprocess hunf) (oracle_const (f.toFun []))
    have htrueBranch := f.computable.preprocess htail
    refine oracle_of_eq (oracle_ite hnil (oracle_const (f.toFun []))
      (oracle_ite hhead htrueBranch hfalseBranch)) fun z => ?_
    cases z with
    | nil => simp [gFun]
    | cons b u =>
      cases b
      · by_cases h1 : (dropFrame u).length = pX.eval (unframe u).length <;> simp [gFun, h1]
      · simp [gFun]
  have hgRange : Set.range gFun = A := by
    refine Set.Subset.antisymm ?_ fun a ha => ?_
    · rintro _ ⟨z, rfl⟩
      cases z with
      | nil => exact f.mem []
      | cons b u =>
        cases b
        · dsimp only [gFun]
          split_ifs with h
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            have hx : unframe u ∈ P.yes := (hLX (unframe u)).mpr ⟨dropFrame u, h.1, h.2⟩
            have hnotno : unframe u ∈ P.noᶜ := Set.disjoint_left.mp P.disjoint hx
            exact (hrmem (unframe u)).mp hnotno
          · exact f.mem []
        · exact f.mem u
    · obtain ⟨w, hw⟩ := f.exists_eq ha
      exact ⟨true :: w, hw⟩
  let g : ProofSystemWithOracle O encBits A := ⟨gFun, hgComp, hgRange⟩
  obtain ⟨q, hq⟩ := hf g
  -- The reduction sends `x` to `(r x, 1^{q(2|x| + 2 + pX(|x|))})`.
  let mPoly : Polynomial ℕ := q.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 2 + pX)
  have hmComp : ComputableInPolyTime (fun x : List Bool => mPoly.eval x.length)
      encBits encUnary :=
    (ComputableInPolyTime.unary_eval mPoly).comp ComputableInPolyTime.length_bits
  have hredComp : ComputableInPolyTimeWithOracle O
      (fun x : List Bool => encPair encBits encUnary (r x, mPoly.eval x.length))
      encBits encBits :=
    (hr.prod (hmComp.computableInPolyTimeWithOracle O)).map
      (ComputableInPolyTime.of_eq fun _ => rfl)
  refine ⟨fun x => encPair encBits encUnary (r x, mPoly.eval x.length), hredComp, ?_, ?_⟩
  · intro x hx
    obtain ⟨w, hw, hVw⟩ := (hLX x).mp hx
    simp only [encBits_apply] at hw
    let z : List Bool := false :: (frame x ++ w)
    have hgz : g.toFun z = r x := by
      simp [g, gFun, z, unframe_frame_append, dropFrame_frame_append, hw, hVw]
    obtain ⟨π, hπeq, hπlen⟩ := hq z
    refine ⟨r x, mPoly.eval x.length, rfl, π, ?_, hπeq.trans hgz⟩
    have hzlen : z.length = 2 * x.length + 2 + pX.eval x.length := by
      have hfl : (frame x).length = 2 * x.length + 1 := by
        simp [frame, List.length_flatMap]; omega
      simp only [z, List.length_cons, List.length_append, hfl, hw]
      omega
    have hmeval : mPoly.eval x.length = q.eval z.length := by
      rw [hzlen]
      simp [mPoly, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul]
    exact hmeval ▸ hπlen
  · intro x hx
    refine ⟨r x, mPoly.eval x.length, rfl, ?_⟩
    intro hrA
    have hnotno : x ∈ P.noᶜ := (hrmem x).mpr hrA
    exact hnotno hx

/-- **Equation (1) (`H_opps^O → H_cpair^O`)**: the existence of an optimal propositional proof
system relative to `O` implies the existence of a complete disjoint `NP^O`-pair. -/
theorem hasCompleteDisjNPWithOracle_of_hasOptimalPPSWithOracle {O : Set (List Bool)}
    (h : HasOptimalPPSWithOracle O) : HasCompleteDisjNPWithOracle O :=
  let ⟨_, hAcomp, f, hf⟩ := h
  ⟨canonicalPair f, canonicalPair_disjNPComplete hAcomp hf⟩

end CanonicalPair

end Papers.lipics_stacs_2020_9
