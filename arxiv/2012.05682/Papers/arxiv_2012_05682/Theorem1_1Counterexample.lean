module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bodirsky, Johannes Greiner, Jakub
   Rydval, "Tractable Combinations of Temporal CSPs", arXiv:2012.05682,
   https://arxiv.org/abs/2012.05682, DOI: https://doi.org/10.46298/lmcs-18(2:11)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_05682.Defs
public import CslibFrontier.Computability.Complexity.Problems.NAEThreeSAT
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.PolyTime.CSP.Vars
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Zero-Megatheorem Counterexample to Literal Theorem 1.1 (`arXiv:2012.05682`)

This module proves, strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`, with **zero** megatheorems), a counterexample to both the claim at
`LMCS-Revision.tex:1952` and literal item (1) of Theorem 1.1 (`thm:dichotomyExpansionsQ`,
`LMCS-Revision.tex:336–348`):

* Let $\mathfrak{A}_1 = (\mathbb{Q}; <)$ (`RatLtLang`) and $\mathfrak{A}_2 = (\mathbb{Q}; R_2)$
  (`R2Lang`), where $R_2(x, y, z) \iff (x = y \land y = z) \lor \mathrm{Betw}(x, y, z)$.
* Both $\mathfrak{A}_1$ and $\mathfrak{A}_2$ are finite-signature temporal structures whose CSPs
  belong to `Cslib.Complexity.P` (via Bellman–Ford for `<` and the constant endomorphism `0` for
  $R_2$) and that both admit the binary injective polymorphism `opLex`.
* Neither `opLl` nor `dualOp opLl` preserves $\mathfrak{A}_2$ (refuting `LMCS-Revision.tex:1952`).
* A direct polynomial-time reduction from `NAEEUThreeSAT` (`NAEEUThreeSAT_npHard`) shows that
  $\mathrm{CSP}(\mathrm{Th}(\mathbb{Q}; <) \cup \mathrm{Th}(\mathbb{Q}; R_2))$ is `NPHard`
  (and hence outside `P` whenever `P ≠ NP`), refuting literal Theorem 1.1 item (1).
-/

public section

namespace Papers.arxiv_2012_05682

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM PaperLib.ModelTheory PaperLib.UniversalAlgebra
open PaperLib.Temporal PaperLib.CSP

section R2Structure

/-- Relation symbol for the counterexample structure $(\mathbb{Q}; R_2)$ where
$R_2(x, y, z) \iff (x = y \land y = z) \lor \mathrm{Betw}(x, y, z)$. -/
inductive R2Rel : ℕ → Type where
  /-- Ternary relation `(x = y ∧ y = z) ∨ Betw(x, y, z)`. -/
  | r2 : R2Rel 3
  deriving DecidableEq

/-- Finite relational signature of $(\mathbb{Q}; R_2)$. -/
@[expose] def R2Lang : Language.{0, 0} where
  Functions _ := Empty
  Relations := R2Rel

instance : R2Lang.IsRelational := fun _ => Empty.instIsEmpty

instance : Finite (AtomSym R2Lang) := by
  let f : AtomSym R2Lang → Fin 3
    | .falsum => 0 | .eq => 1 | .rel _ .r2 => 2
  refine Finite.of_injective f fun a b hab => ?_
  cases a with
  | falsum =>
    cases b with
    | falsum => rfl | eq => simp [f] at hab | rel _ r => cases r; simp [f] at hab
  | eq =>
    cases b with
    | falsum => simp [f] at hab | eq => rfl | rel _ r => cases r; simp [f] at hab
  | rel _ r1 =>
    cases r1; cases b with
    | falsum => simp [f] at hab | eq => simp [f] at hab | rel _ r2' => cases r2'; rfl

/-- The ternary relation $R_2 = \{(x, y, z) \mid (x = y \land y = z) \lor \mathrm{Betw}(x, y, z)\}$.
-/
@[expose] def relR2 : Set (Fin 3 → ℚ) :=
  {x | (x 0 = x 1 ∧ x 1 = x 2) ∨ x ∈ relBetw}

/-- Canonical interpretation of `R2Lang` on `ℚ`. -/
instance r2Structure : R2Lang.Structure ℚ where
  funMap f := isEmptyElim f
  RelMap
    | .r2, x => x ∈ relR2

theorem isTemporalStructure_r2 : IsTemporalStructure R2Lang := by
  refine ⟨fun {k} r => ?_⟩
  cases r
  let _ : Language.order.Structure ℚ := orderStructure ℚ
  exact ((isTemporalRelation_varEq (V := Fin 3) 0 1).inter
    (isTemporalRelation_varEq (V := Fin 3) 1 2)).union isTemporalRelation_relBetw

theorem hasConstantEndomorphism_r2 : HasConstantEndomorphism R2Lang ℚ := by
  refine ⟨0, (isStructurePolymorphism_iff_forall_rel (L := R2Lang)).mpr fun {k} r => ?_⟩
  cases r
  intro _ _
  exact Or.inl ⟨rfl, rfl⟩

/-- `StructureCSP R2Lang ℚ ∈ P`, proved on standard Lean axioms (`0` megatheorems). -/
theorem structureCSP_r2_mem_P (enc : AtomSym R2Lang ↪ List Bool) :
    StructureCSP R2Lang ℚ ∈ P (encCSP enc encNat) :=
  structureCSP_mem_P_of_hasConstantEndomorphism enc hasConstantEndomorphism_r2

/-- `opLex` is a binary injective polymorphism of $(\mathbb{Q}; R_2)$. -/
theorem hasBinaryInjectivePolymorphism_r2 : HasBinaryInjectivePolymorphism R2Lang ℚ := by
  refine ⟨opLex, injective_opLex,
    (isStructurePolymorphism_iff_forall_rel (L := R2Lang) (f := opLex)).mpr fun {k} r => ?_⟩
  cases r
  intro ts hts
  have h0 : ts 0 ∈ relR2 := hts 0
  have h1 : ts 1 ∈ relR2 := hts 1
  change (opLex (fun j => ts j 0) = opLex (fun j => ts j 1) ∧
      opLex (fun j => ts j 1) = opLex (fun j => ts j 2)) ∨
    (opLex (fun j => ts j 0) < opLex (fun j => ts j 1) ∧
      opLex (fun j => ts j 1) < opLex (fun j => ts j 2)) ∨
    (opLex (fun j => ts j 2) < opLex (fun j => ts j 1) ∧
      opLex (fun j => ts j 1) < opLex (fun j => ts j 0))
  rcases h0 with ⟨ha01, ha12⟩ | ⟨ha01, ha12⟩ | ⟨ha21, ha10⟩
  · rcases h1 with ⟨hb01, hb12⟩ | ⟨hb01, hb12⟩ | ⟨hb21, hb10⟩
    · left
      exact ⟨congrArg opLex (funext fun j => by fin_cases j <;> assumption),
        congrArg opLex (funext fun j => by fin_cases j <;> assumption)⟩
    · right; left
      exact ⟨(opLex_lt_iff _ _).mpr (Or.inr ⟨ha01, hb01⟩),
        (opLex_lt_iff _ _).mpr (Or.inr ⟨ha12, hb12⟩)⟩
    · right; right
      exact ⟨(opLex_lt_iff _ _).mpr (Or.inr ⟨ha12.symm, hb21⟩),
        (opLex_lt_iff _ _).mpr (Or.inr ⟨ha01.symm, hb10⟩)⟩
  · right; left
    exact ⟨(opLex_lt_iff _ _).mpr (Or.inl ha01), (opLex_lt_iff _ _).mpr (Or.inl ha12)⟩
  · right; right
    exact ⟨(opLex_lt_iff _ _).mpr (Or.inl ha21), (opLex_lt_iff _ _).mpr (Or.inl ha10)⟩

/-- Neither `opLl` nor `dualOp opLl` preserves $(\mathbb{Q}; R_2)$, refuting
`LMCS-Revision.tex:1952`. -/
theorem not_opLl_or_dualOp_opLl_r2 :
    ¬IsStructurePolymorphism R2Lang opLl ∧ ¬IsStructurePolymorphism R2Lang (dualOp opLl) := by
  have hlt1 : opLl ![0, 2] < opLl ![2, 0] := by
    rw [opLl_lt_iff]; left; exact ⟨by norm_num, by norm_num⟩
  have hlt2 : opLl ![2, 0] < opLl ![1, 1] := by
    rw [opLl_lt_iff]; right; right; left; exact ⟨by norm_num, by norm_num, by norm_num⟩
  constructor
  · intro hll
    let M : Fin 2 → Fin 3 → ℚ := ![![0, 1, 2], ![2, 1, 0] ]
    have h := (isStructurePolymorphism_iff_forall_rel (L := R2Lang)).mp hll R2Rel.r2 M
      (fun j => by
        fin_cases j
        · exact Or.inr (Or.inl ⟨by norm_num [M], by norm_num [M]⟩)
        · exact Or.inr (Or.inr ⟨by norm_num [M], by norm_num [M]⟩))
    have c0 : (fun j : Fin 2 => M j 0) = ![0, 2] := by ext j; fin_cases j <;> rfl
    have c1 : (fun j : Fin 2 => M j 1) = ![1, 1] := by ext j; fin_cases j <;> rfl
    have c2 : (fun j : Fin 2 => M j 2) = ![2, 0] := by ext j; fin_cases j <;> rfl
    change (fun i => opLl (fun j => M j i)) ∈ relR2 at h
    have h' : (opLl ![0, 2] = opLl ![1, 1] ∧ opLl ![1, 1] = opLl ![2, 0]) ∨
        (opLl ![0, 2] < opLl ![1, 1] ∧ opLl ![1, 1] < opLl ![2, 0]) ∨
        (opLl ![2, 0] < opLl ![1, 1] ∧ opLl ![1, 1] < opLl ![0, 2]) := by
      simpa only [Set.mem_ofPred_eq, relR2, mem_relBetw_iff, c0, c1, c2] using h
    rcases h' with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
  · intro hdll
    let M : Fin 2 → Fin 3 → ℚ := ![![0, -1, -2], ![-2, -1, 0] ]
    have h := (isStructurePolymorphism_iff_forall_rel (L := R2Lang)).mp hdll R2Rel.r2 M
      (fun j => by
        fin_cases j
        · exact Or.inr (Or.inr ⟨by norm_num [M], by norm_num [M]⟩)
        · exact Or.inr (Or.inl ⟨by norm_num [M], by norm_num [M]⟩))
    have c0 : (fun j : Fin 2 => -(M j 0)) = ![0, 2] := by ext j; fin_cases j <;> norm_num [M]
    have c1 : (fun j : Fin 2 => -(M j 1)) = ![1, 1] := by ext j; fin_cases j <;> norm_num [M]
    have c2 : (fun j : Fin 2 => -(M j 2)) = ![2, 0] := by ext j; fin_cases j <;> norm_num [M]
    change (fun i => -opLl (fun j => -(M j i))) ∈ relR2 at h
    have h' : (-opLl ![0, 2] = -opLl ![1, 1] ∧ -opLl ![1, 1] = -opLl ![2, 0]) ∨
        (-opLl ![0, 2] < -opLl ![1, 1] ∧ -opLl ![1, 1] < -opLl ![2, 0]) ∨
        (-opLl ![2, 0] < -opLl ![1, 1] ∧ -opLl ![1, 1] < -opLl ![0, 2]) := by
      simpa only [Set.mem_ofPred_eq, relR2, mem_relBetw_iff, c0, c1, c2] using h
    rcases h' with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

end R2Structure

section PolyTimeNAEReduction

private def cnfVarList (φ : CNF ℕ) : List ℕ :=
  φ.flatMap (fun c => c.map Prod.fst)

private def litVarIdx (vs : List ℕ) (l : Literal ℕ) : ℕ :=
  if l.2 then 2 * vs.idxOf l.1 + 1 else 2 * vs.idxOf l.1 + 2

private def cnfChainConstraints (φ : CNF ℕ) : CSP (AtomSym (RatLtLang.sum R2Lang)) ℕ :=
  let vs := cnfVarList φ
  let base := vs ++ vs ++ φ.map (fun _ => 0)
  base.zipIdx.map fun p => ⟨.rel 2 (Sum.inl RatLtRel.lt), [p.2, p.2 + 1]⟩

private def cnfVarConstraints (φ : CNF ℕ) : CSP (AtomSym (RatLtLang.sum R2Lang)) ℕ :=
  (cnfVarList φ).zipIdx.map fun p =>
    ⟨.rel 3 (Sum.inr R2Rel.r2), [2 * p.2 + 1, 0, 2 * p.2 + 2]⟩

private def cnfClauseConstraints (φ : CNF ℕ) : CSP (AtomSym (RatLtLang.sum R2Lang)) ℕ :=
  let vs := cnfVarList φ
  let m := vs.length
  φ.zipIdx.flatMap fun cj =>
    let l0 := cj.1.getD 0 (0, false)
    let l1 := cj.1.getD 1 (0, false)
    let l2 := cj.1.getD 2 (0, false)
    let u := 2 * m + 1 + cj.2
    [⟨.rel 3 (Sum.inr R2Rel.r2), [litVarIdx vs l0, u, litVarIdx vs l1]⟩,
     ⟨.rel 3 (Sum.inr R2Rel.r2), [u, 0, litVarIdx vs l2]⟩]

/-- Polynomial-time reduction from `NAEEUThreeSAT` to
`TheoryCSP (RatLtLang.sum R2Lang) (unionOfTheories (RatLtLang.completeTheory ℚ)
(R2Lang.completeTheory ℚ))`. -/
def cnfToR2CSP (φ : CNF ℕ) : CSP (AtomSym (RatLtLang.sum R2Lang)) ℕ :=
  if EUThreeSAT.syntaxCheck φ then
    cnfChainConstraints φ ++ cnfVarConstraints φ ++ cnfClauseConstraints φ
  else
    [⟨.falsum, []⟩]

private theorem computableInPolyTime_list2 {γ α : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {f g : γ → α}
    (hf : ComputableInPolyTime f encIn encA) (hg : ComputableInPolyTime g encIn encA) :
    ComputableInPolyTime (fun x => [f x, g x]) encIn (encList encA) :=
  (ComputableInPolyTime.cons encA).comp
    (hf.prod ((ComputableInPolyTime.cons encA).comp
      (hg.prod (ComputableInPolyTime.const (encOut := encList encA) ([] : List α)))))

private theorem computableInPolyTime_list3 {γ α : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {f g h : γ → α}
    (hf : ComputableInPolyTime f encIn encA) (hg : ComputableInPolyTime g encIn encA)
    (hh : ComputableInPolyTime h encIn encA) :
    ComputableInPolyTime (fun x => [f x, g x, h x]) encIn (encList encA) :=
  (ComputableInPolyTime.cons encA).comp (hf.prod (computableInPolyTime_list2 hg hh))

private theorem computableInPolyTime_mkConstraint {γ Rel V : Type} {encIn : γ ↪ List Bool}
    {encRel : Rel ↪ List Bool} {encV : V ↪ List Bool}
    (r : Rel) {sc : γ → List V}
    (hsc : ComputableInPolyTime sc encIn (encList encV)) :
    ComputableInPolyTime (fun x => (⟨r, sc x⟩ : Constraint Rel V))
      encIn (encConstraint encRel encV) := by
  have hp : ComputableInPolyTime (fun x => (r, sc x)) encIn (encPair encRel (encList encV)) :=
    (ComputableInPolyTime.const (encOut := encRel) r).prod hsc
  exact hp.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_cnfToR2CSP
    (encSum : AtomSym (RatLtLang.sum R2Lang) ↪ List Bool) :
    ComputableInPolyTime cnfToR2CSP encCNF (encCSP encSum encNat) := by
  refine (CSP.computableInPolyTime_unary_to_binary encSum).comp ?_
  have hvs : ComputableInPolyTime cnfVarList encCNF (encList encNat) := by
    let encLit := encPair encNat encBool
    let encCl := encList encLit
    have hmapCl : ComputableInPolyTime (fun p : CNF ℕ × Clause ℕ => p.2.map Prod.fst)
        (encPair encCNF encCl) (encList encNat) :=
      ComputableInPolyTime.mapWith
        (par := fun p : CNF ℕ × Clause ℕ => p)
        (list := fun p => p.2)
        (f := fun q : (CNF ℕ × Clause ℕ) × Literal ℕ => q.2.1)
        ((ComputableInPolyTime.fst encNat encBool).comp
          (ComputableInPolyTime.snd (encPair encCNF encCl) encLit))
        ComputableInPolyTime.id'
        (ComputableInPolyTime.snd encCNF encCl)
    exact ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.id' hmapCl
  have hchain : ComputableInPolyTime cnfChainConstraints encCNF (encCSP encSum encUnary) := by
    have hzeros : ComputableInPolyTime (fun φ : CNF ℕ => φ.map (fun _ => (0 : ℕ)))
        encCNF (encList encNat) :=
      ComputableInPolyTime.mapWith
        (par := fun φ : CNF ℕ => φ)
        (list := fun φ => φ)
        (f := fun _ : CNF ℕ × Clause ℕ => (0 : ℕ))
        (ComputableInPolyTime.const (0 : ℕ))
        ComputableInPolyTime.id'
        ComputableInPolyTime.id'
    have hbase : ComputableInPolyTime
        (fun φ : CNF ℕ => cnfVarList φ ++ cnfVarList φ ++ φ.map (fun _ => 0))
        encCNF (encList encNat) :=
      (ComputableInPolyTime.listAppend encNat).comp
        (((ComputableInPolyTime.listAppend encNat).comp (hvs.prod hvs)).prod hzeros)
    have hzip : ComputableInPolyTime
        (fun φ : CNF ℕ => (cnfVarList φ ++ cnfVarList φ ++ φ.map (fun _ => 0)).zipIdx)
        encCNF (encList (encPair encNat encUnary)) :=
      (ComputableInPolyTime.zipIdx encNat).comp hbase
    have hp2 : ComputableInPolyTime
        (fun q : CNF ℕ × (ℕ × ℕ) => q.2.2)
        (encPair encCNF (encPair encNat encUnary)) encUnary :=
      (ComputableInPolyTime.snd encNat encUnary).comp
        (ComputableInPolyTime.snd encCNF (encPair encNat encUnary))
    have hbody := computableInPolyTime_mkConstraint (encRel := encSum) (encV := encUnary)
      (.rel 2 (Sum.inl RatLtRel.lt))
      (computableInPolyTime_list2 hp2
        (ComputableInPolyTime.unary_add' hp2 (ComputableInPolyTime.const 1)))
    exact ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id' hzip
  have hvar : ComputableInPolyTime cnfVarConstraints encCNF (encCSP encSum encUnary) := by
    have hzip : ComputableInPolyTime (fun φ : CNF ℕ => (cnfVarList φ).zipIdx)
        encCNF (encList (encPair encNat encUnary)) :=
      (ComputableInPolyTime.zipIdx encNat).comp hvs
    have hp2 : ComputableInPolyTime
        (fun q : CNF ℕ × (ℕ × ℕ) => q.2.2)
        (encPair encCNF (encPair encNat encUnary)) encUnary :=
      (ComputableInPolyTime.snd encNat encUnary).comp
        (ComputableInPolyTime.snd encCNF (encPair encNat encUnary))
    have h2p : ComputableInPolyTime
        (fun q : CNF ℕ × (ℕ × ℕ) => 2 * q.2.2)
        (encPair encCNF (encPair encNat encUnary)) encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hp2
    have hbody := computableInPolyTime_mkConstraint (encRel := encSum) (encV := encUnary)
      (.rel 3 (Sum.inr R2Rel.r2))
      (computableInPolyTime_list3
        (ComputableInPolyTime.unary_add' h2p (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.const 0)
        (ComputableInPolyTime.unary_add' h2p (ComputableInPolyTime.const 2)))
    exact ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id' hzip
  have hclause : ComputableInPolyTime cnfClauseConstraints encCNF (encCSP encSum encUnary) := by
    let encLit := encPair encNat encBool
    let encCl := encList encLit
    let encZ := encPair encCl encUnary
    let encP := encPair encCNF encZ
    have hzip : ComputableInPolyTime (fun φ : CNF ℕ => φ.zipIdx) encCNF (encList encZ) :=
      (ComputableInPolyTime.zipIdx encCl).comp ComputableInPolyTime.id'
    have hvs_p := hvs.comp (ComputableInPolyTime.fst encCNF encZ)
    have hm_p : ComputableInPolyTime (fun q : CNF ℕ × (Clause ℕ × ℕ) => (cnfVarList q.1).length)
        encP encUnary :=
      (ComputableInPolyTime.length_list encNat).comp hvs_p
    have hcl_p : ComputableInPolyTime (fun q : CNF ℕ × (Clause ℕ × ℕ) => q.2.1) encP encCl :=
      (ComputableInPolyTime.fst encCl encUnary).comp (ComputableInPolyTime.snd encCNF encZ)
    have hj_p : ComputableInPolyTime (fun q : CNF ℕ × (Clause ℕ × ℕ) => q.2.2) encP encUnary :=
      (ComputableInPolyTime.snd encCl encUnary).comp (ComputableInPolyTime.snd encCNF encZ)
    have hu_p : ComputableInPolyTime
        (fun q : CNF ℕ × (Clause ℕ × ℕ) => 2 * (cnfVarList q.1).length + 1 + q.2.2) encP encUnary :=
      ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hm_p)
          (ComputableInPolyTime.const 1))
        hj_p
    have hlitAt : ∀ i : ℕ, ComputableInPolyTime
        (fun q : CNF ℕ × (Clause ℕ × ℕ) => litVarIdx (cnfVarList q.1) (q.2.1.getD i (0, false)))
        encP encUnary := fun i => by
      have hl := (EUThreeSAT.computableInPolyTime_literalAt i).comp hcl_p
      have hidx := ComputableInPolyTime.idxOfWithInput hvs_p
        ((ComputableInPolyTime.fst encNat encBool).comp hl)
      have h2idx := ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hidx
      exact ComputableInPolyTime.ite
        ((ComputableInPolyTime.snd encNat encBool).comp hl)
        (ComputableInPolyTime.unary_add' h2idx (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.unary_add' h2idx (ComputableInPolyTime.const 2))
    have hc1 := computableInPolyTime_mkConstraint (encRel := encSum) (encV := encUnary)
      (.rel 3 (Sum.inr R2Rel.r2)) (computableInPolyTime_list3 (hlitAt 0) hu_p (hlitAt 1))
    have hc2 := computableInPolyTime_mkConstraint (encRel := encSum) (encV := encUnary)
      (.rel 3 (Sum.inr R2Rel.r2))
      (computableInPolyTime_list3 hu_p (ComputableInPolyTime.const 0) (hlitAt 2))
    have hbody := computableInPolyTime_list2 hc1 hc2
    exact ComputableInPolyTime.flatMapWithInput hzip hbody
  have hgood : ComputableInPolyTime
      (fun φ : CNF ℕ => cnfChainConstraints φ ++ cnfVarConstraints φ ++ cnfClauseConstraints φ)
      encCNF (encCSP encSum encUnary) :=
    (ComputableInPolyTime.listAppend (encConstraint encSum encUnary)).comp
      (((ComputableInPolyTime.listAppend (encConstraint encSum encUnary)).comp
        (hchain.prod hvar)).prod hclause)
  exact ComputableInPolyTime.ite EUThreeSAT.computableInPolyTime_syntaxCheck hgood
    (ComputableInPolyTime.const ([⟨.falsum, []⟩] : CSP (AtomSym (RatLtLang.sum R2Lang)) ℕ))

private theorem int_add_inv_ne_int (k z : ℤ) (s : ℚ) (hs : s = 1 ∨ s = -1) (j : ℕ) :
    (k : ℚ) + s / ((j + 3 : ℕ) : ℚ) ≠ (z : ℚ) := by
  intro heq
  have hjpos : (0 : ℚ) < ((j + 3 : ℕ) : ℚ) := by positivity
  have hjge : (3 : ℚ) ≤ ((j + 3 : ℕ) : ℚ) := by exact_mod_cast (by omega : 3 ≤ j + 3)
  have hinv_pos : (0 : ℚ) < 1 / ((j + 3 : ℕ) : ℚ) := one_div_pos.mpr hjpos
  have hinv_le : 1 / ((j + 3 : ℕ) : ℚ) ≤ 1 / 3 := by
    rw [one_div_le_one_div hjpos (by norm_num)]; exact hjge
  have hdiff : ((z - k : ℤ) : ℚ) = s / ((j + 3 : ℕ) : ℚ) := by rw [Int.cast_sub]; linarith
  rcases lt_trichotomy (z - k) 0 with hlt | h0 | hgt
  · have hle : (z - k : ℤ) ≤ -1 := by omega
    have hq : ((z - k : ℤ) : ℚ) ≤ -1 := by exact_mod_cast hle
    rcases hs with rfl | rfl <;> linarith [neg_div ((j + 3 : ℕ) : ℚ) 1]
  · rw [h0] at hdiff; simp only [Int.cast_zero] at hdiff
    rcases hs with rfl | rfl <;> linarith [neg_div ((j + 3 : ℕ) : ℚ) 1]
  · have hge : (1 : ℤ) ≤ z - k := by omega
    have hq : (1 : ℚ) ≤ ((z - k : ℤ) : ℚ) := by exact_mod_cast hge
    rcases hs with rfl | rfl <;> linarith [neg_div ((j + 3 : ℕ) : ℚ) 1]

private theorem int_add_inv_inj {k₁ k₂ : ℤ} {s₁ s₂ : ℚ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) {j₁ j₂ : ℕ}
    (heq : (k₁ : ℚ) + s₁ / ((j₁ + 3 : ℕ) : ℚ) = (k₂ : ℚ) + s₂ / ((j₂ + 3 : ℕ) : ℚ)) :
    j₁ = j₂ := by
  have hj1 : (0 : ℚ) < ((j₁ + 3 : ℕ) : ℚ) := by positivity
  have hj2 : (0 : ℚ) < ((j₂ + 3 : ℕ) : ℚ) := by positivity
  have h1le : 1 / ((j₁ + 3 : ℕ) : ℚ) ≤ 1 / 3 := by
    rw [one_div_le_one_div hj1 (by norm_num)]; exact_mod_cast (by omega : 3 ≤ j₁ + 3)
  have h2le : 1 / ((j₂ + 3 : ℕ) : ℚ) ≤ 1 / 3 := by
    rw [one_div_le_one_div hj2 (by norm_num)]; exact_mod_cast (by omega : 3 ≤ j₂ + 3)
  have h1pos : (0 : ℚ) < 1 / ((j₁ + 3 : ℕ) : ℚ) := one_div_pos.mpr hj1
  have h2pos : (0 : ℚ) < 1 / ((j₂ + 3 : ℕ) : ℚ) := one_div_pos.mpr hj2
  have hdiff : ((k₁ - k₂ : ℤ) : ℚ) = s₂ / ((j₂ + 3 : ℕ) : ℚ) - s₁ / ((j₁ + 3 : ℕ) : ℚ) := by
    rw [Int.cast_sub]; linarith
  have hk0 : k₁ - k₂ = 0 := by
    rcases lt_trichotomy (k₁ - k₂) 0 with hlt | h0 | hgt
    · have hq : ((k₁ - k₂ : ℤ) : ℚ) ≤ -1 := by exact_mod_cast (by omega : k₁ - k₂ ≤ -1)
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
        linarith [neg_div ((j₁ + 3 : ℕ) : ℚ) 1, neg_div ((j₂ + 3 : ℕ) : ℚ) 1]
    · exact h0
    · have hq : (1 : ℚ) ≤ ((k₁ - k₂ : ℤ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ k₁ - k₂)
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;>
        linarith [neg_div ((j₁ + 3 : ℕ) : ℚ) 1, neg_div ((j₂ + 3 : ℕ) : ℚ) 1]
  rw [hk0] at hdiff; simp only [Int.cast_zero] at hdiff
  rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
  · have hq : ((j₁ + 3 : ℕ) : ℚ) = ((j₂ + 3 : ℕ) : ℚ) := by
      have hinv : (1 : ℚ) / ((j₁ + 3 : ℕ) : ℚ) = 1 / ((j₂ + 3 : ℕ) : ℚ) := by linarith
      field_simp [hj1.ne', hj2.ne'] at hinv; exact hinv.symm
    have : j₁ + 3 = j₂ + 3 := by exact_mod_cast hq
    omega
  · linarith [neg_div ((j₂ + 3 : ℕ) : ℚ) 1]
  · linarith [neg_div ((j₁ + 3 : ℕ) : ℚ) 1]
  · have hq : ((j₁ + 3 : ℕ) : ℚ) = ((j₂ + 3 : ℕ) : ℚ) := by
      have hinv : (1 : ℚ) / ((j₁ + 3 : ℕ) : ℚ) = 1 / ((j₂ + 3 : ℕ) : ℚ) := by
        linarith [neg_div ((j₁ + 3 : ℕ) : ℚ) 1, neg_div ((j₂ + 3 : ℕ) : ℚ) 1]
      field_simp [hj1.ne', hj2.ne'] at hinv; exact hinv.symm
    have : j₁ + 3 = j₂ + 3 := by exact_mod_cast hq
    omega

@[instance_reducible]
private def permTransportR2 (π : Equiv.Perm ℚ) : R2Lang.Structure ℚ where
  funMap f := isEmptyElim f
  RelMap r xs := Structure.RelMap (L := R2Lang) r (π ∘ xs)

private theorem model_union_ratLt_permR2 (π : Equiv.Perm ℚ) :
    @Theory.Model (RatLtLang.sum R2Lang) ℚ
      (@PaperLib.ModelTheory.sumStructure RatLtLang R2Lang ℚ ratLtStructure (permTransportR2 π))
      (unionOfTheories (RatLtLang.completeTheory ℚ) (R2Lang.completeTheory ℚ)) := by
  let stSum : (RatLtLang.sum R2Lang).Structure ℚ :=
    @PaperLib.ModelTheory.sumStructure RatLtLang R2Lang ℚ ratLtStructure (permTransportR2 π)
  have hM1 : @Theory.Model (RatLtLang.sum R2Lang) ℚ stSum
      ((LHom.sumInl : RatLtLang →ᴸ RatLtLang.sum R2Lang).onTheory
        (RatLtLang.completeTheory ℚ)) := by
    have hExp : @LHom.IsExpansionOn RatLtLang (RatLtLang.sum R2Lang) LHom.sumInl ℚ
        ratLtStructure stSum :=
      @LHom.IsExpansionOn.mk RatLtLang (RatLtLang.sum R2Lang) LHom.sumInl ℚ
        ratLtStructure stSum (fun _ _ => rfl) (fun _ _ => rfl)
    have hMod1 : @Theory.Model RatLtLang ℚ ratLtStructure (RatLtLang.completeTheory ℚ) :=
      (@Theory.model_iff RatLtLang ℚ ratLtStructure _).mpr fun _ h => h
    exact (@LHom.onTheory_model RatLtLang (RatLtLang.sum R2Lang) ℚ ratLtStructure stSum
      LHom.sumInl hExp _).mpr hMod1
  have hM2 : @Theory.Model (RatLtLang.sum R2Lang) ℚ stSum
      ((LHom.sumInr : R2Lang →ᴸ RatLtLang.sum R2Lang).onTheory (R2Lang.completeTheory ℚ)) := by
    have hExp : @LHom.IsExpansionOn R2Lang (RatLtLang.sum R2Lang) LHom.sumInr ℚ
        (permTransportR2 π) stSum :=
      @LHom.IsExpansionOn.mk R2Lang (RatLtLang.sum R2Lang) LHom.sumInr ℚ
        (permTransportR2 π) stSum (fun _ _ => rfl) (fun _ _ => rfl)
    let e : @Language.Equiv R2Lang ℚ ℚ (permTransportR2 π) r2Structure :=
      @Language.Equiv.mk R2Lang ℚ ℚ (permTransportR2 π) r2Structure π
        (fun f => isEmptyElim f) (fun _ _ => Iff.rfl)
    have heq := @Language.ElementaryEmbedding.elementarilyEquivalent R2Lang ℚ ℚ
      (permTransportR2 π) r2Structure
      (@Language.Equiv.toElementaryEmbedding R2Lang ℚ ℚ (permTransportR2 π) r2Structure e)
    have hMod2 : @Theory.Model R2Lang ℚ (permTransportR2 π) (R2Lang.completeTheory ℚ) :=
      (@Theory.model_iff R2Lang ℚ (permTransportR2 π) _).mpr fun ψ hψ =>
        (@Language.ElementarilyEquivalent.realize_sentence R2Lang ℚ ℚ
          (permTransportR2 π) r2Structure heq ψ).mpr hψ
    exact (@LHom.onTheory_model R2Lang (RatLtLang.sum R2Lang) ℚ (permTransportR2 π) stSum
      LHom.sumInr hExp _).mpr hMod2
  exact model_unionOfTheories_iff.mpr ⟨hM1, hM2⟩

private theorem clause_betw_gadgets (aZ bZ cZ : ℤ) (ε : ℚ)
    (hab : aZ ≠ bZ) (ha0 : aZ ≠ 0) (hb0 : bZ ≠ 0) (hc0 : cZ ≠ 0)
    (hpos : (0 : ℚ) < aZ ∨ (0 : ℚ) < bZ ∨ (0 : ℚ) < cZ)
    (hneg : (aZ : ℚ) < 0 ∨ (bZ : ℚ) < 0 ∨ (cZ : ℚ) < 0)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    let uQ : ℚ :=
      if (0 : ℚ) < aZ ∧ (0 : ℚ) < bZ then min (aZ : ℚ) bZ + ε
      else if (aZ : ℚ) < 0 ∧ (bZ : ℚ) < 0 then max (aZ : ℚ) bZ - ε
      else if (0 : ℚ) < cZ then -ε
      else ε
    ![(aZ : ℚ), uQ, (bZ : ℚ)] ∈ relBetw ∧ ![uQ, (0 : ℚ), (cZ : ℚ)] ∈ relBetw := by
  intro uQ
  simp only [uQ, mem_relBetw_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  constructor
  · split_ifs with hpp hnn hcp
    · rcases lt_or_gt_of_ne hab with h | h
      · left
        have hgap : (aZ : ℚ) + 1 ≤ bZ := by exact_mod_cast (by omega : aZ + 1 ≤ bZ)
        rw [min_eq_left (by exact_mod_cast h.le)]
        exact ⟨by linarith, by linarith⟩
      · right
        have hgap : (bZ : ℚ) + 1 ≤ aZ := by exact_mod_cast (by omega : bZ + 1 ≤ aZ)
        rw [min_eq_right (by exact_mod_cast h.le)]
        exact ⟨by linarith, by linarith⟩
    · rcases lt_or_gt_of_ne hab with h | h
      · left
        have hgap : (aZ : ℚ) + 1 ≤ bZ := by exact_mod_cast (by omega : aZ + 1 ≤ bZ)
        rw [max_eq_right (by exact_mod_cast h.le)]
        exact ⟨by linarith, by linarith⟩
      · right
        have hgap : (bZ : ℚ) + 1 ≤ aZ := by exact_mod_cast (by omega : bZ + 1 ≤ aZ)
        rw [max_eq_left (by exact_mod_cast h.le)]
        exact ⟨by linarith, by linarith⟩
    · rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
      · have hb_pos : 0 < bZ := by
          by_contra hb; push Not at hb
          exact hnn ⟨by exact_mod_cast ha_neg, by exact_mod_cast (lt_of_le_of_ne hb hb0)⟩
        left
        have ha1 : (aZ : ℚ) ≤ -1 := by exact_mod_cast (by omega : aZ ≤ -1)
        have hb1 : (1 : ℚ) ≤ bZ := by exact_mod_cast (by omega : 1 ≤ bZ)
        exact ⟨by linarith, by linarith⟩
      · have hb_neg : bZ < 0 := by
          by_contra hb; push Not at hb
          exact hpp ⟨by exact_mod_cast ha_pos, by exact_mod_cast (lt_of_le_of_ne hb hb0.symm)⟩
        right
        have ha1 : (1 : ℚ) ≤ aZ := by exact_mod_cast (by omega : 1 ≤ aZ)
        have hb1 : (bZ : ℚ) ≤ -1 := by exact_mod_cast (by omega : bZ ≤ -1)
        exact ⟨by linarith, by linarith⟩
    · rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
      · have hb_pos : 0 < bZ := by
          by_contra hb; push Not at hb
          exact hnn ⟨by exact_mod_cast ha_neg, by exact_mod_cast (lt_of_le_of_ne hb hb0)⟩
        left
        have ha1 : (aZ : ℚ) ≤ -1 := by exact_mod_cast (by omega : aZ ≤ -1)
        have hb1 : (1 : ℚ) ≤ bZ := by exact_mod_cast (by omega : 1 ≤ bZ)
        exact ⟨by linarith, by linarith⟩
      · have hb_neg : bZ < 0 := by
          by_contra hb; push Not at hb
          exact hpp ⟨by exact_mod_cast ha_pos, by exact_mod_cast (lt_of_le_of_ne hb hb0.symm)⟩
        right
        have ha1 : (1 : ℚ) ≤ aZ := by exact_mod_cast (by omega : 1 ≤ aZ)
        have hb1 : (bZ : ℚ) ≤ -1 := by exact_mod_cast (by omega : bZ ≤ -1)
        exact ⟨by linarith, by linarith⟩
  · split_ifs with hpp hnn hcp
    · have hc_neg : (cZ : ℚ) < 0 := by
        rcases hneg with h | h | h <;> first | exact h | linarith
      right; exact ⟨hc_neg, by linarith [lt_min hpp.1 hpp.2]⟩
    · have hc_pos : (0 : ℚ) < cZ := by
        rcases hpos with h | h | h <;> first | exact h | linarith
      left; exact ⟨by linarith [max_lt hnn.1 hnn.2], hc_pos⟩
    · left; exact ⟨by linarith, hcp⟩
    · right
      have hc_neg : (cZ : ℚ) < 0 := lt_of_le_of_ne (not_lt.mp hcp) (by exact_mod_cast hc0)
      exact ⟨hc_neg, hε0⟩

private theorem mem_theoryCSP_cnfToR2CSP_iff (φ : CNF ℕ) :
    cnfToR2CSP φ ∈ TheoryCSP (RatLtLang.sum R2Lang)
      (unionOfTheories (RatLtLang.completeTheory ℚ) (R2Lang.completeTheory ℚ)) ↔
    φ ∈ NAEEUThreeSAT := by
  classical
  let _ : IsTemporalStructure RatLtLang := isTemporalStructure_ratLt
  let _ : IsTemporalStructure R2Lang := isTemporalStructure_r2
  have hcnt1 : Countable (Σ l, RatLtLang.Relations l) := by
    have : Finite (Σ l, RatLtLang.Relations l) :=
      Finite.of_injective (fun p : Σ l, RatLtLang.Relations l => AtomSym.rel p.1 p.2)
        fun a b h => by
          rcases a with ⟨_, r1⟩; rcases b with ⟨_, r2⟩; cases h; rfl
    infer_instance
  have hcnt2 : Countable (Σ l, R2Lang.Relations l) := by
    have : Finite (Σ l, R2Lang.Relations l) :=
      Finite.of_injective (fun p : Σ l, R2Lang.Relations l => AtomSym.rel p.1 p.2) fun a b h => by
        rcases a with ⟨_, r1⟩; rcases b with ⟨_, r2'⟩; cases h; rfl
    infer_instance
  have hcat1 : IsOmegaCategorical RatLtLang ℚ := IsTemporalStructure.isOmegaCategorical RatLtLang
  have hcat2 : IsOmegaCategorical R2Lang ℚ := IsTemporalStructure.isOmegaCategorical R2Lang
  have hna1 : HasNoAlgebraicity RatLtLang ℚ := IsTemporalStructure.hasNoAlgebraicity RatLtLang
  have hna2 : HasNoAlgebraicity R2Lang ℚ := IsTemporalStructure.hasNoAlgebraicity R2Lang
  obtain ⟨B, stB, hgc⟩ :=
    (exists_isGenericCombination_iff (L₁ := RatLtLang) (L₂ := R2Lang) ℚ ℚ hcat1 hcat2).mpr
      (Or.inl ⟨hna1, hna2⟩)
  let _ : Nonempty B := hgc.nonempty
  let vs := cnfVarList φ
  let m := vs.length
  let N := 2 * m + φ.length
  by_cases hsyn : EUThreeSAT.syntaxCheck φ = true
  · have hexact : φ.IsExactThreeDistinct := (EUThreeSAT.syntaxCheck_iff φ).mp hsyn
    have hF_eq : cnfToR2CSP φ =
        cnfChainConstraints φ ++ cnfVarConstraints φ ++ cnfClauseConstraints φ := by
      simp [cnfToR2CSP, hsyn]
    have hWF : (cnfToR2CSP φ).WellFormed (atomArity (L := RatLtLang.sum R2Lang)) := by
      rw [hF_eq]
      intro c hc
      simp only [List.mem_append] at hc
      rcases hc with (hc | hc) | hc
      · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc; rfl
      · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hc; rfl
      · obtain ⟨cj, _, hmem⟩ := List.mem_flatMap.mp hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl <;> rfl
    constructor
    · intro hmem
      rw [← structureCSP_genericCombination_eq_union hcat1 hcat2 hgc] at hmem
      obtain ⟨_, σ, hσ⟩ := hmem
      obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := hgc.reduct_equivs hcat1 hcat2
      let _ : RatLtLang.Structure B := leftReduct RatLtLang R2Lang B
      let _ : R2Lang.Structure B := rightReduct RatLtLang R2Lang B
      rcases (instanceSatisfied_sum_iff σ (cnfToR2CSP φ)).mp hσ with ⟨hB1, hB2⟩
      let σ₁ : ℕ → ℚ := fun v => e₁ (σ v)
      let σ₂ : ℕ → ℚ := fun v => e₂ (σ v)
      have hsat1 : InstanceSatisfied σ₁ (projectLeft (cnfToR2CSP φ)) :=
        (InstanceSatisfied.map_equiv e₁).mpr hB1
      have hsat2 : InstanceSatisfied σ₂ (projectRight (cnfToR2CSP φ)) :=
        (InstanceSatisfied.map_equiv e₂).mpr hB2
      -- Step 1: `<₁`-chain makes `σ₁` strictly increasing on `0..N`, hence `σ₂` injective on `0..N`
      have hbase_len : (vs ++ vs ++ φ.map (fun _ => 0)).length = N := by
        simp [N, m, vs]; omega
      have hstep_lt : ∀ i : ℕ, i < N → σ₁ i < σ₁ (i + 1) := by
        intro i hi
        have hi' : i < (vs ++ vs ++ φ.map (fun _ => 0)).length := hbase_len ▸ hi
        have hp_mem : ((vs ++ vs ++ φ.map (fun _ => 0))[i]'hi', i) ∈
            (vs ++ vs ++ φ.map (fun _ => 0)).zipIdx := by
          rw [List.mem_zipIdx_iff_getElem?]
          simp
        have hc_mem : ⟨.rel 2 (Sum.inl RatLtRel.lt), [i, i + 1]⟩ ∈ cnfToR2CSP φ := by
          rw [hF_eq]
          exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_map.mpr ⟨_, hp_mem, rfl⟩))
        have hproj : ⟨.rel 2 RatLtRel.lt, [i, i + 1]⟩ ∈ projectLeft (cnfToR2CSP φ) :=
          List.mem_filterMap.mpr ⟨_, hc_mem, rfl⟩
        have hch := (hsat1 _ hproj).2
        change σ₁ ([i, i + 1][0]) < σ₁ ([i, i + 1][1]) at hch
        exact hch
      have hmono1 : ∀ i j : ℕ, i < j → j ≤ N → σ₁ i < σ₁ j := by
        intro i j hij hjN
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
        clear hij
        induction d with
        | zero => exact hstep_lt i (by omega)
        | succ d ih =>
          have h1 := ih (by omega)
          have h2 := hstep_lt (i + 1 + d) (by omega)
          exact lt_trans h1 (by convert h2 using 2 <;> omega)
      have hinj2 : ∀ i j : ℕ, i ≤ N → j ≤ N → i ≠ j → σ₂ i ≠ σ₂ j := by
        intro i j hi hj hne heq2
        have hσeq : σ i = σ j := e₂.toEquiv.injective heq2
        have heq1 : σ₁ i = σ₁ j := congrArg e₁ hσeq
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (hmono1 i j hlt hj).ne heq1
        · exact (hmono1 j i hgt hi).ne' heq1
      have hR2_betw : ∀ a b c : ℕ, a ≤ N → b ≤ N → c ≤ N → a ≠ b →
          ⟨.rel 3 (Sum.inr R2Rel.r2), [a, b, c]⟩ ∈ cnfToR2CSP φ →
          ![σ₂ a, σ₂ b, σ₂ c] ∈ relBetw := by
        intro a b c ha hb hc hab hmem
        have hproj : ⟨.rel 3 R2Rel.r2, [a, b, c]⟩ ∈ projectRight (cnfToR2CSP φ) :=
          List.mem_filterMap.mpr ⟨_, hmem, rfl⟩
        have hch := (hsat2 _ hproj).2
        change (fun idx : Fin 3 => σ₂ ([a, b, c][idx.1]'idx.2)) ∈ relR2 at hch
        have hvec : (fun idx : Fin 3 => σ₂ ([a, b, c][idx.1]'idx.2)) =
            ![σ₂ a, σ₂ b, σ₂ c] := by
          ext idx; fin_cases idx <;> rfl
        have hr2 : ![σ₂ a, σ₂ b, σ₂ c] ∈ relR2 := hvec ▸ hch
        rcases hr2 with ⟨heq, _⟩ | hbetw
        · exact absurd heq (hinj2 a b ha hb hab)
        · exact hbetw
      -- Step 2: define Boolean assignment `τ v := decide (σ₂ 0 < σ₂ (2 * vs.idxOf v + 1))`
      let τ : ℕ → Bool := fun v => decide (σ₂ 0 < σ₂ (2 * vs.idxOf v + 1))
      have hvar_opp : ∀ idx : ℕ, idx < m →
          (σ₂ 0 < σ₂ (2 * idx + 2) ↔ ¬(σ₂ 0 < σ₂ (2 * idx + 1))) := by
        intro idx hidx
        have hp_mem : (vs[idx]'hidx, idx) ∈ vs.zipIdx := by
          rw [List.mem_zipIdx_iff_getElem?]
          simp [List.getElem?_eq_getElem hidx]
        have hc_mem : ⟨.rel 3 (Sum.inr R2Rel.r2), [2 * idx + 1, 0, 2 * idx + 2]⟩ ∈
            cnfToR2CSP φ := by
          rw [hF_eq]
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_map.mpr ⟨_, hp_mem, rfl⟩))
        have hbetw := hR2_betw (2 * idx + 1) 0 (2 * idx + 2)
          (by dsimp [N]; omega) (by omega) (by dsimp [N]; omega) (by omega) hc_mem
        rcases hbetw with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact iff_of_true h2 (not_lt.mpr h1.le)
        · exact iff_of_false (not_lt.mpr h1.le) (not_not.mpr h2)
      have hlit_eval : ∀ (l : Literal ℕ), l.1 ∈ vs →
          (l.eval τ = true ↔ σ₂ 0 < σ₂ (litVarIdx vs l)) := by
        rintro ⟨v, b⟩ hv
        have hidx : vs.idxOf v < m := List.idxOf_lt_length_iff.mpr hv
        cases b
        · simp only [Literal.eval, litVarIdx, Bool.false_eq_true, ↓reduceIte,
            beq_false, Bool.not_eq_true', decide_eq_false_iff_not, τ]
          exact (hvar_opp (vs.idxOf v) hidx).symm
        · simp only [Literal.eval, litVarIdx, ↓reduceIte, beq_true, decide_eq_true_eq, τ]
      refine ⟨hexact, τ, ?_⟩
      simp only [CNF.evalNAE, Bool.and_eq_true, CNF.eval_eq_true_iff]
      have hcl_both : ∀ c ∈ φ, (c.eval τ = true) ∧ (c.eval (fun v => !τ v) = true) := by
        intro c hc
        obtain ⟨j, hj_lt, hcj⟩ := List.mem_iff_getElem.mp hc
        obtain ⟨l0, l1, l2, hc_eq, hne01, hne02, hne12⟩ :=
          Clause.isExactThreeDistinct_iff.mp (hexact c hc)
        have hmem0 : l0.1 ∈ vs :=
          List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨l0, by simp [hc_eq], rfl⟩⟩
        have hmem1 : l1.1 ∈ vs :=
          List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨l1, by simp [hc_eq], rfl⟩⟩
        have hmem2 : l2.1 ∈ vs :=
          List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨l2, by simp [hc_eq], rfl⟩⟩
        have hidx0 : vs.idxOf l0.1 < m := List.idxOf_lt_length_iff.mpr hmem0
        have hidx1 : vs.idxOf l1.1 < m := List.idxOf_lt_length_iff.mpr hmem1
        have hidx2 : vs.idxOf l2.1 < m := List.idxOf_lt_length_iff.mpr hmem2
        have hlt_a : litVarIdx vs l0 ≤ 2 * m := by dsimp [litVarIdx]; split_ifs <;> omega
        have hlt_b : litVarIdx vs l1 ≤ 2 * m := by dsimp [litVarIdx]; split_ifs <;> omega
        have hlt_c : litVarIdx vs l2 ≤ 2 * m := by dsimp [litVarIdx]; split_ifs <;> omega
        let u := 2 * m + 1 + j
        have hu_le : u ≤ N := by dsimp [u, N]; omega
        have hcj_zip : (c, j) ∈ φ.zipIdx := by
          rw [List.mem_zipIdx_iff_getElem?]
          simp [List.getElem?_eq_getElem hj_lt, hcj]
        have hcl_mem1 : ⟨.rel 3 (Sum.inr R2Rel.r2), [litVarIdx vs l0, u, litVarIdx vs l1]⟩ ∈
            cnfToR2CSP φ := by
          rw [hF_eq]
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(c, j), hcj_zip, ?_⟩)
          simp [hc_eq, u, m, vs]
        have hcl_mem2 : ⟨.rel 3 (Sum.inr R2Rel.r2), [u, 0, litVarIdx vs l2]⟩ ∈
            cnfToR2CSP φ := by
          rw [hF_eq]
          refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨(c, j), hcj_zip, ?_⟩)
          simp [hc_eq, u, m, vs]
        have hbetw1 := hR2_betw (litVarIdx vs l0) u (litVarIdx vs l1)
          (by dsimp [N]; omega) hu_le (by dsimp [N]; omega) (by dsimp [u]; omega) hcl_mem1
        have hbetw2 := hR2_betw u 0 (litVarIdx vs l2)
          hu_le (by omega) (by dsimp [N]; omega) (by dsimp [u]; omega) hcl_mem2
        simp only [mem_relBetw_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hbetw1 hbetw2
        have hnot_all_pos : ¬(σ₂ 0 < σ₂ (litVarIdx vs l0) ∧ σ₂ 0 < σ₂ (litVarIdx vs l1) ∧
            σ₂ 0 < σ₂ (litVarIdx vs l2)) := by
          rintro ⟨h0, h1, h2⟩
          have hu_pos : σ₂ 0 < σ₂ u := by
            rcases hbetw1 with ⟨ha, _⟩ | ⟨_, hb⟩ <;> linarith
          rcases hbetw2 with ⟨ha, _⟩ | ⟨_, hb⟩ <;> linarith
        have hnot_all_neg : ¬(σ₂ (litVarIdx vs l0) < σ₂ 0 ∧ σ₂ (litVarIdx vs l1) < σ₂ 0 ∧
            σ₂ (litVarIdx vs l2) < σ₂ 0) := by
          rintro ⟨h0, h1, h2⟩
          have hu_neg : σ₂ u < σ₂ 0 := by
            rcases hbetw1 with ⟨_, hb⟩ | ⟨ha, _⟩ <;> linarith
          rcases hbetw2 with ⟨_, hb⟩ | ⟨ha, _⟩ <;> linarith
        have hne_0a : σ₂ 0 ≠ σ₂ (litVarIdx vs l0) :=
          hinj2 0 (litVarIdx vs l0) (by omega) (hlt_a.trans (by dsimp [N]; omega))
            (by unfold litVarIdx; cases l0.2 <;> simp)
        have hne_0b : σ₂ 0 ≠ σ₂ (litVarIdx vs l1) :=
          hinj2 0 (litVarIdx vs l1) (by omega) (hlt_b.trans (by dsimp [N]; omega))
            (by unfold litVarIdx; cases l1.2 <;> simp)
        have hne_0c : σ₂ 0 ≠ σ₂ (litVarIdx vs l2) :=
          hinj2 0 (litVarIdx vs l2) (by omega) (hlt_c.trans (by dsimp [N]; omega))
            (by unfold litVarIdx; cases l2.2 <;> simp)
        have hpos_ex : σ₂ 0 < σ₂ (litVarIdx vs l0) ∨ σ₂ 0 < σ₂ (litVarIdx vs l1) ∨
            σ₂ 0 < σ₂ (litVarIdx vs l2) := by
          by_contra h
          push Not at h
          exact hnot_all_neg ⟨lt_of_le_of_ne h.1 hne_0a.symm,
            lt_of_le_of_ne h.2.1 hne_0b.symm, lt_of_le_of_ne h.2.2 hne_0c.symm⟩
        have hneg_ex : ¬(σ₂ 0 < σ₂ (litVarIdx vs l0)) ∨ ¬(σ₂ 0 < σ₂ (litVarIdx vs l1)) ∨
            ¬(σ₂ 0 < σ₂ (litVarIdx vs l2)) := by
          by_contra h
          push Not at h
          exact hnot_all_pos h
        constructor
        · rw [Clause.eval_eq_true_iff]
          rcases hpos_ex with h0 | h1 | h2
          · exact ⟨l0, by simp [hc_eq], by
              have := (hlit_eval l0 hmem0).mpr h0; simpa [Literal.eval] using this⟩
          · exact ⟨l1, by simp [hc_eq], by
              have := (hlit_eval l1 hmem1).mpr h1; simpa [Literal.eval] using this⟩
          · exact ⟨l2, by simp [hc_eq], by
              have := (hlit_eval l2 hmem2).mpr h2; simpa [Literal.eval] using this⟩
        · rw [Clause.eval_eq_true_iff]
          rcases hneg_ex with h0 | h1 | h2
          · refine ⟨l0, by simp [hc_eq], ?_⟩
            have hf : τ l0.1 ≠ l0.2 := fun heq =>
              h0 ((hlit_eval l0 hmem0).mp (by simp [Literal.eval, heq]))
            cases h1' : τ l0.1 <;> cases h2' : l0.2 <;> simp_all
          · refine ⟨l1, by simp [hc_eq], ?_⟩
            have hf : τ l1.1 ≠ l1.2 := fun heq =>
              h1 ((hlit_eval l1 hmem1).mp (by simp [Literal.eval, heq]))
            cases h1' : τ l1.1 <;> cases h2' : l1.2 <;> simp_all
          · refine ⟨l2, by simp [hc_eq], ?_⟩
            have hf : τ l2.1 ≠ l2.2 := fun heq =>
              h2 ((hlit_eval l2 hmem2).mp (by simp [Literal.eval, heq]))
            cases h1' : τ l2.1 <;> cases h2' : l2.2 <;> simp_all
      exact ⟨fun c hc => (hcl_both c hc).1, fun c hc => (hcl_both c hc).2⟩
    · rintro ⟨_, τ, hτ⟩
      simp only [CNF.evalNAE, Bool.and_eq_true, CNF.eval_eq_true_iff] at hτ
      -- Explicit integer values on `0..2m` and non-integer `±1/(j+3)` values on `2m+1..N`
      let valInt (k : ℕ) : ℤ :=
        if k = 0 then 0
        else
          let idx := (k - 1) / 2
          let sign : ℤ := if τ (vs.getD idx 0) then ((idx + 1 : ℕ) : ℤ) else -((idx + 1 : ℕ) : ℤ)
          if (k - 1) % 2 = 0 then sign else -sign
      let valAux (j : ℕ) : ℚ :=
        let c := φ.getD j []
        let a : ℚ := (valInt (litVarIdx vs (c.getD 0 (0, false))) : ℚ)
        let b : ℚ := (valInt (litVarIdx vs (c.getD 1 (0, false))) : ℚ)
        let cc : ℚ := (valInt (litVarIdx vs (c.getD 2 (0, false))) : ℚ)
        let ε : ℚ := 1 / ((j + 3 : ℕ) : ℚ)
        if 0 < a ∧ 0 < b then min a b + ε
        else if a < 0 ∧ b < 0 then max a b - ε
        else if 0 < cc then -ε
        else ε
      let σ₂ : ℕ → ℚ := fun k =>
        if k ≤ 2 * m then (valInt k : ℚ) else valAux (k - (2 * m + 1))
      let σ₁ : ℕ → ℚ := fun k => (k : ℚ)
      have hvalInt_pos : ∀ idx : ℕ, valInt (2 * idx + 1) =
          if τ (vs.getD idx 0) then ((idx + 1 : ℕ) : ℤ) else -((idx + 1 : ℕ) : ℤ) := by
        intro idx
        dsimp only [valInt]
        have hne : 2 * idx + 1 ≠ 0 := by omega
        have hdiv : (2 * idx + 1 - 1) / 2 = idx := by omega
        have hmod : (2 * idx + 1 - 1) % 2 = 0 := by omega
        simp only [hne, hdiv, hmod, ↓reduceIte]
      have hvalInt_neg : ∀ idx : ℕ, valInt (2 * idx + 2) =
          if τ (vs.getD idx 0) then -((idx + 1 : ℕ) : ℤ) else ((idx + 1 : ℕ) : ℤ) := by
        intro idx
        dsimp only [valInt]
        have hne : 2 * idx + 2 ≠ 0 := by omega
        have hdiv : (2 * idx + 2 - 1) / 2 = idx := by omega
        have hmod : (2 * idx + 2 - 1) % 2 ≠ 0 := by omega
        simp only [hne, hdiv, hmod, ↓reduceIte]
        split_ifs <;> simp
      have habs_val : ∀ k : ℕ, k ≠ 0 → |valInt k| = (((k - 1) / 2 + 1 : ℕ) : ℤ) := by
        intro k hk
        dsimp only [valInt]
        simp only [hk, ↓reduceIte]
        split_ifs <;> (try simp only [neg_neg, abs_neg]) <;> exact abs_of_nonneg (by positivity)
      have hvalInt_inj : ∀ k₁ k₂ : ℕ, valInt k₁ = valInt k₂ → k₁ = k₂ := by
        intro k₁ k₂ heq
        by_cases h1 : k₁ = 0 <;> by_cases h2 : k₂ = 0
        · exact h1.trans h2.symm
        · subst h1
          have hz : valInt 0 = 0 := rfl
          rw [hz] at heq
          have h0 : (0 : ℤ) = (((k₂ - 1) / 2 + 1 : ℕ) : ℤ) := by
            simpa [habs_val k₂ h2] using congrArg abs heq
          omega
        · subst h2
          have hz : valInt 0 = 0 := rfl
          rw [hz] at heq
          have h0 : (((k₁ - 1) / 2 + 1 : ℕ) : ℤ) = 0 := by
            simpa [habs_val k₁ h1] using congrArg abs heq
          omega
        · have habs : ((k₁ - 1) / 2 + 1 : ℕ) = ((k₂ - 1) / 2 + 1 : ℕ) := by
            have h := congrArg abs heq
            rw [habs_val k₁ h1, habs_val k₂ h2] at h
            exact_mod_cast h
          have hdiv_eq : (k₁ - 1) / 2 = (k₂ - 1) / 2 := by omega
          dsimp only [valInt] at heq
          simp only [h1, h2, ↓reduceIte, hdiv_eq] at heq
          have hmod_eq : (k₁ - 1) % 2 = (k₂ - 1) % 2 := by
            by_cases hm1 : (k₁ - 1) % 2 = 0 <;> by_cases hm2 : (k₂ - 1) % 2 = 0
            · exact hm1.trans hm2.symm
            · simp only [hm1, hm2, ↓reduceIte] at heq
              split_ifs at heq <;> omega
            · simp only [hm1, hm2, ↓reduceIte] at heq
              split_ifs at heq <;> omega
            · omega
          omega
      have hvalAux_form : ∀ j : ℕ, ∃ (k : ℤ) (s : ℚ), (s = 1 ∨ s = -1) ∧
          valAux j = (k : ℚ) + s / ((j + 3 : ℕ) : ℚ) := by
        intro j
        dsimp only [valAux]
        split_ifs with h1 h2 h3
        · let a := valInt (litVarIdx vs ((φ.getD j []).getD 0 (0, false)))
          let b := valInt (litVarIdx vs ((φ.getD j []).getD 1 (0, false)))
          refine ⟨min a b, 1, Or.inl rfl, ?_⟩
          rcases le_total a b with hab | hab
          · have hq : (a : ℚ) ≤ (b : ℚ) := Int.cast_le.mpr hab
            rw [min_eq_left hab, min_eq_left hq]
          · have hq : (b : ℚ) ≤ (a : ℚ) := Int.cast_le.mpr hab
            rw [min_eq_right hab, min_eq_right hq]
        · let a := valInt (litVarIdx vs ((φ.getD j []).getD 0 (0, false)))
          let b := valInt (litVarIdx vs ((φ.getD j []).getD 1 (0, false)))
          refine ⟨max a b, -1, Or.inr rfl, ?_⟩
          rcases le_total a b with hab | hab
          · have hq : (a : ℚ) ≤ (b : ℚ) := Int.cast_le.mpr hab
            rw [max_eq_right hab, max_eq_right hq, sub_eq_add_neg, neg_div]
          · have hq : (b : ℚ) ≤ (a : ℚ) := Int.cast_le.mpr hab
            rw [max_eq_left hab, max_eq_left hq, sub_eq_add_neg, neg_div]
        · exact ⟨0, -1, Or.inr rfl, by simp [neg_div]⟩
        · exact ⟨0, 1, Or.inl rfl, by simp⟩
      have hσ2_inj : Set.InjOn σ₂ (Finset.range (N + 1) : Set ℕ) := by
        intro k₁ _ k₂ _ heq
        dsimp only [σ₂] at heq
        split_ifs at heq with hk1 hk2
        · exact hvalInt_inj k₁ k₂ (by exact_mod_cast heq)
        · obtain ⟨k, s, hs, hform⟩ := hvalAux_form (k₂ - (2 * m + 1))
          rw [hform] at heq
          exact absurd heq.symm (int_add_inv_ne_int k (valInt k₁) s hs _)
        · obtain ⟨k, s, hs, hform⟩ := hvalAux_form (k₁ - (2 * m + 1))
          rw [hform] at heq
          exact absurd heq (int_add_inv_ne_int k (valInt k₂) s hs _)
        · obtain ⟨ka, sa, hsa, hfa⟩ := hvalAux_form (k₁ - (2 * m + 1))
          obtain ⟨kb, sb, hsb, hfb⟩ := hvalAux_form (k₂ - (2 * m + 1))
          rw [hfa, hfb] at heq
          have hj := int_add_inv_inj hsa hsb heq
          omega
      have hσ1_inj : Set.InjOn σ₁ (Finset.range (N + 1) : Set ℕ) :=
        fun k₁ _ k₂ _ heq => by dsimp only [σ₁] at heq; exact_mod_cast heq
      obtain ⟨π, hπ⟩ := exists_perm_agree_on_finset (Finset.range (N + 1)) σ₁ σ₂ hσ1_inj hσ2_inj
      let stSum : (RatLtLang.sum R2Lang).Structure ℚ :=
        @PaperLib.ModelTheory.sumStructure RatLtLang R2Lang ℚ ratLtStructure (permTransportR2 π)
      have hMod := model_union_ratLt_permR2 π
      refine @mem_theoryCSP_of_model (RatLtLang.sum R2Lang) _ ℚ inferInstance stSum hMod
        (cnfToR2CSP φ) hWF σ₁ ?_
      have hlit_sign : ∀ (l : Literal ℕ), l.1 ∈ vs →
          (l.eval τ = true ↔ 0 < (valInt (litVarIdx vs l) : ℚ)) ∧
          (l.eval τ = false ↔ (valInt (litVarIdx vs l) : ℚ) < 0) := by
        rintro ⟨v, b⟩ hv
        have hidx : vs.idxOf v < m := List.idxOf_lt_length_iff.mpr hv
        have hget : vs.getD (vs.idxOf v) 0 = v := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
          exact List.getElem_idxOf hidx
        have hpos_idx : (0 : ℚ) < ((vs.idxOf v + 1 : ℕ) : ℚ) := by positivity
        cases b <;> cases htv : τ v
        · simp only [Literal.eval, litVarIdx, Bool.false_eq_true, ↓reduceIte, hvalInt_neg, hget,
            htv, beq_self_eq_true, Int.cast_natCast]
          exact ⟨iff_of_true trivial hpos_idx,
            iff_of_false (by decide) (not_lt_of_gt hpos_idx)⟩
        · simp only [Literal.eval, litVarIdx, Bool.false_eq_true, ↓reduceIte, hvalInt_neg, hget,
            htv, Int.cast_neg, Int.cast_natCast]
          exact ⟨iff_of_false (by decide) (by linarith), iff_of_true rfl (by linarith)⟩
        · simp only [Literal.eval, litVarIdx, ↓reduceIte, hvalInt_pos, hget, htv,
            Bool.false_eq_true, Int.cast_neg, Int.cast_natCast]
          exact ⟨iff_of_false (by decide) (by linarith), iff_of_true rfl (by linarith)⟩
        · simp only [Literal.eval, litVarIdx, ↓reduceIte, hvalInt_pos, hget, htv,
            beq_self_eq_true, Int.cast_natCast]
          exact ⟨iff_of_true trivial hpos_idx,
            iff_of_false (by decide) (not_lt_of_gt hpos_idx)⟩
      intro c hc
      rw [hF_eq] at hc
      simp only [List.mem_append] at hc
      rcases hc with (hc | hc) | hc
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
        have hlt : p.2 < N := by
          have := (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)).1
          simp [N, m, vs] at this ⊢; omega
        refine ⟨rfl, ?_⟩
        change (p.2 : ℚ) < ((p.2 + 1 : ℕ) : ℚ)
        exact_mod_cast Nat.lt_succ_self p.2
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc
        have hidx : p.2 < m :=
          (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hp)).1
        refine ⟨rfl, ?_⟩
        have h1 : π (σ₁ (2 * p.2 + 1)) = σ₂ (2 * p.2 + 1) :=
          hπ _ (Finset.mem_range.mpr (by dsimp [N]; omega))
        have h0 : π (σ₁ 0) = σ₂ 0 := hπ _ (Finset.mem_range.mpr (by omega))
        have h2 : π (σ₁ (2 * p.2 + 2)) = σ₂ (2 * p.2 + 2) :=
          hπ _ (Finset.mem_range.mpr (by dsimp [N]; omega))
        have hvec : (π ∘ fun i : Fin 3 => σ₁ ([2 * p.2 + 1, 0, 2 * p.2 + 2][i.1]'i.2)) =
            ![σ₂ (2 * p.2 + 1), σ₂ 0, σ₂ (2 * p.2 + 2)] := by
          ext i; fin_cases i <;> simpa [Function.comp_apply]
        change (π ∘ _) ∈ relR2
        rw [hvec]
        right
        simp only [σ₂, show 2 * p.2 + 1 ≤ 2 * m by omega, show 0 ≤ 2 * m by omega,
          show 2 * p.2 + 2 ≤ 2 * m by omega, ↓reduceIte, hvalInt_pos, hvalInt_neg]
        have hz : (valInt 0 : ℚ) = 0 := rfl
        rw [hz]
        cases τ (vs.getD p.2 0)
        · left; simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; constructor <;> linarith
        · right; simp only [↓reduceIte]; push_cast; constructor <;> linarith
      · obtain ⟨cj, hcj_zip, hmem⟩ := List.mem_flatMap.mp hc
        obtain ⟨hj_lt, hcj_eq⟩ :=
          List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hcj_zip)
        have hcj_mem : cj.1 ∈ φ := hcj_eq ▸ List.getElem_mem hj_lt
        obtain ⟨l0, l1, l2, hcl_eq, hne01, hne02, hne12⟩ :=
          Clause.isExactThreeDistinct_iff.mp (hexact cj.1 hcj_mem)
        have hgetφ : φ.getD cj.2 [] = cj.1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]; exact hcj_eq
        have hmem0 : l0.1 ∈ vs :=
          List.mem_flatMap.mpr ⟨cj.1, hcj_mem, List.mem_map.mpr ⟨l0, by simp [hcl_eq], rfl⟩⟩
        have hmem1 : l1.1 ∈ vs :=
          List.mem_flatMap.mpr ⟨cj.1, hcj_mem, List.mem_map.mpr ⟨l1, by simp [hcl_eq], rfl⟩⟩
        have hmem2 : l2.1 ∈ vs :=
          List.mem_flatMap.mpr ⟨cj.1, hcj_mem, List.mem_map.mpr ⟨l2, by simp [hcl_eq], rfl⟩⟩
        have hidx0 : vs.idxOf l0.1 < m := List.idxOf_lt_length_iff.mpr hmem0
        have hidx1 : vs.idxOf l1.1 < m := List.idxOf_lt_length_iff.mpr hmem1
        have hidx2 : vs.idxOf l2.1 < m := List.idxOf_lt_length_iff.mpr hmem2
        have hv0_le : litVarIdx vs l0 ≤ 2 * m := by dsimp [litVarIdx]; split_ifs <;> omega
        have hv1_le : litVarIdx vs l1 ≤ 2 * m := by dsimp [litVarIdx]; split_ifs <;> omega
        have hv2_le : litVarIdx vs l2 ≤ 2 * m := by dsimp [litVarIdx]; split_ifs <;> omega
        have hne_v01 : litVarIdx vs l0 ≠ litVarIdx vs l1 := by
          intro heq
          have hidx_eq : vs.idxOf l0.1 = vs.idxOf l1.1 := by
            dsimp [litVarIdx] at heq; split_ifs at heq <;> omega
          have h0g : vs[vs.idxOf l0.1]'hidx0 = l0.1 := List.getElem_idxOf hidx0
          have h1g : vs[vs.idxOf l1.1]'hidx1 = l1.1 := List.getElem_idxOf hidx1
          have h01 : vs[vs.idxOf l0.1]'hidx0 = vs[vs.idxOf l1.1]'hidx1 := by simp only [hidx_eq]
          exact hne01 (h0g.symm.trans (h01.trans h1g))
        let aZ : ℤ := valInt (litVarIdx vs l0)
        let bZ : ℤ := valInt (litVarIdx vs l1)
        let cZ : ℤ := valInt (litVarIdx vs l2)
        have haZ_ne_bZ : aZ ≠ bZ := fun h => hne_v01 (hvalInt_inj _ _ h)
        have haZ_ne0 : aZ ≠ 0 := fun h => by
          have := hvalInt_inj _ 0 h; dsimp [litVarIdx] at this; split_ifs at this
        have hbZ_ne0 : bZ ≠ 0 := fun h => by
          have := hvalInt_inj _ 0 h; dsimp [litVarIdx] at this; split_ifs at this
        have hcZ_ne0 : cZ ≠ 0 := fun h => by
          have := hvalInt_inj _ 0 h; dsimp [litVarIdx] at this; split_ifs at this
        have hsat_t : l0.eval τ = true ∨ l1.eval τ = true ∨ l2.eval τ = true := by
          have h1 := hτ.1 cj.1 hcj_mem
          rw [Clause.eval_eq_true_iff] at h1
          obtain ⟨l, hl, hlt⟩ := h1
          have hlt' : l.eval τ = true := by simp [Literal.eval, hlt]
          rw [hcl_eq] at hl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl <;> tauto
        have hsat_f : l0.eval τ = false ∨ l1.eval τ = false ∨ l2.eval τ = false := by
          have h2 := hτ.2 cj.1 hcj_mem
          rw [Clause.eval_eq_true_iff] at h2
          obtain ⟨l, hl, hlt⟩ := h2
          have hlt' : l.eval τ = false := by
            simp only [Literal.eval, beq_eq_false_iff_ne]
            intro heq; rw [heq] at hlt; cases l.2 <;> simp at hlt
          rw [hcl_eq] at hl
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl | rfl <;> tauto
        have hpos_one : (0 : ℚ) < aZ ∨ (0 : ℚ) < bZ ∨ (0 : ℚ) < cZ := by
          rcases hsat_t with h | h | h
          · exact Or.inl ((hlit_sign l0 hmem0).1.mp h)
          · exact Or.inr (Or.inl ((hlit_sign l1 hmem1).1.mp h))
          · exact Or.inr (Or.inr ((hlit_sign l2 hmem2).1.mp h))
        have hneg_one : (aZ : ℚ) < 0 ∨ (bZ : ℚ) < 0 ∨ (cZ : ℚ) < 0 := by
          rcases hsat_f with h | h | h
          · exact Or.inl ((hlit_sign l0 hmem0).2.mp h)
          · exact Or.inr (Or.inl ((hlit_sign l1 hmem1).2.mp h))
          · exact Or.inr (Or.inr ((hlit_sign l2 hmem2).2.mp h))
        let u := 2 * m + 1 + cj.2
        have hu_gt : ¬(u ≤ 2 * m) := by dsimp [u]; omega
        have hu_sub : u - (2 * m + 1) = cj.2 := by dsimp [u]; omega
        have hε_pos : (0 : ℚ) < 1 / ((cj.2 + 3 : ℕ) : ℚ) := by positivity
        have hε_lt1 : 1 / ((cj.2 + 3 : ℕ) : ℚ) < 1 := by
          rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < cj.2 + 3)
        have hσu : σ₂ u =
            if (0 : ℚ) < aZ ∧ (0 : ℚ) < bZ then min (aZ : ℚ) bZ + 1 / ((cj.2 + 3 : ℕ) : ℚ)
            else if (aZ : ℚ) < 0 ∧ (bZ : ℚ) < 0 then max (aZ : ℚ) bZ - 1 / ((cj.2 + 3 : ℕ) : ℚ)
            else if (0 : ℚ) < cZ then -(1 / ((cj.2 + 3 : ℕ) : ℚ))
            else 1 / ((cj.2 + 3 : ℕ) : ℚ) := by
          simp only [σ₂, hu_gt, ↓reduceIte, hu_sub, valAux, hgetφ, hcl_eq,
            List.getD_cons_zero, List.getD_cons_succ, aZ, bZ, cZ]
        have hgab := clause_betw_gadgets aZ bZ cZ (1 / ((cj.2 + 3 : ℕ) : ℚ))
          haZ_ne_bZ haZ_ne0 hbZ_ne0 hcZ_ne0 hpos_one hneg_one hε_pos hε_lt1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · refine ⟨rfl, ?_⟩
          have hvec : (π ∘ fun i : Fin 3 =>
              σ₁ ([litVarIdx vs (cj.1.getD 0 (0, false)), u,
                litVarIdx vs (cj.1.getD 1 (0, false))][i.1]'i.2)) =
              ![(aZ : ℚ), σ₂ u, (bZ : ℚ)] := by
            ext i; fin_cases i
            · simp only [Function.comp_apply, List.getElem_cons_zero, hcl_eq,
                List.getD_cons_zero]
              rw [hπ _ (Finset.mem_range.mpr (by dsimp [N]; omega))]
              simp [σ₂, hv0_le, aZ]
            · simp only [Function.comp_apply, List.getElem_cons_succ, List.getElem_cons_zero]
              exact hπ u (Finset.mem_range.mpr (by dsimp [u, N]; omega))
            · simp only [Function.comp_apply, List.getElem_cons_succ, List.getElem_cons_zero,
                hcl_eq, List.getD_cons_succ, List.getD_cons_zero]
              rw [hπ _ (Finset.mem_range.mpr (by dsimp [N]; omega))]
              simp [σ₂, hv1_le, bZ]
          change (π ∘ _) ∈ relR2
          rw [hvec, hσu]
          exact Or.inr hgab.1
        · refine ⟨rfl, ?_⟩
          have hvec : (π ∘ fun i : Fin 3 =>
              σ₁ ([u, 0, litVarIdx vs (cj.1.getD 2 (0, false))][i.1]'i.2)) =
              ![σ₂ u, (0 : ℚ), (cZ : ℚ)] := by
            ext i; fin_cases i
            · simp only [Function.comp_apply, List.getElem_cons_zero]
              exact hπ u (Finset.mem_range.mpr (by dsimp [u, N]; omega))
            · simp only [Function.comp_apply, List.getElem_cons_succ, List.getElem_cons_zero]
              rw [hπ 0 (Finset.mem_range.mpr (by omega))]
              simp [σ₂, valInt]
            · simp only [Function.comp_apply, List.getElem_cons_succ, List.getElem_cons_zero,
                hcl_eq, List.getD_cons_succ, List.getD_cons_zero]
              rw [hπ _ (Finset.mem_range.mpr (by dsimp [N]; omega))]
              simp [σ₂, hv2_le, cZ]
          change (π ∘ _) ∈ relR2
          rw [hvec, hσu]
          exact Or.inr hgab.2
  · have hF_eq : cnfToR2CSP φ = [⟨.falsum, []⟩] := by
      simp [cnfToR2CSP, hsyn]
    constructor
    · intro hmem
      rw [hF_eq] at hmem
      obtain ⟨M, _, _, _, σ, hσ⟩ := exists_model_of_mem_theoryCSP hmem
      exact False.elim (hσ ⟨.falsum, []⟩ List.mem_cons_self)
    · intro hmem
      exact absurd ((EUThreeSAT.syntaxCheck_iff φ).mpr hmem.1) hsyn

/-- `TheoryCSP (RatLtLang.sum R2Lang) (unionOfTheories (RatLtLang.completeTheory ℚ)
(R2Lang.completeTheory ℚ))` is `NPHard`, proved strictly under standard Lean axioms (`0`
megatheorems) by polynomial-time reduction from `NAEEUThreeSAT`. -/
theorem npHard_union_ratLt_r2 (encSum : AtomSym (RatLtLang.sum R2Lang) ↪ List Bool) :
    NPHard (encCSP encSum encNat)
      (TheoryCSP (RatLtLang.sum R2Lang)
        (unionOfTheories (RatLtLang.completeTheory ℚ) (R2Lang.completeTheory ℚ))) := by
  have hred : PolyTimeReducible encCNF (encCSP encSum encNat) NAEEUThreeSAT
      (TheoryCSP (RatLtLang.sum R2Lang)
        (unionOfTheories (RatLtLang.completeTheory ℚ) (R2Lang.completeTheory ℚ))) :=
    ⟨cnfToR2CSP, computableInPolyTime_cnfToR2CSP encSum,
      fun φ => (mem_theoryCSP_cnfToR2CSP_iff φ).symm⟩
  exact NAEEUThreeSAT_npHard.trans hred

/-- **Zero-megatheorem counterexample to literal Theorem 1.1 (`thm:dichotomyExpansionsQ`,
`LMCS-Revision.tex:336–348`) and `LMCS-Revision.tex:1952`.**
Both $(\mathbb{Q}; <)$ and $(\mathbb{Q}; R_2)$ are finite-signature temporal structures whose CSPs
lie in `P` and that admit a binary injective polymorphism (`opLex`), yet:
1. $(\mathbb{Q}; R_2)$ is preserved by neither `opLl` nor `dualOp opLl` (refuting L1952);
2. $\mathrm{CSP}(\mathrm{Th}(\mathbb{Q}; <) \cup \mathrm{Th}(\mathbb{Q}; R_2))$ is `NPHard`, and
   hence outside `P` whenever `P ≠ NP` (refuting literal Theorem 1.1 item (1)). -/
theorem counterexample_thm1_1_literal
    (enc₁ : AtomSym RatLtLang ↪ List Bool)
    (enc₂ : AtomSym R2Lang ↪ List Bool)
    (encSum : AtomSym (RatLtLang.sum R2Lang) ↪ List Bool) :
    IsTemporalStructure RatLtLang ∧
    IsTemporalStructure R2Lang ∧
    StructureCSP RatLtLang ℚ ∈ P (encCSP enc₁ encNat) ∧
    StructureCSP R2Lang ℚ ∈ P (encCSP enc₂ encNat) ∧
    HasBinaryInjectivePolymorphism RatLtLang ℚ ∧
    HasBinaryInjectivePolymorphism R2Lang ℚ ∧
    ¬IsStructurePolymorphism R2Lang opLl ∧
    ¬IsStructurePolymorphism R2Lang (dualOp opLl) ∧
    NPHard (encCSP encSum encNat)
      (TheoryCSP (RatLtLang.sum R2Lang)
        (unionOfTheories (RatLtLang.completeTheory ℚ) (R2Lang.completeTheory ℚ))) ∧
    ((∃ (γ : Type) (encC : γ ↪ List Bool), P encC ≠ NP encC) →
      TheoryCSP (RatLtLang.sum R2Lang)
        (unionOfTheories (RatLtLang.completeTheory ℚ) (R2Lang.completeTheory ℚ)) ∉
        P (encCSP encSum encNat)) :=
  ⟨isTemporalStructure_ratLt,
   isTemporalStructure_r2,
   structureCSP_ratLt_mem_P enc₁,
   structureCSP_r2_mem_P enc₂,
   hasBinaryInjectivePolymorphism_ratLt,
   hasBinaryInjectivePolymorphism_r2,
   not_opLl_or_dualOp_opLl_r2.1,
   not_opLl_or_dualOp_opLl_r2.2,
   npHard_union_ratLt_r2 encSum,
   fun hsep hP => not_npHard_of_mem_P_of_P_ne_NP hP hsep (npHard_union_ratLt_r2 encSum)⟩

end PolyTimeNAEReduction

end Papers.arxiv_2012_05682
