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


public import Papers.arxiv_2012_05682.CrossPreventionHardness
public import Papers.arxiv_2012_05682.Theorem1_1Counterexample
public import Papers.arxiv_2012_05682.TemporalDichotomyGadgets
public import Papers.arxiv_2012_05682.TemporalDichotomyHelpers
import Papers.arxiv_2012_05682.DefinabilityDichotomy
import PaperLib.Computability.Complexity.TemporalCSPComplexity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Complexity Dichotomy for Disjoint Combinations of Temporal CSPs (Theorem 1.1 & Conjecture 7.1)

This module proves the sharp repair of **Theorem 1.1 (`thm:dichotomyExpansionsQ`,
`LMCS-Revision.tex:336–348`, `1930–2040`)** and states **Conjecture 7.1**
(`LMCS-Revision.tex:2048–2057`) of Bodirsky, Greiner, and Rydval
(*Tractable Combinations of Temporal CSPs*, `arXiv:2012.05682`, `LMCS` 18(2:11), 2022):

* As proved under standard Lean axioms in `Papers.arxiv_2012_05682.Theorem1_1Counterexample`, the
  literal wording of item (1) of Theorem 1.1 (requiring only a binary injective polymorphism and
  `CSP ∈ P` for both structures) is false on $(\mathbb{Q}; <)$ and $(\mathbb{Q}; R_2)$.
* Replacing item (1) with the exact clone condition from the proof (`LMCS-Revision.tex:1952`)—that
  both structures are preserved by `opLl` or `dualOp opLl`—yields a complete, unconditional P vs.
  NP-complete dichotomy (`thm_dichotomy_temporal_combinations` and
  `thm_dichotomy_temporal_combinations_P_or_NPComplete`).

## Main definitions

* `Papers.arxiv_2012_05682.TemporalCombinationTractable`: the sharp three-case tractability
  characterization for disjoint combinations of finite-signature temporal structures.
* `Papers.arxiv_2012_05682.CrossPreventionCombinationConjecture`: Conjecture 7.1
  (`LMCS-Revision.tex:2048–2057`), kept strictly as a `Prop` definition.

## Main results

* `Papers.arxiv_2012_05682.thm_dichotomy_temporal_combinations`: sharp repair of Theorem 1.1.
* `Papers.arxiv_2012_05682.thm_dichotomy_temporal_combinations_P_or_NPComplete`: complexity
  dichotomy `C ∈ P ∨ NPComplete C` for every disjoint union of finite-signature temporal theories.
* `Papers.arxiv_2012_05682.witness_thm_dichotomy_tractable` and
  `Papers.arxiv_2012_05682.witness_thm_dichotomy_npComplete`: unconditional non-degenerate
  joint-hypothesis witnesses for both branches of Theorem 1.1.

## References

* M. Bodirsky, J. Greiner, and J. Rydval, "Tractable Combinations of Temporal CSPs",
  *Logical Methods in Computer Science*, 18(2:11), 2022, `arXiv:2012.05682`,
  DOI: `10.46298/lmcs-18(2:11)2022`.
-/

public section

namespace Papers.arxiv_2012_05682

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM PaperLib.ModelTheory PaperLib.UniversalAlgebra PaperLib.Temporal
open PaperLib.CSP


section Theorem1_1AndConjecture7_1

private theorem isPPDefinable_relJ_or_dualRelJ_of_canon_not_ll {L : Language.{0, 0}}
    [L.IsRelational] [Finite (AtomSym L)] [st : L.Structure ℚ]
    (hexp : IsFOExpansionOfRatLt L)
    (hcanon : IsStructurePolymorphism L opMin ∨ IsStructurePolymorphism L opMi ∨
      IsStructurePolymorphism L opMx ∨ IsStructurePolymorphism L opLl ∨
      IsStructurePolymorphism L (dualOp opMin) ∨ IsStructurePolymorphism L (dualOp opMi) ∨
      IsStructurePolymorphism L (dualOp opMx) ∨ IsStructurePolymorphism L (dualOp opLl))
    (hnll : ¬IsStructurePolymorphism L opLl)
    (hndll : ¬IsStructurePolymorphism L (dualOp opLl)) :
    IsPPDefinable L ℚ relJ ∨ IsPPDefinable L ℚ (dualRel relJ) := by
  let _ : IsTemporalStructure L := hexp.1
  let _ : Countable (Σ l, L.Relations l) := countable_rels_of_finite_atomSym
  have hdual_case : IsStructurePolymorphism L (dualOp opPp) →
      IsPPDefinable L ℚ (dualRel relJ) := by
    intro hdp
    let stD : (AddLtLang L).Structure ℚ :=
      { funMap := fun {_} f => Empty.elim f
        RelMap := fun {k} r x => match r with
          | .old r => Structure.RelMap (L := L) r (fun i => -x i)
          | .lt => x 0 < x 1 }
    let _ : (AddLtLang L).IsRelational := addLtIsRelational L
    let _ : Finite (AtomSym (AddLtLang L)) := finite_atomSym_addLt
    let _ : Countable (Σ l, (AddLtLang L).Relations l) := countable_rels_of_finite_atomSym
    have hexpD : @IsFOExpansionOfRatLt (AddLtLang L) _ stD := by
      refine ⟨⟨fun {k} r => ?_⟩, ⟨AddLtRel.lt, fun _ => Iff.rfl⟩⟩
      cases r with
      | old r =>
        have hR := hexp.1.definable_rel r
        rw [isTemporalRelation_iff_orderInvariant] at hR ⊢
        intro a b hprof ha
        exact hR (fun i j => by simp only [neg_le_neg_iff]; exact hprof j i) ha
      | lt => exact isTemporalRelation_relLt
    have hppD : @IsStructurePolymorphism (AddLtLang L) ℚ stD 2 opPp := by
      rw [@isStructurePolymorphism_iff_forall_rel (AddLtLang L) _ ℚ stD]
      intro k r
      cases r with
      | old r =>
        exact (isPolymorphism_dualOp_iff opPp _).mp
          ((isStructurePolymorphism_iff_forall_rel (L := L)).mp hdp r)
      | lt => exact isPolymorphism_opPp_relLt
    have hnllD : ¬@IsStructurePolymorphism (AddLtLang L) ℚ stD 2 opLl := by
      intro hllD
      apply hndll
      rw [isStructurePolymorphism_iff_forall_rel (L := L)]
      intro k r
      exact (isPolymorphism_dualOp_iff opLl _).mpr
        ((@isStructurePolymorphism_iff_forall_rel (AddLtLang L) _ ℚ stD 2 opLl).mp hllD (.old r))
    have hJD : @IsPPDefinable (AddLtLang L) ℚ stD (Fin 3) relJ :=
      (@thm_dichotomy_pp_J_iff_not_ll (AddLtLang L) _ _ stD hexpD hppD).mpr hnllD
    obtain ⟨rLt, hrLt⟩ := hexp.2
    let stNeg : L.Structure ℚ :=
      { funMap := fun f => isEmptyElim f
        RelMap := fun {k} r x => Structure.RelMap (L := L) r (fun i => -x i) }
    have hJNeg : @IsPPDefinable L ℚ stNeg (Fin 3) relJ := by
      refine @isPPDefinable_of_isPPDefinable_in_ppDef (AddLtLang L) L ℚ stD stNeg
        (fun {k} r => ?_) (Fin 3) relJ hJD
      cases r with
      | old r => exact @IsPPDefinable.rel L ℚ stNeg (Fin k) k r id
      | lt =>
        have heq : {x : Fin 2 → ℚ | @Structure.RelMap (AddLtLang L) ℚ stD 2 .lt x} =
            {x : Fin 2 → ℚ | @Structure.RelMap L ℚ stNeg 2 rLt (x ∘ ![1, 0])} := by
          ext x
          simp only [Set.mem_ofPred_eq]
          change x 0 < x 1 ↔ @Structure.RelMap L ℚ st 2 rLt (fun i => -(x ∘ ![1, 0]) i)
          rw [hrLt]; simp [Function.comp_apply]
        rw [heq]; exact @IsPPDefinable.rel L ℚ stNeg (Fin 2) 2 rLt ![1, 0]
    obtain ⟨φ, hφ⟩ := hJNeg
    refine ⟨φ, ?_⟩
    ext a
    have ha : a ∈ dualRel relJ ↔ (fun i => -a i) ∈ relJ := Iff.rfl
    rw [ha, hφ]
    simp only [Set.mem_ofPred_eq, PPFormula.realize_iff]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨fun j => -w j, fun at_ hat => ?_⟩
      have h0 := hw at_ hat
      cases at_ with
      | falsum => exact h0
      | varEq u v =>
        change Sum.elim a (fun j => -w j) u = Sum.elim a (fun j => -w j) v
        have h0' : Sum.elim (fun i => -a i) w u = Sum.elim (fun i => -a i) w v := h0
        cases u <;> cases v <;> simp at h0' ⊢ <;> linarith
      | rel r xs =>
        rw [PPAtom.realize_rel] at h0 ⊢
        change @Structure.RelMap L ℚ st _ r (fun i => -(Sum.elim (fun i => -a i) w (xs i))) at h0
        convert h0 using 1; ext i; cases hxs : xs i <;> simp [hxs]
    · rintro ⟨w, hw⟩
      refine ⟨fun j => -w j, fun at_ hat => ?_⟩
      have h0 := hw at_ hat
      cases at_ with
      | falsum => exact h0
      | varEq u v =>
        change Sum.elim (fun i => -a i) (fun j => -w j) u =
          Sum.elim (fun i => -a i) (fun j => -w j) v
        have h0' : Sum.elim a w u = Sum.elim a w v := h0
        cases u <;> cases v <;> simp at h0' ⊢ <;> linarith
      | rel r xs =>
        rw [PPAtom.realize_rel] at h0 ⊢
        change @Structure.RelMap L ℚ st _ r
          (fun i => -(Sum.elim (fun i => -a i) (fun j => -w j) (xs i)))
        convert h0 using 1; ext i; cases hxs : xs i <;> simp [hxs]
  rcases hcanon with hmin | hmi | hmx | hll | hdmin | hdmi | hdmx | hdll
  · left
    have hpp : IsStructurePolymorphism L opPp := by
      rw [isStructurePolymorphism_iff_forall_rel]
      intro k r
      exact (hexp.1.definable_rel r).isPolymorphism_of_mem_localClosure
        ((isStructurePolymorphism_iff_forall_rel (L := L)).mp hmin r) opPp_mem_localClosure_opMin
    exact (thm_dichotomy_pp_J_iff_not_ll hexp hpp).mpr hnll
  · left
    have hpp : IsStructurePolymorphism L opPp := by
      rw [isStructurePolymorphism_iff_forall_rel]
      intro k r
      exact (hexp.1.definable_rel r).isPolymorphism_of_mem_localClosure
        ((isStructurePolymorphism_iff_forall_rel (L := L)).mp hmi r) opPp_mem_localClosure_opMi
    exact (thm_dichotomy_pp_J_iff_not_ll hexp hpp).mpr hnll
  · left
    have hpp : IsStructurePolymorphism L opPp := by
      rw [isStructurePolymorphism_iff_forall_rel]
      intro k r
      exact (hexp.1.definable_rel r).isPolymorphism_of_mem_localClosure
        ((isStructurePolymorphism_iff_forall_rel (L := L)).mp hmx r) opPp_mem_localClosure_opMx
    exact (thm_dichotomy_pp_J_iff_not_ll hexp hpp).mpr hnll
  · exact absurd hll hnll
  · right
    apply hdual_case
    rw [isStructurePolymorphism_iff_forall_rel]
    intro k r
    exact (hexp.1.definable_rel r).isPolymorphism_of_mem_localClosure
      ((isStructurePolymorphism_iff_forall_rel (L := L)).mp hdmin r)
      dualOp_opPp_mem_localClosure_dualOp_opMin
  · right
    apply hdual_case
    rw [isStructurePolymorphism_iff_forall_rel]
    intro k r
    exact (hexp.1.definable_rel r).isPolymorphism_of_mem_localClosure
      ((isStructurePolymorphism_iff_forall_rel (L := L)).mp hdmi r)
      dualOp_opPp_mem_localClosure_dualOp_opMi
  · right
    apply hdual_case
    rw [isStructurePolymorphism_iff_forall_rel]
    intro k r
    exact (hexp.1.definable_rel r).isPolymorphism_of_mem_localClosure
      ((isStructurePolymorphism_iff_forall_rel (L := L)).mp hdmx r)
      dualOp_opPp_mem_localClosure_dualOp_opMx
  · exact absurd hdll hndll

private theorem theoryCSP_union_mem_P_of_both_const {L₁ L₂ : Language.{0, 0}}
    [L₁.IsRelational] [L₂.IsRelational] [Finite (AtomSym L₁)] [Finite (AtomSym L₂)]
    [st₁ : Language.Structure L₁ ℚ] [st₂ : Language.Structure L₂ ℚ]
    [ht₁ : IsTemporalStructure L₁]
    (encSum : AtomSym (L₁.sum L₂) ↪ List Bool)
    (hc₁ : HasConstantEndomorphism L₁ ℚ) (hc₂ : HasConstantEndomorphism L₂ ℚ) :
    TheoryCSP (L₁.sum L₂) (unionOfTheories (L₁.completeTheory ℚ) (L₂.completeTheory ℚ)) ∈
      P (encCSP encSum encNat) := by
  obtain ⟨c₁, hpol₁⟩ := hc₁
  obtain ⟨c₂, hpol₂⟩ := hc₂
  let stSum : (L₁.sum L₂).Structure ℚ := @PaperLib.ModelTheory.sumStructure L₁ L₂ ℚ st₁ st₂
  have hpol₁_c₂ : IsStructurePolymorphism L₁ (fun _ : Fin 1 → ℚ => c₂) := by
    rw [isStructurePolymorphism_iff_forall_rel]
    intro k r ts hts
    have h1 := (isStructurePolymorphism_iff_forall_rel (L := L₁)).mp hpol₁ r ts hts
    let α : ℚ ≃o ℚ :=
      { toFun := fun q => q + (c₂ - c₁), invFun := fun q => q - (c₂ - c₁),
        left_inv := fun q => by ring, right_inv := fun q => by ring,
        map_rel_iff' := by
          intro a b
          change a + (c₂ - c₁) ≤ b + (c₂ - c₁) ↔ a ≤ b
          constructor <;> intro h <;> linarith }
    have h2 := (ht₁.definable_rel r).map_orderIso α h1
    convert h2 using 1; ext i; simp [α]
  have hconstSum : @HasConstantEndomorphism (L₁.sum L₂) ℚ stSum := by
    refine ⟨c₂, (@isStructurePolymorphism_iff_forall_rel (L₁.sum L₂) _ ℚ stSum 1 _).mpr ?_⟩
    intro k r ts hts
    cases r with
    | inl r => exact (isStructurePolymorphism_iff_forall_rel (L := L₁)).mp hpol₁_c₂ r ts hts
    | inr r => exact (isStructurePolymorphism_iff_forall_rel (L := L₂)).mp hpol₂ r ts hts
  have hEq : @StructureCSP (L₁.sum L₂) ℚ stSum =
      TheoryCSP (L₁.sum L₂) (unionOfTheories (L₁.completeTheory ℚ) (L₂.completeTheory ℚ)) := by
    ext F
    constructor
    · rintro ⟨hWF, σ, hσ⟩
      have hMod : @Theory.Model (L₁.sum L₂) ℚ stSum
          (unionOfTheories (L₁.completeTheory ℚ) (L₂.completeTheory ℚ)) := by
        rw [model_unionOfTheories_iff]
        refine ⟨?_, ?_⟩
        · have hE : @LHom.IsExpansionOn L₁ (L₁.sum L₂) LHom.sumInl ℚ st₁ stSum :=
            { map_onFunction := fun _ _ => rfl, map_onRelation := fun _ _ => rfl }
          exact (@LHom.onTheory_model L₁ (L₁.sum L₂) ℚ st₁ stSum LHom.sumInl hE _).mpr inferInstance
        · have hE : @LHom.IsExpansionOn L₂ (L₁.sum L₂) LHom.sumInr ℚ st₂ stSum :=
            { map_onFunction := fun _ _ => rfl, map_onRelation := fun _ _ => rfl }
          exact (@LHom.onTheory_model L₂ (L₁.sum L₂) ℚ st₂ stSum LHom.sumInr hE _).mpr inferInstance
      exact @mem_theoryCSP_of_model (L₁.sum L₂) _ ℚ inferInstance stSum hMod F hWF σ hσ
    · intro hmem
      obtain ⟨M, hne, hstM, hMT, σ, hσ⟩ := exists_model_of_mem_theoryCSP hmem
      have hM1 : @Theory.Model L₁ M (leftReduct L₁ L₂ M) (L₁.completeTheory ℚ) := by
        have : @LHom.IsExpansionOn L₁ (L₁.sum L₂) LHom.sumInl M (leftReduct L₁ L₂ M) _ :=
          LHom.isExpansionOn_reduct LHom.sumInl M
        exact (@LHom.onTheory_model L₁ (L₁.sum L₂) M (leftReduct L₁ L₂ M) _ LHom.sumInl _ _).mp
          (Theory.model_union_iff.mp hMT).1
      have hM2 : @Theory.Model L₂ M (rightReduct L₁ L₂ M) (L₂.completeTheory ℚ) := by
        have : @LHom.IsExpansionOn L₂ (L₁.sum L₂) LHom.sumInr M (rightReduct L₁ L₂ M) _ :=
          LHom.isExpansionOn_reduct LHom.sumInr M
        exact (@LHom.onTheory_model L₂ (L₁.sum L₂) M (rightReduct L₁ L₂ M) _ LHom.sumInr _ _).mp
          (Theory.model_union_iff.mp hMT).2
      refine ⟨hmem.1, fun _ => c₂, fun c hc => ?_⟩
      have hsat := hσ c hc
      rcases c with ⟨rel, sc⟩
      cases rel with
      | falsum => exact hsat
      | eq => exact ⟨hsat.1, rfl⟩
      | rel k r =>
        obtain ⟨hlen, hrel⟩ := hsat
        change sc.length = k at hlen
        refine ⟨hlen, ?_⟩
        cases r with
        | inl r =>
          let F1 : CSP (AtomSym L₁) ℕ := [⟨.rel k r, sc⟩]
          have hF1_sat : @InstanceSatisfied L₁ M (leftReduct L₁ L₂ M) σ F1 := by
            intro d hd; simp only [F1, List.mem_cons, List.not_mem_nil, or_false] at hd
            subst hd; exact ⟨hlen, hrel⟩
          have hM1_sent : @Sentence.Realize L₁ M (leftReduct L₁ L₂ M) (instanceSentence F1) :=
            (@realize_instanceSentence_iff L₁ M hne (leftReduct L₁ L₂ M) F1).mpr ⟨σ, hF1_sat⟩
          have hQ1_sent : ℚ ⊨ instanceSentence F1 := by
            by_contra hnot
            exact ((@Theory.model_iff L₁ M (leftReduct L₁ L₂ M) _).mp hM1
              (instanceSentence F1).not hnot) hM1_sent
          obtain ⟨τ, hτ⟩ := (realize_instanceSentence_iff F1).mp hQ1_sent
          have hτr := (hτ _ List.mem_cons_self).2
          exact (isStructurePolymorphism_iff_forall_rel (L := L₁)).mp hpol₁_c₂ r
            (fun _ => fun i : Fin k => τ (sc[i.1]'(hlen ▸ i.2))) (fun _ => hτr)
        | inr r =>
          let F2 : CSP (AtomSym L₂) ℕ := [⟨.rel k r, sc⟩]
          have hF2_sat : @InstanceSatisfied L₂ M (rightReduct L₁ L₂ M) σ F2 := by
            intro d hd; simp only [F2, List.mem_cons, List.not_mem_nil, or_false] at hd
            subst hd; exact ⟨hlen, hrel⟩
          have hM2_sent : @Sentence.Realize L₂ M (rightReduct L₁ L₂ M) (instanceSentence F2) :=
            (@realize_instanceSentence_iff L₂ M hne (rightReduct L₁ L₂ M) F2).mpr ⟨σ, hF2_sat⟩
          have hQ2_sent : ℚ ⊨ instanceSentence F2 := by
            by_contra hnot
            exact ((@Theory.model_iff L₂ M (rightReduct L₁ L₂ M) _).mp hM2
              (instanceSentence F2).not hnot) hM2_sent
          obtain ⟨τ, hτ⟩ := (realize_instanceSentence_iff F2).mp hQ2_sent
          have hτr := (hτ _ List.mem_cons_self).2
          exact (isStructurePolymorphism_iff_forall_rel (L := L₂)).mp hpol₂ r
            (fun _ => fun i : Fin k => τ (sc[i.1]'(hlen ▸ i.2))) (fun _ => hτr)
  let _ : Finite (AtomSym (L₁.sum L₂)) := finite_atomSym_sum
  rw [← hEq]
  exact @structureCSP_mem_P_of_hasConstantEndomorphism (L₁.sum L₂) _ encSum ℚ stSum hconstSum

private theorem theoryCSP_union_mem_P_of_both_ll {L₁ L₂ : Language.{0, 0}}
    [L₁.IsRelational] [L₂.IsRelational] [Finite (AtomSym L₁)] [Finite (AtomSym L₂)]
    [st₁ : Language.Structure L₁ ℚ] [st₂ : Language.Structure L₂ ℚ]
    [ht₁ : IsTemporalStructure L₁] [IsTemporalStructure L₂]
    (encSum : AtomSym (L₁.sum L₂) ↪ List Bool)
    (h1 : IsStructurePolymorphism L₁ opLl ∨ IsStructurePolymorphism L₁ (dualOp opLl))
    (h2 : IsStructurePolymorphism L₂ opLl ∨ IsStructurePolymorphism L₂ (dualOp opLl)) :
    TheoryCSP (L₁.sum L₂) (unionOfTheories (L₁.completeTheory ℚ) (L₂.completeTheory ℚ)) ∈
      P (encCSP encSum encNat) := by
  let _ : (AddNeLang L₁).IsRelational := addNeIsRelational L₁
  let _ : (AddNeLang L₂).IsRelational := addNeIsRelational L₂
  let _ : (AddNeLang L₁).Structure ℚ := addNeStructure L₁
  let _ : (AddNeLang L₂).Structure ℚ := addNeStructure L₂
  let _ : IsTemporalStructure (AddNeLang L₁) := isTemporalStructure_addNe L₁
  let _ : IsTemporalStructure (AddNeLang L₂) := isTemporalStructure_addNe L₂
  let _ : Finite (AtomSym (AddNeLang L₁)) := finite_atomSym_addNe
  let _ : Finite (AtomSym (AddNeLang L₂)) := finite_atomSym_addNe
  let _ : Finite (AtomSym ((AddNeLang L₁).sum (AddNeLang L₂))) := finite_atomSym_sum
  have hinj_dll : Function.Injective (dualOp opLl) := fun a b hab => by
    have h := injective_opLl (neg_inj.mp hab)
    ext j; exact neg_inj.mp (congrFun h j)
  have haux : ∀ {L : Language.{0, 0}} [L.IsRelational] [Finite (AtomSym L)] [L.Structure ℚ]
      [IsTemporalStructure L]
      (hl : IsStructurePolymorphism L opLl ∨ IsStructurePolymorphism L (dualOp opLl)),
      TheoryCSP (AddNeLang L) (@Language.completeTheory (AddNeLang L) ℚ (addNeStructure L)) ∈
        P (encCSP (@finEnc (AtomSym (AddNeLang L)) finite_atomSym_addNe) encNat) ∧
      IsDiseqIndependent (AddNeLang L)
        (@Language.completeTheory (AddNeLang L) ℚ (addNeStructure L)) := by
    intro L _ _ _ _ hl
    let _ : (AddNeLang L).IsRelational := addNeIsRelational L
    let _ : (AddNeLang L).Structure ℚ := addNeStructure L
    let _ : IsTemporalStructure (AddNeLang L) := isTemporalStructure_addNe L
    let _ : Finite (AtomSym (AddNeLang L)) := finite_atomSym_addNe
    rcases hl with hll | hdll
    · have hpol : @IsStructurePolymorphism (AddNeLang L) ℚ (addNeStructure L) 2 opLl := by
        rw [@isStructurePolymorphism_iff_forall_rel (AddNeLang L) _ ℚ (addNeStructure L)]
        intro k r; cases r with
        | old r => exact (isStructurePolymorphism_iff_forall_rel (L := L)).mp hll r
        | ne => exact isPolymorphism_relNe_of_injective injective_opLl
      refine ⟨?_, isDiseqIndependent_of_hasBinaryInjectivePolymorphism ⟨opLl, injective_opLl, hpol⟩⟩
      rw [← structureCSP_eq_theoryCSP_completeTheory]
      exact temporal_csp_mem_P_of_canonical_polymorphism (AddNeLang L) _
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpol)))))
    · have hpol : @IsStructurePolymorphism (AddNeLang L) ℚ (addNeStructure L) 2 (dualOp opLl) := by
        rw [@isStructurePolymorphism_iff_forall_rel (AddNeLang L) _ ℚ (addNeStructure L)]
        intro k r; cases r with
        | old r => exact (isStructurePolymorphism_iff_forall_rel (L := L)).mp hdll r
        | ne => exact isPolymorphism_relNe_of_injective hinj_dll
      refine ⟨?_,
        isDiseqIndependent_of_hasBinaryInjectivePolymorphism ⟨dualOp opLl, hinj_dll, hpol⟩⟩
      rw [← structureCSP_eq_theoryCSP_completeTheory]
      exact temporal_csp_mem_P_of_canonical_polymorphism (AddNeLang L) _
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hpol))))))))
  obtain ⟨hP₁, hind₁⟩ := haux h1
  obtain ⟨hP₂, hind₂⟩ := haux h2
  have hPNe : TheoryCSP ((AddNeLang L₁).sum (AddNeLang L₂))
      (unionOfTheories ((AddNeLang L₁).completeTheory ℚ) ((AddNeLang L₂).completeTheory ℚ)) ∈
      P (encCSP (finEnc (α := AtomSym ((AddNeLang L₁).sum (AddNeLang L₂)))) encNat) :=
    theoryCSP_union_mem_P _ _ _ (areCardinalityCompatible_completeTheory_of_equiv (Equiv.refl ℚ))
      hP₁ hP₂ hind₁ hind₂ hasEPDefOfNe_addNe hasEPDefOfNe_addNe
  exact (polyTimeReducible_embedAddNe L₁ L₂ encSum _).mem_P hPNe

/-- Helper for the NP-hardness branch of Theorem 1.1 assuming `(L₁, ℚ)` pp-defines `<₁`, neither
`(L₁, ℚ)` nor `(L₂, ℚ)` is preserved by all permutations, and at least one fails
`opLl ∨ dualOp opLl`. -/
private theorem npHard_of_ppDef_lt_left {L₁ L₂ : Language.{0, 0}}
    [L₁.IsRelational] [L₂.IsRelational] [Finite (AtomSym L₁)] [Finite (AtomSym L₂)]
    [st₁ : Language.Structure L₁ ℚ] [st₂ : Language.Structure L₂ ℚ]
    [ht₁ : IsTemporalStructure L₁] [ht₂ : IsTemporalStructure L₂]
    (encSum : AtomSym (L₁.sum L₂) ↪ List Bool)
    (hlt₁ : IsPPDefinable L₁ ℚ relLt)
    (hnperm₂ : ¬IsPreservedByAllPermutations L₂ ℚ)
    (hnll : ¬((IsStructurePolymorphism L₁ opLl ∨ IsStructurePolymorphism L₁ (dualOp opLl)) ∧
              (IsStructurePolymorphism L₂ opLl ∨ IsStructurePolymorphism L₂ (dualOp opLl)))) :
    NPHard (encCSP encSum encNat)
      (TheoryCSP (L₁.sum L₂)
        (unionOfTheories (L₁.completeTheory ℚ) (L₂.completeTheory ℚ))) := by
  classical
  let _ : Finite (AtomSym (L₁.sum L₂)) := finite_atomSym_sum
  let _ : Countable (Σ l, L₁.Relations l) := countable_rels_of_finite_atomSym
  let _ : Countable (Σ l, L₂.Relations l) := countable_rels_of_finite_atomSym
  have hcat₁ := IsTemporalStructure.isOmegaCategorical L₁
  have hcat₂ := IsTemporalStructure.isOmegaCategorical L₂
  have hna₁ := IsTemporalStructure.hasNoAlgebraicity L₁
  have hna₂ := IsTemporalStructure.hasNoAlgebraicity L₂
  obtain ⟨B, stB, hgc⟩ :=
    (exists_isGenericCombination_iff (L₁ := L₁) (L₂ := L₂) ℚ ℚ hcat₁ hcat₂).mpr
      (Or.inl ⟨hna₁, hna₂⟩)
  let _ : Nonempty B := hgc.nonempty
  let _ : L₁.Structure B := leftReduct L₁ L₂ B
  let _ : L₂.Structure B := rightReduct L₁ L₂ B
  obtain ⟨⟨e₁⟩, ⟨e₂⟩⟩ := hgc.reduct_equivs hcat₁ hcat₂
  have hg₁_lt : ∀ (g : @Language.Equiv L₁ B B (leftReduct L₁ L₂ B) (leftReduct L₁ L₂ B)),
      ∀ a b : B, e₁ a < e₁ b → e₁ (g a) < e₁ (g b) := fun g a b hab => by
    let gQ : ℚ ≃[L₁] ℚ := (e₁.comp g).comp e₁.symm
    have hpol := hlt₁.isPolymorphism le_rfl (isStructurePolymorphism_of_equiv gQ)
    simpa [gQ, mem_relLt_iff] using hpol (fun _ => ![e₁ a, e₁ b]) (fun _ => hab)
  -- Reduce both outcomes of `exists_ppDef_lt_or_ne_in_genericCombination` to having `<₂` in `B`
  have hfrom_lt2 :
      IsPPDefinable (L₁.sum L₂) B {p : Fin 2 → B | e₂ (p 0) < e₂ (p 1)} →
      (∀ g : ℚ ≃[L₂] ℚ, ∀ a b : ℚ, a < b → g a < g b) →
      NPHard (encCSP encSum encNat)
        (TheoryCSP (L₁.sum L₂)
          (unionOfTheories (L₁.completeTheory ℚ) (L₂.completeTheory ℚ))) := by
    intro hlt₂_B hg₂_lt_Q
    have hg₂_lt : ∀ (g : @Language.Equiv L₂ B B (rightReduct L₁ L₂ B) (rightReduct L₁ L₂ B)),
        ∀ a b : B, e₂ a < e₂ b → e₂ (g a) < e₂ (g b) := fun g a b hab => by
      have h := hg₂_lt_Q ((e₂.comp g).comp e₂.symm) (e₂ a) (e₂ b) hab
      simpa using h
    let _ : (AddLtLang L₁).IsRelational := addLtIsRelational L₁
    let _ : (AddLtLang L₂).IsRelational := addLtIsRelational L₂
    let _ : (AddLtLang L₁).Structure ℚ := addLtStructure L₁
    let _ : (AddLtLang L₂).Structure ℚ := addLtStructure L₂
    let _ : Finite (AtomSym (AddLtLang L₁)) := finite_atomSym_addLt
    let _ : Finite (AtomSym (AddLtLang L₂)) := finite_atomSym_addLt
    have hexp₁' : IsFOExpansionOfRatLt (AddLtLang L₁) := isFOExpansionOfRatLt_addLt L₁
    have hexp₂' : IsFOExpansionOfRatLt (AddLtLang L₂) := isFOExpansionOfRatLt_addLt L₂
    let _ : IsTemporalStructure (AddLtLang L₁) := hexp₁'.1
    let _ : IsTemporalStructure (AddLtLang L₂) := hexp₂'.1
    have hlt₁_B : IsPPDefinable (L₁.sum L₂) B {p : Fin 2 → B | e₁ (p 0) < e₁ (p 1)} :=
      isPPDefinable_liftLeft e₁ hlt₁
    have hred₁' : PolyTimeReducible (encCSP (finEnc (α := AtomSym (AddLtLang L₁))) encNat)
        (encCSP encSum encNat) (StructureCSP (AddLtLang L₁) ℚ)
        (TheoryCSP (L₁.sum L₂) (unionOfTheories (L₁.completeTheory ℚ) (L₂.completeTheory ℚ))) := by
      rw [← structureCSP_genericCombination_eq_union hcat₁ hcat₂ hgc]
      refine polyTimeReducible_structureCSP_of_ppDef_transport e₁.toEquiv (fun {k} r => ?_) _ _
      cases r with
      | old r =>
        have h := IsPPDefinable.rel (L := L₁.sum L₂) (M := B) (Sum.inl r) (id : Fin k → Fin k)
        convert h using 1; ext x; exact e₁.map_rel' r x
      | lt => exact hlt₁_B
    have hred₂' : PolyTimeReducible (encCSP (finEnc (α := AtomSym (AddLtLang L₂))) encNat)
        (encCSP encSum encNat) (StructureCSP (AddLtLang L₂) ℚ)
        (TheoryCSP (L₁.sum L₂) (unionOfTheories (L₁.completeTheory ℚ) (L₂.completeTheory ℚ))) := by
      rw [← structureCSP_genericCombination_eq_union hcat₁ hcat₂ hgc]
      refine polyTimeReducible_structureCSP_of_ppDef_transport e₂.toEquiv (fun {k} r => ?_) _ _
      cases r with
      | old r =>
        have h := IsPPDefinable.rel (L := L₁.sum L₂) (M := B) (Sum.inr r) (id : Fin k → Fin k)
        convert h using 1; ext x; exact e₂.map_rel' r x
      | lt => exact hlt₂_B
    by_cases hcan₁ : IsStructurePolymorphism (AddLtLang L₁) opMin ∨
        IsStructurePolymorphism (AddLtLang L₁) opMi ∨
        IsStructurePolymorphism (AddLtLang L₁) opMx ∨
        IsStructurePolymorphism (AddLtLang L₁) opLl ∨
        IsStructurePolymorphism (AddLtLang L₁) (dualOp opMin) ∨
        IsStructurePolymorphism (AddLtLang L₁) (dualOp opMi) ∨
        IsStructurePolymorphism (AddLtLang L₁) (dualOp opMx) ∨
        IsStructurePolymorphism (AddLtLang L₁) (dualOp opLl)
    · by_cases hcan₂ : IsStructurePolymorphism (AddLtLang L₂) opMin ∨
          IsStructurePolymorphism (AddLtLang L₂) opMi ∨
          IsStructurePolymorphism (AddLtLang L₂) opMx ∨
          IsStructurePolymorphism (AddLtLang L₂) opLl ∨
          IsStructurePolymorphism (AddLtLang L₂) (dualOp opMin) ∨
          IsStructurePolymorphism (AddLtLang L₂) (dualOp opMi) ∨
          IsStructurePolymorphism (AddLtLang L₂) (dualOp opMx) ∨
          IsStructurePolymorphism (AddLtLang L₂) (dualOp opLl)
      · have hpol_old : ∀ {L : Language.{0, 0}} [L.IsRelational] [L.Structure ℚ]
            {f : (Fin 2 → ℚ) → ℚ},
            @IsStructurePolymorphism (AddLtLang L) ℚ (addLtStructure L) 2 f →
            IsStructurePolymorphism L f := fun {L} _ _ {f} hf => by
          let _ : (AddLtLang L).IsRelational := addLtIsRelational L
          rw [isStructurePolymorphism_iff_forall_rel (L := L)]
          intro k r
          exact (@isStructurePolymorphism_iff_forall_rel (AddLtLang L) _ ℚ
            (addLtStructure L) 2 f).mp hf (.old r)
        have hlift_addLt₁ : ∀ {k : ℕ} {R : Set (Fin k → ℚ)},
            IsPPDefinable (AddLtLang L₁) ℚ R →
            IsPPDefinable (L₁.sum L₂) B {x : Fin k → B | e₁ ∘ x ∈ R} := by
          intro k R hR
          let stB1' : (AddLtLang L₁).Structure B :=
            { funMap := fun {_} f => Empty.elim f
              RelMap := fun {m} r x => @Structure.RelMap (AddLtLang L₁) ℚ (addLtStructure L₁) m r
                (e₁ ∘ x) }
          have hR_B : @IsPPDefinable (AddLtLang L₁) B stB1' (Fin k) {x | e₁ ∘ x ∈ R} := by
            obtain ⟨φ, hφ⟩ := hR
            refine ⟨φ, ?_⟩
            ext x; simp only [Set.mem_ofPred_eq, hφ, PPFormula.realize_iff]
            constructor
            · rintro ⟨w, hw⟩
              refine ⟨e₁.symm ∘ w, fun a ha => ?_⟩
              have ha' := hw a ha
              have helim : e₁ ∘ Sum.elim x (e₁.symm ∘ w) = Sum.elim (e₁ ∘ x) w := by
                ext (i | j) <;> simp
              cases a with
              | falsum => exact ha'
              | varEq u v =>
                change Sum.elim x (e₁.symm ∘ w) u = Sum.elim x (e₁.symm ∘ w) v
                exact e₁.toEquiv.injective (by
                  simpa [Function.comp_apply] using
                    (congrFun helim u).trans (ha'.trans (congrFun helim v).symm))
              | rel r xs =>
                change @Structure.RelMap (AddLtLang L₁) ℚ (addLtStructure L₁) _ r
                  (e₁ ∘ Sum.elim x (e₁.symm ∘ w) ∘ xs)
                have hc : e₁ ∘ Sum.elim x (e₁.symm ∘ w) ∘ xs = Sum.elim (e₁ ∘ x) w ∘ xs := by
                  ext i; exact congrFun helim (xs i)
                exact hc.symm ▸ ha'
            · rintro ⟨y, hy⟩
              refine ⟨e₁ ∘ y, fun a ha => ?_⟩
              have ha' := hy a ha
              have helim : e₁ ∘ Sum.elim x y = Sum.elim (e₁ ∘ x) (e₁ ∘ y) := by
                ext (i | j) <;> rfl
              cases a with
              | falsum => exact ha'
              | varEq u v =>
                change Sum.elim (e₁ ∘ x) (e₁ ∘ y) u = Sum.elim (e₁ ∘ x) (e₁ ∘ y) v
                exact (congrFun helim u).symm.trans ((congrArg e₁ ha').trans (congrFun helim v))
              | rel r xs =>
                rw [PPAtom.realize_rel] at ha' ⊢
                have hc : Sum.elim (e₁ ∘ x) (e₁ ∘ y) ∘ xs = e₁ ∘ Sum.elim x y ∘ xs := by
                  ext i; exact (congrFun helim (xs i)).symm
                exact hc.symm ▸ ha'
          refine @isPPDefinable_of_isPPDefinable_in_ppDef (AddLtLang L₁) (L₁.sum L₂) B stB1' stB
            (fun {m} r => ?_) (Fin k) _ hR_B
          cases r with
          | old r =>
            have h := IsPPDefinable.rel (L := L₁.sum L₂) (M := B) (Sum.inl r) (id : Fin m → Fin m)
            convert h using 1; ext x; exact e₁.map_rel' r x
          | lt => exact hlt₁_B
        have hlift_addLt₂ : ∀ {k : ℕ} {R : Set (Fin k → ℚ)},
            IsPPDefinable (AddLtLang L₂) ℚ R →
            IsPPDefinable (L₁.sum L₂) B {x : Fin k → B | e₂ ∘ x ∈ R} := by
          intro k R hR
          let stB2' : (AddLtLang L₂).Structure B :=
            { funMap := fun {_} f => Empty.elim f
              RelMap := fun {m} r x => @Structure.RelMap (AddLtLang L₂) ℚ (addLtStructure L₂) m r
                (e₂ ∘ x) }
          have hR_B : @IsPPDefinable (AddLtLang L₂) B stB2' (Fin k) {x | e₂ ∘ x ∈ R} := by
            obtain ⟨φ, hφ⟩ := hR
            refine ⟨φ, ?_⟩
            ext x; simp only [Set.mem_ofPred_eq, hφ, PPFormula.realize_iff]
            constructor
            · rintro ⟨w, hw⟩
              refine ⟨e₂.symm ∘ w, fun a ha => ?_⟩
              have ha' := hw a ha
              have helim : e₂ ∘ Sum.elim x (e₂.symm ∘ w) = Sum.elim (e₂ ∘ x) w := by
                ext (i | j) <;> simp
              cases a with
              | falsum => exact ha'
              | varEq u v =>
                change Sum.elim x (e₂.symm ∘ w) u = Sum.elim x (e₂.symm ∘ w) v
                exact e₂.toEquiv.injective (by
                  simpa [Function.comp_apply] using
                    (congrFun helim u).trans (ha'.trans (congrFun helim v).symm))
              | rel r xs =>
                change @Structure.RelMap (AddLtLang L₂) ℚ (addLtStructure L₂) _ r
                  (e₂ ∘ Sum.elim x (e₂.symm ∘ w) ∘ xs)
                have hc : e₂ ∘ Sum.elim x (e₂.symm ∘ w) ∘ xs = Sum.elim (e₂ ∘ x) w ∘ xs := by
                  ext i; exact congrFun helim (xs i)
                exact hc.symm ▸ ha'
            · rintro ⟨y, hy⟩
              refine ⟨e₂ ∘ y, fun a ha => ?_⟩
              have ha' := hy a ha
              have helim : e₂ ∘ Sum.elim x y = Sum.elim (e₂ ∘ x) (e₂ ∘ y) := by
                ext (i | j) <;> rfl
              cases a with
              | falsum => exact ha'
              | varEq u v =>
                change Sum.elim (e₂ ∘ x) (e₂ ∘ y) u = Sum.elim (e₂ ∘ x) (e₂ ∘ y) v
                exact (congrFun helim u).symm.trans ((congrArg e₂ ha').trans (congrFun helim v))
              | rel r xs =>
                rw [PPAtom.realize_rel] at ha' ⊢
                have hc : Sum.elim (e₂ ∘ x) (e₂ ∘ y) ∘ xs = e₂ ∘ Sum.elim x y ∘ xs := by
                  ext i; exact (congrFun helim (xs i)).symm
                exact hc.symm ▸ ha'
          refine @isPPDefinable_of_isPPDefinable_in_ppDef (AddLtLang L₂) (L₁.sum L₂) B stB2' stB
            (fun {m} r => ?_) (Fin k) _ hR_B
          cases r with
          | old r =>
            have h := IsPPDefinable.rel (L := L₁.sum L₂) (M := B) (Sum.inr r) (id : Fin m → Fin m)
            convert h using 1; ext x; exact e₂.map_rel' r x
          | lt => exact hlt₂_B
        let _ : Finite (AtomSym (RatLtJLang.sum RatLtLang)) := finite_atomSym_sum
        let encJ : AtomSym (RatLtJLang.sum RatLtLang) ↪ List Bool := finEnc
        by_cases hll1 : IsStructurePolymorphism L₁ opLl ∨ IsStructurePolymorphism L₁ (dualOp opLl)
        · have hnot2 : ¬IsStructurePolymorphism (AddLtLang L₂) opLl ∧
              ¬IsStructurePolymorphism (AddLtLang L₂) (dualOp opLl) :=
            ⟨fun h => hnll ⟨hll1, Or.inl (hpol_old h)⟩,
             fun h => hnll ⟨hll1, Or.inr (hpol_old h)⟩⟩
          have hJ2 := isPPDefinable_relJ_or_dualRelJ_of_canon_not_ll hexp₂' hcan₂ hnot2.1 hnot2.2
          -- Swap `L₁` and `L₂` via `polyTimeReducible_swapSum`
          let _ : Finite (AtomSym (L₂.sum L₁)) := finite_atomSym_sum
          let encSwap : AtomSym (L₂.sum L₁) ↪ List Bool := finEnc
          have hredSwap := polyTimeReducible_swapSum encSwap encSum
            (L₁.completeTheory ℚ) (L₂.completeTheory ℚ)
          let stBSwap : (L₂.sum L₁).Structure B :=
            @PaperLib.ModelTheory.sumStructure L₂ L₁ B (rightReduct L₁ L₂ B) (leftReduct L₁ L₂ B)
          have hgcSwap : @IsGenericCombination L₂ L₁ ℚ st₂ ℚ st₁ B stBSwap :=
            { countable := hgc.countable
              nonempty := hgc.nonempty
              models_left := hgc.models_right
              models_right := hgc.models_left
              orbit_inter_nonempty := fun k a b ha hb => by
                rw [Set.inter_comm]; exact hgc.orbit_inter_nonempty k b a hb ha
              orbit_inter_eq := fun k a ha => by
                have horb := hgc.orbit_inter_eq k a ha
                rw [Set.inter_comm]
                change autOrbit L₁ a ∩ autOrbit L₂ a = _
                rw [horb]
                ext t; constructor
                · rintro ⟨g, rfl⟩
                  exact ⟨{ toEquiv := g.toEquiv, map_fun' := fun f => isEmptyElim f
                           map_rel' := fun r xs => by
                             cases r with
                             | inl r => exact g.map_rel' (.inr r) xs
                             | inr r => exact g.map_rel' (.inl r) xs }, rfl⟩
                · rintro ⟨g, rfl⟩
                  exact ⟨{ toEquiv := g.toEquiv, map_fun' := fun f => isEmptyElim f
                           map_rel' := fun r xs => by
                             cases r with
                             | inl r => exact g.map_rel' (.inr r) xs
                             | inr r => exact g.map_rel' (.inl r) xs }, rfl⟩ }
          have hlift_swap : ∀ {k : ℕ} {R : Set (Fin k → B)},
              IsPPDefinable (L₁.sum L₂) B R →
              @IsPPDefinable (L₂.sum L₁) B stBSwap (Fin k) R := by
            intro k R ⟨φ, hφ⟩
            let sw : PPAtom (L₁.sum L₂) (Fin k ⊕ Fin φ.numQuant) →
                PPAtom (L₂.sum L₁) (Fin k ⊕ Fin φ.numQuant)
              | .falsum => .falsum
              | .varEq u v => .varEq u v
              | .rel (.inl r) xs => .rel (.inr r) xs
              | .rel (.inr r) xs => .rel (.inl r) xs
            refine ⟨⟨φ.numQuant, φ.atoms.map sw⟩, ?_⟩
            ext x; simp only [hφ, Set.mem_ofPred_eq, PPFormula.realize_iff, List.mem_map]
            refine exists_congr fun w => ⟨fun h a ha => ?_, fun h a ha => ?_⟩
            · rcases ha with ⟨a₀, ha₀, rfl⟩
              have h0 := h a₀ ha₀
              cases a₀ with
              | falsum => exact h0 | varEq _ _ => exact h0 | rel r xs => cases r <;> exact h0
            · have h0 := h _ ⟨a, ha, rfl⟩
              cases a with
              | falsum => exact h0 | varEq _ _ => exact h0 | rel r xs => cases r <;> exact h0
          rcases hJ2 with hJ2 | hDJ2
          · have hred := @polyTimeReducible_ratLtJ_ratLt_of_ppDef L₂ L₁ _ _ _ _ st₂ st₁ ht₂ ht₁
              B stBSwap hgcSwap e₂.toEquiv e₁.toEquiv hg₂_lt hg₁_lt
              (hlift_swap hlt₂_B) (hlift_swap (hlift_addLt₂ hJ2)) (hlift_swap hlt₁_B) encJ encSwap
            exact (witness_thm_JPreventCrossesHard encJ).trans (hred.trans hredSwap)
          · let f₂neg : B ≃ ℚ := e₂.toEquiv.trans (Equiv.neg ℚ)
            have hf₂neg_inv : ∀ (g : @Language.Equiv L₂ B B (rightReduct L₁ L₂ B)
                (rightReduct L₁ L₂ B)), ∀ a b : B, f₂neg a < f₂neg b → f₂neg (g a) < f₂neg (g b) :=
              fun g a b hab => neg_lt_neg (hg₂_lt g b a (neg_lt_neg_iff.mp hab))
            have hlt₂_neg : IsPPDefinable (L₁.sum L₂) B
                {p : Fin 2 → B | f₂neg (p 0) < f₂neg (p 1)} := by
              have h := hlt₂_B.preimage_comp (![1, 0] : Fin 2 → Fin 2)
              have hset : {p : Fin 2 → B | f₂neg (p 0) < f₂neg (p 1)} =
                  {w : Fin 2 → B | w ∘ (![1, 0] : Fin 2 → Fin 2) ∈
                    {p : Fin 2 → B | e₂ (p 0) < e₂ (p 1)}} := by
                ext p; simp only [Set.mem_ofPred_eq, f₂neg, Equiv.trans_apply, Equiv.neg_apply,
                  neg_lt_neg_iff, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
                rfl
              rw [hset]; exact h
            have hJ₂_neg : IsPPDefinable (L₁.sum L₂) B {x : Fin 3 → B | f₂neg ∘ x ∈ relJ} := by
              have h := hlift_addLt₂ hDJ2
              convert h using 1; ext x; rfl
            have hred := @polyTimeReducible_ratLtJ_ratLt_of_ppDef L₂ L₁ _ _ _ _ st₂ st₁ ht₂ ht₁
              B stBSwap hgcSwap f₂neg e₁.toEquiv hf₂neg_inv hg₁_lt
              (hlift_swap hlt₂_neg) (hlift_swap hJ₂_neg) (hlift_swap hlt₁_B) encJ encSwap
            exact (witness_thm_JPreventCrossesHard encJ).trans (hred.trans hredSwap)
        · have hnot1 : ¬IsStructurePolymorphism (AddLtLang L₁) opLl ∧
              ¬IsStructurePolymorphism (AddLtLang L₁) (dualOp opLl) :=
            ⟨fun h => hll1 (Or.inl (hpol_old h)), fun h => hll1 (Or.inr (hpol_old h))⟩
          have hJ1 := isPPDefinable_relJ_or_dualRelJ_of_canon_not_ll hexp₁' hcan₁ hnot1.1 hnot1.2
          rcases hJ1 with hJ1 | hDJ1
          · have hred := polyTimeReducible_ratLtJ_ratLt_of_ppDef L₁ L₂ hgc e₁.toEquiv e₂.toEquiv
              hg₁_lt hg₂_lt hlt₁_B (hlift_addLt₁ hJ1) hlt₂_B encJ encSum
            exact (witness_thm_JPreventCrossesHard encJ).trans hred
          · let f₁neg : B ≃ ℚ := e₁.toEquiv.trans (Equiv.neg ℚ)
            have hf₁neg_inv : ∀ (g : @Language.Equiv L₁ B B (leftReduct L₁ L₂ B)
                (leftReduct L₁ L₂ B)), ∀ a b : B, f₁neg a < f₁neg b → f₁neg (g a) < f₁neg (g b) :=
              fun g a b hab => neg_lt_neg (hg₁_lt g b a (neg_lt_neg_iff.mp hab))
            have hlt₁_neg : IsPPDefinable (L₁.sum L₂) B
                {p : Fin 2 → B | f₁neg (p 0) < f₁neg (p 1)} := by
              have h := hlt₁_B.preimage_comp (![1, 0] : Fin 2 → Fin 2)
              have hset : {p : Fin 2 → B | f₁neg (p 0) < f₁neg (p 1)} =
                  {w : Fin 2 → B | w ∘ (![1, 0] : Fin 2 → Fin 2) ∈
                    {p : Fin 2 → B | e₁ (p 0) < e₁ (p 1)}} := by
                ext p; simp only [Set.mem_ofPred_eq, f₁neg, Equiv.trans_apply, Equiv.neg_apply,
                  neg_lt_neg_iff, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
                rfl
              rw [hset]; exact h
            have hJ₁_neg : IsPPDefinable (L₁.sum L₂) B {x : Fin 3 → B | f₁neg ∘ x ∈ relJ} := by
              have h := hlift_addLt₁ hDJ1
              convert h using 1; ext x; rfl
            have hred := polyTimeReducible_ratLtJ_ratLt_of_ppDef L₁ L₂ hgc f₁neg e₂.toEquiv
              hf₁neg_inv hg₂_lt hlt₁_neg hJ₁_neg hlt₂_B encJ encSum
            exact (witness_thm_JPreventCrossesHard encJ).trans hred
      · push Not at hcan₂
        have hhard₂' := (temporal_csp_npComplete_of_not_canonical_polymorphism
          (AddLtLang L₂) (finEnc (α := AtomSym (AddLtLang L₂)))
          not_hasConstantEndomorphism_addLt
          hcan₂.1 hcan₂.2.1 hcan₂.2.2.1 hcan₂.2.2.2.1
          hcan₂.2.2.2.2.1 hcan₂.2.2.2.2.2.1 hcan₂.2.2.2.2.2.2.1 hcan₂.2.2.2.2.2.2.2).2
        exact hhard₂'.trans hred₂'
    · push Not at hcan₁
      have hhard₁' := (temporal_csp_npComplete_of_not_canonical_polymorphism
        (AddLtLang L₁) (finEnc (α := AtomSym (AddLtLang L₁)))
        not_hasConstantEndomorphism_addLt
        hcan₁.1 hcan₁.2.1 hcan₁.2.2.1 hcan₁.2.2.2.1
        hcan₁.2.2.2.2.1 hcan₁.2.2.2.2.2.1 hcan₁.2.2.2.2.2.2.1 hcan₁.2.2.2.2.2.2.2).2
      exact hhard₁'.trans hred₁'
  -- Apply the four-gadget lemma
  rcases exists_ppDef_lt_or_ne_in_genericCombination L₁ L₂ hgc e₁ e₂ hlt₁ hnperm₂ with
      ⟨hlt₂_B, hg₂_lt⟩ | hne_B
  · exact hfrom_lt2 hlt₂_B hg₂_lt
  · let _ : (AddNeLang L₂).IsRelational := addNeIsRelational L₂
    let _ : (AddNeLang L₂).Structure ℚ := addNeStructure L₂
    let _ : IsTemporalStructure (AddNeLang L₂) := isTemporalStructure_addNe L₂
    let _ : Finite (AtomSym (AddNeLang L₂)) := finite_atomSym_addNe
    rcases temporal_endomorphism_classification (AddNeLang L₂) with
        hconst | hlt₂_ne | hcycl | hbetw | hsep | hperm
    · exact absurd hconst not_hasConstantEndomorphism_addNe
    · have hlt₂_B : IsPPDefinable (L₁.sum L₂) B {p : Fin 2 → B | e₂ (p 0) < e₂ (p 1)} := by
        let stB2Ne : (AddNeLang L₂).Structure B :=
          { funMap := fun {_} f => Empty.elim f
            RelMap := fun {k} r x => @Structure.RelMap (AddNeLang L₂) ℚ (addNeStructure L₂) k r
              (e₂ ∘ x) }
        have hlt_BNe : @IsPPDefinable (AddNeLang L₂) B stB2Ne (Fin 2)
            {p | e₂ (p 0) < e₂ (p 1)} := by
          obtain ⟨φ, hφ⟩ := hlt₂_ne
          refine ⟨φ, ?_⟩
          ext x
          have hmem : e₂ (x 0) < e₂ (x 1) ↔ e₂ ∘ x ∈ relLt := Iff.rfl
          rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hmem, hφ]
          simp only [Set.mem_ofPred_eq, PPFormula.realize_iff]
          constructor
          · rintro ⟨w, hw⟩
            refine ⟨e₂.symm ∘ w, fun a ha => ?_⟩
            have ha' := hw a ha
            have helim : e₂ ∘ Sum.elim x (e₂.symm ∘ w) = Sum.elim (e₂ ∘ x) w := by
              ext (i | j) <;> simp
            cases a with
            | falsum => exact ha'
            | varEq u v =>
              change Sum.elim x (e₂.symm ∘ w) u = Sum.elim x (e₂.symm ∘ w) v
              exact e₂.toEquiv.injective (by
                simpa [Function.comp_apply] using
                  (congrFun helim u).trans (ha'.trans (congrFun helim v).symm))
            | rel r xs =>
              change @Structure.RelMap (AddNeLang L₂) ℚ (addNeStructure L₂) _ r
                (e₂ ∘ Sum.elim x (e₂.symm ∘ w) ∘ xs)
              have hc : e₂ ∘ Sum.elim x (e₂.symm ∘ w) ∘ xs = Sum.elim (e₂ ∘ x) w ∘ xs := by
                ext i; exact congrFun helim (xs i)
              exact hc.symm ▸ ha'
          · rintro ⟨y, hy⟩
            refine ⟨e₂ ∘ y, fun a ha => ?_⟩
            have ha' := hy a ha
            have helim : e₂ ∘ Sum.elim x y = Sum.elim (e₂ ∘ x) (e₂ ∘ y) := by
              ext (i | j) <;> rfl
            cases a with
            | falsum => exact ha'
            | varEq u v =>
              change Sum.elim (e₂ ∘ x) (e₂ ∘ y) u = Sum.elim (e₂ ∘ x) (e₂ ∘ y) v
              exact (congrFun helim u).symm.trans ((congrArg e₂ ha').trans (congrFun helim v))
            | rel r xs =>
              rw [PPAtom.realize_rel] at ha' ⊢
              have hc : Sum.elim (e₂ ∘ x) (e₂ ∘ y) ∘ xs = e₂ ∘ Sum.elim x y ∘ xs := by
                ext i; exact (congrFun helim (xs i)).symm
              exact hc.symm ▸ ha'
        refine @isPPDefinable_of_isPPDefinable_in_ppDef (AddNeLang L₂) (L₁.sum L₂) B stB2Ne stB
          (fun {k} r => ?_) (Fin 2) _ hlt_BNe
        cases r with
        | old r =>
          have h := IsPPDefinable.rel (L := L₁.sum L₂) (M := B) (Sum.inr r) (id : Fin k → Fin k)
          convert h using 1; ext x; exact e₂.map_rel' r x
        | ne =>
          convert hne_B using 1; ext p; exact e₂.toEquiv.injective.ne_iff
      have hg₂_lt : ∀ g : ℚ ≃[L₂] ℚ, ∀ a b : ℚ, a < b → g a < g b := fun g a b hab => by
        let gNe : @Language.Equiv (AddNeLang L₂) ℚ ℚ (addNeStructure L₂) (addNeStructure L₂) :=
          { toEquiv := g.toEquiv, map_fun' := fun {_} f => Empty.elim f
            map_rel' := fun r xs => by
              cases r with
              | old r => exact g.map_rel' r xs
              | ne => exact g.toEquiv.injective.ne_iff }
        have hpol := hlt₂_ne.isPolymorphism le_rfl (isStructurePolymorphism_of_equiv gNe)
        exact hpol (fun _ => ![a, b]) (fun _ => hab)
      exact hfrom_lt2 hlt₂_B hg₂_lt
    · have hhard := npHard_of_ppDef_betw_cycl_sep (AddNeLang L₂)
        (finEnc (α := AtomSym (AddNeLang L₂))) (Or.inr (Or.inl hcycl))
      have hred : PolyTimeReducible (encCSP (finEnc (α := AtomSym (AddNeLang L₂))) encNat)
          (encCSP encSum encNat) (StructureCSP (AddNeLang L₂) ℚ)
          (TheoryCSP (L₁.sum L₂)
            (unionOfTheories (L₁.completeTheory ℚ) (L₂.completeTheory ℚ))) := by
        rw [← structureCSP_genericCombination_eq_union hcat₁ hcat₂ hgc]
        refine polyTimeReducible_structureCSP_of_ppDef_transport e₂.toEquiv (fun {k} r => ?_) _ _
        cases r with
        | old r =>
          have h := IsPPDefinable.rel (L := L₁.sum L₂) (M := B) (Sum.inr r) (id : Fin k → Fin k)
          convert h using 1; ext x; exact e₂.map_rel' r x
        | ne => convert hne_B using 1; ext p; exact e₂.toEquiv.injective.ne_iff
      exact hhard.trans hred
    · have hhard := npHard_of_ppDef_betw_cycl_sep (AddNeLang L₂)
        (finEnc (α := AtomSym (AddNeLang L₂))) (Or.inl hbetw)
      have hred : PolyTimeReducible (encCSP (finEnc (α := AtomSym (AddNeLang L₂))) encNat)
          (encCSP encSum encNat) (StructureCSP (AddNeLang L₂) ℚ)
          (TheoryCSP (L₁.sum L₂)
            (unionOfTheories (L₁.completeTheory ℚ) (L₂.completeTheory ℚ))) := by
        rw [← structureCSP_genericCombination_eq_union hcat₁ hcat₂ hgc]
        refine polyTimeReducible_structureCSP_of_ppDef_transport e₂.toEquiv (fun {k} r => ?_) _ _
        cases r with
        | old r =>
          have h := IsPPDefinable.rel (L := L₁.sum L₂) (M := B) (Sum.inr r) (id : Fin k → Fin k)
          convert h using 1; ext x; exact e₂.map_rel' r x
        | ne => convert hne_B using 1; ext p; exact e₂.toEquiv.injective.ne_iff
      exact hhard.trans hred
    · have hhard := npHard_of_ppDef_betw_cycl_sep (AddNeLang L₂)
        (finEnc (α := AtomSym (AddNeLang L₂))) (Or.inr (Or.inr hsep))
      have hred : PolyTimeReducible (encCSP (finEnc (α := AtomSym (AddNeLang L₂))) encNat)
          (encCSP encSum encNat) (StructureCSP (AddNeLang L₂) ℚ)
          (TheoryCSP (L₁.sum L₂)
            (unionOfTheories (L₁.completeTheory ℚ) (L₂.completeTheory ℚ))) := by
        rw [← structureCSP_genericCombination_eq_union hcat₁ hcat₂ hgc]
        refine polyTimeReducible_structureCSP_of_ppDef_transport e₂.toEquiv (fun {k} r => ?_) _ _
        cases r with
        | old r =>
          have h := IsPPDefinable.rel (L := L₁.sum L₂) (M := B) (Sum.inr r) (id : Fin k → Fin k)
          convert h using 1; ext x; exact e₂.map_rel' r x
        | ne => convert hne_B using 1; ext p; exact e₂.toEquiv.injective.ne_iff
      exact hhard.trans hred
    · exact absurd hperm (not_permInv_addNe hnperm₂)

/-- **Sharp tractability condition for Theorem 1.1 (`thm:dichotomyExpansionsQ`,
`LMCS-Revision.tex:336–348`, `1930–2040`).**
Replaces the refuted literal item (1) with the exact clone condition (`opLl ∨ dualOp opLl`) while
keeping items (2) and (3) verbatim. -/
@[expose] def TemporalCombinationTractable (L₁ L₂ : Language.{0, 0})
    [L₁.IsRelational] [L₂.IsRelational]
    [Language.Structure L₁ ℚ] [Language.Structure L₂ ℚ]
    (encSum : AtomSym (L₁.sum L₂) ↪ List Bool) : Prop :=
  ((IsStructurePolymorphism L₁ opLl ∨ IsStructurePolymorphism L₁ (dualOp opLl)) ∧
    (IsStructurePolymorphism L₂ opLl ∨ IsStructurePolymorphism L₂ (dualOp opLl))) ∨
  (HasConstantEndomorphism L₁ ℚ ∧ HasConstantEndomorphism L₂ ℚ) ∨
  (∃ (stB : (L₁.sum L₂).Structure ℚ),
    @IsTemporalStructure (L₁.sum L₂) inferInstance stB ∧
    @StructureCSP (L₁.sum L₂) ℚ stB =
      TheoryCSP (L₁.sum L₂) (unionOfTheories (L₁.completeTheory ℚ) (L₂.completeTheory ℚ)) ∧
    @StructureCSP (L₁.sum L₂) ℚ stB ∈ P (encCSP encSum encNat))

/-- **Sharp repair of Theorem 1.1 (`thm:dichotomyExpansionsQ`, `LMCS-Revision.tex:336–348`,
`1930–2040`).**
Let `(L₁, ℚ)` and `(L₂, ℚ)` be finite-signature temporal structures with disjoint signatures, and
let `C = CSP(Th(L₁, ℚ) ∪ Th(L₂, ℚ))`. If `TemporalCombinationTractable L₁ L₂ encSum` holds, then
`C ∈ P`; otherwise `C` is `NPComplete`. -/
theorem thm_dichotomy_temporal_combinations
    (L₁ L₂ : Language.{0, 0}) [L₁.IsRelational] [L₂.IsRelational]
    [Finite (AtomSym L₁)] [Finite (AtomSym L₂)]
    [st₁ : Language.Structure L₁ ℚ] [st₂ : Language.Structure L₂ ℚ]
    [ht₁ : IsTemporalStructure L₁] [IsTemporalStructure L₂]
    (encSum : AtomSym (L₁.sum L₂) ↪ List Bool) :
    let C := TheoryCSP (L₁.sum L₂)
      (unionOfTheories (L₁.completeTheory ℚ) (L₂.completeTheory ℚ))
    (TemporalCombinationTractable L₁ L₂ encSum → C ∈ P (encCSP encSum encNat)) ∧
    (¬TemporalCombinationTractable L₁ L₂ encSum → NPComplete (encCSP encSum encNat) C) := by
  classical
  let C := TheoryCSP (L₁.sum L₂) (unionOfTheories (L₁.completeTheory ℚ) (L₂.completeTheory ℚ))
  constructor
  · rintro (⟨h1, h2⟩ | ⟨hc1, hc2⟩ | ⟨stB, _, hEq, hP⟩)
    · exact theoryCSP_union_mem_P_of_both_ll encSum h1 h2
    · exact theoryCSP_union_mem_P_of_both_const encSum hc1 hc2
    · exact hEq ▸ hP
  · intro hnt
    refine ⟨theoryCSP_union_temporal_mem_NP L₁ L₂ encSum, ?_⟩
    have hnll : ¬((IsStructurePolymorphism L₁ opLl ∨ IsStructurePolymorphism L₁ (dualOp opLl)) ∧
        (IsStructurePolymorphism L₂ opLl ∨ IsStructurePolymorphism L₂ (dualOp opLl))) :=
      fun h => hnt (Or.inl h)
    have hnconst : ¬(HasConstantEndomorphism L₁ ℚ ∧ HasConstantEndomorphism L₂ ℚ) :=
      fun h => hnt (Or.inr (Or.inl h))
    have hntempP : ¬∃ (stB : (L₁.sum L₂).Structure ℚ),
        @IsTemporalStructure (L₁.sum L₂) inferInstance stB ∧
        @StructureCSP (L₁.sum L₂) ℚ stB = C ∧
        @StructureCSP (L₁.sum L₂) ℚ stB ∈ P (encCSP encSum encNat) :=
      fun h => hnt (Or.inr (Or.inr h))
    let _ : Finite (AtomSym (L₁.sum L₂)) := finite_atomSym_sum
    -- Helper: if `stSum` is temporal and `StructureCSP stSum = C`, then `C` is `NPHard`
    have hhard_of_stSum :
        let stSum := @PaperLib.ModelTheory.sumStructure L₁ L₂ ℚ st₁ st₂
        @IsTemporalStructure (L₁.sum L₂) inferInstance stSum →
        @StructureCSP (L₁.sum L₂) ℚ stSum = C →
        NPHard (encCSP encSum encNat) C := by
      intro stSum hts hEq
      have hnP : @StructureCSP (L₁.sum L₂) ℚ stSum ∉ P (encCSP encSum encNat) :=
        fun hP => hntempP ⟨stSum, hts, hEq, hP⟩
      have hncan : ¬(@HasConstantEndomorphism (L₁.sum L₂) ℚ stSum ∨
          @IsStructurePolymorphism (L₁.sum L₂) ℚ stSum 2 opMin ∨
          @IsStructurePolymorphism (L₁.sum L₂) ℚ stSum 2 opMi ∨
          @IsStructurePolymorphism (L₁.sum L₂) ℚ stSum 2 opMx ∨
          @IsStructurePolymorphism (L₁.sum L₂) ℚ stSum 2 opLl ∨
          @IsStructurePolymorphism (L₁.sum L₂) ℚ stSum 2 (dualOp opMin) ∨
          @IsStructurePolymorphism (L₁.sum L₂) ℚ stSum 2 (dualOp opMi) ∨
          @IsStructurePolymorphism (L₁.sum L₂) ℚ stSum 2 (dualOp opMx) ∨
          @IsStructurePolymorphism (L₁.sum L₂) ℚ stSum 2 (dualOp opLl)) :=
        fun h => hnP
          (@temporal_csp_mem_P_of_canonical_polymorphism (L₁.sum L₂) _ _ stSum hts encSum h)
      push Not at hncan
      rw [← hEq]
      exact (@temporal_csp_npComplete_of_not_canonical_polymorphism (L₁.sum L₂) _ _ stSum hts encSum
        hncan.1 hncan.2.1 hncan.2.2.1 hncan.2.2.2.1 hncan.2.2.2.2.1
        hncan.2.2.2.2.2.1 hncan.2.2.2.2.2.2.1 hncan.2.2.2.2.2.2.2.1 hncan.2.2.2.2.2.2.2.2).2
    by_cases hperm₁ : IsPreservedByAllPermutations L₁ ℚ
    · obtain ⟨hts, hEq⟩ := structureCSP_sum_eq_union_of_permInv_left L₁ L₂ hperm₁
      exact hhard_of_stSum hts hEq
    · by_cases hperm₂ : IsPreservedByAllPermutations L₂ ℚ
      · obtain ⟨hts, hEq⟩ := structureCSP_sum_eq_union_of_permInv_right L₁ L₂ hperm₂
        exact hhard_of_stSum hts hEq
      · rcases temporal_endomorphism_classification L₁ with
            hc₁ | hlt₁ | hcycl₁ | hbetw₁ | hsep₁ | hperm₁'
        · rcases temporal_endomorphism_classification L₂ with
              hc₂ | hlt₂ | hcycl₂ | hbetw₂ | hsep₂ | hperm₂'
          · exact absurd ⟨hc₁, hc₂⟩ hnconst
          · let _ : Finite (AtomSym (L₂.sum L₁)) := finite_atomSym_sum
            let encSwap : AtomSym (L₂.sum L₁) ↪ List Bool := finEnc
            have hhardSwap := npHard_of_ppDef_lt_left (L₁ := L₂) (L₂ := L₁) encSwap hlt₂ hperm₁
              (fun ⟨h2, h1⟩ => hnll ⟨h1, h2⟩)
            exact hhardSwap.trans (polyTimeReducible_swapSum encSwap encSum _ _)
          · let _ : Finite (AtomSym (L₂.sum L₁)) := finite_atomSym_sum
            let encSwap : AtomSym (L₂.sum L₁) ↪ List Bool := finEnc
            exact ((npHard_of_ppDef_betw_cycl_sep L₂ (finEnc (α := AtomSym L₂))
              (Or.inr (Or.inl hcycl₂))).trans
              (polyTimeReducible_embedLeft_union (L₁ := L₂) (L₂ := L₁) _ encSwap)).trans
              (polyTimeReducible_swapSum encSwap encSum _ _)
          · let _ : Finite (AtomSym (L₂.sum L₁)) := finite_atomSym_sum
            let encSwap : AtomSym (L₂.sum L₁) ↪ List Bool := finEnc
            exact ((npHard_of_ppDef_betw_cycl_sep L₂ (finEnc (α := AtomSym L₂))
              (Or.inl hbetw₂)).trans
              (polyTimeReducible_embedLeft_union (L₁ := L₂) (L₂ := L₁) _ encSwap)).trans
              (polyTimeReducible_swapSum encSwap encSum _ _)
          · let _ : Finite (AtomSym (L₂.sum L₁)) := finite_atomSym_sum
            let encSwap : AtomSym (L₂.sum L₁) ↪ List Bool := finEnc
            exact ((npHard_of_ppDef_betw_cycl_sep L₂ (finEnc (α := AtomSym L₂))
              (Or.inr (Or.inr hsep₂))).trans
              (polyTimeReducible_embedLeft_union (L₁ := L₂) (L₂ := L₁) _ encSwap)).trans
              (polyTimeReducible_swapSum encSwap encSum _ _)
          · exact absurd hperm₂' hperm₂
        · exact npHard_of_ppDef_lt_left encSum hlt₁ hperm₂ hnll
        · exact (npHard_of_ppDef_betw_cycl_sep L₁ (finEnc (α := AtomSym L₁))
            (Or.inr (Or.inl hcycl₁))).trans (polyTimeReducible_embedLeft_union _ encSum)
        · exact (npHard_of_ppDef_betw_cycl_sep L₁ (finEnc (α := AtomSym L₁))
            (Or.inl hbetw₁)).trans (polyTimeReducible_embedLeft_union _ encSum)
        · exact (npHard_of_ppDef_betw_cycl_sep L₁ (finEnc (α := AtomSym L₁))
            (Or.inr (Or.inr hsep₁))).trans (polyTimeReducible_embedLeft_union _ encSum)
        · exact absurd hperm₁' hperm₁

/-- **Complexity dichotomy corollary of Theorem 1.1 (`thm:dichotomyExpansionsQ`).**
For any two finite-signature temporal structures `(L₁, ℚ)` and `(L₂, ℚ)`, the CSP of the disjoint
union theory $\mathrm{Th}(L_1, \mathbb{Q}) \cup \mathrm{Th}(L_2, \mathbb{Q})$ is either in `P` or
`NPComplete`. -/
theorem thm_dichotomy_temporal_combinations_P_or_NPComplete
    (L₁ L₂ : Language.{0, 0}) [L₁.IsRelational] [L₂.IsRelational]
    [Finite (AtomSym L₁)] [Finite (AtomSym L₂)]
    [Language.Structure L₁ ℚ] [Language.Structure L₂ ℚ]
    [IsTemporalStructure L₁] [IsTemporalStructure L₂]
    (encSum : AtomSym (L₁.sum L₂) ↪ List Bool) :
    let C := TheoryCSP (L₁.sum L₂)
      (unionOfTheories (L₁.completeTheory ℚ) (L₂.completeTheory ℚ))
    C ∈ P (encCSP encSum encNat) ∨ NPComplete (encCSP encSum encNat) C := by
  have h := thm_dichotomy_temporal_combinations L₁ L₂ encSum
  by_cases ht : TemporalCombinationTractable L₁ L₂ encSum
  · exact Or.inl (h.1 ht)
  · exact Or.inr (h.2 ht)

/-- Non-degenerate joint-hypothesis witness for the tractable branch of Theorem 1.1:
$\mathrm{Th}(\mathbb{Q}; <) \cup \mathrm{Th}(\mathbb{Q}; <)$ satisfies
`TemporalCombinationTractable` and lies in `P`. -/
theorem witness_thm_dichotomy_tractable
    (encSum : AtomSym (RatLtLang.sum RatLtLang) ↪ List Bool) :
    TemporalCombinationTractable RatLtLang RatLtLang encSum ∧
    TheoryCSP (RatLtLang.sum RatLtLang)
      (unionOfTheories (RatLtLang.completeTheory ℚ) (RatLtLang.completeTheory ℚ)) ∈
      P (encCSP encSum encNat) := by
  let _ : IsTemporalStructure RatLtLang := isTemporalStructure_ratLt
  have ht : TemporalCombinationTractable RatLtLang RatLtLang encSum :=
    Or.inl ⟨Or.inl isStructurePolymorphism_opLl_ratLt, Or.inl isStructurePolymorphism_opLl_ratLt⟩
  exact ⟨ht, (thm_dichotomy_temporal_combinations RatLtLang RatLtLang encSum).1 ht⟩

/-- Non-degenerate joint-hypothesis witness for the NP-complete branch of Theorem 1.1:
$\mathrm{Th}(\mathbb{Q}; <, J) \cup \mathrm{Th}(\mathbb{Q}; <)$ unconditionally fails
`TemporalCombinationTractable` and is `NPComplete`. -/
theorem witness_thm_dichotomy_npComplete
    (encSum : AtomSym (RatLtJLang.sum RatLtLang) ↪ List Bool) :
    ¬TemporalCombinationTractable RatLtJLang RatLtLang encSum ∧
    NPComplete (encCSP encSum encNat)
      (TheoryCSP (RatLtJLang.sum RatLtLang)
        (unionOfTheories (RatLtJLang.completeTheory ℚ) (RatLtLang.completeTheory ℚ))) := by
  let _ : IsTemporalStructure RatLtJLang := isTemporalStructure_ratLtJ
  let _ : IsTemporalStructure RatLtLang := isTemporalStructure_ratLt
  have hnt : ¬TemporalCombinationTractable RatLtJLang RatLtLang encSum := by
    rintro (⟨h1, _⟩ | ⟨hc1, _⟩ | ⟨stB, hts, hEq, _⟩)
    · rcases h1 with hll | hdll
      · exact not_isPolymorphism_relJ_of_binary_injective injective_opLl
          ((isStructurePolymorphism_iff_forall_rel (L := RatLtJLang)).mp hll RatLtJRel.relJ)
      · have hinj_dll : Function.Injective (dualOp opLl) := fun a b hab => by
          have h := injective_opLl (neg_inj.mp hab); ext j; exact neg_inj.mp (congrFun h j)
        have hpol_J :=
          (isStructurePolymorphism_iff_forall_rel (L := RatLtJLang)).mp hdll RatLtJRel.relJ
        have hpol_dJ : IsPolymorphism opLl (dualRel relJ) :=
          (isPolymorphism_dualOp_iff opLl relJ).mp hpol_J
        -- Evaluate `opLl` on two tuples in `dualRel relJ` to get a contradiction
        let M : Fin 2 → Fin 3 → ℚ := ![![1, 1, 0], ![0, 1, 2] ]
        have hres := hpol_dJ M (fun j => by
          fin_cases j
          · exact Or.inl rfl
          · exact Or.inr ⟨by norm_num [M], by norm_num [M]⟩)
        change (-opLl (fun j => M j 0) = -opLl (fun j => M j 1)) ∨
          (-opLl (fun j => M j 2) < -opLl (fun j => M j 0) ∧
           -opLl (fun j => M j 2) < -opLl (fun j => M j 1)) at hres
        have c0 : (fun j => M j 0) = ![1, 0] := by ext j; fin_cases j <;> rfl
        have c1 : (fun j => M j 1) = ![1, 1] := by ext j; fin_cases j <;> rfl
        have c2 : (fun j => M j 2) = ![0, 2] := by ext j; fin_cases j <;> rfl
        rw [c0, c1, c2] at hres
        have h20 : opLl ![0, 2] < opLl ![1, 0] := by
          rw [opLl_lt_iff]; left; exact ⟨by norm_num, by norm_num⟩
        have h01 : opLl ![1, 0] < opLl ![1, 1] := by
          rw [opLl_lt_iff]; right; right; left; exact ⟨by norm_num, by norm_num, by norm_num⟩
        rcases hres with heq | ⟨ha, _⟩ <;> linarith
    · rcases hc1 with ⟨c, hc⟩
      have hcc := (isStructurePolymorphism_iff_forall_rel (L := RatLtJLang)).mp hc RatLtJRel.lt
        (fun _ => ![(0 : ℚ), 1]) (fun _ => by change (0 : ℚ) < 1; norm_num)
      exact lt_irrefl c hcc
    · -- No temporal structure `stB` on `ℚ` can have `StructureCSP stB = TheoryCSP (Th₁ ∪ Th₂)`:
      -- both `[0 <₁ 1, 0 <₂ 1]` and `[0 <₁ 1, 1 <₂ 0]` are in `TheoryCSP`, whereas `[0 <₁ 0]` and
      -- `[0 <₁ 1, 1 <₁ 0]` are not, forcing `<₁` and `<₂` to be `±<` on `ℚ`.
      have hsame_sat : [⟨.rel 2 (.inl RatLtJRel.lt), [0, 1]⟩,
          ⟨.rel 2 (.inr RatLtRel.lt), [0, 1]⟩] ∈
          @StructureCSP (RatLtJLang.sum RatLtLang) ℚ stB := by
        rw [hEq]
        let stSum := @PaperLib.ModelTheory.sumStructure RatLtJLang RatLtLang ℚ
          ratLtJStructure ratLtStructure
        have hMod : @Theory.Model (RatLtJLang.sum RatLtLang) ℚ stSum
            (unionOfTheories (RatLtJLang.completeTheory ℚ) (RatLtLang.completeTheory ℚ)) := by
          rw [model_unionOfTheories_iff]
          refine ⟨?_, ?_⟩
          · have hE : @LHom.IsExpansionOn RatLtJLang (RatLtJLang.sum RatLtLang)
                LHom.sumInl ℚ ratLtJStructure stSum :=
              { map_onFunction := fun _ _ => rfl, map_onRelation := fun _ _ => rfl }
            exact (@LHom.onTheory_model RatLtJLang (RatLtJLang.sum RatLtLang) ℚ
              ratLtJStructure stSum LHom.sumInl hE _).mpr inferInstance
          · have hE : @LHom.IsExpansionOn RatLtLang (RatLtJLang.sum RatLtLang)
                LHom.sumInr ℚ ratLtStructure stSum :=
              { map_onFunction := fun _ _ => rfl, map_onRelation := fun _ _ => rfl }
            exact (@LHom.onTheory_model RatLtLang (RatLtJLang.sum RatLtLang) ℚ
              ratLtStructure stSum LHom.sumInr hE _).mpr inferInstance
        refine @mem_theoryCSP_of_model (RatLtJLang.sum RatLtLang) _ ℚ inferInstance stSum hMod _
          (fun c hc => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl <;> rfl)
          (fun n => (n : ℚ)) fun c hc => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> exact ⟨rfl, by change (0 : ℚ) < 1; norm_num⟩
      have hopp_sat : [⟨.rel 2 (.inl RatLtJRel.lt), [0, 1]⟩,
          ⟨.rel 2 (.inr RatLtRel.lt), [1, 0]⟩] ∈
          @StructureCSP (RatLtJLang.sum RatLtLang) ℚ stB := by
        rw [hEq]
        let st1D : RatLtJLang.Structure ℚᵒᵈ :=
          { funMap := fun f => isEmptyElim f
            RelMap := fun r x => Structure.RelMap (L := RatLtJLang) r (OrderDual.ofDual ∘ x) }
        let st2D : RatLtLang.Structure ℚᵒᵈ :=
          { funMap := fun f => isEmptyElim f
            RelMap := fun r x =>
              Structure.RelMap (L := RatLtLang) r (fun i => -OrderDual.ofDual (x i)) }
        let stOpp : (RatLtJLang.sum RatLtLang).Structure ℚᵒᵈ :=
          @PaperLib.ModelTheory.sumStructure RatLtJLang RatLtLang ℚᵒᵈ st1D st2D
        let eq1 : ℚᵒᵈ ≃[RatLtJLang] ℚ :=
          { toEquiv := OrderDual.ofDual, map_fun' := fun f => isEmptyElim f
            map_rel' := fun _ _ => Iff.rfl }
        let eq2 : ℚᵒᵈ ≃[RatLtLang] ℚ :=
          { toEquiv := OrderDual.ofDual.trans (Equiv.neg ℚ), map_fun' := fun f => isEmptyElim f
            map_rel' := fun _ _ => Iff.rfl }
        have hMod1 : ℚᵒᵈ ⊨ RatLtJLang.completeTheory ℚ :=
          ⟨fun ψ hψ =>
            (eq1.toElementaryEmbedding.elementarilyEquivalent.realize_sentence ψ).mpr hψ⟩
        have hMod2 : ℚᵒᵈ ⊨ RatLtLang.completeTheory ℚ :=
          ⟨fun ψ hψ =>
            (eq2.toElementaryEmbedding.elementarilyEquivalent.realize_sentence ψ).mpr hψ⟩
        have hMod : ℚᵒᵈ ⊨
            unionOfTheories (RatLtJLang.completeTheory ℚ) (RatLtLang.completeTheory ℚ) := by
          rw [model_unionOfTheories_iff]
          refine ⟨?_, ?_⟩
          · let _ : LHom.IsExpansionOn (LHom.sumInl (L := RatLtJLang) (L' := RatLtLang)) ℚᵒᵈ :=
              { map_onFunction := fun _ _ => rfl, map_onRelation := fun _ _ => rfl }
            exact (LHom.onTheory_model _ _).mpr hMod1
          · let _ : LHom.IsExpansionOn (LHom.sumInr (L := RatLtJLang) (L' := RatLtLang)) ℚᵒᵈ :=
              { map_onFunction := fun _ _ => rfl, map_onRelation := fun _ _ => rfl }
            exact (LHom.onTheory_model _ _).mpr hMod2
        refine @mem_theoryCSP_of_model (RatLtJLang.sum RatLtLang) _ ℚᵒᵈ inferInstance stOpp hMod _
          (fun c hc => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl <;> rfl)
          (fun n => OrderDual.toDual (n : ℚ)) fun c hc => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact ⟨rfl, by change (0 : ℚ) < 1; norm_num⟩
        · exact ⟨rfl, by change (-(1 : ℚ)) < -(0 : ℚ); norm_num⟩
      have hnot_symm : ∀ (r : (RatLtJLang.sum RatLtLang).Relations 2),
          (r = .inl RatLtJRel.lt ∨ r = .inr RatLtRel.lt) →
          ¬(@Structure.RelMap (RatLtJLang.sum RatLtLang) ℚ stB 2 r ![0, 1] ∧
            @Structure.RelMap (RatLtJLang.sum RatLtLang) ℚ stB 2 r ![1, 0]) := by
        rintro r hr ⟨h01, h10⟩
        have hF : [⟨.rel 2 r, [0, 1]⟩, ⟨.rel 2 r, [1, 0]⟩] ∈
            @StructureCSP (RatLtJLang.sum RatLtLang) ℚ stB := by
          refine ⟨fun c hc => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
              rcases hc with rfl | rfl <;> rfl,
            fun n => (n : ℚ), fun c hc => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl
          · exact ⟨rfl, by convert h01 using 1; ext i; fin_cases i <;> norm_num⟩
          · exact ⟨rfl, by convert h10 using 1; ext i; fin_cases i <;> norm_num⟩
        rw [hEq] at hF
        obtain ⟨M, _, _, hMT, σ, hσ⟩ := exists_model_of_mem_theoryCSP hF
        have hs0 := (hσ _ List.mem_cons_self).2
        have hs1 := (hσ _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
        rcases hr with rfl | rfl
        · have hM1 : @Theory.Model RatLtJLang M (leftReduct RatLtJLang RatLtLang M)
              (RatLtJLang.completeTheory ℚ) := by
            have : @LHom.IsExpansionOn RatLtJLang (RatLtJLang.sum RatLtLang) LHom.sumInl M
                (leftReduct RatLtJLang RatLtLang M) _ := LHom.isExpansionOn_reduct LHom.sumInl M
            exact (@LHom.onTheory_model RatLtJLang (RatLtJLang.sum RatLtLang) M
              (leftReduct RatLtJLang RatLtLang M) _ LHom.sumInl _ _).mp
              (Theory.model_union_iff.mp hMT).1
          let φ : RatLtJLang.Sentence :=
            ∀' ∀' ((Relations.boundedFormula RatLtJRel.lt
              ![Term.var (Sum.inr 0), Term.var (Sum.inr 1)]).imp
              (Relations.boundedFormula RatLtJRel.lt
                ![Term.var (Sum.inr 1), Term.var (Sum.inr 0)]).not)
          have hQ : ℚ ⊨ φ := by
            simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
              BoundedFormula.realize_imp, BoundedFormula.realize_not]
            intro x y; exact lt_asymm
          have hMφ := (@Theory.model_iff RatLtJLang M (leftReduct RatLtJLang RatLtLang M) _).mp
            hM1 φ hQ
          simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
            BoundedFormula.realize_imp, BoundedFormula.realize_not] at hMφ
          exact hMφ (σ 0) (σ 1)
            (by change Structure.RelMap (L := RatLtJLang.sum RatLtLang) (Sum.inl RatLtJRel.lt) _
                convert hs0 using 1; ext i; fin_cases i <;> rfl)
            (by change Structure.RelMap (L := RatLtJLang.sum RatLtLang) (Sum.inl RatLtJRel.lt) _
                convert hs1 using 1; ext i; fin_cases i <;> rfl)
        · have hM2 : @Theory.Model RatLtLang M (rightReduct RatLtJLang RatLtLang M)
              (RatLtLang.completeTheory ℚ) := by
            have : @LHom.IsExpansionOn RatLtLang (RatLtJLang.sum RatLtLang) LHom.sumInr M
                (rightReduct RatLtJLang RatLtLang M) _ := LHom.isExpansionOn_reduct LHom.sumInr M
            exact (@LHom.onTheory_model RatLtLang (RatLtJLang.sum RatLtLang) M
              (rightReduct RatLtJLang RatLtLang M) _ LHom.sumInr _ _).mp
              (Theory.model_union_iff.mp hMT).2
          let φ : RatLtLang.Sentence :=
            ∀' ∀' ((Relations.boundedFormula RatLtRel.lt
              ![Term.var (Sum.inr 0), Term.var (Sum.inr 1)]).imp
              (Relations.boundedFormula RatLtRel.lt
                ![Term.var (Sum.inr 1), Term.var (Sum.inr 0)]).not)
          have hQ : ℚ ⊨ φ := by
            simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
              BoundedFormula.realize_imp, BoundedFormula.realize_not]
            intro x y; exact lt_asymm
          have hMφ := (@Theory.model_iff RatLtLang M (rightReduct RatLtJLang RatLtLang M) _).mp
            hM2 φ hQ
          simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
            BoundedFormula.realize_imp, BoundedFormula.realize_not] at hMφ
          exact hMφ (σ 0) (σ 1)
            (by change Structure.RelMap (L := RatLtJLang.sum RatLtLang) (Sum.inr RatLtRel.lt) _
                convert hs0 using 1; ext i; fin_cases i <;> rfl)
            (by change Structure.RelMap (L := RatLtJLang.sum RatLtLang) (Sum.inr RatLtRel.lt) _
                convert hs1 using 1; ext i; fin_cases i <;> rfl)
      have hnot_refl : ∀ (r : (RatLtJLang.sum RatLtLang).Relations 2),
          (r = .inl RatLtJRel.lt ∨ r = .inr RatLtRel.lt) →
          ∀ x : ℚ, ¬@Structure.RelMap (RatLtJLang.sum RatLtLang) ℚ stB 2 r ![x, x] := by
        intro r hr x hxx
        have hF : [⟨.rel 2 r, [0, 0]⟩] ∈ @StructureCSP (RatLtJLang.sum RatLtLang) ℚ stB :=
          ⟨fun c hc => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc; rfl,
           fun _ => x, fun c hc => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; subst hc
            exact ⟨rfl, by convert hxx using 1; ext i; fin_cases i <;> rfl⟩⟩
        rw [hEq] at hF
        obtain ⟨M, _, _, hMT, σ, hσ⟩ := exists_model_of_mem_theoryCSP hF
        have hs0 := (hσ _ List.mem_cons_self).2
        rcases hr with rfl | rfl
        · have hM1 : @Theory.Model RatLtJLang M (leftReduct RatLtJLang RatLtLang M)
              (RatLtJLang.completeTheory ℚ) := by
            have : @LHom.IsExpansionOn RatLtJLang (RatLtJLang.sum RatLtLang) LHom.sumInl M
                (leftReduct RatLtJLang RatLtLang M) _ := LHom.isExpansionOn_reduct LHom.sumInl M
            exact (@LHom.onTheory_model RatLtJLang (RatLtJLang.sum RatLtLang) M
              (leftReduct RatLtJLang RatLtLang M) _ LHom.sumInl _ _).mp
              (Theory.model_union_iff.mp hMT).1
          let φ : RatLtJLang.Sentence :=
            ∀' (Relations.boundedFormula RatLtJRel.lt
              ![Term.var (Sum.inr 0), Term.var (Sum.inr 0)]).not
          have hQ : ℚ ⊨ φ := by
            simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
              BoundedFormula.realize_not]
            intro q; exact lt_irrefl q
          have hMφ := (@Theory.model_iff RatLtJLang M (leftReduct RatLtJLang RatLtLang M) _).mp
            hM1 φ hQ
          simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
            BoundedFormula.realize_not] at hMφ
          exact hMφ (σ 0)
            (by change Structure.RelMap (L := RatLtJLang.sum RatLtLang) (Sum.inl RatLtJRel.lt) _
                convert hs0 using 1; ext i; fin_cases i <;> rfl)
        · have hM2 : @Theory.Model RatLtLang M (rightReduct RatLtJLang RatLtLang M)
              (RatLtLang.completeTheory ℚ) := by
            have : @LHom.IsExpansionOn RatLtLang (RatLtJLang.sum RatLtLang) LHom.sumInr M
                (rightReduct RatLtJLang RatLtLang M) _ := LHom.isExpansionOn_reduct LHom.sumInr M
            exact (@LHom.onTheory_model RatLtLang (RatLtJLang.sum RatLtLang) M
              (rightReduct RatLtJLang RatLtLang M) _ LHom.sumInr _ _).mp
              (Theory.model_union_iff.mp hMT).2
          let φ : RatLtLang.Sentence :=
            ∀' (Relations.boundedFormula RatLtRel.lt
              ![Term.var (Sum.inr 0), Term.var (Sum.inr 0)]).not
          have hQ : ℚ ⊨ φ := by
            simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
              BoundedFormula.realize_not]
            intro q; exact lt_irrefl q
          have hMφ := (@Theory.model_iff RatLtLang M (rightReduct RatLtJLang RatLtLang M) _).mp
            hM2 φ hQ
          simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
            BoundedFormula.realize_not] at hMφ
          exact hMφ (σ 0)
            (by change Structure.RelMap (L := RatLtJLang.sum RatLtLang) (Sum.inr RatLtRel.lt) _
                convert hs0 using 1; ext i; fin_cases i <;> rfl)
      have hcanon_rel : ∀ (r : (RatLtJLang.sum RatLtLang).Relations 2) (a b : ℚ),
          @Structure.RelMap (RatLtJLang.sum RatLtLang) ℚ stB 2 r ![a, b] →
          a < b → @Structure.RelMap (RatLtJLang.sum RatLtLang) ℚ stB 2 r ![0, 1] := by
        intro r a b hab hlt
        obtain ⟨α, hα⟩ := exists_rat_orderIso_interpolating ![a, b] ![0, 1]
          (fun i j hij => by
            fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact hlt)
          (fun i j hij => by
            fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num)
        have h := (hts.definable_rel r).map_orderIso α hab
        dsimp only [Set.mem_ofPred_eq] at h
        convert h using 1; ext i; fin_cases i
        · exact (hα 0).symm
        · exact (hα 1).symm
      have hcanon_rev : ∀ (r : (RatLtJLang.sum RatLtLang).Relations 2) (a b : ℚ),
          @Structure.RelMap (RatLtJLang.sum RatLtLang) ℚ stB 2 r ![a, b] →
          b < a → @Structure.RelMap (RatLtJLang.sum RatLtLang) ℚ stB 2 r ![1, 0] := by
        intro r a b hab hlt
        obtain ⟨α, hα⟩ := exists_rat_orderIso_interpolating ![b, a] ![0, 1]
          (fun i j hij => by
            fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | exact hlt)
          (fun i j hij => by
            fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | norm_num)
        have h := (hts.definable_rel r).map_orderIso α hab
        dsimp only [Set.mem_ofPred_eq] at h
        convert h using 1; ext i; fin_cases i
        · exact (hα 1).symm
        · exact (hα 0).symm
      obtain ⟨_, σs, hσs⟩ := hsame_sat
      obtain ⟨_, σo, hσo⟩ := hopp_sat
      have hs1 : @Structure.RelMap (RatLtJLang.sum RatLtLang) ℚ stB 2 (.inl RatLtJRel.lt)
          ![σs 0, σs 1] := by
        have h := (hσs _ List.mem_cons_self).2; convert h using 1; ext i; fin_cases i <;> rfl
      have hs2 : @Structure.RelMap (RatLtJLang.sum RatLtLang) ℚ stB 2 (.inr RatLtRel.lt)
          ![σs 0, σs 1] := by
        have h := (hσs _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
        convert h using 1; ext i; fin_cases i <;> rfl
      have ho1 : @Structure.RelMap (RatLtJLang.sum RatLtLang) ℚ stB 2 (.inl RatLtJRel.lt)
          ![σo 0, σo 1] := by
        have h := (hσo _ List.mem_cons_self).2; convert h using 1; ext i; fin_cases i <;> rfl
      have ho2 : @Structure.RelMap (RatLtJLang.sum RatLtLang) ℚ stB 2 (.inr RatLtRel.lt)
          ![σo 1, σo 0] := by
        have h := (hσo _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
        convert h using 1; ext i; fin_cases i <;> rfl
      rcases lt_trichotomy (σs 0) (σs 1) with hslt | hseq | hsgt
      · rcases lt_trichotomy (σo 0) (σo 1) with holt | hoeq | hogt
        · exact hnot_symm (.inr RatLtRel.lt) (Or.inr rfl)
            ⟨hcanon_rel _ _ _ hs2 hslt, hcanon_rev _ _ _ ho2 holt⟩
        · exact hnot_refl (.inl RatLtJRel.lt) (Or.inl rfl) (σo 0) (hoeq ▸ ho1)
        · exact hnot_symm (.inl RatLtJRel.lt) (Or.inl rfl)
            ⟨hcanon_rel _ _ _ hs1 hslt, hcanon_rev _ _ _ ho1 hogt⟩
      · exact hnot_refl (.inl RatLtJRel.lt) (Or.inl rfl) (σs 0) (hseq ▸ hs1)
      · rcases lt_trichotomy (σo 0) (σo 1) with holt | hoeq | hogt
        · exact hnot_symm (.inl RatLtJRel.lt) (Or.inl rfl)
            ⟨hcanon_rel _ _ _ ho1 holt, hcanon_rev _ _ _ hs1 hsgt⟩
        · exact hnot_refl (.inl RatLtJRel.lt) (Or.inl rfl) (σo 0) (hoeq ▸ ho1)
        · exact hnot_symm (.inr RatLtRel.lt) (Or.inr rfl)
            ⟨hcanon_rel _ _ _ ho2 hogt, hcanon_rev _ _ _ hs2 hsgt⟩
  exact ⟨hnt, (thm_dichotomy_temporal_combinations RatLtJLang RatLtLang encSum).2 hnt⟩

/-- **Conjecture 7.1 (`LMCS-Revision.tex:2048–2057`).**
Open conjecture (defined strictly as a `Prop`, never asserted as an axiom) proposing a complexity
dichotomy for disjoint combinations of countably infinite $\omega$-categorical structures without
algebraicity that are not preserved by all permutations and can prevent crosses. -/
@[expose] def CrossPreventionCombinationConjecture : Prop :=
  ∀ (L₁ L₂ : Language.{0, 0}) [L₁.IsRelational] [L₂.IsRelational]
    [Finite (AtomSym L₁)] [Finite (AtomSym L₂)]
    (M₁ M₂ : Type) [Countable M₁] [Infinite M₁] [Countable M₂] [Infinite M₂]
    [L₁.Structure M₁] [L₂.Structure M₂]
    (enc₁ : AtomSym L₁ ↪ List Bool) (enc₂ : AtomSym L₂ ↪ List Bool)
    (encSum : AtomSym (L₁.sum L₂) ↪ List Bool),
    IsOmegaCategorical L₁ M₁ → IsOmegaCategorical L₂ M₂ →
    HasNoAlgebraicity L₁ M₁ → HasNoAlgebraicity L₂ M₂ →
    ¬IsPreservedByAllPermutations L₁ M₁ → ¬IsPreservedByAllPermutations L₂ M₂ →
    CanPreventCrosses L₁ M₁ → CanPreventCrosses L₂ M₂ →
    let C := TheoryCSP (L₁.sum L₂)
      (unionOfTheories (L₁.completeTheory M₁) (L₂.completeTheory M₂))
    let tractable :=
      (StructureCSP L₁ M₁ ∈ P (encCSP enc₁ encNat) ∧ HasBinaryInjectivePolymorphism L₁ M₁ ∧
       StructureCSP L₂ M₂ ∈ P (encCSP enc₂ encNat) ∧ HasBinaryInjectivePolymorphism L₂ M₂) ∨
      (HasConstantEndomorphism L₁ M₁ ∧ HasConstantEndomorphism L₂ M₂)
    (tractable → C ∈ P (encCSP encSum encNat)) ∧
    (¬tractable → NPHard (encCSP encSum encNat) C)

end Theorem1_1AndConjecture7_1

end Papers.arxiv_2012_05682
