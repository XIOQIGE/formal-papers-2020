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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Signature, Reduction, and Hardness Helpers for Temporal CSP Combinations (`arXiv:2012.05682`, §6)

Helper signatures (`AddLtLang`), polynomial-time reduction transport lemmas, hardness from
`relBetw`/`relCycl`/`relSep`, and the master reduction from
$\mathrm{CSP}(\mathrm{Th}(\mathbb{Q}; <, J) \cup \mathrm{Th}(\mathbb{Q}; <))$ used in the proof of
Theorem 1.1 (`Papers.arxiv_2012_05682.TemporalDichotomy`).
-/

public section

namespace Papers.arxiv_2012_05682

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM PaperLib.ModelTheory PaperLib.UniversalAlgebra PaperLib.Temporal
open PaperLib.CSP

section SignatureAndReductionHelpers

/-- Binary encoding of any finite type into `List Bool` via `Finite.equivFin` and `encNat`. -/
noncomputable def finEnc {α : Type} [Finite α] : α ↪ List Bool :=
  (Finite.equivFin α).toEmbedding.trans (Fin.valEmbedding.trans encNat)

/-- Relation symbols for the expansion of a relational language `L` by a binary symbol `<`. -/
inductive AddLtRel (L : Language.{0, 0}) : ℕ → Type where
  | old {k : ℕ} (r : L.Relations k) : AddLtRel L k
  | lt : AddLtRel L 2

/-- Relational language expanding `L` by a binary strict-order relation symbol `<`. -/
@[expose] def AddLtLang (L : Language.{0, 0}) : Language.{0, 0} where
  Functions _ := Empty
  Relations := AddLtRel L

theorem addLtIsRelational (L : Language.{0, 0}) : (AddLtLang L).IsRelational :=
  fun _ => Empty.instIsEmpty

/-- Expansion of an `L`-structure on `ℚ` interpreting the new binary symbol as `<`. -/
@[expose, instance_reducible]
def addLtStructure (L : Language.{0, 0}) [st : L.Structure ℚ] :
    (AddLtLang L).Structure ℚ where
  funMap := fun {_} f => Empty.elim f
  RelMap
    | .old r, x => @Structure.RelMap L ℚ st _ r x
    | .lt, x => x 0 < x 1

theorem finite_atomSym_addLt {L : Language.{0, 0}} [Finite (AtomSym L)] :
    Finite (AtomSym (AddLtLang L)) := by
  let f : AtomSym (AddLtLang L) → AtomSym L ⊕ Unit
    | .falsum => .inl .falsum
    | .eq => .inl .eq
    | .rel k (.old r) => .inl (.rel k r)
    | .rel _ .lt => .inr ()
  refine Finite.of_injective f fun a b hab => ?_
  cases a with
  | falsum =>
    cases b with
    | falsum => rfl | eq => simp [f] at hab | rel _ r => cases r <;> simp [f] at hab
  | eq =>
    cases b with
    | falsum => simp [f] at hab | eq => rfl | rel _ r => cases r <;> simp [f] at hab
  | rel _ r₁ =>
    cases r₁ with
    | old r₁ =>
      cases b with
      | falsum => simp [f] at hab | eq => simp [f] at hab
      | rel _ r₂ =>
        cases r₂ with
        | old r₂ =>
          simp only [f, Sum.inl.injEq, AtomSym.rel.injEq] at hab
          rcases hab with ⟨rfl, hr⟩; cases eq_of_heq hr; rfl
        | lt => simp [f] at hab
    | lt =>
      cases b with
      | falsum => simp [f] at hab | eq => simp [f] at hab
      | rel _ r₂ => cases r₂ <;> simp [f] at hab; rfl

theorem isFOExpansionOfRatLt_addLt (L : Language.{0, 0}) [L.IsRelational] [L.Structure ℚ]
    [ht : IsTemporalStructure L] :
    @IsFOExpansionOfRatLt (AddLtLang L) (addLtIsRelational L) (addLtStructure L) := by
  let _ : (AddLtLang L).IsRelational := addLtIsRelational L
  let _ : (AddLtLang L).Structure ℚ := addLtStructure L
  refine ⟨⟨fun {k} r => ?_⟩, ⟨AddLtRel.lt, fun _ => Iff.rfl⟩⟩
  cases r with
  | old r => exact ht.definable_rel r
  | lt => exact isTemporalRelation_relLt

theorem not_hasConstantEndomorphism_addLt {L : Language.{0, 0}}
    [L.Structure ℚ] :
    ¬@HasConstantEndomorphism (AddLtLang L) ℚ (addLtStructure L) := by
  let _ : (AddLtLang L).IsRelational := addLtIsRelational L
  rintro ⟨c, hc⟩
  have h01 : @Structure.RelMap (AddLtLang L) ℚ (addLtStructure L) 2 .lt ![(0 : ℚ), 1] := by
    change (0 : ℚ) < 1; norm_num
  have hcc := (@isStructurePolymorphism_iff_forall_rel (AddLtLang L) _ ℚ
    (addLtStructure L) 1 _).mp hc AddLtRel.lt (fun _ => ![(0 : ℚ), 1]) (fun _ => h01)
  exact lt_irrefl c hcc

private theorem computableInPolyTime_mapAtomSym {L₁ L₂ : Language.{0, 0}}
    [Finite (AtomSym L₁)] (enc₁ : AtomSym L₁ ↪ List Bool) (enc₂ : AtomSym L₂ ↪ List Bool)
    (g : AtomSym L₁ → AtomSym L₂) :
    ComputableInPolyTime (fun F : CSP (AtomSym L₁) ℕ => F.map fun c => ⟨g c.rel, c.scope⟩)
      (encCSP enc₁ encNat) (encCSP enc₂ encNat) := by
  have hg : ComputableInPolyTime g enc₁ enc₂ := ComputableInPolyTime.of_finite g
  have hbody : ComputableInPolyTime
      (fun p : CSP (AtomSym L₁) ℕ × Constraint (AtomSym L₁) ℕ =>
        (⟨g p.2.rel, p.2.scope⟩ : Constraint (AtomSym L₂) ℕ))
      (encPair (encCSP enc₁ encNat) (encConstraint enc₁ encNat))
      (encConstraint enc₂ encNat) :=
    encConstraint_mk_polyTime
      (hg.comp (encConstraint_rel_polyTime
        (ComputableInPolyTime.snd (encCSP enc₁ encNat) (encConstraint enc₁ encNat))))
      (encConstraint_scope_polyTime
        (ComputableInPolyTime.snd (encCSP enc₁ encNat) (encConstraint enc₁ encNat)))
  exact ComputableInPolyTime.mapWith hbody ComputableInPolyTime.id' ComputableInPolyTime.id'

private lemma wellFormed_mapAtomSym_iff {L₁ L₂ : Language.{0, 0}}
    (f : AtomSym L₁ → AtomSym L₂) (hf : ∀ a, atomArity (f a) = atomArity a)
    (F : CSP (AtomSym L₁) ℕ) :
    F.WellFormed (atomArity (L := L₁)) ↔
      CSP.WellFormed (atomArity (L := L₂)) (F.map fun c => ⟨f c.rel, c.scope⟩) := by
  constructor
  · intro h c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    exact (h c₀ hc₀).trans (hf c₀.rel).symm
  · intro h c hc
    exact (h _ (List.mem_map.mpr ⟨c, hc, rfl⟩)).trans (hf c.rel)

private def swapAtomSym {L₁ L₂ : Language.{0, 0}} :
    AtomSym (L₂.sum L₁) → AtomSym (L₁.sum L₂)
  | .falsum => .falsum
  | .eq => .eq
  | .rel k (.inl r) => .rel k (.inr r)
  | .rel k (.inr r) => .rel k (.inl r)

theorem polyTimeReducible_swapSum {L₁ L₂ : Language.{0, 0}}
    [Finite (AtomSym L₁)] [Finite (AtomSym L₂)]
    (enc₂₁ : AtomSym (L₂.sum L₁) ↪ List Bool) (enc₁₂ : AtomSym (L₁.sum L₂) ↪ List Bool)
    (T₁ : L₁.Theory) (T₂ : L₂.Theory) :
    PolyTimeReducible (encCSP enc₂₁ encNat) (encCSP enc₁₂ encNat)
      (TheoryCSP (L₂.sum L₁) (unionOfTheories T₂ T₁))
      (TheoryCSP (L₁.sum L₂) (unionOfTheories T₁ T₂)) := by
  let _ : Finite (AtomSym (L₂.sum L₁)) := finite_atomSym_sum
  refine ⟨fun F => F.map fun c => ⟨swapAtomSym c.rel, c.scope⟩,
    computableInPolyTime_mapAtomSym enc₂₁ enc₁₂ swapAtomSym, fun F => ?_⟩
  have hWF_iff := wellFormed_mapAtomSym_iff swapAtomSym (fun a => by
    cases a with | falsum => rfl | eq => rfl | rel _ r => cases r <;> rfl) F
  constructor
  · intro hmem
    obtain ⟨M, hne, hst, hMT, σ, hσ⟩ := exists_model_of_mem_theoryCSP hmem
    have hM2 : @Theory.Model L₂ M (leftReduct L₂ L₁ M) T₂ := by
      have : @LHom.IsExpansionOn L₂ (L₂.sum L₁) LHom.sumInl M (leftReduct L₂ L₁ M) _ :=
        LHom.isExpansionOn_reduct LHom.sumInl M
      exact (@LHom.onTheory_model L₂ (L₂.sum L₁) M (leftReduct L₂ L₁ M) _ LHom.sumInl _ T₂).mp
        (Theory.model_union_iff.mp hMT).1
    have hM1 : @Theory.Model L₁ M (rightReduct L₂ L₁ M) T₁ := by
      have : @LHom.IsExpansionOn L₁ (L₂.sum L₁) LHom.sumInr M (rightReduct L₂ L₁ M) _ :=
        LHom.isExpansionOn_reduct LHom.sumInr M
      exact (@LHom.onTheory_model L₁ (L₂.sum L₁) M (rightReduct L₂ L₁ M) _ LHom.sumInr _ T₁).mp
        (Theory.model_union_iff.mp hMT).2
    let stSwap : (L₁.sum L₂).Structure M :=
      @PaperLib.ModelTheory.sumStructure L₁ L₂ M (rightReduct L₂ L₁ M) (leftReduct L₂ L₁ M)
    have hModSwap : @Theory.Model (L₁.sum L₂) M stSwap (unionOfTheories T₁ T₂) := by
      let _ : L₁.Structure M := rightReduct L₂ L₁ M
      let _ : L₂.Structure M := leftReduct L₂ L₁ M
      rw [model_unionOfTheories_iff]
      refine ⟨?_, ?_⟩
      · have hE : @LHom.IsExpansionOn L₁ (L₁.sum L₂) LHom.sumInl M (rightReduct L₂ L₁ M) stSwap :=
          { map_onFunction := fun _ _ => rfl, map_onRelation := fun _ _ => rfl }
        exact (@LHom.onTheory_model L₁ (L₁.sum L₂) M (rightReduct L₂ L₁ M) stSwap
          LHom.sumInl hE T₁).mpr hM1
      · have hE : @LHom.IsExpansionOn L₂ (L₁.sum L₂) LHom.sumInr M (leftReduct L₂ L₁ M) stSwap :=
          { map_onFunction := fun _ _ => rfl, map_onRelation := fun _ _ => rfl }
        exact (@LHom.onTheory_model L₂ (L₁.sum L₂) M (leftReduct L₂ L₁ M) stSwap
          LHom.sumInr hE T₂).mpr hM2
    refine @mem_theoryCSP_of_model (L₁.sum L₂) _ M hne stSwap hModSwap _ (hWF_iff.mp hmem.1) σ ?_
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    have h0 := hσ c₀ hc₀
    rcases c₀ with ⟨rel, sc⟩
    cases rel with
    | falsum => exact h0
    | eq => exact h0
    | rel k r => cases r <;> exact h0
  · intro hmem
    obtain ⟨M, hne, hst, hMT, σ, hσ⟩ := exists_model_of_mem_theoryCSP hmem
    have hM1 : @Theory.Model L₁ M (leftReduct L₁ L₂ M) T₁ := by
      have : @LHom.IsExpansionOn L₁ (L₁.sum L₂) LHom.sumInl M (leftReduct L₁ L₂ M) _ :=
        LHom.isExpansionOn_reduct LHom.sumInl M
      exact (@LHom.onTheory_model L₁ (L₁.sum L₂) M (leftReduct L₁ L₂ M) _ LHom.sumInl _ T₁).mp
        (Theory.model_union_iff.mp hMT).1
    have hM2 : @Theory.Model L₂ M (rightReduct L₁ L₂ M) T₂ := by
      have : @LHom.IsExpansionOn L₂ (L₁.sum L₂) LHom.sumInr M (rightReduct L₁ L₂ M) _ :=
        LHom.isExpansionOn_reduct LHom.sumInr M
      exact (@LHom.onTheory_model L₂ (L₁.sum L₂) M (rightReduct L₁ L₂ M) _ LHom.sumInr _ T₂).mp
        (Theory.model_union_iff.mp hMT).2
    let stSwap : (L₂.sum L₁).Structure M :=
      @PaperLib.ModelTheory.sumStructure L₂ L₁ M (rightReduct L₁ L₂ M) (leftReduct L₁ L₂ M)
    have hModSwap : @Theory.Model (L₂.sum L₁) M stSwap (unionOfTheories T₂ T₁) := by
      let _ : L₂.Structure M := rightReduct L₁ L₂ M
      let _ : L₁.Structure M := leftReduct L₁ L₂ M
      rw [model_unionOfTheories_iff]
      refine ⟨?_, ?_⟩
      · have hE : @LHom.IsExpansionOn L₂ (L₂.sum L₁) LHom.sumInl M (rightReduct L₁ L₂ M) stSwap :=
          { map_onFunction := fun _ _ => rfl, map_onRelation := fun _ _ => rfl }
        exact (@LHom.onTheory_model L₂ (L₂.sum L₁) M (rightReduct L₁ L₂ M) stSwap
          LHom.sumInl hE T₂).mpr hM2
      · have hE : @LHom.IsExpansionOn L₁ (L₂.sum L₁) LHom.sumInr M (leftReduct L₁ L₂ M) stSwap :=
          { map_onFunction := fun _ _ => rfl, map_onRelation := fun _ _ => rfl }
        exact (@LHom.onTheory_model L₁ (L₂.sum L₁) M (leftReduct L₁ L₂ M) stSwap
          LHom.sumInr hE T₁).mpr hM1
    refine @mem_theoryCSP_of_model (L₂.sum L₁) _ M hne stSwap hModSwap F (hWF_iff.mpr hmem.1) σ ?_
    intro c hc
    have h0 := hσ _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
    rcases c with ⟨rel, sc⟩
    cases rel with
    | falsum => exact h0
    | eq => exact h0
    | rel k r => cases r <;> exact h0

theorem polyTimeReducible_embedLeft_union {L₁ L₂ : Language.{0, 0}}
    [Finite (AtomSym L₁)] (enc₁ : AtomSym L₁ ↪ List Bool)
    (enc₁₂ : AtomSym (L₁.sum L₂) ↪ List Bool)
    [st₁ : Language.Structure L₁ ℚ] [st₂ : Language.Structure L₂ ℚ] :
    PolyTimeReducible (encCSP enc₁ encNat) (encCSP enc₁₂ encNat)
      (StructureCSP L₁ ℚ)
      (TheoryCSP (L₁.sum L₂) (unionOfTheories (L₁.completeTheory ℚ) (L₂.completeTheory ℚ))) := by
  let fromL : AtomSym L₁ → AtomSym (L₁.sum L₂)
    | .falsum => .falsum
    | .eq => .eq
    | .rel k r => .rel k (.inl r)
  refine ⟨fun F => F.map fun c => ⟨fromL c.rel, c.scope⟩,
    computableInPolyTime_mapAtomSym enc₁ enc₁₂ fromL, fun F => ?_⟩
  have hWF_iff := wellFormed_mapAtomSym_iff fromL (fun a => by cases a <;> rfl) F
  constructor
  · rintro ⟨hWF, σ, hσ⟩
    let stSum : (L₁.sum L₂).Structure ℚ := @PaperLib.ModelTheory.sumStructure L₁ L₂ ℚ st₁ st₂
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
    refine @mem_theoryCSP_of_model (L₁.sum L₂) _ ℚ inferInstance stSum hMod _
      (hWF_iff.mp hWF) σ ?_
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    have h0 := hσ c₀ hc₀
    rcases c₀ with ⟨rel, sc⟩
    cases rel <;> exact h0
  · intro hmem
    obtain ⟨N, hne, hst, hNT, σ, hσ⟩ := exists_model_of_mem_theoryCSP hmem
    have hN1 : @Theory.Model L₁ N (leftReduct L₁ L₂ N) (L₁.completeTheory ℚ) := by
      have : @LHom.IsExpansionOn L₁ (L₁.sum L₂) LHom.sumInl N (leftReduct L₁ L₂ N) _ :=
        LHom.isExpansionOn_reduct LHom.sumInl N
      exact (@LHom.onTheory_model L₁ (L₁.sum L₂) N (leftReduct L₁ L₂ N) _ LHom.sumInl _ _).mp
        (Theory.model_union_iff.mp hNT).1
    have hF1 : @InstanceSatisfied L₁ N (leftReduct L₁ L₂ N) σ F := by
      intro c hc
      have h0 := hσ _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
      rcases c with ⟨rel, sc⟩
      cases rel <;> exact h0
    rw [structureCSP_eq_theoryCSP_completeTheory]
    exact @mem_theoryCSP_of_model L₁ (L₁.completeTheory ℚ) N hne (leftReduct L₁ L₂ N) hN1 F
      (hWF_iff.mpr hmem.1) σ hF1

private theorem exists_genericCombination_temporal {L₁ L₂ : Language.{0, 0}}
    [L₁.IsRelational] [L₂.IsRelational] [Finite (AtomSym L₁)] [Finite (AtomSym L₂)]
    [st₁ : Language.Structure L₁ ℚ] [st₂ : Language.Structure L₂ ℚ]
    [IsTemporalStructure L₁] [IsTemporalStructure L₂] :
    ∃ (B : Type) (_ : (L₁.sum L₂).Structure B),
      IsGenericCombination L₁ L₂ ℚ ℚ B ∧
      IsOmegaCategorical L₁ ℚ ∧ IsOmegaCategorical L₂ ℚ ∧
      Nonempty (@Language.Equiv L₁ B ℚ (leftReduct L₁ L₂ B) st₁) ∧
      Nonempty (@Language.Equiv L₂ B ℚ (rightReduct L₁ L₂ B) st₂) := by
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
  obtain ⟨he₁, he₂⟩ := hgc.reduct_equivs hcat₁ hcat₂
  exact ⟨B, stB, hgc, hcat₁, hcat₂, he₁, he₂⟩

private theorem structureCSP_sum_eq_union_of_equiv {L₁ L₂ : Language.{0, 0}}
    [st₁ : Language.Structure L₁ ℚ] [st₂ : Language.Structure L₂ ℚ]
    {B : Type} [stB : (L₁.sum L₂).Structure B]
    (hgc : IsGenericCombination L₁ L₂ ℚ ℚ B)
    (hcat₁ : IsOmegaCategorical L₁ ℚ) (hcat₂ : IsOmegaCategorical L₂ ℚ)
    (eFull : @Language.Equiv (L₁.sum L₂) B ℚ stB
      (@PaperLib.ModelTheory.sumStructure L₁ L₂ ℚ st₁ st₂)) :
    @StructureCSP (L₁.sum L₂) ℚ (@PaperLib.ModelTheory.sumStructure L₁ L₂ ℚ st₁ st₂) =
      TheoryCSP (L₁.sum L₂) (unionOfTheories (L₁.completeTheory ℚ) (L₂.completeTheory ℚ)) := by
  let _ : Nonempty B := hgc.nonempty
  let stSum : (L₁.sum L₂).Structure ℚ := @PaperLib.ModelTheory.sumStructure L₁ L₂ ℚ st₁ st₂
  rw [← structureCSP_genericCombination_eq_union hcat₁ hcat₂ hgc]
  ext F
  simp only [mem_structureCSP_iff]
  refine and_congr_right fun _ => ⟨fun ⟨σ, hσ⟩ => ?_, fun ⟨σ, hσ⟩ => ?_⟩
  · exact ⟨eFull.symm ∘ σ, (@InstanceSatisfied.map_equiv (L₁.sum L₂) ℚ B stSum stB
      eFull.symm σ F).mpr hσ⟩
  · exact ⟨eFull ∘ σ, (@InstanceSatisfied.map_equiv (L₁.sum L₂) B ℚ stB stSum
      eFull σ F).mpr hσ⟩

private lemma isTemporalStructure_sum {L₁ L₂ : Language.{0, 0}}
    [L₁.IsRelational] [L₂.IsRelational]
    [st₁ : Language.Structure L₁ ℚ] [st₂ : Language.Structure L₂ ℚ]
    [ht₁ : IsTemporalStructure L₁] [ht₂ : IsTemporalStructure L₂] :
    @IsTemporalStructure (L₁.sum L₂) inferInstance
      (@PaperLib.ModelTheory.sumStructure L₁ L₂ ℚ st₁ st₂) :=
  @IsTemporalStructure.mk (L₁.sum L₂) inferInstance
    (@PaperLib.ModelTheory.sumStructure L₁ L₂ ℚ st₁ st₂) fun r => by
    cases r with
    | inl r => exact ht₁.definable_rel r
    | inr r => exact ht₂.definable_rel r

theorem structureCSP_sum_eq_union_of_permInv_left (L₁ L₂ : Language.{0, 0})
    [L₁.IsRelational] [L₂.IsRelational] [Finite (AtomSym L₁)] [Finite (AtomSym L₂)]
    [st₁ : Language.Structure L₁ ℚ] [st₂ : Language.Structure L₂ ℚ]
    [ht₁ : IsTemporalStructure L₁] [ht₂ : IsTemporalStructure L₂]
    (hperm : IsPreservedByAllPermutations L₁ ℚ) :
    @IsTemporalStructure (L₁.sum L₂) inferInstance
      (@PaperLib.ModelTheory.sumStructure L₁ L₂ ℚ st₁ st₂) ∧
    @StructureCSP (L₁.sum L₂) ℚ (@PaperLib.ModelTheory.sumStructure L₁ L₂ ℚ st₁ st₂) =
      TheoryCSP (L₁.sum L₂) (unionOfTheories (L₁.completeTheory ℚ) (L₂.completeTheory ℚ)) := by
  refine ⟨isTemporalStructure_sum, ?_⟩
  obtain ⟨B, stB, hgc, hcat₁, hcat₂, ⟨e₁⟩, ⟨e₂⟩⟩ :=
    exists_genericCombination_temporal (L₁ := L₁) (L₂ := L₂)
  let _ : L₁.Structure B := leftReduct L₁ L₂ B; let _ : L₂.Structure B := rightReduct L₁ L₂ B
  obtain ⟨gπ, hgπ⟩ := hperm (e₁.toEquiv.symm.trans e₂.toEquiv)
  exact structureCSP_sum_eq_union_of_equiv hgc hcat₁ hcat₂
    (@Language.Equiv.mk (L₁.sum L₂) B ℚ stB (@PaperLib.ModelTheory.sumStructure L₁ L₂ ℚ st₁ st₂)
      e₂.toEquiv (fun f => isEmptyElim f) fun {k} r xs => by
        cases r with
        | inl r =>
          have h1 : @Structure.RelMap (L₁.sum L₂) B stB k (Sum.inl r) xs ↔
              @Structure.RelMap L₁ ℚ st₁ k r (e₁ ∘ xs) :=
            (e₁.map_rel' r xs).symm
          rw [h1]
          have hcomp : e₂ ∘ xs = gπ ∘ (e₁ ∘ xs) := by
            ext i; change e₂ (xs i) = gπ (e₁ (xs i)); rw [hgπ]
            change e₂ (xs i) = e₂ (e₁.symm (e₁ (xs i)))
            rw [e₁.symm_apply_apply]
          change @Structure.RelMap L₁ ℚ st₁ k r (e₂ ∘ xs) ↔ _
          rw [hcomp]
          exact gπ.map_rel' r (e₁ ∘ xs)
        | inr r => exact e₂.map_rel' r xs)

theorem structureCSP_sum_eq_union_of_permInv_right (L₁ L₂ : Language.{0, 0})
    [L₁.IsRelational] [L₂.IsRelational] [Finite (AtomSym L₁)] [Finite (AtomSym L₂)]
    [st₁ : Language.Structure L₁ ℚ] [st₂ : Language.Structure L₂ ℚ]
    [ht₁ : IsTemporalStructure L₁] [ht₂ : IsTemporalStructure L₂]
    (hperm : IsPreservedByAllPermutations L₂ ℚ) :
    @IsTemporalStructure (L₁.sum L₂) inferInstance
      (@PaperLib.ModelTheory.sumStructure L₁ L₂ ℚ st₁ st₂) ∧
    @StructureCSP (L₁.sum L₂) ℚ (@PaperLib.ModelTheory.sumStructure L₁ L₂ ℚ st₁ st₂) =
      TheoryCSP (L₁.sum L₂) (unionOfTheories (L₁.completeTheory ℚ) (L₂.completeTheory ℚ)) := by
  refine ⟨isTemporalStructure_sum, ?_⟩
  obtain ⟨B, stB, hgc, hcat₁, hcat₂, ⟨e₁⟩, ⟨e₂⟩⟩ :=
    exists_genericCombination_temporal (L₁ := L₁) (L₂ := L₂)
  let _ : L₁.Structure B := leftReduct L₁ L₂ B; let _ : L₂.Structure B := rightReduct L₁ L₂ B
  obtain ⟨gπ, hgπ⟩ := hperm (e₂.toEquiv.symm.trans e₁.toEquiv)
  exact structureCSP_sum_eq_union_of_equiv hgc hcat₁ hcat₂
    (@Language.Equiv.mk (L₁.sum L₂) B ℚ stB (@PaperLib.ModelTheory.sumStructure L₁ L₂ ℚ st₁ st₂)
      e₁.toEquiv (fun f => isEmptyElim f) fun {k} r xs => by
        cases r with
        | inl r => exact e₁.map_rel' r xs
        | inr r =>
          have h2 : @Structure.RelMap (L₁.sum L₂) B stB k (Sum.inr r) xs ↔
              @Structure.RelMap L₂ ℚ st₂ k r (e₂ ∘ xs) :=
            (e₂.map_rel' r xs).symm
          rw [h2]
          have hcomp : e₁ ∘ xs = gπ ∘ (e₂ ∘ xs) := by
            ext i; change e₁ (xs i) = gπ (e₂ (xs i)); rw [hgπ]
            change e₁ (xs i) = e₁ (e₂.symm (e₂ (xs i)))
            rw [e₂.symm_apply_apply]
          change @Structure.RelMap L₂ ℚ st₂ k r (e₁ ∘ xs) ↔ _
          rw [hcomp]
          exact gπ.map_rel' r (e₂ ∘ xs))

theorem polyTimeReducible_embedAddNe (L₁ L₂ : Language.{0, 0})
    [L₁.IsRelational] [L₂.IsRelational] [Finite (AtomSym L₁)] [Finite (AtomSym L₂)]
    [st₁ : Language.Structure L₁ ℚ] [st₂ : Language.Structure L₂ ℚ]
    [ht₁ : IsTemporalStructure L₁] [ht₂ : IsTemporalStructure L₂]
    (enc₁₂ : AtomSym (L₁.sum L₂) ↪ List Bool)
    (encNe₁₂ : AtomSym ((AddNeLang L₁).sum (AddNeLang L₂)) ↪ List Bool) :
    PolyTimeReducible (encCSP enc₁₂ encNat) (encCSP encNe₁₂ encNat)
      (TheoryCSP (L₁.sum L₂) (unionOfTheories (L₁.completeTheory ℚ) (L₂.completeTheory ℚ)))
      (TheoryCSP ((AddNeLang L₁).sum (AddNeLang L₂))
        (unionOfTheories (@Language.completeTheory (AddNeLang L₁) ℚ (addNeStructure L₁))
          (@Language.completeTheory (AddNeLang L₂) ℚ (addNeStructure L₂)))) := by
  let _ : (AddNeLang L₁).IsRelational := addNeIsRelational L₁
  let _ : (AddNeLang L₂).IsRelational := addNeIsRelational L₂
  let _ : (AddNeLang L₁).Structure ℚ := addNeStructure L₁
  let _ : (AddNeLang L₂).Structure ℚ := addNeStructure L₂
  let _ : Finite (AtomSym (L₁.sum L₂)) := finite_atomSym_sum
  let toNe : AtomSym (L₁.sum L₂) → AtomSym ((AddNeLang L₁).sum (AddNeLang L₂))
    | .falsum => .falsum
    | .eq => .eq
    | .rel k (.inl r) => .rel k (.inl (.old r))
    | .rel k (.inr r) => .rel k (.inr (.old r))
  refine ⟨fun F => F.map fun c => ⟨toNe c.rel, c.scope⟩,
    computableInPolyTime_mapAtomSym enc₁₂ encNe₁₂ toNe, fun F => ?_⟩
  have hWF_iff := wellFormed_mapAtomSym_iff toNe (fun a => by
    cases a with | falsum => rfl | eq => rfl | rel _ r => cases r <;> rfl) F
  obtain ⟨B, stB, hgc, hcat₁, hcat₂, ⟨e₁⟩, ⟨e₂⟩⟩ :=
    exists_genericCombination_temporal (L₁ := L₁) (L₂ := L₂)
  let _ : Nonempty B := hgc.nonempty
  let _ : L₁.Structure B := leftReduct L₁ L₂ B
  let _ : L₂.Structure B := rightReduct L₁ L₂ B
  constructor
  · intro hmem
    rw [← structureCSP_genericCombination_eq_union hcat₁ hcat₂ hgc] at hmem
    obtain ⟨hWF, σ, hσ⟩ := hmem
    let stB1Ne : (AddNeLang L₁).Structure B :=
      { funMap := fun {_} f => Empty.elim f
        RelMap := fun {k} r x => match r with
          | .old r => @Structure.RelMap L₁ B (leftReduct L₁ L₂ B) k r x
          | .ne => x 0 ≠ x 1 }
    let stB2Ne : (AddNeLang L₂).Structure B :=
      { funMap := fun {_} f => Empty.elim f
        RelMap := fun {k} r x => match r with
          | .old r => @Structure.RelMap L₂ B (rightReduct L₁ L₂ B) k r x
          | .ne => x 0 ≠ x 1 }
    let stBNe : ((AddNeLang L₁).sum (AddNeLang L₂)).Structure B :=
      @PaperLib.ModelTheory.sumStructure (AddNeLang L₁) (AddNeLang L₂) B stB1Ne stB2Ne
    let eq1 : @Language.Equiv (AddNeLang L₁) B ℚ stB1Ne (addNeStructure L₁) :=
      { toEquiv := e₁.toEquiv
        map_fun' := fun {_} f => Empty.elim f
        map_rel' := fun {k} r xs => by
          cases r with
          | old r => exact e₁.map_rel' r xs
          | ne => exact e₁.toEquiv.injective.ne_iff }
    let eq2 : @Language.Equiv (AddNeLang L₂) B ℚ stB2Ne (addNeStructure L₂) :=
      { toEquiv := e₂.toEquiv
        map_fun' := fun {_} f => Empty.elim f
        map_rel' := fun {k} r xs => by
          cases r with
          | old r => exact e₂.map_rel' r xs
          | ne => exact e₂.toEquiv.injective.ne_iff }
    have hMod1 : @Theory.Model (AddNeLang L₁) B stB1Ne ((AddNeLang L₁).completeTheory ℚ) := by
      have he := (@Language.Equiv.toElementaryEmbedding (AddNeLang L₁) B ℚ stB1Ne
        (addNeStructure L₁) eq1).elementarilyEquivalent
      exact (@Theory.model_iff (AddNeLang L₁) B stB1Ne _).mpr fun ψ hψ =>
        (he.realize_sentence ψ).mpr hψ
    have hMod2 : @Theory.Model (AddNeLang L₂) B stB2Ne ((AddNeLang L₂).completeTheory ℚ) := by
      have he := (@Language.Equiv.toElementaryEmbedding (AddNeLang L₂) B ℚ stB2Ne
        (addNeStructure L₂) eq2).elementarilyEquivalent
      exact (@Theory.model_iff (AddNeLang L₂) B stB2Ne _).mpr fun ψ hψ =>
        (he.realize_sentence ψ).mpr hψ
    have hModSum : @Theory.Model ((AddNeLang L₁).sum (AddNeLang L₂)) B stBNe
        (unionOfTheories ((AddNeLang L₁).completeTheory ℚ) ((AddNeLang L₂).completeTheory ℚ)) := by
      rw [model_unionOfTheories_iff]
      refine ⟨?_, ?_⟩
      · have hE : @LHom.IsExpansionOn (AddNeLang L₁) ((AddNeLang L₁).sum (AddNeLang L₂))
            LHom.sumInl B stB1Ne stBNe :=
          { map_onFunction := fun _ _ => rfl, map_onRelation := fun _ _ => rfl }
        exact (@LHom.onTheory_model (AddNeLang L₁) ((AddNeLang L₁).sum (AddNeLang L₂)) B
          stB1Ne stBNe LHom.sumInl hE _).mpr hMod1
      · have hE : @LHom.IsExpansionOn (AddNeLang L₂) ((AddNeLang L₁).sum (AddNeLang L₂))
            LHom.sumInr B stB2Ne stBNe :=
          { map_onFunction := fun _ _ => rfl, map_onRelation := fun _ _ => rfl }
        exact (@LHom.onTheory_model (AddNeLang L₂) ((AddNeLang L₁).sum (AddNeLang L₂)) B
          stB2Ne stBNe LHom.sumInr hE _).mpr hMod2
    refine @mem_theoryCSP_of_model ((AddNeLang L₁).sum (AddNeLang L₂)) _ B inferInstance stBNe
      hModSum _ (hWF_iff.mp hWF) σ ?_
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    have h0 := hσ c₀ hc₀
    rcases c₀ with ⟨rel, sc⟩
    cases rel with
    | falsum => exact h0
    | eq => exact h0
    | rel k r => cases r <;> exact h0
  · intro hmem
    obtain ⟨M, hne, hst, hMT, σ, hσ⟩ := exists_model_of_mem_theoryCSP hmem
    let inc1 : L₁ →ᴸ AddNeLang L₁ :=
      { onFunction := fun {_} f => isEmptyElim f, onRelation := fun {_} r => .old r }
    let inc2 : L₂ →ᴸ AddNeLang L₂ :=
      { onFunction := fun {_} f => isEmptyElim f, onRelation := fun {_} r => .old r }
    let stM1 : L₁.Structure M :=
      @LHom.reduct L₁ (AddNeLang L₁) inc1 M (leftReduct (AddNeLang L₁) (AddNeLang L₂) M)
    let stM2 : L₂.Structure M :=
      @LHom.reduct L₂ (AddNeLang L₂) inc2 M (rightReduct (AddNeLang L₁) (AddNeLang L₂) M)
    let stMSum : (L₁.sum L₂).Structure M := @PaperLib.ModelTheory.sumStructure L₁ L₂ M stM1 stM2
    have hM1Ne : @Theory.Model (AddNeLang L₁) M (leftReduct (AddNeLang L₁) (AddNeLang L₂) M)
        ((AddNeLang L₁).completeTheory ℚ) := by
      have : @LHom.IsExpansionOn (AddNeLang L₁) ((AddNeLang L₁).sum (AddNeLang L₂)) LHom.sumInl M
          (leftReduct (AddNeLang L₁) (AddNeLang L₂) M) _ :=
        LHom.isExpansionOn_reduct LHom.sumInl M
      exact (@LHom.onTheory_model (AddNeLang L₁) ((AddNeLang L₁).sum (AddNeLang L₂)) M
        (leftReduct (AddNeLang L₁) (AddNeLang L₂) M) _ LHom.sumInl _ _).mp
        (Theory.model_union_iff.mp hMT).1
    have hM2Ne : @Theory.Model (AddNeLang L₂) M (rightReduct (AddNeLang L₁) (AddNeLang L₂) M)
        ((AddNeLang L₂).completeTheory ℚ) := by
      have : @LHom.IsExpansionOn (AddNeLang L₂) ((AddNeLang L₁).sum (AddNeLang L₂)) LHom.sumInr M
          (rightReduct (AddNeLang L₁) (AddNeLang L₂) M) _ :=
        LHom.isExpansionOn_reduct LHom.sumInr M
      exact (@LHom.onTheory_model (AddNeLang L₂) ((AddNeLang L₁).sum (AddNeLang L₂)) M
        (rightReduct (AddNeLang L₁) (AddNeLang L₂) M) _ LHom.sumInr _ _).mp
        (Theory.model_union_iff.mp hMT).2
    have hM1 : @Theory.Model L₁ M stM1 (L₁.completeTheory ℚ) := by
      let _ : (AddNeLang L₁).Structure M := leftReduct (AddNeLang L₁) (AddNeLang L₂) M
      have hE1Q : @LHom.IsExpansionOn L₁ (AddNeLang L₁) inc1 ℚ st₁ (addNeStructure L₁) :=
        { map_onFunction := fun f _ => isEmptyElim f, map_onRelation := fun _ _ => rfl }
      have hE1M : @LHom.IsExpansionOn L₁ (AddNeLang L₁) inc1 M stM1
          (leftReduct (AddNeLang L₁) (AddNeLang L₂) M) :=
        LHom.isExpansionOn_reduct inc1 M
      refine (@Theory.model_iff L₁ M stM1 _).mpr fun ψ hψ => ?_
      have hψQ : @Sentence.Realize (AddNeLang L₁) ℚ (addNeStructure L₁) (inc1.onSentence ψ) :=
        (@LHom.realize_onSentence L₁ (AddNeLang L₁) ℚ st₁ (addNeStructure L₁) inc1 hE1Q ψ).mpr hψ
      have hψM := (@Theory.model_iff (AddNeLang L₁) M
        (leftReduct (AddNeLang L₁) (AddNeLang L₂) M) _).mp hM1Ne (inc1.onSentence ψ) hψQ
      exact (@LHom.realize_onSentence L₁ (AddNeLang L₁) M stM1
        (leftReduct (AddNeLang L₁) (AddNeLang L₂) M) inc1 hE1M ψ).mp hψM
    have hM2 : @Theory.Model L₂ M stM2 (L₂.completeTheory ℚ) := by
      let _ : (AddNeLang L₂).Structure M := rightReduct (AddNeLang L₁) (AddNeLang L₂) M
      have hE2Q : @LHom.IsExpansionOn L₂ (AddNeLang L₂) inc2 ℚ st₂ (addNeStructure L₂) :=
        { map_onFunction := fun f _ => isEmptyElim f, map_onRelation := fun _ _ => rfl }
      have hE2M : @LHom.IsExpansionOn L₂ (AddNeLang L₂) inc2 M stM2
          (rightReduct (AddNeLang L₁) (AddNeLang L₂) M) :=
        LHom.isExpansionOn_reduct inc2 M
      refine (@Theory.model_iff L₂ M stM2 _).mpr fun ψ hψ => ?_
      have hψQ : @Sentence.Realize (AddNeLang L₂) ℚ (addNeStructure L₂) (inc2.onSentence ψ) :=
        (@LHom.realize_onSentence L₂ (AddNeLang L₂) ℚ st₂ (addNeStructure L₂) inc2 hE2Q ψ).mpr hψ
      have hψM := (@Theory.model_iff (AddNeLang L₂) M
        (rightReduct (AddNeLang L₁) (AddNeLang L₂) M) _).mp hM2Ne (inc2.onSentence ψ) hψQ
      exact (@LHom.realize_onSentence L₂ (AddNeLang L₂) M stM2
        (rightReduct (AddNeLang L₁) (AddNeLang L₂) M) inc2 hE2M ψ).mp hψM
    have hMSum : @Theory.Model (L₁.sum L₂) M stMSum
        (unionOfTheories (L₁.completeTheory ℚ) (L₂.completeTheory ℚ)) := by
      rw [model_unionOfTheories_iff]
      refine ⟨?_, ?_⟩
      · have hE : @LHom.IsExpansionOn L₁ (L₁.sum L₂) LHom.sumInl M stM1 stMSum :=
          { map_onFunction := fun _ _ => rfl, map_onRelation := fun _ _ => rfl }
        exact (@LHom.onTheory_model L₁ (L₁.sum L₂) M stM1 stMSum LHom.sumInl hE _).mpr hM1
      · have hE : @LHom.IsExpansionOn L₂ (L₁.sum L₂) LHom.sumInr M stM2 stMSum :=
          { map_onFunction := fun _ _ => rfl, map_onRelation := fun _ _ => rfl }
        exact (@LHom.onTheory_model L₂ (L₁.sum L₂) M stM2 stMSum LHom.sumInr hE _).mpr hM2
    refine @mem_theoryCSP_of_model (L₁.sum L₂) _ M hne stMSum hMSum F (hWF_iff.mpr hmem.1) σ ?_
    intro c hc
    have h0 := hσ _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
    rcases c with ⟨rel, sc⟩
    cases rel with
    | falsum => exact h0
    | eq => exact h0
    | rel k r => cases r <;> exact h0

theorem polyTimeReducible_structureCSP_of_ppDef_transport
    {L' L : Language.{0, 0}} [L'.IsRelational] [Finite (AtomSym L')]
    [st' : L'.Structure ℚ] {B : Type} [Nonempty B] [stB : L.Structure B]
    (e : B ≃ ℚ)
    (hdef : ∀ {k : ℕ} (r : L'.Relations k),
      IsPPDefinable L B {x : Fin k → B | @Structure.RelMap L' ℚ st' k r (e ∘ x)})
    (enc' : AtomSym L' ↪ List Bool) (enc : AtomSym L ↪ List Bool) :
    PolyTimeReducible (encCSP enc' encNat) (encCSP enc encNat)
      (StructureCSP L' ℚ) (StructureCSP L B) := by
  let stB' : L'.Structure B :=
    { funMap := fun f => isEmptyElim f
      RelMap := fun {k} r x => @Structure.RelMap L' ℚ st' k r (e ∘ x) }
  let eqB : @Language.Equiv L' B ℚ stB' st' :=
    { toEquiv := e, map_fun' := fun f => isEmptyElim f, map_rel' := fun _ _ => Iff.rfl }
  have hEq : @StructureCSP L' B stB' = StructureCSP L' ℚ := by
    ext F; simp only [mem_structureCSP_iff]
    refine and_congr_right fun _ => ⟨fun ⟨σ, hσ⟩ => ?_, fun ⟨σ, hσ⟩ => ?_⟩
    · exact ⟨eqB ∘ σ, (@InstanceSatisfied.map_equiv L' B ℚ stB' st' eqB σ F).mpr hσ⟩
    · exact ⟨eqB.symm ∘ σ, (@InstanceSatisfied.map_equiv L' ℚ B st' stB' eqB.symm σ F).mpr hσ⟩
  rw [← hEq]
  exact @polyTimeReducible_of_ppDef L' L _ enc' enc B inferInstance stB' stB fun k r =>
    let ⟨φ, hφ⟩ := hdef r
    ⟨φ, fun x => Set.ext_iff.mp hφ x⟩

end SignatureAndReductionHelpers

section HardnessFromBetwCyclSep

private theorem isPolymorphism_dualOp_relBetw_iff {m : ℕ} (f : (Fin m → ℚ) → ℚ) :
    IsPolymorphism (dualOp f) relBetw ↔ IsPolymorphism f relBetw := by
  have hd : dualRel relBetw = relBetw := by
    ext x; simp only [mem_dualRel_iff, mem_relBetw_iff, neg_lt_neg_iff]; tauto
  rw [isPolymorphism_dualOp_iff, hd]

private theorem isPolymorphism_dualOp_relCycl_iff {m : ℕ} (f : (Fin m → ℚ) → ℚ) :
    IsPolymorphism (dualOp f) relCycl ↔ IsPolymorphism f relCycl := by
  have hd : dualRel relCycl = {x : Fin 3 → ℚ | x ∘ ![2, 1, 0] ∈ relCycl} := by
    ext x
    simp only [mem_dualRel_iff, mem_relCycl_iff, Set.mem_ofPred_eq, neg_lt_neg_iff,
      Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    tauto
  rw [isPolymorphism_dualOp_iff, hd]
  constructor
  · intro hf rows hrows
    have h := hf (fun j => rows j ∘ ![2, 1, 0]) (fun j => by
      have hj := hrows j
      simp only [Set.mem_ofPred_eq] at hj ⊢
      convert hj using 1; ext i; fin_cases i <;> rfl)
    simp only [Set.mem_ofPred_eq, Function.comp_apply] at h
    convert h using 1; ext i; fin_cases i <;> rfl
  · intro hf rows hrows
    exact hf (fun j => rows j ∘ ![2, 1, 0]) hrows

private theorem isPolymorphism_dualOp_relSep_iff {m : ℕ} (f : (Fin m → ℚ) → ℚ) :
    IsPolymorphism (dualOp f) relSep ↔ IsPolymorphism f relSep := by
  have hd : dualRel relSep = relSep := by
    ext x
    simp only [mem_dualRel_iff, mem_relSep_iff, neg_lt_neg_iff]
    constructor <;> rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
        ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h3, h2, h1⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h2, h1⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h2, h1⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h2, h1⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h2, h1⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨h3, h2, h1⟩))
    · exact Or.inr (Or.inl ⟨h3, h2, h1⟩)
    · exact Or.inl ⟨h3, h2, h1⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h3, h2, h1⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h2, h1⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h2, h1⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h2, h1⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h2, h1⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨h3, h2, h1⟩))
    · exact Or.inr (Or.inl ⟨h3, h2, h1⟩)
    · exact Or.inl ⟨h3, h2, h1⟩
  rw [isPolymorphism_dualOp_iff, hd]

private theorem not_canonical_relBetw :
    (∀ c : ℚ, ¬IsPolymorphism (fun _ : Fin 1 → ℚ => c) relBetw) ∧
    ¬IsPolymorphism opMin relBetw ∧ ¬IsPolymorphism opMi relBetw ∧
    ¬IsPolymorphism opMx relBetw ∧ ¬IsPolymorphism opLl relBetw := by
  let M : Fin 2 → Fin 3 → ℚ := ![![0, 1, 2], ![2, 1, 0] ]
  have hM : ∀ j : Fin 2, M j ∈ relBetw := fun j => by
    fin_cases j
    · exact Or.inl ⟨by norm_num [M], by norm_num [M]⟩
    · exact Or.inr ⟨by norm_num [M], by norm_num [M]⟩
  have c0 : (fun j : Fin 2 => M j 0) = ![0, 2] := by ext j; fin_cases j <;> rfl
  have c1 : (fun j : Fin 2 => M j 1) = ![1, 1] := by ext j; fin_cases j <;> rfl
  have c2 : (fun j : Fin 2 => M j 2) = ![2, 0] := by ext j; fin_cases j <;> rfl
  refine ⟨fun c hc => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h := hc (fun _ => ![0, 1, 2]) (fun _ => Or.inl ⟨by norm_num, by norm_num⟩)
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact lt_irrefl c h1
  · have hm := h M hM
    simp only [mem_relBetw_iff, c0, c1, c2] at hm
    simp only [opMin_eq] at hm
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> norm_num at h1 h2
  · have hm := h M hM
    simp only [mem_relBetw_iff, c0, c1, c2] at hm
    have h01 : opMi ![0, 2] < opMi ![1, 1] := by
      rw [opMi_lt_iff]; refine ⟨Or.inl (by norm_num), ?_⟩
      rintro (h1 | ⟨h1, _⟩) <;> norm_num at h1
    have h21 : opMi ![2, 0] < opMi ![1, 1] := by
      rw [opMi_lt_iff]; refine ⟨Or.inl (by norm_num), ?_⟩
      rintro (h1 | ⟨h1, _⟩) <;> norm_num at h1
    rcases hm with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
  · have hm := h M hM
    simp only [mem_relBetw_iff, c0, c1, c2] at hm
    have h01 : opMx ![0, 2] < opMx ![1, 1] := by
      rw [opMx_lt_iff]; simp only [mxPreorder_iff]; refine ⟨Or.inl (by norm_num), ?_⟩
      rintro (h1 | ⟨h1, _⟩) <;> norm_num at h1
    have h21 : opMx ![2, 0] < opMx ![1, 1] := by
      rw [opMx_lt_iff]; simp only [mxPreorder_iff]; refine ⟨Or.inl (by norm_num), ?_⟩
      rintro (h1 | ⟨h1, _⟩) <;> norm_num at h1
    rcases hm with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
  · have hm := h M hM
    simp only [mem_relBetw_iff, c0, c1, c2] at hm
    have h01 : opLl ![0, 2] < opLl ![1, 1] := by rw [opLl_lt_iff]; left; norm_num
    have h21 : opLl ![2, 0] < opLl ![1, 1] := by
      rw [opLl_lt_iff]; right; right; left; exact ⟨by norm_num, by norm_num, by norm_num⟩
    rcases hm with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith

private theorem not_canonical_relCycl :
    (∀ c : ℚ, ¬IsPolymorphism (fun _ : Fin 1 → ℚ => c) relCycl) ∧
    ¬IsPolymorphism opMin relCycl ∧ ¬IsPolymorphism opMi relCycl ∧
    ¬IsPolymorphism opMx relCycl ∧ ¬IsPolymorphism opLl relCycl := by
  let M : Fin 2 → Fin 3 → ℚ := ![![0, 1, 2], ![2, 0, 1] ]
  have hM : ∀ j : Fin 2, M j ∈ relCycl := fun j => by
    fin_cases j
    · exact Or.inl ⟨by norm_num [M], by norm_num [M]⟩
    · exact Or.inr (Or.inl ⟨by norm_num [M], by norm_num [M]⟩)
  have c0 : (fun j : Fin 2 => M j 0) = ![0, 2] := by ext j; fin_cases j <;> rfl
  have c1 : (fun j : Fin 2 => M j 1) = ![1, 0] := by ext j; fin_cases j <;> rfl
  have c2 : (fun j : Fin 2 => M j 2) = ![2, 1] := by ext j; fin_cases j <;> rfl
  refine ⟨fun c hc => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h := hc (fun _ => ![0, 1, 2]) (fun _ => Or.inl ⟨by norm_num, by norm_num⟩)
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact lt_irrefl c h1
  · have hm := h M hM
    simp only [mem_relCycl_iff, c0, c1, c2] at hm
    simp only [opMin_eq] at hm
    rcases hm with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
    · norm_num at h1
    · norm_num at h2
    · norm_num at h1
  · have hm := h M hM
    simp only [mem_relCycl_iff, c0, c1, c2] at hm
    have h10 : opMi ![1, 0] < opMi ![0, 2] := by
      rw [opMi_lt_iff]; refine ⟨Or.inr ⟨by norm_num, by norm_num [miRank_eq]⟩, ?_⟩
      rintro (h1 | ⟨_, h1⟩) <;> norm_num [miRank_eq] at h1
    have h02 : opMi ![0, 2] < opMi ![2, 1] := by
      rw [opMi_lt_iff]; refine ⟨Or.inl (by norm_num), ?_⟩
      rintro (h1 | ⟨h1, _⟩) <;> norm_num at h1
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  · have hm := h M hM
    simp only [mem_relCycl_iff, c0, c1, c2] at hm
    have h01 : opMx ![0, 2] = opMx ![1, 0] := by
      apply le_antisymm <;>
        { rw [opMx_le_iff]; right; exact ⟨by norm_num, by norm_num [mxRank_eq]⟩ }
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  · let N : Fin 2 → Fin 3 → ℚ := ![![-2, 1, 2], ![1, 2, -1] ]
    have hN : ∀ j : Fin 2, N j ∈ relCycl := fun j => by
      fin_cases j
      · exact Or.inl ⟨by norm_num [N], by norm_num [N]⟩
      · exact Or.inr (Or.inr ⟨by norm_num [N], by norm_num [N]⟩)
    have d0 : (fun j : Fin 2 => N j 0) = ![-2, 1] := by ext j; fin_cases j <;> rfl
    have d1 : (fun j : Fin 2 => N j 1) = ![1, 2] := by ext j; fin_cases j <;> rfl
    have d2 : (fun j : Fin 2 => N j 2) = ![2, -1] := by ext j; fin_cases j <;> rfl
    have hn := h N hN
    simp only [mem_relCycl_iff, d0, d1, d2] at hn
    have h02 : opLl ![-2, 1] < opLl ![2, -1] := by rw [opLl_lt_iff]; left; norm_num
    have h21 : opLl ![2, -1] < opLl ![1, 2] := by
      rw [opLl_lt_iff]; right; right; left; exact ⟨by norm_num, by norm_num, by norm_num⟩
    rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith

private theorem not_canonical_relSep :
    (∀ c : ℚ, ¬IsPolymorphism (fun _ : Fin 1 → ℚ => c) relSep) ∧
    ¬IsPolymorphism opMin relSep ∧ ¬IsPolymorphism opMi relSep ∧
    ¬IsPolymorphism opMx relSep ∧ ¬IsPolymorphism opLl relSep := by
  let M : Fin 2 → Fin 4 → ℚ := ![![0, 2, 1, 3], ![2, 0, 1, 3] ]
  have hM : ∀ j : Fin 2, M j ∈ relSep := fun j => by
    fin_cases j
    · exact Or.inl ⟨by norm_num [M], by norm_num [M], by norm_num [M]⟩
    · exact Or.inr (Or.inl ⟨by norm_num [M], by norm_num [M], by norm_num [M]⟩)
  have c0 : (fun j : Fin 2 => M j 0) = ![0, 2] := by ext j; fin_cases j <;> rfl
  have c1 : (fun j : Fin 2 => M j 1) = ![2, 0] := by ext j; fin_cases j <;> rfl
  have c2 : (fun j : Fin 2 => M j 2) = ![1, 1] := by ext j; fin_cases j <;> rfl
  have c3 : (fun j : Fin 2 => M j 3) = ![3, 3] := by ext j; fin_cases j <;> rfl
  refine ⟨fun c hc => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h := hc (fun _ => ![0, 2, 1, 3])
      (fun _ => Or.inl ⟨by norm_num, by norm_num, by norm_num⟩)
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ |
      ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact lt_irrefl c h1
  · have hm := h M hM
    simp only [mem_relSep_iff, opMin_eq] at hm
    norm_num [M] at hm
  · have hm := h M hM
    simp only [mem_relSep_iff, c0, c1, c2, c3] at hm
    have h02 : opMi ![0, 2] < opMi ![1, 1] := by
      rw [opMi_lt_iff]; refine ⟨Or.inl (by norm_num), ?_⟩
      rintro (h1 | ⟨h1, _⟩) <;> norm_num at h1
    have h12 : opMi ![2, 0] < opMi ![1, 1] := by
      rw [opMi_lt_iff]; refine ⟨Or.inl (by norm_num), ?_⟩
      rintro (h1 | ⟨h1, _⟩) <;> norm_num at h1
    have h23 : opMi ![1, 1] < opMi ![3, 3] := by
      rw [opMi_lt_iff]; refine ⟨Or.inl (by norm_num), ?_⟩
      rintro (h1 | ⟨h1, _⟩) <;> norm_num at h1
    rcases hm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> linarith
  · have hm := h M hM
    simp only [mem_relSep_iff, c0, c1, c2, c3] at hm
    have h02 : opMx ![0, 2] < opMx ![1, 1] := by
      rw [opMx_lt_iff]; simp only [mxPreorder_iff]; refine ⟨Or.inl (by norm_num), ?_⟩
      rintro (h1 | ⟨h1, _⟩) <;> norm_num at h1
    have h12 : opMx ![2, 0] < opMx ![1, 1] := by
      rw [opMx_lt_iff]; simp only [mxPreorder_iff]; refine ⟨Or.inl (by norm_num), ?_⟩
      rintro (h1 | ⟨h1, _⟩) <;> norm_num at h1
    have h23 : opMx ![1, 1] < opMx ![3, 3] := by
      rw [opMx_lt_iff]; simp only [mxPreorder_iff]; refine ⟨Or.inl (by norm_num), ?_⟩
      rintro (h1 | ⟨h1, _⟩) <;> norm_num at h1
    rcases hm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> linarith
  · have hm := h M hM
    simp only [mem_relSep_iff, c0, c1, c2, c3] at hm
    have h02 : opLl ![0, 2] < opLl ![1, 1] := by rw [opLl_lt_iff]; left; norm_num
    have h12 : opLl ![2, 0] < opLl ![1, 1] := by
      rw [opLl_lt_iff]; right; right; left; exact ⟨by norm_num, by norm_num, by norm_num⟩
    have h23 : opLl ![1, 1] < opLl ![3, 3] := by
      rw [opLl_lt_iff]; right; right; left; exact ⟨by norm_num, by norm_num, by norm_num⟩
    rcases hm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> linarith

theorem npHard_of_ppDef_betw_cycl_sep (L : Language.{0, 0}) [L.IsRelational]
    [Finite (AtomSym L)] [L.Structure ℚ] [IsTemporalStructure L]
    (enc : AtomSym L ↪ List Bool)
    (h : IsPPDefinable L ℚ relBetw ∨ IsPPDefinable L ℚ relCycl ∨ IsPPDefinable L ℚ relSep) :
    NPHard (encCSP enc encNat) (StructureCSP L ℚ) := by
  have hkill : ∀ {k : ℕ} {R : Set (Fin k → ℚ)}, IsPPDefinable L ℚ R →
      (∀ c : ℚ, ¬IsPolymorphism (fun _ : Fin 1 → ℚ => c) R) →
      ¬IsPolymorphism opMin R → ¬IsPolymorphism opMi R →
      ¬IsPolymorphism opMx R → ¬IsPolymorphism opLl R →
      (∀ (f : (Fin 2 → ℚ) → ℚ), IsPolymorphism (dualOp f) R ↔ IsPolymorphism f R) →
      NPHard (encCSP enc encNat) (StructureCSP L ℚ) := by
    intro k R hR hc hmin hmi hmx hll hdual
    exact (temporal_csp_npComplete_of_not_canonical_polymorphism L enc
      (fun ⟨c, hfc⟩ => hc c (hR.isPolymorphism le_rfl hfc))
      (fun hf => hmin (hR.isPolymorphism (by decide) hf))
      (fun hf => hmi (hR.isPolymorphism (by decide) hf))
      (fun hf => hmx (hR.isPolymorphism (by decide) hf))
      (fun hf => hll (hR.isPolymorphism (by decide) hf))
      (fun hf => hmin ((hdual opMin).mp (hR.isPolymorphism (by decide) hf)))
      (fun hf => hmi ((hdual opMi).mp (hR.isPolymorphism (by decide) hf)))
      (fun hf => hmx ((hdual opMx).mp (hR.isPolymorphism (by decide) hf)))
      (fun hf => hll ((hdual opLl).mp (hR.isPolymorphism (by decide) hf)))).2
  rcases h with hB | hC | hS
  · exact hkill hB not_canonical_relBetw.1 not_canonical_relBetw.2.1
      not_canonical_relBetw.2.2.1 not_canonical_relBetw.2.2.2.1 not_canonical_relBetw.2.2.2.2
      isPolymorphism_dualOp_relBetw_iff
  · exact hkill hC not_canonical_relCycl.1 not_canonical_relCycl.2.1
      not_canonical_relCycl.2.2.1 not_canonical_relCycl.2.2.2.1 not_canonical_relCycl.2.2.2.2
      isPolymorphism_dualOp_relCycl_iff
  · exact hkill hS not_canonical_relSep.1 not_canonical_relSep.2.1
      not_canonical_relSep.2.2.1 not_canonical_relSep.2.2.2.1 not_canonical_relSep.2.2.2.2
      isPolymorphism_dualOp_relSep_iff

end HardnessFromBetwCyclSep

section MasterReductionAndTheorem1_1

private theorem exists_rat_order_embedding_of_strictOrder {M : Type*} {k : ℕ}
    (s : Fin k → M) (hs_inj : Function.Injective s)
    (ltM : M → M → Prop)
    (hirr : ∀ a, ¬ltM a a)
    (htrans : ∀ a b c, ltM a b → ltM b c → ltM a c)
    (htrich : ∀ a b, a = b ∨ ltM a b ∨ ltM b a) :
    ∃ q : Fin k → ℚ, Function.Injective q ∧
      ∀ i j : Fin k, q i < q j ↔ ltM (s i) (s j) := by
  classical
  let q : Fin k → ℚ := fun i => ((Finset.univ.filter fun t : Fin k => ltM (s t) (s i)).card : ℚ)
  have hfwd : ∀ i j : Fin k, ltM (s i) (s j) → q i < q j := fun i j hij => by
    have hss : (Finset.univ.filter fun t : Fin k => ltM (s t) (s i)) ⊂
        (Finset.univ.filter fun t : Fin k => ltM (s t) (s j)) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun t ht => ?_, fun heq => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        exact htrans _ _ _ ht hij
      · have hi : i ∈ Finset.univ.filter (fun t : Fin k => ltM (s t) (s j)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩
        rw [← heq] at hi
        exact hirr (s i) (Finset.mem_filter.mp hi).2
    exact Nat.cast_lt.mpr (Finset.card_lt_card hss)
  have hiff : ∀ i j : Fin k, q i < q j ↔ ltM (s i) (s j) := fun i j => by
    refine ⟨fun hlt => ?_, hfwd i j⟩
    rcases htrich (s i) (s j) with heq | h1 | h2
    · rw [hs_inj heq] at hlt; exact absurd hlt (lt_irrefl _)
    · exact h1
    · exact absurd (lt_trans hlt (hfwd j i h2)) (lt_irrefl _)
  refine ⟨q, fun i j heq => ?_, hiff⟩
  rcases htrich (s i) (s j) with h | h1 | h2
  · exact hs_inj h
  · exact absurd (heq ▸ hfwd i j h1) (lt_irrefl _)
  · exact absurd (heq ▸ hfwd j i h2) (lt_irrefl _)

theorem polyTimeReducible_ratLtJ_ratLt_of_ppDef
    (L₁ L₂ : Language.{0, 0}) [L₁.IsRelational] [L₂.IsRelational]
    [Finite (AtomSym L₁)] [Finite (AtomSym L₂)]
    [st₁ : Language.Structure L₁ ℚ] [st₂ : Language.Structure L₂ ℚ]
    [ht₁ : IsTemporalStructure L₁] [ht₂ : IsTemporalStructure L₂]
    {B : Type} [stB : (L₁.sum L₂).Structure B]
    (hgc : IsGenericCombination L₁ L₂ ℚ ℚ B)
    (f₁ f₂ : B ≃ ℚ)
    (hf₁_inv : ∀ (g : @Language.Equiv L₁ B B (leftReduct L₁ L₂ B) (leftReduct L₁ L₂ B)),
      ∀ a b : B, f₁ a < f₁ b → f₁ (g a) < f₁ (g b))
    (hf₂_inv : ∀ (g : @Language.Equiv L₂ B B (rightReduct L₁ L₂ B) (rightReduct L₁ L₂ B)),
      ∀ a b : B, f₂ a < f₂ b → f₂ (g a) < f₂ (g b))
    (hlt₁ : IsPPDefinable (L₁.sum L₂) B {p : Fin 2 → B | f₁ (p 0) < f₁ (p 1)})
    (hJ₁ : IsPPDefinable (L₁.sum L₂) B {x : Fin 3 → B | f₁ ∘ x ∈ relJ})
    (hlt₂ : IsPPDefinable (L₁.sum L₂) B {p : Fin 2 → B | f₂ (p 0) < f₂ (p 1)})
    (encSrc : AtomSym (RatLtJLang.sum RatLtLang) ↪ List Bool)
    (encDst : AtomSym (L₁.sum L₂) ↪ List Bool) :
    PolyTimeReducible (encCSP encSrc encNat) (encCSP encDst encNat)
      (TheoryCSP (RatLtJLang.sum RatLtLang)
        (unionOfTheories (RatLtJLang.completeTheory ℚ) (RatLtLang.completeTheory ℚ)))
      (TheoryCSP (L₁.sum L₂)
        (unionOfTheories (L₁.completeTheory ℚ) (L₂.completeTheory ℚ))) := by
  classical
  let _ : Nonempty B := hgc.nonempty
  let _ : L₁.Structure B := leftReduct L₁ L₂ B
  let _ : L₂.Structure B := rightReduct L₁ L₂ B
  let _ : Countable (Σ l, L₁.Relations l) := countable_rels_of_finite_atomSym
  let _ : Countable (Σ l, L₂.Relations l) := countable_rels_of_finite_atomSym
  have hcat₁ := IsTemporalStructure.isOmegaCategorical L₁
  have hcat₂ := IsTemporalStructure.isOmegaCategorical L₂
  let stB1 : RatLtJLang.Structure B :=
    { funMap := fun f => isEmptyElim f
      RelMap := fun {k} r x => match r with
        | .lt => f₁ (x 0) < f₁ (x 1)
        | .relJ => f₁ ∘ x ∈ relJ }
  let stB2 : RatLtLang.Structure B :=
    { funMap := fun f => isEmptyElim f
      RelMap := fun {k} r x => match r with
        | .lt => f₂ (x 0) < f₂ (x 1) }
  let stB' : (RatLtJLang.sum RatLtLang).Structure B :=
    @PaperLib.ModelTheory.sumStructure RatLtJLang RatLtLang B stB1 stB2
  have hEqB' : @StructureCSP (RatLtJLang.sum RatLtLang) B stB' =
      TheoryCSP (RatLtJLang.sum RatLtLang)
        (unionOfTheories (RatLtJLang.completeTheory ℚ) (RatLtLang.completeTheory ℚ)) := by
    ext F
    constructor
    · rintro ⟨hWF, σ, hσ⟩
      let eq1 : @Language.Equiv RatLtJLang B ℚ stB1 ratLtJStructure :=
        { toEquiv := f₁, map_fun' := fun f => isEmptyElim f
          map_rel' := fun r _ => by cases r <;> exact Iff.rfl }
      let eq2 : @Language.Equiv RatLtLang B ℚ stB2 ratLtStructure :=
        { toEquiv := f₂, map_fun' := fun f => isEmptyElim f
          map_rel' := fun r _ => by cases r; exact Iff.rfl }
      have hMod1 : @Theory.Model RatLtJLang B stB1 (RatLtJLang.completeTheory ℚ) := by
        have he := (@Language.Equiv.toElementaryEmbedding RatLtJLang B ℚ stB1
          ratLtJStructure eq1).elementarilyEquivalent
        exact (@Theory.model_iff RatLtJLang B stB1 _).mpr fun ψ hψ =>
          (he.realize_sentence ψ).mpr hψ
      have hMod2 : @Theory.Model RatLtLang B stB2 (RatLtLang.completeTheory ℚ) := by
        have he := (@Language.Equiv.toElementaryEmbedding RatLtLang B ℚ stB2
          ratLtStructure eq2).elementarilyEquivalent
        exact (@Theory.model_iff RatLtLang B stB2 _).mpr fun ψ hψ =>
          (he.realize_sentence ψ).mpr hψ
      have hModSum : @Theory.Model (RatLtJLang.sum RatLtLang) B stB'
          (unionOfTheories (RatLtJLang.completeTheory ℚ) (RatLtLang.completeTheory ℚ)) := by
        rw [model_unionOfTheories_iff]
        refine ⟨?_, ?_⟩
        · have hE : @LHom.IsExpansionOn RatLtJLang (RatLtJLang.sum RatLtLang)
              LHom.sumInl B stB1 stB' :=
            { map_onFunction := fun _ _ => rfl, map_onRelation := fun _ _ => rfl }
          exact (@LHom.onTheory_model RatLtJLang (RatLtJLang.sum RatLtLang) B
            stB1 stB' LHom.sumInl hE _).mpr hMod1
        · have hE : @LHom.IsExpansionOn RatLtLang (RatLtJLang.sum RatLtLang)
              LHom.sumInr B stB2 stB' :=
            { map_onFunction := fun _ _ => rfl, map_onRelation := fun _ _ => rfl }
          exact (@LHom.onTheory_model RatLtLang (RatLtJLang.sum RatLtLang) B
            stB2 stB' LHom.sumInr hE _).mpr hMod2
      exact @mem_theoryCSP_of_model (RatLtJLang.sum RatLtLang) _ B inferInstance stB' hModSum F
        hWF σ hσ
    · intro hmem
      obtain ⟨M, hne, hstM, hMT, σ, hσ⟩ := exists_model_of_mem_theoryCSP hmem
      have hM1 : @Theory.Model RatLtJLang M (leftReduct RatLtJLang RatLtLang M)
          (RatLtJLang.completeTheory ℚ) := by
        have : @LHom.IsExpansionOn RatLtJLang (RatLtJLang.sum RatLtLang) LHom.sumInl M
            (leftReduct RatLtJLang RatLtLang M) _ := LHom.isExpansionOn_reduct LHom.sumInl M
        exact (@LHom.onTheory_model RatLtJLang (RatLtJLang.sum RatLtLang) M
          (leftReduct RatLtJLang RatLtLang M) _ LHom.sumInl _ _).mp
          (Theory.model_union_iff.mp hMT).1
      have hM2 : @Theory.Model RatLtLang M (rightReduct RatLtJLang RatLtLang M)
          (RatLtLang.completeTheory ℚ) := by
        have : @LHom.IsExpansionOn RatLtLang (RatLtJLang.sum RatLtLang) LHom.sumInr M
            (rightReduct RatLtJLang RatLtLang M) _ := LHom.isExpansionOn_reduct LHom.sumInr M
        exact (@LHom.onTheory_model RatLtLang (RatLtJLang.sum RatLtLang) M
          (rightReduct RatLtJLang RatLtLang M) _ LHom.sumInr _ _).mp
          (Theory.model_union_iff.mp hMT).2
      let _ : RatLtJLang.Structure M := leftReduct RatLtJLang RatLtLang M
      let _ : RatLtLang.Structure M := rightReduct RatLtJLang RatLtLang M
      let lt1M (a b : M) : Prop :=
        @Structure.RelMap RatLtJLang M (leftReduct RatLtJLang RatLtLang M) 2 .lt ![a, b]
      let relJM (a b c : M) : Prop :=
        @Structure.RelMap RatLtJLang M (leftReduct RatLtJLang RatLtLang M) 3 .relJ ![a, b, c]
      let lt2M (a b : M) : Prop :=
        @Structure.RelMap RatLtLang M (rightReduct RatLtJLang RatLtLang M) 2 .lt ![a, b]
      have hlt1_irr : ∀ a : M, ¬lt1M a a := fun a => by
        let φ : RatLtJLang.Sentence :=
          ∀' (Relations.boundedFormula RatLtJRel.lt
            ![Term.var (Sum.inr 0), Term.var (Sum.inr 0)]).not
        have hQ : ℚ ⊨ φ := by
          simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
            BoundedFormula.realize_not]
          intro x; exact lt_irrefl x
        have hMφ := (@Theory.model_iff RatLtJLang M (leftReduct RatLtJLang RatLtLang M) _).mp
          hM1 φ hQ
        simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
          BoundedFormula.realize_not] at hMφ
        intro h
        apply hMφ a
        change Structure.RelMap (L := RatLtJLang) RatLtJRel.lt _
        dsimp only [lt1M] at h; convert h using 1; ext i; fin_cases i <;> rfl
      have hlt1_trans : ∀ a b c : M, lt1M a b → lt1M b c → lt1M a c := fun a b c hab hbc => by
        let φ : RatLtJLang.Sentence :=
          ∀' ∀' ∀' ((Relations.boundedFormula RatLtJRel.lt
            ![Term.var (Sum.inr 0), Term.var (Sum.inr 1)]).imp
            ((Relations.boundedFormula RatLtJRel.lt
              ![Term.var (Sum.inr 1), Term.var (Sum.inr 2)]).imp
              (Relations.boundedFormula RatLtJRel.lt
                ![Term.var (Sum.inr 0), Term.var (Sum.inr 2)])))
        have hQ : ℚ ⊨ φ := by
          simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
            BoundedFormula.realize_imp]
          intro x y z; exact lt_trans
        have hMφ := (@Theory.model_iff RatLtJLang M (leftReduct RatLtJLang RatLtLang M) _).mp
          hM1 φ hQ
        simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
          BoundedFormula.realize_imp] at hMφ
        have h := hMφ a b c
          (by change Structure.RelMap (L := RatLtJLang) RatLtJRel.lt _
              dsimp only [lt1M] at hab; convert hab using 1; ext i; fin_cases i <;> rfl)
          (by change Structure.RelMap (L := RatLtJLang) RatLtJRel.lt _
              dsimp only [lt1M] at hbc; convert hbc using 1; ext i; fin_cases i <;> rfl)
        change Structure.RelMap (L := RatLtJLang) RatLtJRel.lt _ at h
        dsimp only [lt1M]; convert h using 1; ext i; fin_cases i <;> rfl
      have hlt1_trich : ∀ a b : M, a = b ∨ lt1M a b ∨ lt1M b a := fun a b => by
        let φ : RatLtJLang.Sentence :=
          ∀' ∀' ((Term.var (Sum.inr 0) =' Term.var (Sum.inr 1)) ⊔
            ((Relations.boundedFormula RatLtJRel.lt ![Term.var (Sum.inr 0), Term.var (Sum.inr 1)]) ⊔
             (Relations.boundedFormula RatLtJRel.lt ![Term.var (Sum.inr 1), Term.var (Sum.inr 0)])))
        have hQ : ℚ ⊨ φ := by
          simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
            BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
            Term.realize_var, Sum.elim_inr]
          intro x y
          rcases lt_trichotomy x y with h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        have hMφ := (@Theory.model_iff RatLtJLang M (leftReduct RatLtJLang RatLtLang M) _).mp
          hM1 φ hQ
        simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
          BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
          Term.realize_var, Sum.elim_inr] at hMφ
        rcases hMφ a b with h | h | h
        · exact Or.inl h
        · refine Or.inr (Or.inl ?_)
          change Structure.RelMap (L := RatLtJLang) RatLtJRel.lt _ at h
          dsimp only [lt1M]; convert h using 1; ext i; fin_cases i <;> rfl
        · refine Or.inr (Or.inr ?_)
          change Structure.RelMap (L := RatLtJLang) RatLtJRel.lt _ at h
          dsimp only [lt1M]; convert h using 1; ext i; fin_cases i <;> rfl
      have hJ_iff : ∀ a b c : M, relJM a b c ↔ a = b ∨ (lt1M c a ∧ lt1M c b) := fun a b c => by
        let φ : RatLtJLang.Sentence :=
          ∀' ∀' ∀' ((Relations.boundedFormula RatLtJRel.relJ
            ![Term.var (Sum.inr 0), Term.var (Sum.inr 1), Term.var (Sum.inr 2)]).iff
            ((Term.var (Sum.inr 0) =' Term.var (Sum.inr 1)) ⊔
              ((Relations.boundedFormula RatLtJRel.lt
                  ![Term.var (Sum.inr 2), Term.var (Sum.inr 0)]) ⊓
               (Relations.boundedFormula RatLtJRel.lt
                  ![Term.var (Sum.inr 2), Term.var (Sum.inr 1)]))))
        have hQ : ℚ ⊨ φ := by
          simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
            BoundedFormula.realize_iff, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
            BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr]
          intro x y z; exact Iff.rfl
        have hMφ := (@Theory.model_iff RatLtJLang M (leftReduct RatLtJLang RatLtLang M) _).mp
          hM1 φ hQ
        simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
          BoundedFormula.realize_iff, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
          BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr] at hMφ
        have h := hMφ a b c
        change Structure.RelMap (L := RatLtJLang) RatLtJRel.relJ _ ↔
          a = b ∨ (Structure.RelMap (L := RatLtJLang) RatLtJRel.lt _ ∧
            Structure.RelMap (L := RatLtJLang) RatLtJRel.lt _) at h
        dsimp only [relJM, lt1M]
        convert h using 1
        · rw [iff_eq_eq]; congr 1; ext i; fin_cases i <;> rfl
        · refine or_congr Iff.rfl (and_congr ?_ ?_)
          · rw [iff_eq_eq]; congr 1; ext i; fin_cases i <;> rfl
          · rw [iff_eq_eq]; congr 1; ext i; fin_cases i <;> rfl
      have hlt2_irr : ∀ a : M, ¬lt2M a a := fun a => by
        let φ : RatLtLang.Sentence :=
          ∀' (Relations.boundedFormula RatLtRel.lt
            ![Term.var (Sum.inr 0), Term.var (Sum.inr 0)]).not
        have hQ : ℚ ⊨ φ := by
          simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
            BoundedFormula.realize_not]
          intro x; exact lt_irrefl x
        have hMφ := (@Theory.model_iff RatLtLang M (rightReduct RatLtJLang RatLtLang M) _).mp
          hM2 φ hQ
        simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
          BoundedFormula.realize_not] at hMφ
        intro h
        apply hMφ a
        change Structure.RelMap (L := RatLtLang) RatLtRel.lt _
        dsimp only [lt2M] at h; convert h using 1; ext i; fin_cases i <;> rfl
      have hlt2_trans : ∀ a b c : M, lt2M a b → lt2M b c → lt2M a c := fun a b c hab hbc => by
        let φ : RatLtLang.Sentence :=
          ∀' ∀' ∀' ((Relations.boundedFormula RatLtRel.lt
            ![Term.var (Sum.inr 0), Term.var (Sum.inr 1)]).imp
            ((Relations.boundedFormula RatLtRel.lt
              ![Term.var (Sum.inr 1), Term.var (Sum.inr 2)]).imp
              (Relations.boundedFormula RatLtRel.lt
                ![Term.var (Sum.inr 0), Term.var (Sum.inr 2)])))
        have hQ : ℚ ⊨ φ := by
          simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
            BoundedFormula.realize_imp]
          intro x y z; exact lt_trans
        have hMφ := (@Theory.model_iff RatLtLang M (rightReduct RatLtJLang RatLtLang M) _).mp
          hM2 φ hQ
        simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
          BoundedFormula.realize_imp] at hMφ
        have h := hMφ a b c
          (by change Structure.RelMap (L := RatLtLang) RatLtRel.lt _
              dsimp only [lt2M] at hab; convert hab using 1; ext i; fin_cases i <;> rfl)
          (by change Structure.RelMap (L := RatLtLang) RatLtRel.lt _
              dsimp only [lt2M] at hbc; convert hbc using 1; ext i; fin_cases i <;> rfl)
        change Structure.RelMap (L := RatLtLang) RatLtRel.lt _ at h
        dsimp only [lt2M]; convert h using 1; ext i; fin_cases i <;> rfl
      have hlt2_trich : ∀ a b : M, a = b ∨ lt2M a b ∨ lt2M b a := fun a b => by
        let φ : RatLtLang.Sentence :=
          ∀' ∀' ((Term.var (Sum.inr 0) =' Term.var (Sum.inr 1)) ⊔
            ((Relations.boundedFormula RatLtRel.lt ![Term.var (Sum.inr 0), Term.var (Sum.inr 1)]) ⊔
             (Relations.boundedFormula RatLtRel.lt ![Term.var (Sum.inr 1), Term.var (Sum.inr 0)])))
        have hQ : ℚ ⊨ φ := by
          simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
            BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
            Term.realize_var, Sum.elim_inr]
          intro x y
          rcases lt_trichotomy x y with h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        have hMφ := (@Theory.model_iff RatLtLang M (rightReduct RatLtJLang RatLtLang M) _).mp
          hM2 φ hQ
        simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
          BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
          Term.realize_var, Sum.elim_inr] at hMφ
        rcases hMφ a b with h | h | h
        · exact Or.inl h
        · refine Or.inr (Or.inl ?_)
          change Structure.RelMap (L := RatLtLang) RatLtRel.lt _ at h
          dsimp only [lt2M]; convert h using 1; ext i; fin_cases i <;> rfl
        · refine Or.inr (Or.inr ?_)
          change Structure.RelMap (L := RatLtLang) RatLtRel.lt _ at h
          dsimp only [lt2M]; convert h using 1; ext i; fin_cases i <;> rfl
      let V : Finset ℕ := F.vars.toFinset
      let S : Finset M := V.image σ
      let k : ℕ := S.card
      let enum : Fin k ≃ S := S.equivFin.symm
      let s : Fin k → M := fun i => (enum i).1
      have hs_inj : Function.Injective s := fun i j h => enum.injective (Subtype.ext h)
      obtain ⟨q₁, hq₁_inj, hq₁_ord⟩ :=
        exists_rat_order_embedding_of_strictOrder s hs_inj lt1M hlt1_irr hlt1_trans hlt1_trich
      obtain ⟨q₂, hq₂_inj, hq₂_ord⟩ :=
        exists_rat_order_embedding_of_strictOrder s hs_inj lt2M hlt2_irr hlt2_trans hlt2_trich
      obtain ⟨d, ⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩ :=
        hgc.orbit_inter_nonempty k (f₁.symm ∘ q₁) (f₂.symm ∘ q₂)
          (f₁.symm.injective.comp hq₁_inj) (f₂.symm.injective.comp hq₂_inj)
      have hd1_lt : ∀ i j : Fin k, lt1M (s i) (s j) → f₁ (d i) < f₁ (d j) := fun i j hij => by
        have hdi : d i = g₁ (f₁.symm (q₁ i)) := (congrFun hg₁ i).symm
        have hdj : d j = g₁ (f₁.symm (q₁ j)) := (congrFun hg₁ j).symm
        rw [hdi, hdj]
        exact hf₁_inv g₁ _ _ (by simp [(hq₁_ord i j).mpr hij])
      have hd2_lt : ∀ i j : Fin k, lt2M (s i) (s j) → f₂ (d i) < f₂ (d j) := fun i j hij => by
        have hdi : d i = g₂ (f₂.symm (q₂ i)) := (congrFun hg₂ i).symm
        have hdj : d j = g₂ (f₂.symm (q₂ j)) := (congrFun hg₂ j).symm
        rw [hdi, hdj]
        exact hf₂_inv g₂ _ _ (by simp [(hq₂_ord i j).mpr hij])
      let τ : ℕ → B := fun v =>
        if hv : v ∈ V then d (enum.symm ⟨σ v, Finset.mem_image_of_mem σ hv⟩)
        else Classical.arbitrary B
      have hτ_var : ∀ v ∈ V, ∃ i : Fin k, s i = σ v ∧ τ v = d i := fun v hv => by
        refine ⟨enum.symm ⟨σ v, Finset.mem_image_of_mem σ hv⟩, by simp [s], by simp [τ, hv]⟩
      refine ⟨hmem.1, τ, fun c hc => ?_⟩
      have hsat := hσ c hc
      have hsc_mem : ∀ v ∈ c.scope, v ∈ V := fun v hv =>
        List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨c, hc, hv⟩)
      rcases c with ⟨rel, sc⟩
      cases rel with
      | falsum => exact hsat
      | eq =>
        obtain ⟨hlen, heq⟩ := hsat
        change sc.length = 2 at hlen
        refine ⟨hlen, ?_⟩
        have hv0 : sc[0]'(by omega) ∈ V := hsc_mem _ (List.getElem_mem _)
        have hv1 : sc[1]'(by omega) ∈ V := hsc_mem _ (List.getElem_mem _)
        obtain ⟨i0, hs0, hτ0⟩ := hτ_var _ hv0
        obtain ⟨i1, hs1, hτ1⟩ := hτ_var _ hv1
        rw [hτ0, hτ1, hs_inj (hs0.trans (heq.trans hs1.symm))]
      | rel ar r =>
        obtain ⟨hlen, hrel⟩ := hsat
        change sc.length = ar at hlen
        refine ⟨hlen, ?_⟩
        cases r with
        | inl r =>
          cases r with
          | lt =>
            have hv0 : sc[0]'(by omega) ∈ V := hsc_mem _ (List.getElem_mem _)
            have hv1 : sc[1]'(by omega) ∈ V := hsc_mem _ (List.getElem_mem _)
            obtain ⟨i0, hs0, hτ0⟩ := hτ_var _ hv0
            obtain ⟨i1, hs1, hτ1⟩ := hτ_var _ hv1
            change f₁ (τ (sc[0]'(by omega))) < f₁ (τ (sc[1]'(by omega)))
            rw [hτ0, hτ1]
            apply hd1_lt
            rw [hs0, hs1]
            change Structure.RelMap (L := RatLtJLang.sum RatLtLang) (Sum.inl RatLtJRel.lt) _
            convert hrel using 1; ext idx; fin_cases idx <;> rfl
          | relJ =>
            have hv0 : sc[0]'(by omega) ∈ V := hsc_mem _ (List.getElem_mem _)
            have hv1 : sc[1]'(by omega) ∈ V := hsc_mem _ (List.getElem_mem _)
            have hv2 : sc[2]'(by omega) ∈ V := hsc_mem _ (List.getElem_mem _)
            obtain ⟨i0, hs0, hτ0⟩ := hτ_var _ hv0
            obtain ⟨i1, hs1, hτ1⟩ := hτ_var _ hv1
            obtain ⟨i2, hs2, hτ2⟩ := hτ_var _ hv2
            have hJ0 : relJM (s i0) (s i1) (s i2) := by
              rw [hs0, hs1, hs2]
              change Structure.RelMap (L := RatLtJLang.sum RatLtLang) (Sum.inl RatLtJRel.relJ) _
              convert hrel using 1; ext idx; fin_cases idx <;> rfl
            change f₁ (τ (sc[0]'(by omega))) = f₁ (τ (sc[1]'(by omega))) ∨
              (f₁ (τ (sc[2]'(by omega))) < f₁ (τ (sc[0]'(by omega))) ∧
               f₁ (τ (sc[2]'(by omega))) < f₁ (τ (sc[1]'(by omega))))
            rw [hτ0, hτ1, hτ2]
            rcases (hJ_iff _ _ _).mp hJ0 with heq | ⟨h20, h21⟩
            · exact Or.inl (congrArg (fun i => f₁ (d i)) (hs_inj heq))
            · exact Or.inr ⟨hd1_lt _ _ h20, hd1_lt _ _ h21⟩
        | inr r =>
          cases r with
          | lt =>
            have hv0 : sc[0]'(by omega) ∈ V := hsc_mem _ (List.getElem_mem _)
            have hv1 : sc[1]'(by omega) ∈ V := hsc_mem _ (List.getElem_mem _)
            obtain ⟨i0, hs0, hτ0⟩ := hτ_var _ hv0
            obtain ⟨i1, hs1, hτ1⟩ := hτ_var _ hv1
            change f₂ (τ (sc[0]'(by omega))) < f₂ (τ (sc[1]'(by omega)))
            rw [hτ0, hτ1]
            apply hd2_lt
            rw [hs0, hs1]
            change Structure.RelMap (L := RatLtJLang.sum RatLtLang) (Sum.inr RatLtRel.lt) _
            convert hrel using 1; ext idx; fin_cases idx <;> rfl
  rw [← hEqB', ← structureCSP_genericCombination_eq_union hcat₁ hcat₂ hgc]
  let _ : Finite (AtomSym (RatLtJLang.sum RatLtLang)) := finite_atomSym_sum
  refine @polyTimeReducible_of_ppDef (RatLtJLang.sum RatLtLang) (L₁.sum L₂) _ encSrc encDst B
    inferInstance stB' stB fun k r => ?_
  cases r with
  | inl r =>
    cases r with
    | lt => let ⟨φ, hφ⟩ := hlt₁; exact ⟨φ, fun x => Set.ext_iff.mp hφ x⟩
    | relJ => let ⟨φ, hφ⟩ := hJ₁; exact ⟨φ, fun x => Set.ext_iff.mp hφ x⟩
  | inr r =>
    cases r with
    | lt => let ⟨φ, hφ⟩ := hlt₂; exact ⟨φ, fun x => Set.ext_iff.mp hφ x⟩


end MasterReductionAndTheorem1_1

end Papers.arxiv_2012_05682
