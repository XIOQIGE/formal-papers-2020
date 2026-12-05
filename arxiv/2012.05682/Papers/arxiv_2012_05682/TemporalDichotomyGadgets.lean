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

public import PaperLib.Computability.Complexity.ConstraintSatisfaction
public import PaperLib.Logic.Temporal.Operations
public import PaperLib.ModelTheory.Fraisse.GenericCombination
import PaperLib.Logic.Temporal.ClassificationPillar
import PaperLib.Logic.Temporal.NormalForms
import PaperLib.ModelTheory.TypeSpace.RyllNardzewski
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Four-Gadget Single-Orbit Collapse for Generic Temporal Combinations (`arXiv:2012.05682`, §6.2)

This module proves the single-orbit collapse and four-gadget lemma used in the hardness proof of
**Theorem 1.1 (`thm:dichotomyExpansionsQ`, `LMCS-Revision.tex:1963–2035`)** of Bodirsky, Greiner,
and Rydval (*Tractable Combinations of Temporal CSPs*, `arXiv:2012.05682`, `LMCS` 18(2:11), 2022):

* `AddNeLang`: expansion of a relational signature `L` by a fresh binary symbol for `≠`.
* `exists_ppDef_orbit_lt1`: single-orbit equality collapse over existential witnesses in a generic
  combination `B`, yielding a pp-definable `L₁.sum L₂`-relation covering the full `Aut(L₂, ℚ)`-orbit
  of an injective tuple `a₀` while linearly ordering coordinates by `<₁`.
* `exists_ppDef_lt_or_ne_in_genericCombination`: if `(L₁, ℚ)` pp-defines `<₁` and `(L₂, ℚ)` is not
  preserved by all permutations, then the generic combination `B` pp-defines either `<₂` (with `<₂`
  invariant under `Aut(L₂, ℚ)`) or `≠`.
-/

public section

namespace Papers.arxiv_2012_05682

open FirstOrder FirstOrder.Language Cslib.Logic PaperLib.ModelTheory PaperLib.UniversalAlgebra
open PaperLib.Temporal PaperLib.CSP

section AddNeHelpers

/-- Relation symbols of `L` expanded by a fresh binary symbol `ne` interpreted as `≠`. -/
inductive AddNeRel (L : Language.{0, 0}) : ℕ → Type where
  | old {k : ℕ} (r : L.Relations k) : AddNeRel L k
  | ne : AddNeRel L 2

/-- Signature obtained from `L` by adding a binary disequality relation symbol. -/
@[expose] def AddNeLang (L : Language.{0, 0}) : Language.{0, 0} where
  Functions _ := Empty
  Relations := AddNeRel L

/-- `AddNeLang L` is relational. -/
theorem addNeIsRelational (L : Language.{0, 0}) : (AddNeLang L).IsRelational :=
  fun _ => Empty.instIsEmpty

/-- Canonical structure on `ℚ` interpreting `.old r` as in `L` and `.ne` as `≠`. -/
@[expose, instance_reducible]
def addNeStructure (L : Language.{0, 0}) [st : L.Structure ℚ] :
    (AddNeLang L).Structure ℚ where
  funMap := fun {_} f => Empty.elim f
  RelMap
    | .old r, x => @Structure.RelMap L ℚ st _ r x
    | .ne, x => x 0 ≠ x 1

theorem finite_atomSym_addNe {L : Language.{0, 0}} [Finite (AtomSym L)] :
    Finite (AtomSym (AddNeLang L)) := by
  let f : AtomSym (AddNeLang L) → AtomSym L ⊕ Unit
    | .falsum => .inl .falsum
    | .eq => .inl .eq
    | .rel k (.old r) => .inl (.rel k r)
    | .rel _ .ne => .inr ()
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
        | ne => simp [f] at hab
    | ne =>
      cases b with
      | falsum => simp [f] at hab | eq => simp [f] at hab
      | rel _ r₂ => cases r₂ with | old _ => simp [f] at hab | ne => rfl

theorem countable_rels_of_finite_atomSym {L : Language.{0, 0}} [Finite (AtomSym L)] :
    Countable (Σ l, L.Relations l) := by
  have : Finite (Σ l, L.Relations l) :=
    Finite.of_injective (fun p : Σ l, L.Relations l => AtomSym.rel p.1 p.2) fun a b h => by
      rcases a with ⟨_, r₁⟩; rcases b with ⟨_, r₂⟩; cases h; rfl
  infer_instance

theorem isTemporalStructure_addNe (L : Language.{0, 0}) [L.IsRelational] [L.Structure ℚ]
    [ht : IsTemporalStructure L] :
    @IsTemporalStructure (AddNeLang L) (addNeIsRelational L) (addNeStructure L) := by
  let _ : (AddNeLang L).IsRelational := addNeIsRelational L
  let _ : (AddNeLang L).Structure ℚ := addNeStructure L
  refine ⟨fun {k} r => ?_⟩
  cases r with
  | old r => exact ht.definable_rel r
  | ne => exact isTemporalRelation_relNe

theorem not_hasConstantEndomorphism_addNe {L : Language.{0, 0}}
    [L.Structure ℚ] :
    ¬@HasConstantEndomorphism (AddNeLang L) ℚ (addNeStructure L) := by
  let _ : (AddNeLang L).IsRelational := addNeIsRelational L
  rintro ⟨c, hc⟩
  have h01 : @Structure.RelMap (AddNeLang L) ℚ (addNeStructure L) 2 .ne ![(0 : ℚ), 1] := by
    change (0 : ℚ) ≠ 1; norm_num
  have hcc := (@isStructurePolymorphism_iff_forall_rel (AddNeLang L) _ ℚ
    (addNeStructure L) 1 _).mp hc AddNeRel.ne (fun _ => ![(0 : ℚ), 1]) (fun _ => h01)
  exact hcc rfl

theorem not_permInv_addNe {L : Language.{0, 0}} [L.IsRelational] [L.Structure ℚ]
    (h : ¬IsPreservedByAllPermutations L ℚ) :
    ¬@IsPreservedByAllPermutations (AddNeLang L) ℚ (addNeStructure L) := by
  let _ : (AddNeLang L).Structure ℚ := addNeStructure L
  intro hall
  apply h
  intro π
  obtain ⟨g, hg⟩ := hall π
  refine ⟨{ toEquiv := g.toEquiv
            map_fun' := fun f => isEmptyElim f
            map_rel' := fun r xs => g.map_rel' (.old r) xs }, hg⟩

theorem isPolymorphism_relNe_of_injective {m : ℕ} [NeZero m] {f : (Fin m → ℚ) → ℚ}
    (hf : Function.Injective f) : IsPolymorphism f relNe := by
  intro rows hrows heq
  exact hrows (0 : Fin m) (congrFun (hf heq) (0 : Fin m))

theorem hasEPDefOfNe_addNe {L : Language.{0, 0}} [L.Structure ℚ] :
    HasEPDefOfNe (AddNeLang L) (@Language.completeTheory (AddNeLang L) ℚ (addNeStructure L)) := by
  let _ : (AddNeLang L).Structure ℚ := addNeStructure L
  refine ⟨[⟨0, [.rel AddNeRel.ne ![Sum.inl 0, Sum.inl 1] ]⟩], ?_⟩
  intro M _ _ hM a b
  let φ : (AddNeLang L).Sentence :=
    ∀' ∀' ((Term.var (Sum.inr 0) =' Term.var (Sum.inr 1)).not.iff
      (Relations.boundedFormula AddNeRel.ne ![Term.var (Sum.inr 0), Term.var (Sum.inr 1)]))
  have hQ : ℚ ⊨ φ := by
    simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
      BoundedFormula.realize_iff, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
      Relations.boundedFormula, Term.realize_var, Sum.elim_inr]
    intro x y; exact Iff.rfl
  have hMφ : M ⊨ φ := (@Theory.model_iff (AddNeLang L) M _ _).mp hM φ hQ
  simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_iff, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    Relations.boundedFormula, Term.realize_var, Sum.elim_inr] at hMφ
  have hab := hMφ a b
  change a ≠ b ↔ Structure.RelMap (L := AddNeLang L) AddNeRel.ne
      (fun i => Term.realize (Sum.elim (default : Empty → M) (Fin.snoc (Fin.snoc default a) b))
        ((![Term.var (Sum.inr (0 : Fin 2)), Term.var (Sum.inr 1)] :
          Fin 2 → (AddNeLang L).Term (Empty ⊕ Fin 2)) i)) at hab
  have hv : (fun i : Fin 2 =>
      Term.realize (Sum.elim (default : Empty → M) (Fin.snoc (Fin.snoc default a) b))
        ((![Term.var (Sum.inr (0 : Fin 2)), Term.var (Sum.inr 1)] :
          Fin 2 → (AddNeLang L).Term (Empty ⊕ Fin 2)) i)) = ![a, b] := by
    ext i; fin_cases i <;> rfl
  rw [hv] at hab
  rw [hab]
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, PPFormula.realize_iff]
  constructor
  · intro h
    refine ⟨Fin.elim0, fun at_ hat => ?_⟩
    subst hat
    change Structure.RelMap (L := AddNeLang L) AddNeRel.ne
      (Sum.elim ![a, b] Fin.elim0 ∘ ![Sum.inl 0, Sum.inl 1])
    convert h using 1; ext i; fin_cases i <;> rfl
  · rintro ⟨_, h⟩
    have h' : Structure.RelMap (L := AddNeLang L) AddNeRel.ne
        (Sum.elim ![a, b] _ ∘ ![Sum.inl 0, Sum.inl 1]) := h _ rfl
    convert h' using 1; ext i; fin_cases i <;> rfl

end AddNeHelpers

section SingleOrbitCollapseAndFourGadgets

private theorem isPPDefinable_iInter_finset {L : Language.{0, 0}} {M : Type} [L.Structure M]
    {V ι : Type*} (s : Finset ι) (R : ι → Set (V → M))
    (hR : ∀ i ∈ s, IsPPDefinable L M (R i)) :
    IsPPDefinable L M {v : V → M | ∀ i ∈ s, v ∈ R i} := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨⟨0, []⟩, ?_⟩
    ext v; simp [PPFormula.realize_iff]
  | insert a s ha ih =>
    have h1 := hR a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hR i (Finset.mem_insert_of_mem hi)
    convert h1.inter h2 using 1
    ext v; simp [Set.mem_inter_iff]

private theorem isPPDefinable_iInter_list {L : Language.{0, 0}} {M : Type} [L.Structure M]
    {V α : Type*} (l : List α) (R : α → Set (V → M))
    (hR : ∀ a ∈ l, IsPPDefinable L M (R a)) :
    IsPPDefinable L M {v : V → M | ∀ a ∈ l, v ∈ R a} := by
  induction l with
  | nil =>
    refine ⟨⟨0, []⟩, ?_⟩
    ext v; simp [PPFormula.realize_iff]
  | cons a l ih =>
    have h1 := hR a List.mem_cons_self
    have h2 := ih fun x hx => hR x (List.mem_cons_of_mem a hx)
    convert h1.inter h2 using 1
    ext v; simp [Set.mem_inter_iff]

theorem isPPDefinable_liftLeft {L₁ L₂ : Language.{0, 0}}
    {B : Type} [stB : (L₁.sum L₂).Structure B] [st₁ : L₁.Structure ℚ]
    (e₁ : @Language.Equiv L₁ B ℚ (leftReduct L₁ L₂ B) st₁)
    {k : ℕ} {R : Set (Fin k → ℚ)} (hR : IsPPDefinable L₁ ℚ R) :
    IsPPDefinable (L₁.sum L₂) B {x : Fin k → B | e₁ ∘ x ∈ R} := by
  let _ : L₁.Structure B := leftReduct L₁ L₂ B
  obtain ⟨φ, hφ⟩ := hR
  let liftAtom : PPAtom L₁ (Fin k ⊕ Fin φ.numQuant) →
      PPAtom (L₁.sum L₂) (Fin k ⊕ Fin φ.numQuant)
    | .falsum => .falsum
    | .varEq u v => .varEq u v
    | .rel r xs => .rel (.inl r) xs
  refine ⟨⟨φ.numQuant, φ.atoms.map liftAtom⟩, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, hφ, PPFormula.realize_iff, List.mem_map]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨e₁.symm ∘ w, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    have ha' := hw a ha
    have helim : e₁ ∘ Sum.elim x (e₁.symm ∘ w) = Sum.elim (e₁ ∘ x) w := by
      ext (i | j) <;> simp
    cases a with
    | falsum => exact ha'
    | varEq u v =>
      change Sum.elim x (e₁.symm ∘ w) u = Sum.elim x (e₁.symm ∘ w) v
      have h1 : e₁ (Sum.elim x (e₁.symm ∘ w) u) = e₁ (Sum.elim x (e₁.symm ∘ w) v) := by
        simpa [Function.comp_apply] using
          (congrFun helim u).trans (ha'.trans (congrFun helim v).symm)
      exact e₁.toEquiv.injective h1
    | rel r xs =>
      change @Structure.RelMap L₁ B (leftReduct L₁ L₂ B) _ r (Sum.elim x (e₁.symm ∘ w) ∘ xs)
      change @Structure.RelMap L₁ ℚ st₁ _ r (Sum.elim (e₁ ∘ x) w ∘ xs) at ha'
      rw [← e₁.map_rel' r]
      convert ha' using 1; ext i; exact congrFun helim (xs i)
  · rintro ⟨y, hy⟩
    refine ⟨e₁ ∘ y, fun a ha => ?_⟩
    have ha' := hy _ ⟨a, ha, rfl⟩
    have helim : e₁ ∘ Sum.elim x y = Sum.elim (e₁ ∘ x) (e₁ ∘ y) := by
      ext (i | j) <;> rfl
    cases a with
    | falsum => exact ha'
    | varEq u v =>
      change Sum.elim (e₁ ∘ x) (e₁ ∘ y) u = Sum.elim (e₁ ∘ x) (e₁ ∘ y) v
      exact (congrFun helim u).symm.trans ((congrArg e₁ ha').trans (congrFun helim v))
    | rel r xs =>
      change @Structure.RelMap L₁ ℚ st₁ _ r (Sum.elim (e₁ ∘ x) (e₁ ∘ y) ∘ xs)
      have hcomp : Sum.elim (e₁ ∘ x) (e₁ ∘ y) ∘ xs = e₁ ∘ (Sum.elim x y ∘ xs) := by
        ext i; exact (congrFun helim (xs i)).symm
      rw [hcomp]
      exact (e₁.map_rel' r _).mpr ha'

theorem isPPDefinable_liftRight {L₁ L₂ : Language.{0, 0}}
    {B : Type} [stB : (L₁.sum L₂).Structure B] [st₂ : L₂.Structure ℚ]
    (e₂ : @Language.Equiv L₂ B ℚ (rightReduct L₁ L₂ B) st₂)
    {k : ℕ} {R : Set (Fin k → ℚ)} (hR : IsPPDefinable L₂ ℚ R) :
    IsPPDefinable (L₁.sum L₂) B {x : Fin k → B | e₂ ∘ x ∈ R} := by
  let _ : L₂.Structure B := rightReduct L₁ L₂ B
  obtain ⟨φ, hφ⟩ := hR
  let liftAtom : PPAtom L₂ (Fin k ⊕ Fin φ.numQuant) →
      PPAtom (L₁.sum L₂) (Fin k ⊕ Fin φ.numQuant)
    | .falsum => .falsum
    | .varEq u v => .varEq u v
    | .rel r xs => .rel (.inr r) xs
  refine ⟨⟨φ.numQuant, φ.atoms.map liftAtom⟩, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, hφ, PPFormula.realize_iff, List.mem_map]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨e₂.symm ∘ w, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    have ha' := hw a ha
    have helim : e₂ ∘ Sum.elim x (e₂.symm ∘ w) = Sum.elim (e₂ ∘ x) w := by
      ext (i | j) <;> simp
    cases a with
    | falsum => exact ha'
    | varEq u v =>
      change Sum.elim x (e₂.symm ∘ w) u = Sum.elim x (e₂.symm ∘ w) v
      have h1 : e₂ (Sum.elim x (e₂.symm ∘ w) u) = e₂ (Sum.elim x (e₂.symm ∘ w) v) := by
        simpa [Function.comp_apply] using
          (congrFun helim u).trans (ha'.trans (congrFun helim v).symm)
      exact e₂.toEquiv.injective h1
    | rel r xs =>
      change @Structure.RelMap L₂ B (rightReduct L₁ L₂ B) _ r (Sum.elim x (e₂.symm ∘ w) ∘ xs)
      change @Structure.RelMap L₂ ℚ st₂ _ r (Sum.elim (e₂ ∘ x) w ∘ xs) at ha'
      rw [← e₂.map_rel' r]
      convert ha' using 1; ext i; exact congrFun helim (xs i)
  · rintro ⟨y, hy⟩
    refine ⟨e₂ ∘ y, fun a ha => ?_⟩
    have ha' := hy _ ⟨a, ha, rfl⟩
    have helim : e₂ ∘ Sum.elim x y = Sum.elim (e₂ ∘ x) (e₂ ∘ y) := by
      ext (i | j) <;> rfl
    cases a with
    | falsum => exact ha'
    | varEq u v =>
      change Sum.elim (e₂ ∘ x) (e₂ ∘ y) u = Sum.elim (e₂ ∘ x) (e₂ ∘ y) v
      exact (congrFun helim u).symm.trans ((congrArg e₂ ha').trans (congrFun helim v))
    | rel r xs =>
      change @Structure.RelMap L₂ ℚ st₂ _ r (Sum.elim (e₂ ∘ x) (e₂ ∘ y) ∘ xs)
      have hcomp : Sum.elim (e₂ ∘ x) (e₂ ∘ y) ∘ xs = e₂ ∘ (Sum.elim x y ∘ xs) := by
        ext i; exact (congrFun helim (xs i)).symm
      rw [hcomp]
      exact (e₂.map_rel' r _).mpr ha'

private theorem orderIso_of_isTemporalStructure {L : Language.{0, 0}} [L.IsRelational]
    [st : L.Structure ℚ] [ht : IsTemporalStructure L] (α : ℚ ≃o ℚ) :
    ∀ {k : ℕ} (r : L.Relations k) (x : Fin k → ℚ),
      Structure.RelMap r (α ∘ x) ↔ Structure.RelMap r x := fun {k} r x => by
  have hrel := ht.definable_rel r
  constructor
  · intro h
    simpa [Function.comp_def] using hrel.map_orderIso α.symm h
  · intro h
    exact hrel.map_orderIso α h

private def orderIsoToEquiv {L : Language.{0, 0}} [L.IsRelational]
    [st : L.Structure ℚ] [ht : IsTemporalStructure L] (α : ℚ ≃o ℚ) : ℚ ≃[L] ℚ where
  toEquiv := α.toEquiv
  map_fun' f := isEmptyElim f
  map_rel' r xs := orderIso_of_isTemporalStructure α r xs

private theorem orderIso_between_injective_same_order {n : ℕ} (a b : Fin n → ℚ)
    (hord : ∀ i j : Fin n, a i ≤ a j ↔ b i ≤ b j) :
    ∃ α : ℚ ≃o ℚ, b = α ∘ a := by
  classical
  let sA : Finset ℚ := Finset.univ.image a
  let src : Fin sA.card → ℚ := fun t => sA.orderEmbOfFin rfl t
  have hpick : ∀ t : Fin sA.card, ∃ i : Fin n, a i = src t := fun t => by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (sA.orderEmbOfFin_mem rfl t)
    exact ⟨i, hi⟩
  let dst : Fin sA.card → ℚ := fun t => b (hpick t).choose
  have hdst : StrictMono dst := by
    intro t₁ t₂ ht
    have hlt : src t₁ < src t₂ := (sA.orderEmbOfFin rfl).strictMono ht
    rw [← (hpick t₁).choose_spec, ← (hpick t₂).choose_spec] at hlt
    have hle := (hord _ _).mp hlt.le
    have hne : dst t₁ ≠ dst t₂ := fun heq => not_le_of_gt hlt ((hord _ _).mpr heq.ge)
    exact lt_of_le_of_ne hle hne
  obtain ⟨α, hα⟩ := exists_rat_orderIso_interpolating src dst (sA.orderEmbOfFin rfl).strictMono hdst
  refine ⟨α, ?_⟩
  ext i
  have hi : a i ∈ (sA : Set ℚ) := Finset.mem_image_of_mem a (Finset.mem_univ i)
  rw [← Finset.range_orderEmbOfFin sA rfl] at hi
  obtain ⟨t, ht⟩ := hi
  have heq_a : a (hpick t).choose = a i := (hpick t).choose_spec.trans ht
  have heq_b : b (hpick t).choose = b i :=
    le_antisymm ((hord _ _).mp heq_a.le) ((hord _ _).mp heq_a.ge)
  change b i = α (a i)
  rw [← ht, hα t]
  exact heq_b.symm

/-- **Single-orbit collapse lemma** (airtight repair of `LMCS-Revision.tex:1970–1986`).
Given a relation `R ⊆ ℚⁿ` pp-definable in `(L₂; ≠)`, an injective tuple `a₀ ∈ R`, and a
permutation `π : Equiv.Perm (Fin n)`, there is a relation `S ⊆ Bⁿ` pp-definable in the generic
combination `B` such that:
1. `x ∈ S` implies `e₂ ∘ x ∈ R` and `e₁ ∘ x` is strictly ordered according to `π`;
2. every `x` with `e₂ ∘ x` in the full `Aut(L₂, ℚ)`-orbit of `a₀` and `e₁ ∘ x` strictly ordered
   according to `π` belongs to `S`;
3. `S` is shift-invariant: if `x ∈ S`, `e₂ ∘ x'` is in the `Aut(L₂, ℚ)`-orbit of `e₂ ∘ x`, and
   `e₁ ∘ x'` is strictly ordered according to `π`, then `x' ∈ S`. -/
private theorem exists_ppDef_orbit_lt1
    {L₁ L₂ : Language.{0, 0}}
    [st₁ : Language.Structure L₁ ℚ] [st₂ : Language.Structure L₂ ℚ]
    {B : Type} [stB : (L₁.sum L₂).Structure B]
    (hgc : IsGenericCombination L₁ L₂ ℚ ℚ B)
    (e₁ : @Language.Equiv L₁ B ℚ (leftReduct L₁ L₂ B) st₁)
    (e₂ : @Language.Equiv L₂ B ℚ (rightReduct L₁ L₂ B) st₂)
    (hlt₁ : IsPPDefinable L₁ ℚ relLt)
    {n : ℕ} {R : Set (Fin n → ℚ)}
    (hR : @IsPPDefinable (AddNeLang L₂) ℚ (addNeStructure L₂) (Fin n) R)
    (a₀ : Fin n → ℚ) (ha₀ : a₀ ∈ R) (ha₀_inj : Function.Injective a₀)
    (π : Equiv.Perm (Fin n)) :
    ∃ S : Set (Fin n → B),
      IsPPDefinable (L₁.sum L₂) B S ∧
      (∀ x : Fin n → B, x ∈ S →
        e₂ ∘ x ∈ R ∧ ∀ i j : Fin n, π i < π j → e₁ (x i) < e₁ (x j)) ∧
      (∀ x : Fin n → B, (∃ g₂ : ℚ ≃[L₂] ℚ, e₂ ∘ x = g₂ ∘ a₀) →
        (∀ i j : Fin n, π i < π j → e₁ (x i) < e₁ (x j)) → x ∈ S) ∧
      (∀ (x x' : Fin n → B), x ∈ S →
        (∃ g₂ : ℚ ≃[L₂] ℚ, e₂ ∘ x' = g₂ ∘ (e₂ ∘ x)) →
        (∀ i j : Fin n, π i < π j → e₁ (x' i) < e₁ (x' j)) → x' ∈ S) := by
  classical
  let _ : L₁.Structure B := leftReduct L₁ L₂ B
  let _ : L₂.Structure B := rightReduct L₁ L₂ B
  let _ : (AddNeLang L₂).Structure ℚ := addNeStructure L₂
  obtain ⟨φ, hφ⟩ := hR
  have ha₀_real : φ.Realize ℚ a₀ := by rw [hφ] at ha₀; exact ha₀
  obtain ⟨b₀, hb₀⟩ := ha₀_real
  let V_new : Finset ℚ := (Finset.univ.image b₀).filter fun val => ∀ i : Fin n, a₀ i ≠ val
  let q : ℕ := V_new.card
  let eNew : Fin q ≃ V_new := V_new.equivFin.symm
  let κ : Fin n ⊕ Fin φ.numQuant → Fin n ⊕ Fin q
    | .inl i => .inl i
    | .inr j =>
      if h : ∃ i : Fin n, a₀ i = b₀ j then .inl h.choose
      else .inr (eNew.symm ⟨b₀ j, Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem b₀ (Finset.mem_univ j), fun i hi => h ⟨i, hi⟩⟩⟩)
  let w₀ : Fin n ⊕ Fin q → ℚ := Sum.elim a₀ (fun t => (eNew t).1)
  have hw₀_κ : w₀ ∘ κ = Sum.elim a₀ b₀ := by
    ext z
    cases z with
    | inl i => rfl
    | inr j =>
      simp only [Function.comp_apply, κ]
      split_ifs with h
      · exact h.choose_spec
      · simp [w₀]
  have hw₀_inj : Function.Injective w₀ := by
    intro u v huv
    cases u with
    | inl i₁ =>
      cases v with
      | inl i₂ => exact congrArg Sum.inl (ha₀_inj huv)
      | inr t₂ => exact absurd huv ((Finset.mem_filter.mp (eNew t₂).2).2 i₁)
    | inr t₁ =>
      cases v with
      | inl i₂ => exact absurd huv.symm ((Finset.mem_filter.mp (eNew t₁).2).2 i₂)
      | inr t₂ => exact congrArg Sum.inr (eNew.injective (Subtype.ext huv))
  let fullRank : Fin n ⊕ Fin q → ℕ := Sum.elim (fun i => (π i).1) (fun t => n + t.1)
  have hfullRank_inj : Function.Injective fullRank := by
    intro u v huv
    cases u with
    | inl i₁ =>
      cases v with
      | inl i₂ => exact congrArg Sum.inl (π.injective (Fin.ext huv))
      | inr t₂ => have := (π i₁).2; dsimp [fullRank] at huv; omega
    | inr t₁ =>
      cases v with
      | inl i₂ => have := (π i₂).2; dsimp [fullRank] at huv; omega
      | inr t₂ => dsimp [fullRank] at huv; exact congrArg Sum.inr (Fin.ext (by omega))
  let atomProp (a : PPAtom (AddNeLang L₂) (Fin n ⊕ Fin φ.numQuant))
      (z : Fin n ⊕ Fin q → B) : Prop :=
    match a with
    | .rel (.old r) xs => @Structure.RelMap (L₁.sum L₂) B stB _ (.inr r) (z ∘ κ ∘ xs)
    | _ => True
  let bodyRel : Set ((Fin n ⊕ Fin q) → B) :=
    {z | (∀ a ∈ φ.atoms, atomProp a z) ∧
         (∀ u v : Fin n ⊕ Fin q, fullRank u < fullRank v → e₁ (z u) < e₁ (z v))}
  let S : Set (Fin n → B) := {x | ∃ y : Fin q → B, Sum.elim x y ∈ bodyRel}
  have hlt₁_B : IsPPDefinable (L₁.sum L₂) B {p : Fin 2 → B | e₁ (p 0) < e₁ (p 1)} :=
    isPPDefinable_liftLeft e₁ hlt₁
  have hS_pp : IsPPDefinable (L₁.sum L₂) B S := by
    apply IsPPDefinable.exists_fin
    have h1 : IsPPDefinable (L₁.sum L₂) B
        {z : Fin n ⊕ Fin q → B | ∀ a ∈ φ.atoms, atomProp a z} := by
      refine isPPDefinable_iInter_list φ.atoms (fun a => {z | atomProp a z}) fun a _ => ?_
      cases a with
      | falsum => exact ⟨⟨0, []⟩, by ext z; simp [atomProp, PPFormula.realize_iff]⟩
      | varEq _ _ => exact ⟨⟨0, []⟩, by ext z; simp [atomProp, PPFormula.realize_iff]⟩
      | rel r xs =>
        cases r with
        | old r => exact IsPPDefinable.rel (L := L₁.sum L₂) (Sum.inr r) (κ ∘ xs)
        | ne => exact ⟨⟨0, []⟩, by ext z; simp [atomProp, PPFormula.realize_iff]⟩
    have h2 : IsPPDefinable (L₁.sum L₂) B
        {z : Fin n ⊕ Fin q → B |
          ∀ p ∈ (Finset.univ : Finset ((Fin n ⊕ Fin q) × (Fin n ⊕ Fin q))),
            fullRank p.1 < fullRank p.2 → e₁ (z p.1) < e₁ (z p.2)} := by
      refine isPPDefinable_iInter_finset (L := L₁.sum L₂) Finset.univ
        (fun p : (Fin n ⊕ Fin q) × (Fin n ⊕ Fin q) =>
          {z : Fin n ⊕ Fin q → B | fullRank p.1 < fullRank p.2 → e₁ (z p.1) < e₁ (z p.2)})
        fun p _ => ?_
      by_cases hlt : fullRank p.1 < fullRank p.2
      · have hpre := hlt₁_B.preimage_comp (W := Fin n ⊕ Fin q) ![p.1, p.2]
        convert hpre using 1
        ext z; simp [hlt, Function.comp_apply]
      · exact ⟨⟨0, []⟩, by ext z; simp [hlt, PPFormula.realize_iff]⟩
    convert h1.inter h2 using 1
    ext z; simp [bodyRel, Set.mem_inter_iff]
  have hS_upper : ∀ x : Fin n → B, x ∈ S →
      e₂ ∘ x ∈ R ∧ ∀ i j : Fin n, π i < π j → e₁ (x i) < e₁ (x j) := by
    rintro x ⟨y, hy_atoms, hy_ord⟩
    refine ⟨?_, fun i j hij => hy_ord (.inl i) (.inl j) hij⟩
    rw [hφ]
    refine ⟨fun j => e₂ (Sum.elim x y (κ (.inr j))), fun a ha => ?_⟩
    have h0 := hb₀ a ha
    have hcomp_eq : Sum.elim (e₂ ∘ x) (fun j => e₂ (Sum.elim x y (κ (.inr j)))) =
        e₂ ∘ Sum.elim x y ∘ κ := by
      ext (i | j) <;> rfl
    rw [hcomp_eq]
    cases a with
    | falsum => exact False.elim h0
    | varEq u v =>
      have hw0eq : w₀ (κ u) = w₀ (κ v) := by
        simpa [Function.comp_apply, ← hw₀_κ] using h0
      have hkeq : κ u = κ v := hw₀_inj hw0eq
      change e₂ (Sum.elim x y (κ u)) = e₂ (Sum.elim x y (κ v))
      rw [hkeq]
    | rel r xs =>
      cases r with
      | old r =>
        have hrel := hy_atoms _ ha
        change @Structure.RelMap L₂ B (rightReduct L₁ L₂ B) _ r (Sum.elim x y ∘ κ ∘ xs) at hrel
        exact (e₂.map_rel' r _).mpr hrel
      | ne =>
        have hw0ne : w₀ (κ (xs 0)) ≠ w₀ (κ (xs 1)) := by
          change Sum.elim a₀ b₀ (xs 0) ≠ Sum.elim a₀ b₀ (xs 1) at h0
          simpa [Function.comp_apply, ← hw₀_κ] using h0
        have hkne : κ (xs 0) ≠ κ (xs 1) := fun h => hw0ne (congrArg w₀ h)
        have hrank_ne : fullRank (κ (xs 0)) ≠ fullRank (κ (xs 1)) :=
          fun h => hkne (hfullRank_inj h)
        have he1_ne : e₁ (Sum.elim x y (κ (xs 0))) ≠ e₁ (Sum.elim x y (κ (xs 1))) := by
          rcases lt_or_gt_of_ne hrank_ne with hlt | hgt
          · exact (hy_ord _ _ hlt).ne
          · exact (hy_ord _ _ hgt).ne'
        change e₂ (Sum.elim x y (κ (xs 0))) ≠ e₂ (Sum.elim x y (κ (xs 1)))
        exact fun h => he1_ne (congrArg e₁ (e₂.toEquiv.injective h))
  have hlift_witness : ∀ (x : Fin n → B) (y₂ : Fin q → ℚ),
      (∀ i j : Fin n, π i < π j → e₁ (x i) < e₁ (x j)) →
      Function.Injective y₂ →
      (∀ t : Fin q, y₂ t ∉ Set.range (e₂ ∘ x)) →
      (∀ a ∈ φ.atoms, match a with
        | .rel (.old r) xs => Structure.RelMap (L := L₂) r (Sum.elim (e₂ ∘ x) y₂ ∘ κ ∘ xs)
        | _ => True) →
      x ∈ S := by
    intro x y₂ hx_ord hy₂_inj hy₂_disj hy₂_atoms
    have hmax_ex : ∃ M : ℚ, ∀ i : Fin n, e₁ (x i) < M := by
      by_cases hn : 0 < n
      · let s : Finset ℚ := Finset.univ.image (e₁ ∘ x)
        have hs : s.Nonempty := ⟨e₁ (x ⟨0, hn⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        refine ⟨s.max' hs + 1, fun i => ?_⟩
        linarith [s.le_max' (e₁ (x i)) (Finset.mem_image_of_mem _ (Finset.mem_univ i))]
      · exact ⟨0, fun i =>
          False.elim (hn (Nat.pos_of_ne_zero (fun h0 => by subst h0; exact i.elim0)))⟩
    obtain ⟨M, hM⟩ := hmax_ex
    let t₁ : Fin q → B := fun t => e₁.symm (M + t.1)
    let t₂ : Fin q → B := fun t => e₂.symm (y₂ t)
    have hdisj₁ : ∀ t : Fin q, t₁ t ∉ Set.range x := by
      rintro t ⟨i, hi⟩
      have h1 : e₁ (x i) = M + t.1 := by rw [hi]; simp [t₁]
      have ht0 : (0 : ℚ) ≤ t.1 := Nat.cast_nonneg _
      linarith [hM i]
    have hdisj₂ : ∀ t : Fin q, t₂ t ∉ Set.range x := by
      rintro t ⟨i, hi⟩
      exact hy₂_disj t ⟨i, by change e₂ (x i) = y₂ t; rw [hi]; simp [t₂]⟩
    have hker : ∀ s t : Fin q, t₁ s = t₁ t ↔ t₂ s = t₂ t := by
      intro s t
      constructor
      · intro h
        have h1 : M + (s.1 : ℚ) = M + (t.1 : ℚ) := e₁.symm.toEquiv.injective h
        have h2 : s.1 = t.1 := by exact_mod_cast (add_left_cancel h1)
        exact congrArg t₂ (Fin.ext h2)
      · intro h
        exact congrArg t₁ (hy₂_inj (e₂.symm.toEquiv.injective h))
    obtain ⟨g₁, g₂, hg₁x, hg₂x, hmatch⟩ :=
      hgc.exists_orbit_inter_over_params x t₁ t₂ hdisj₁ hdisj₂ hker
    let y : Fin q → B := g₁ ∘ t₁
    refine ⟨y, ?_, ?_⟩
    · intro a ha
      cases a with
      | falsum => trivial
      | varEq _ _ => trivial
      | rel r xs =>
        cases r with
        | ne => trivial
        | old r =>
          have hrel := hy₂_atoms _ ha
          have helim : Sum.elim x y = g₂ ∘ Sum.elim x t₂ := by
            ext (i | t)
            · exact (congrFun hg₂x i).symm
            · exact congrFun hmatch t
          change @Structure.RelMap L₂ B (rightReduct L₁ L₂ B) _ r (Sum.elim x y ∘ κ ∘ xs)
          rw [helim]
          refine (g₂.map_rel' r (Sum.elim x t₂ ∘ κ ∘ xs)).mpr
            ((e₂.map_rel' r (Sum.elim x t₂ ∘ κ ∘ xs)).mp ?_)
          convert hrel using 1
          ext idx
          simp only [Function.comp_apply]
          cases hκ : κ (xs idx) with
          | inl i => rfl
          | inr t => exact e₂.apply_symm_apply _
    · have hg₁_lt : ∀ a b : B, e₁ a < e₁ b → e₁ (g₁ a) < e₁ (g₁ b) := by
        intro a b hab
        let g₁Q : ℚ ≃[L₁] ℚ := (e₁.comp g₁).comp e₁.symm
        have hpol := hlt₁.isPolymorphism le_rfl (isStructurePolymorphism_of_equiv g₁Q)
        simpa [g₁Q, mem_relLt_iff] using hpol (fun _ => ![e₁ a, e₁ b]) (fun _ => hab)
      have helim1 : Sum.elim x y = g₁ ∘ Sum.elim x t₁ := by
        ext (i | t)
        · exact (congrFun hg₁x i).symm
        · rfl
      intro u v huv
      rw [helim1]
      apply hg₁_lt
      cases u with
      | inl i₁ =>
        cases v with
        | inl i₂ => exact hx_ord i₁ i₂ huv
        | inr t₂' =>
          simp only [Sum.elim_inl, Sum.elim_inr, t₁, Language.Equiv.apply_symm_apply]
          have ht0 : (0 : ℚ) ≤ t₂'.1 := Nat.cast_nonneg _
          linarith [hM i₁]
      | inr t₁' =>
        cases v with
        | inl i₂ => have := (π i₂).2; dsimp [fullRank] at huv; omega
        | inr t₂' =>
          simp only [Sum.elim_inr, t₁, Language.Equiv.apply_symm_apply]
          dsimp [fullRank] at huv
          have hlt : (t₁'.1 : ℚ) < (t₂'.1 : ℚ) := by exact_mod_cast (by omega : t₁'.1 < t₂'.1)
          linarith
  refine ⟨S, hS_pp, hS_upper, ?_, ?_⟩
  · rintro x ⟨g₂, hg₂⟩ hx_ord
    refine hlift_witness x (fun t => g₂ (eNew t).1) hx_ord
      (fun t₁ t₂ h => eNew.injective (Subtype.ext (g₂.toEquiv.injective h)))
      (fun t ⟨i, hi⟩ => (Finset.mem_filter.mp (eNew t).2).2 i
        (g₂.toEquiv.injective (by
          have h0 : e₂ (x i) = g₂ (a₀ i) := congrFun hg₂ i
          exact h0.symm.trans hi)))
      (fun a ha => ?_)
    cases a with
    | falsum => trivial
    | varEq _ _ => trivial
    | rel r xs =>
      cases r with
      | ne => trivial
      | old r =>
        have h0 : Structure.RelMap (L := L₂) r (Sum.elim a₀ b₀ ∘ xs) := hb₀ _ ha
        dsimp only
        have hcomp : Sum.elim (e₂ ∘ x) (fun t => g₂ (eNew t).1) ∘ κ = g₂ ∘ Sum.elim a₀ b₀ := by
          rw [← hw₀_κ]; ext z; simp only [Function.comp_apply]
          cases hz : κ z with
          | inl i => simpa [w₀] using congrFun hg₂ i
          | inr t => simp [w₀]
        convert (g₂.map_rel' r (Sum.elim a₀ b₀ ∘ xs)).mpr h0 using 1
        ext idx; exact congrFun hcomp (xs idx)
  · rintro x x' ⟨y, hy_atoms, hy_ord⟩ ⟨g₂, hg₂⟩ hx'_ord
    have hy_inj : Function.Injective (fun t : Fin q => e₂ (y t)) := by
      intro t₁ t₂ ht
      have hyeq : y t₁ = y t₂ := e₂.toEquiv.injective ht
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact (hy_ord (.inr t₁) (.inr t₂) (by dsimp [fullRank]; omega)).ne (congrArg e₁ hyeq)
      · exact (hy_ord (.inr t₂) (.inr t₁) (by dsimp [fullRank]; omega)).ne' (congrArg e₁ hyeq)
    have hy_disj : ∀ t : Fin q, e₂ (y t) ∉ Set.range (e₂ ∘ x) := by
      rintro t ⟨i, hi⟩
      have hxy : x i = y t := e₂.toEquiv.injective hi
      have hlt : fullRank (.inl i) < fullRank (.inr t) := by
        have := (π i).2; dsimp [fullRank]; omega
      exact (hy_ord (.inl i) (.inr t) hlt).ne (congrArg e₁ hxy)
    refine hlift_witness x' (fun t => g₂ (e₂ (y t))) hx'_ord
      (fun t₁ t₂ h => hy_inj (g₂.toEquiv.injective h))
      (fun t ⟨i, hi⟩ => hy_disj t ⟨i, g₂.toEquiv.injective (by
        have h0 : e₂ (x' i) = g₂ (e₂ (x i)) := congrFun hg₂ i
        exact h0.symm.trans hi)⟩)
      (fun a ha => ?_)
    cases a with
    | falsum => trivial
    | varEq _ _ => trivial
    | rel r xs =>
      cases r with
      | ne => trivial
      | old r =>
        have hrel := hy_atoms _ ha
        change @Structure.RelMap L₂ B (rightReduct L₁ L₂ B) _ r (Sum.elim x y ∘ κ ∘ xs) at hrel
        have hrelQ : Structure.RelMap (L := L₂) r (e₂ ∘ (Sum.elim x y ∘ κ ∘ xs)) :=
          (e₂.map_rel' r _).mpr hrel
        dsimp only
        convert (g₂.map_rel' r (e₂ ∘ (Sum.elim x y ∘ κ ∘ xs))).mpr hrelQ using 1
        ext idx; simp only [Function.comp_apply]
        cases hκ : κ (xs idx) with
        | inl i => exact congrFun hg₂ i
        | inr t => rfl

private def liftEquivAddNe {L : Language.{0, 0}} [L.Structure ℚ]
    (g : ℚ ≃[L] ℚ) :
    @Language.Equiv (AddNeLang L) ℚ ℚ (addNeStructure L) (addNeStructure L) :=
  let _ : (AddNeLang L).Structure ℚ := addNeStructure L
  { toEquiv := g.toEquiv
    map_fun' := fun {_} f => Empty.elim f
    map_rel' := fun {k} r xs => by
      cases r with
      | old r => exact g.map_rel' r xs
      | ne => exact g.toEquiv.injective.ne_iff }

section GadgetHelpers

variable {L₁ L₂ : Language.{0, 0}}
  [st₁ : Language.Structure L₁ ℚ] [st₂ : Language.Structure L₂ ℚ]
  {B : Type} [stB : (L₁.sum L₂).Structure B]

private lemma exists_orderIso_pair_rev {a b c d : ℚ} (h1 : b < a) (h2 : d < c) :
    ∃ α : ℚ ≃o ℚ, α a = c ∧ α b = d := by
  obtain ⟨α, hα⟩ := orderIso_between_injective_same_order ![b, a] ![d, c]
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [h1.le, h2.le, h1.not_ge, h2.not_ge])
  exact ⟨α, (congrFun hα 1).symm, (congrFun hα 0).symm⟩

private lemma ne_of_orderIso_eq {f₁ f₂ : B → ℚ} (hf₂ : Function.Injective f₂)
    {α : ℚ ≃o ℚ} {a b c : B} (hα : α (f₂ b) = f₂ c) (hlt : f₁ b < f₁ a) :
    α (f₂ a) ≠ f₂ c :=
  fun h => hlt.ne (congrArg f₁ (hf₂ (α.injective (h.trans hα.symm)))).symm

private theorem gadget_not_mono_of_forbid
    (hgc : IsGenericCombination L₁ L₂ ℚ ℚ B)
    (e₁ : @Language.Equiv L₁ B ℚ (leftReduct L₁ L₂ B) st₁)
    (e₂ : @Language.Equiv L₂ B ℚ (rightReduct L₁ L₂ B) st₂)
    (hlt₁ : IsPPDefinable L₁ ℚ relLt)
    (hforb : ∀ g₂ : ℚ ≃[L₂] ℚ,
      ¬(g₂ 0 < g₂ 2 ∧ g₂ 2 < g₂ 1 ∧ g₂ 1 < g₂ 3) ∧
      ¬(g₂ 3 < g₂ 1 ∧ g₂ 1 < g₂ 2 ∧ g₂ 2 < g₂ 0)) :
    (∃ u v : B, e₁ u < e₁ v ∧ e₂ v < e₂ u) ∧ (∃ u v : B, e₁ u < e₁ v ∧ e₂ u < e₂ v) := by
  let _ : L₁.Structure B := leftReduct L₁ L₂ B
  let _ : L₂.Structure B := rightReduct L₁ L₂ B
  let t₁ : Fin 4 → B := ![e₁.symm 0, e₁.symm 1, e₁.symm 2, e₁.symm 3]
  let t₂ : Fin 4 → B := ![e₂.symm 0, e₂.symm 2, e₂.symm 1, e₂.symm 3]
  have ht₁_inj : Function.Injective t₁ := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp [t₁] at hij ⊢
  have ht₂_inj : Function.Injective t₂ := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp [t₂] at hij ⊢
  obtain ⟨d, ⟨g₁, hg₁⟩, ⟨g₂B, hg₂B⟩⟩ := hgc.orbit_inter_nonempty 4 t₁ t₂ ht₁_inj ht₂_inj
  have hg₁_lt : ∀ a b : B, e₁ a < e₁ b → e₁ (g₁ a) < e₁ (g₁ b) := by
    intro a b hab
    let g₁Q : ℚ ≃[L₁] ℚ := (e₁.comp g₁).comp e₁.symm
    have hpol := hlt₁.isPolymorphism le_rfl (isStructurePolymorphism_of_equiv g₁Q)
    simpa [g₁Q, mem_relLt_iff] using hpol (fun _ => ![e₁ a, e₁ b]) (fun _ => hab)
  have hd1 : e₁ (d 0) < e₁ (d 1) ∧ e₁ (d 1) < e₁ (d 2) ∧ e₁ (d 2) < e₁ (d 3) := by
    have h0 : d 0 = g₁ (e₁.symm 0) := (congrFun hg₁ 0).symm
    have h1 : d 1 = g₁ (e₁.symm 1) := (congrFun hg₁ 1).symm
    have h2 : d 2 = g₁ (e₁.symm 2) := (congrFun hg₁ 2).symm
    have h3 : d 3 = g₁ (e₁.symm 3) := (congrFun hg₁ 3).symm
    rw [h0, h1, h2, h3]
    exact ⟨hg₁_lt _ _ (by simp), hg₁_lt _ _ (by simp), hg₁_lt _ _ (by simp; norm_num)⟩
  let g₂ : ℚ ≃[L₂] ℚ := (e₂.comp g₂B).comp e₂.symm
  have hg₂0 : e₂ (d 0) = g₂ 0 := by have h := congrFun hg₂B 0; simp [g₂, t₂, ← h]
  have hg₂1 : e₂ (d 1) = g₂ 2 := by have h := congrFun hg₂B 1; simp [g₂, t₂, ← h]
  have hg₂2 : e₂ (d 2) = g₂ 1 := by have h := congrFun hg₂B 2; simp [g₂, t₂, ← h]
  have hg₂3 : e₂ (d 3) = g₂ 3 := by have h := congrFun hg₂B 3; simp [g₂, t₂, ← h]
  constructor
  · by_contra hno; push Not at hno
    have hmono : ∀ u v : B, e₁ u < e₁ v → e₂ u < e₂ v := fun u v huv =>
      lt_of_le_of_ne (hno u v huv) fun heq => huv.ne (congrArg e₁ (e₂.toEquiv.injective heq))
    exact (hforb g₂).1 ⟨hg₂0 ▸ hg₂1 ▸ hmono _ _ hd1.1,
      hg₂1 ▸ hg₂2 ▸ hmono _ _ hd1.2.1, hg₂2 ▸ hg₂3 ▸ hmono _ _ hd1.2.2⟩
  · by_contra hno; push Not at hno
    have hanti : ∀ u v : B, e₁ u < e₁ v → e₂ v < e₂ u := fun u v huv =>
      lt_of_le_of_ne (hno u v huv) fun heq => huv.ne' (congrArg e₁ (e₂.toEquiv.injective heq))
    exact (hforb g₂).2 ⟨hg₂2 ▸ hg₂3 ▸ hanti _ _ hd1.2.2,
      hg₂1 ▸ hg₂2 ▸ hanti _ _ hd1.2.1, hg₂0 ▸ hg₂1 ▸ hanti _ _ hd1.1⟩

private theorem gadget_finish
    [L₁.IsRelational] [L₂.IsRelational] [IsTemporalStructure L₁] [IsTemporalStructure L₂]
    (hgc : IsGenericCombination L₁ L₂ ℚ ℚ B)
    (e₁ : @Language.Equiv L₁ B ℚ (leftReduct L₁ L₂ B) st₁)
    (e₂ : @Language.Equiv L₂ B ℚ (rightReduct L₁ L₂ B) st₂)
    (P : Set (Fin 2 → B)) (hP : IsPPDefinable (L₁.sum L₂) B P)
    (hne : ∀ p : Fin 2 → B, p ∈ P → e₂ (p 0) ≠ e₂ (p 1))
    (hlt : ∀ p : Fin 2 → B, e₂ (p 0) < e₂ (p 1) → p ∈ P)
    (hrev : ∀ p p' : Fin 2 → B, e₂ (p 1) < e₂ (p 0) → e₂ (p' 1) < e₂ (p' 0) → p ∈ P → p' ∈ P)
    (hanti : ∃ u v : B, e₁ u < e₁ v ∧ e₂ v < e₂ u)
    (hmono : ∃ u v : B, e₁ u < e₁ v ∧ e₂ u < e₂ v) :
    (IsPPDefinable (L₁.sum L₂) B {p : Fin 2 → B | e₂ (p 0) < e₂ (p 1)} ∧
      ∀ g : ℚ ≃[L₂] ℚ, ∀ a b : ℚ, a < b → g a < g b) ∨
    IsPPDefinable (L₁.sum L₂) B {p : Fin 2 → B | p 0 ≠ p 1} := by
  let _ : L₁.Structure B := leftReduct L₁ L₂ B
  let _ : L₂.Structure B := rightReduct L₁ L₂ B
  obtain ⟨q₀, q₁, hq1, hq2⟩ := hanti
  obtain ⟨p₀, p₁, hp1, hp2⟩ := hmono
  by_cases hex : ∃ p : Fin 2 → B, e₂ (p 1) < e₂ (p 0) ∧ p ∈ P
  · right
    obtain ⟨pStar, hpStar_gt, hpStar_P⟩ := hex
    have hPeq : P = {p : Fin 2 → B | p 0 ≠ p 1} := by
      ext p; simp only [Set.mem_ofPred_eq]
      constructor
      · intro hp h; exact hne p hp (congrArg e₂ h)
      · intro hpne
        rcases lt_or_gt_of_ne (e₂.toEquiv.injective.ne hpne) with hlt' | hgt'
        · exact hlt p hlt'
        · exact hrev pStar p hpStar_gt hgt' hpStar_P
    rwa [← hPeq]
  · left
    push Not at hex
    have hPeq : P = {p : Fin 2 → B | e₂ (p 0) < e₂ (p 1)} := by
      ext p; simp only [Set.mem_ofPred_eq]
      constructor
      · intro hp
        rcases lt_or_gt_of_ne (hne p hp) with h | h
        · exact h
        · exact False.elim (hex p h hp)
      · exact hlt p
    refine ⟨hPeq ▸ hP, fun g a b hab => ?_⟩
    by_contra hng
    have hgb_lt : g b < g a := lt_of_le_of_ne (not_lt.mp hng) (g.toEquiv.injective.ne hab.ne')
    let p : Fin 2 → B := ![p₀, p₁]
    let q : Fin 2 → B := ![q₀, q₁]
    have hp_inj : Function.Injective p := fun i j hij => by
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd (congrArg e₁ hij) hp1.ne
      · exact absurd (congrArg e₁ hij) hp1.ne'
      · rfl
    obtain ⟨α, hα⟩ := orderIso_between_injective_same_order ![e₂ p₀, e₂ p₁] ![a, b]
      (fun i j => by
        fin_cases i <;> fin_cases j <;> simp [hp2.le, hab.le, hp2.not_ge, hab.not_ge])
    obtain ⟨β, hβ⟩ := orderIso_between_injective_same_order ![g b, g a] ![e₂ q₁, e₂ q₀]
      (fun i j => by
        fin_cases i <;> fin_cases j <;> simp [hgb_lt.le, hq2.le, hgb_lt.not_ge, hq2.not_ge])
    obtain ⟨γ, hγ⟩ := orderIso_between_injective_same_order ![e₁ p₀, e₁ p₁] ![e₁ q₀, e₁ q₁]
      (fun i j => by
        fin_cases i <;> fin_cases j <;> simp [hp1.le, hq1.le, hp1.not_ge, hq1.not_ge])
    let h₁B : @Language.Equiv L₁ B B (leftReduct L₁ L₂ B) (leftReduct L₁ L₂ B) :=
      (e₁.symm.comp (orderIsoToEquiv γ)).comp e₁
    let h₂Q : ℚ ≃[L₂] ℚ := (orderIsoToEquiv β).comp (g.comp (orderIsoToEquiv α))
    let h₂B : @Language.Equiv L₂ B B (rightReduct L₁ L₂ B) (rightReduct L₁ L₂ B) :=
      (e₂.symm.comp h₂Q).comp e₂
    have hq_mem : q ∈ @autOrbit L₁ B (leftReduct L₁ L₂ B) (Fin 2) p ∩
        @autOrbit L₂ B (rightReduct L₁ L₂ B) (Fin 2) p := by
      refine ⟨⟨h₁B, ?_⟩, ⟨h₂B, ?_⟩⟩
      · ext i; fin_cases i
        · change e₁.symm (γ (e₁ p₀)) = q₀
          have h0 : e₁ q₀ = γ (e₁ p₀) := congrFun hγ 0; rw [← h0]; simp
        · change e₁.symm (γ (e₁ p₁)) = q₁
          have h1 : e₁ q₁ = γ (e₁ p₁) := congrFun hγ 1; rw [← h1]; simp
      · ext i; fin_cases i
        · change e₂.symm (β (g (α (e₂ p₀)))) = q₀
          have ha0 : a = α (e₂ p₀) := congrFun hα 0
          have hb1 : e₂ q₀ = β (g a) := congrFun hβ 1; rw [← ha0, ← hb1]; simp
        · change e₂.symm (β (g (α (e₂ p₁)))) = q₁
          have ha1 : b = α (e₂ p₁) := congrFun hα 1
          have hb0 : e₂ q₁ = β (g b) := congrFun hβ 0; rw [← ha1, ← hb0]; simp
    rw [hgc.orbit_inter_eq 2 p hp_inj] at hq_mem
    obtain ⟨gB, hgB⟩ := hq_mem
    have hqP : q ∈ P := by
      have hpol := hP.isPolymorphism le_rfl (isStructurePolymorphism_of_equiv gB)
      exact hgB ▸ hpol (fun _ => p) (fun _ => hlt p hp2)
    have hq_lt : e₂ q₀ < e₂ q₁ := by rw [hPeq] at hqP; exact hqP
    linarith

private theorem gadget_pick_above
    (hgc : IsGenericCombination L₁ L₂ ℚ ℚ B)
    (e₁ : @Language.Equiv L₁ B ℚ (leftReduct L₁ L₂ B) st₁)
    (e₂ : @Language.Equiv L₂ B ℚ (rightReduct L₁ L₂ B) st₂)
    (hlt₁ : IsPPDefinable L₁ ℚ relLt)
    (x y : B) {r : ℕ} (v₂ : Fin r → ℚ)
    (hv₂_inj : Function.Injective v₂) (hv₂_disj : ∀ t, v₂ t ≠ e₂ x ∧ v₂ t ≠ e₂ y) :
    ∃ u : Fin r → B,
      (∀ t, e₁ x < e₁ (u t) ∧ e₁ y < e₁ (u t)) ∧
      (∀ s t : Fin r, s < t → e₁ (u s) < e₁ (u t)) ∧
      ∃ g₂ : ℚ ≃[L₂] ℚ, g₂ (e₂ x) = e₂ x ∧ g₂ (e₂ y) = e₂ y ∧ ∀ t, e₂ (u t) = g₂ (v₂ t) := by
  let _ : L₁.Structure B := leftReduct L₁ L₂ B
  let _ : L₂.Structure B := rightReduct L₁ L₂ B
  let M : ℚ := max (e₁ x) (e₁ y) + 1
  let t₁ : Fin r → B := fun t => e₁.symm (M + t.1)
  let t₂ : Fin r → B := fun t => e₂.symm (v₂ t)
  have hdisj₁ : ∀ t : Fin r, t₁ t ∉ Set.range ![x, y] := by
    rintro t ⟨i, hi⟩
    fin_cases i
    · have h1 : e₁ x = M + t.1 := by have h := congrArg e₁ hi; simpa [t₁] using h
      have : (0 : ℚ) ≤ t.1 := Nat.cast_nonneg _
      linarith [le_max_left (e₁ x) (e₁ y)]
    · have h1 : e₁ y = M + t.1 := by have h := congrArg e₁ hi; simpa [t₁] using h
      have : (0 : ℚ) ≤ t.1 := Nat.cast_nonneg _
      linarith [le_max_right (e₁ x) (e₁ y)]
  have hdisj₂ : ∀ t : Fin r, t₂ t ∉ Set.range ![x, y] := by
    rintro t ⟨i, hi⟩
    fin_cases i
    · exact (hv₂_disj t).1 (by have := congrArg e₂ hi; simpa [t₂] using this.symm)
    · exact (hv₂_disj t).2 (by have := congrArg e₂ hi; simpa [t₂] using this.symm)
  have hker : ∀ s t : Fin r, t₁ s = t₁ t ↔ t₂ s = t₂ t := fun s t => by
    constructor
    · intro h
      have h1 : M + (s.1 : ℚ) = M + (t.1 : ℚ) := e₁.symm.toEquiv.injective h
      exact congrArg t₂ (Fin.ext (by exact_mod_cast (add_left_cancel h1)))
    · intro h; exact congrArg t₁ (hv₂_inj (e₂.symm.toEquiv.injective h))
  obtain ⟨g₁, g₂, hg₁c, hg₂c, hmatch⟩ :=
    hgc.exists_orbit_inter_over_params ![x, y] t₁ t₂ hdisj₁ hdisj₂ hker
  have hg₁_lt : ∀ a b : B, e₁ a < e₁ b → e₁ (g₁ a) < e₁ (g₁ b) := by
    intro a b hab
    let g₁Q : ℚ ≃[L₁] ℚ := (e₁.comp g₁).comp e₁.symm
    have hpol := hlt₁.isPolymorphism le_rfl (isStructurePolymorphism_of_equiv g₁Q)
    simpa [g₁Q, mem_relLt_iff] using hpol (fun _ => ![e₁ a, e₁ b]) (fun _ => hab)
  have hg₁x : g₁ x = x := congrFun hg₁c 0
  have hg₁y : g₁ y = y := congrFun hg₁c 1
  have hg₂x : g₂ x = x := congrFun hg₂c 0
  have hg₂y : g₂ y = y := congrFun hg₂c 1
  refine ⟨g₁ ∘ t₁, fun t => ⟨?_, ?_⟩, fun s t hst => ?_,
    (e₂.comp g₂).comp e₂.symm, ?_, ?_, fun t => ?_⟩
  · rw [← hg₁x]; apply hg₁_lt; simp only [t₁, Language.Equiv.apply_symm_apply]
    have : (0 : ℚ) ≤ t.1 := Nat.cast_nonneg _; linarith [le_max_left (e₁ x) (e₁ y)]
  · rw [← hg₁y]; apply hg₁_lt; simp only [t₁, Language.Equiv.apply_symm_apply]
    have : (0 : ℚ) ≤ t.1 := Nat.cast_nonneg _; linarith [le_max_right (e₁ x) (e₁ y)]
  · apply hg₁_lt; simp only [t₁, Language.Equiv.apply_symm_apply]
    have : (s.1 : ℚ) < (t.1 : ℚ) := by exact_mod_cast hst
    linarith
  · simp [hg₂x]
  · simp [hg₂y]
  · have hm : g₁ (t₁ t) = g₂ (t₂ t) := congrFun hmatch t
    change e₂ (g₁ (t₁ t)) = e₂ (g₂ (e₂.symm (v₂ t))); rw [hm]

private theorem gadget_case_lt
    [L₂.IsRelational] [IsTemporalStructure L₂]
    (hgc : IsGenericCombination L₁ L₂ ℚ ℚ B)
    (e₁ : @Language.Equiv L₁ B ℚ (leftReduct L₁ L₂ B) st₁)
    (e₂ : @Language.Equiv L₂ B ℚ (rightReduct L₁ L₂ B) st₂)
    (hlt₁ : IsPPDefinable L₁ ℚ relLt)
    (hlt : @IsPPDefinable (AddNeLang L₂) ℚ (addNeStructure L₂) (Fin 2) relLt) :
    (IsPPDefinable (L₁.sum L₂) B {p : Fin 2 → B | e₂ (p 0) < e₂ (p 1)} ∧
      ∀ g : ℚ ≃[L₂] ℚ, ∀ a b : ℚ, a < b → g a < g b) ∨
    IsPPDefinable (L₁.sum L₂) B {p : Fin 2 → B | p 0 ≠ p 1} := by
  let _ : L₁.Structure B := leftReduct L₁ L₂ B
  let _ : L₂.Structure B := rightReduct L₁ L₂ B
  let _ : (AddNeLang L₂).Structure ℚ := addNeStructure L₂
  obtain ⟨S₁, hS₁_pp, hS₁_up, hS₁_lo, _⟩ :=
    exists_ppDef_orbit_lt1 hgc e₁ e₂ hlt₁ hlt ![0, 1] (by norm_num [mem_relLt_iff])
      (fun i j h => by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h)
      (Equiv.refl (Fin 2))
  obtain ⟨S₂, hS₂_pp, hS₂_up, hS₂_lo, _⟩ :=
    exists_ppDef_orbit_lt1 hgc e₁ e₂ hlt₁ hlt ![0, 1] (by norm_num [mem_relLt_iff])
      (fun i j h => by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h)
      (Equiv.swap 0 1)
  let P : Set (Fin 2 → B) := {p | ∃ z : B, ![p 0, z] ∈ S₁ ∧ ![z, p 1] ∈ S₂}
  have hP_pp : IsPPDefinable (L₁.sum L₂) B P := by
    have h1 := hS₁_pp.preimage_comp (W := Fin 2 ⊕ Fin 1) ![Sum.inl 0, Sum.inr 0]
    have h2 := hS₂_pp.preimage_comp (W := Fin 2 ⊕ Fin 1) ![Sum.inr 0, Sum.inl 1]
    convert (h1.inter h2).exists_fin using 1
    ext p; simp only [P, Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨z, hz1, hz2⟩
      exact ⟨fun _ => z, by convert hz1 using 1; ext i; fin_cases i <;> rfl,
        by convert hz2 using 1; ext i; fin_cases i <;> rfl⟩
    · rintro ⟨z, hz1, hz2⟩
      exact ⟨z 0, by convert hz1 using 1; ext i; fin_cases i <;> rfl,
        by convert hz2 using 1; ext i; fin_cases i <;> rfl⟩
  have hP_eq : P = {p : Fin 2 → B | e₂ (p 0) < e₂ (p 1)} := by
    ext p; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, hz1, hz2⟩; exact lt_trans (hS₁_up _ hz1).1 (hS₂_up _ hz2).1
    · intro hlt_p
      let mid : ℚ := (e₂ (p 0) + e₂ (p 1)) / 2
      obtain ⟨u, hu_gt, _, g₂, hg₂0, hg₂1, hu_eq⟩ :=
        gadget_pick_above hgc e₁ e₂ hlt₁ (p 0) (p 1) (fun _ : Fin 1 => mid)
          (fun _ _ _ => Subsingleton.elim _ _)
          (fun _ => ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩)
      obtain ⟨α₁, hα₁⟩ := orderIso_between_injective_same_order ![0, 1] ![e₂ (p 0), mid]
        (fun i j => by
          fin_cases i <;> fin_cases j <;> dsimp [mid] <;>
            simp [show e₂ (p 0) ≤ (e₂ (p 0) + e₂ (p 1)) / 2 by linarith,
              show ¬(e₂ (p 0) + e₂ (p 1)) / 2 ≤ e₂ (p 0) by linarith])
      obtain ⟨α₂, hα₂⟩ := orderIso_between_injective_same_order ![0, 1] ![mid, e₂ (p 1)]
        (fun i j => by
          fin_cases i <;> fin_cases j <;> dsimp [mid] <;>
            simp [show (e₂ (p 0) + e₂ (p 1)) / 2 ≤ e₂ (p 1) by linarith,
              show ¬e₂ (p 1) ≤ (e₂ (p 0) + e₂ (p 1)) / 2 by linarith])
      refine ⟨u 0, hS₁_lo _ ⟨g₂.comp (orderIsoToEquiv α₁), ?_⟩ ?_,
        hS₂_lo _ ⟨g₂.comp (orderIsoToEquiv α₂), ?_⟩ ?_⟩
      · ext i; fin_cases i
        · change e₂ (p 0) = g₂ (α₁ 0)
          have h0 : α₁ 0 = e₂ (p 0) := (congrFun hα₁ 0).symm; rw [h0, hg₂0]
        · change e₂ (u 0) = g₂ (α₁ 1)
          have h1 : α₁ 1 = mid := (congrFun hα₁ 1).symm; rw [h1]; exact hu_eq 0
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij; exact (hu_gt 0).1
      · ext i; fin_cases i
        · change e₂ (u 0) = g₂ (α₂ 0)
          have h0 : α₂ 0 = mid := (congrFun hα₂ 0).symm; rw [h0]; exact hu_eq 0
        · change e₂ (p 1) = g₂ (α₂ 1)
          have h1 : α₂ 1 = e₂ (p 1) := (congrFun hα₂ 1).symm; rw [h1, hg₂1]
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij; exact (hu_gt 0).2
  left
  refine ⟨hP_eq ▸ hP_pp, fun g a b hab => ?_⟩
  have hpol := hlt.isPolymorphism le_rfl (isStructurePolymorphism_of_equiv (liftEquivAddNe g))
  exact hpol (fun _ => ![a, b]) (fun _ => hab)

private theorem gadget_case_cycl
    [L₁.IsRelational] [L₂.IsRelational] [IsTemporalStructure L₁] [IsTemporalStructure L₂]
    (hgc : IsGenericCombination L₁ L₂ ℚ ℚ B)
    (e₁ : @Language.Equiv L₁ B ℚ (leftReduct L₁ L₂ B) st₁)
    (e₂ : @Language.Equiv L₂ B ℚ (rightReduct L₁ L₂ B) st₂)
    (hlt₁ : IsPPDefinable L₁ ℚ relLt)
    (hcycl : @IsPPDefinable (AddNeLang L₂) ℚ (addNeStructure L₂) (Fin 3) relCycl) :
    (IsPPDefinable (L₁.sum L₂) B {p : Fin 2 → B | e₂ (p 0) < e₂ (p 1)} ∧
      ∀ g : ℚ ≃[L₂] ℚ, ∀ a b : ℚ, a < b → g a < g b) ∨
    IsPPDefinable (L₁.sum L₂) B {p : Fin 2 → B | p 0 ≠ p 1} := by
  let _ : L₁.Structure B := leftReduct L₁ L₂ B
  let _ : L₂.Structure B := rightReduct L₁ L₂ B
  let _ : (AddNeLang L₂).Structure ℚ := addNeStructure L₂
  let π₂ : Equiv.Perm (Fin 3) :=
    { toFun := ![1, 0, 2], invFun := ![1, 0, 2],
      left_inv := fun i => by fin_cases i <;> rfl,
      right_inv := fun i => by fin_cases i <;> rfl }
  obtain ⟨S₁, hS₁_pp, hS₁_up, hS₁_lo, hS₁_sh⟩ :=
    exists_ppDef_orbit_lt1 hgc e₁ e₂ hlt₁ hcycl ![0, 1, 2] (Or.inl ⟨by norm_num, by norm_num⟩)
      (fun i j h => by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h)
      (Equiv.refl (Fin 3))
  obtain ⟨S₂, hS₂_pp, hS₂_up, hS₂_lo, hS₂_sh⟩ :=
    exists_ppDef_orbit_lt1 hgc e₁ e₂ hlt₁ hcycl ![0, 1, 2] (Or.inl ⟨by norm_num, by norm_num⟩)
      (fun i j h => by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h) π₂
  let P : Set (Fin 2 → B) := {p | ∃ u v : B, ![p 0, u, v] ∈ S₁ ∧ ![u, p 1, v] ∈ S₂}
  have hP_pp : IsPPDefinable (L₁.sum L₂) B P := by
    have h1 := hS₁_pp.preimage_comp (W := Fin 2 ⊕ Fin 2) ![Sum.inl 0, Sum.inr 0, Sum.inr 1]
    have h2 := hS₂_pp.preimage_comp (W := Fin 2 ⊕ Fin 2) ![Sum.inr 0, Sum.inl 1, Sum.inr 1]
    convert (h1.inter h2).exists_fin using 1
    ext p; simp only [P, Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨u, v, h1', h2'⟩
      exact ⟨![u, v], by convert h1' using 1; ext i; fin_cases i <;> rfl,
        by convert h2' using 1; ext i; fin_cases i <;> rfl⟩
    · rintro ⟨w, h1', h2'⟩
      exact ⟨w 0, w 1, by convert h1' using 1; ext i; fin_cases i <;> rfl,
        by convert h2' using 1; ext i; fin_cases i <;> rfl⟩
  have hP_ne : ∀ p : Fin 2 → B, p ∈ P → e₂ (p 0) ≠ e₂ (p 1) := by
    rintro p ⟨u, v, h1', h2'⟩ heq
    have hc1 := (hS₁_up _ h1').1; have hc2 := (hS₂_up _ h2').1
    simp only [mem_relCycl_iff, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hc1 hc2
    rw [heq] at hc1
    rcases hc1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases hc2 with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> linarith
  have hP_lt : ∀ p : Fin 2 → B, e₂ (p 0) < e₂ (p 1) → p ∈ P := by
    intro p hlt_p
    let uQ : ℚ := (e₂ (p 0) + e₂ (p 1)) / 2
    let vQ : ℚ := e₂ (p 1) + 1
    obtain ⟨w, hw_gt, hw_ord, g₂, hg₂0, hg₂1, hw_eq⟩ :=
      gadget_pick_above hgc e₁ e₂ hlt₁ (p 0) (p 1) ![uQ, vQ]
        (Fin.strictMono_iff_lt_succ.mpr fun i => by fin_cases i; dsimp [uQ, vQ]; linarith).injective
        (fun i => by fin_cases i <;> dsimp [uQ, vQ] <;> constructor <;> linarith)
    obtain ⟨α₁, hα₁⟩ := orderIso_between_injective_same_order ![0, 1, 2] ![e₂ (p 0), uQ, vQ]
      (fun i j => by
        fin_cases i <;> fin_cases j <;> dsimp [uQ, vQ] <;>
          first | exact iff_of_true (by linarith) (by linarith)
                | exact iff_of_false (by linarith) (by linarith))
    obtain ⟨α₂, hα₂⟩ := orderIso_between_injective_same_order ![0, 1, 2] ![uQ, e₂ (p 1), vQ]
      (fun i j => by
        fin_cases i <;> fin_cases j <;> dsimp [uQ, vQ] <;>
          first | exact iff_of_true (by linarith) (by linarith)
                | exact iff_of_false (by linarith) (by linarith))
    refine ⟨w 0, w 1, hS₁_lo _ ⟨g₂.comp (orderIsoToEquiv α₁), ?_⟩ ?_,
      hS₂_lo _ ⟨g₂.comp (orderIsoToEquiv α₂), ?_⟩ ?_⟩
    · ext i; fin_cases i
      · change e₂ (p 0) = g₂ (α₁ 0)
        have h0 : α₁ 0 = e₂ (p 0) := (congrFun hα₁ 0).symm; rw [h0, hg₂0]
      · change e₂ (w 0) = g₂ (α₁ 1)
        have h1 : α₁ 1 = uQ := (congrFun hα₁ 1).symm; rw [h1]; exact hw_eq 0
      · change e₂ (w 1) = g₂ (α₁ 2)
        have h2 : α₁ 2 = vQ := (congrFun hα₁ 2).symm; rw [h2]; exact hw_eq 1
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij
      · exact (hw_gt 0).1
      · exact (hw_gt 1).1
      · exact hw_ord 0 1 (by decide)
    · ext i; fin_cases i
      · change e₂ (w 0) = g₂ (α₂ 0)
        have h0 : α₂ 0 = uQ := (congrFun hα₂ 0).symm; rw [h0]; exact hw_eq 0
      · change e₂ (p 1) = g₂ (α₂ 1)
        have h1 : α₂ 1 = e₂ (p 1) := (congrFun hα₂ 1).symm; rw [h1, hg₂1]
      · change e₂ (w 1) = g₂ (α₂ 2)
        have h2 : α₂ 2 = vQ := (congrFun hα₂ 2).symm; rw [h2]; exact hw_eq 1
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp [π₂] at hij
      · exact hw_ord 0 1 (by decide)
      · exact (hw_gt 0).2
      · exact (hw_gt 1).2
  have hP_rev : ∀ p p' : Fin 2 → B,
      e₂ (p 1) < e₂ (p 0) → e₂ (p' 1) < e₂ (p' 0) → p ∈ P → p' ∈ P := by
    rintro p p' hgt hgt' ⟨u, v, h1', h2'⟩
    have hu1 := (hS₁_up _ h1').2; have hu2 := (hS₂_up _ h2').2
    have hp0_u : e₁ (p 0) < e₁ u := hu1 0 1 (by decide)
    have hu_v : e₁ u < e₁ v := hu1 1 2 (by decide)
    have hp1_u : e₁ (p 1) < e₁ u := hu2 1 0 (by decide)
    obtain ⟨α, hα0, hα1⟩ := exists_orderIso_pair_rev hgt hgt'
    obtain ⟨w, hw_gt, hw_ord, g₂, hg₂0, hg₂1, hw_eq⟩ :=
      gadget_pick_above hgc e₁ e₂ hlt₁ (p' 0) (p' 1) ![α (e₂ u), α (e₂ v)]
        (fun i j h => by
          fin_cases i <;> fin_cases j <;> try rfl
          · exact absurd (congrArg e₁ (e₂.toEquiv.injective (α.injective h))) hu_v.ne
          · exact absurd (congrArg e₁ (e₂.toEquiv.injective (α.injective h))) hu_v.ne')
        (fun i => by
          fin_cases i
          · exact ⟨ne_of_orderIso_eq e₂.toEquiv.injective hα0 hp0_u,
              ne_of_orderIso_eq e₂.toEquiv.injective hα1 hp1_u⟩
          · exact ⟨ne_of_orderIso_eq e₂.toEquiv.injective hα0 (hp0_u.trans hu_v),
              ne_of_orderIso_eq e₂.toEquiv.injective hα1 (hp1_u.trans hu_v)⟩)
    let h₂ : ℚ ≃[L₂] ℚ := g₂.comp (orderIsoToEquiv α)
    refine ⟨w 0, w 1, hS₁_sh _ _ h1' ⟨h₂, ?_⟩ ?_, hS₂_sh _ _ h2' ⟨h₂, ?_⟩ ?_⟩
    · ext i; fin_cases i
      · change e₂ (p' 0) = g₂ (α (e₂ (p 0))); rw [hα0, hg₂0]
      · change e₂ (w 0) = g₂ (α (e₂ u)); exact hw_eq 0
      · change e₂ (w 1) = g₂ (α (e₂ v)); exact hw_eq 1
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij
      · exact (hw_gt 0).1
      · exact (hw_gt 1).1
      · exact hw_ord 0 1 (by decide)
    · ext i; fin_cases i
      · change e₂ (w 0) = g₂ (α (e₂ u)); exact hw_eq 0
      · change e₂ (p' 1) = g₂ (α (e₂ (p 1))); rw [hα1, hg₂1]
      · change e₂ (w 1) = g₂ (α (e₂ v)); exact hw_eq 1
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp [π₂] at hij
      · exact hw_ord 0 1 (by decide)
      · exact (hw_gt 0).2
      · exact (hw_gt 1).2
  have hnm := gadget_not_mono_of_forbid hgc e₁ e₂ hlt₁ fun g₂ => by
    have hpol :=
      hcycl.isPolymorphism le_rfl (isStructurePolymorphism_of_equiv (liftEquivAddNe g₂))
    constructor
    · rintro ⟨h1, h2, _⟩
      have hres := hpol (fun _ => ![0, 1, 2]) (fun _ => Or.inl ⟨by norm_num, by norm_num⟩)
      change (g₂ 0 < g₂ 1 ∧ g₂ 1 < g₂ 2) ∨ (g₂ 1 < g₂ 2 ∧ g₂ 2 < g₂ 0) ∨
        (g₂ 2 < g₂ 0 ∧ g₂ 0 < g₂ 1) at hres
      rcases hres with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> linarith
    · rintro ⟨h1, h2, h3⟩
      have hres := hpol (fun _ => ![0, 1, 3]) (fun _ => Or.inl ⟨by norm_num, by norm_num⟩)
      change (g₂ 0 < g₂ 1 ∧ g₂ 1 < g₂ 3) ∨ (g₂ 1 < g₂ 3 ∧ g₂ 3 < g₂ 0) ∨
        (g₂ 3 < g₂ 0 ∧ g₂ 0 < g₂ 1) at hres
      rcases hres with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> linarith
  exact gadget_finish hgc e₁ e₂ P hP_pp hP_ne hP_lt hP_rev hnm.1 hnm.2

private theorem gadget_case_betw
    [L₁.IsRelational] [L₂.IsRelational] [IsTemporalStructure L₁] [IsTemporalStructure L₂]
    (hgc : IsGenericCombination L₁ L₂ ℚ ℚ B)
    (e₁ : @Language.Equiv L₁ B ℚ (leftReduct L₁ L₂ B) st₁)
    (e₂ : @Language.Equiv L₂ B ℚ (rightReduct L₁ L₂ B) st₂)
    (hlt₁ : IsPPDefinable L₁ ℚ relLt)
    (hbetw : @IsPPDefinable (AddNeLang L₂) ℚ (addNeStructure L₂) (Fin 3) relBetw) :
    (IsPPDefinable (L₁.sum L₂) B {p : Fin 2 → B | e₂ (p 0) < e₂ (p 1)} ∧
      ∀ g : ℚ ≃[L₂] ℚ, ∀ a b : ℚ, a < b → g a < g b) ∨
    IsPPDefinable (L₁.sum L₂) B {p : Fin 2 → B | p 0 ≠ p 1} := by
  let _ : L₁.Structure B := leftReduct L₁ L₂ B
  let _ : L₂.Structure B := rightReduct L₁ L₂ B
  let _ : (AddNeLang L₂).Structure ℚ := addNeStructure L₂
  let π₂ : Equiv.Perm (Fin 3) :=
    { toFun := ![1, 2, 0], invFun := ![2, 0, 1],
      left_inv := fun i => by fin_cases i <;> rfl,
      right_inv := fun i => by fin_cases i <;> rfl }
  obtain ⟨S₁, hS₁_pp, hS₁_up, hS₁_lo, hS₁_sh⟩ :=
    exists_ppDef_orbit_lt1 hgc e₁ e₂ hlt₁ hbetw ![0, 1, 2] (Or.inl ⟨by norm_num, by norm_num⟩)
      (fun i j h => by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h)
      (Equiv.refl (Fin 3))
  obtain ⟨S₂, hS₂_pp, hS₂_up, hS₂_lo, hS₂_sh⟩ :=
    exists_ppDef_orbit_lt1 hgc e₁ e₂ hlt₁ hbetw ![0, 1, 2] (Or.inl ⟨by norm_num, by norm_num⟩)
      (fun i j h => by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h) π₂
  let P : Set (Fin 2 → B) := {p | ∃ u v : B, ![p 0, u, v] ∈ S₁ ∧ ![u, v, p 1] ∈ S₂}
  have hP_pp : IsPPDefinable (L₁.sum L₂) B P := by
    have h1 := hS₁_pp.preimage_comp (W := Fin 2 ⊕ Fin 2) ![Sum.inl 0, Sum.inr 0, Sum.inr 1]
    have h2 := hS₂_pp.preimage_comp (W := Fin 2 ⊕ Fin 2) ![Sum.inr 0, Sum.inr 1, Sum.inl 1]
    convert (h1.inter h2).exists_fin using 1
    ext p; simp only [P, Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨u, v, h1', h2'⟩
      exact ⟨![u, v], by convert h1' using 1; ext i; fin_cases i <;> rfl,
        by convert h2' using 1; ext i; fin_cases i <;> rfl⟩
    · rintro ⟨w, h1', h2'⟩
      exact ⟨w 0, w 1, by convert h1' using 1; ext i; fin_cases i <;> rfl,
        by convert h2' using 1; ext i; fin_cases i <;> rfl⟩
  have hP_ne : ∀ p : Fin 2 → B, p ∈ P → e₂ (p 0) ≠ e₂ (p 1) := by
    rintro p ⟨u, v, h1', h2'⟩ heq
    have hb1 := (hS₁_up _ h1').1; have hb2 := (hS₂_up _ h2').1
    simp only [mem_relBetw_iff, Function.comp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hb1 hb2
    rw [heq] at hb1
    rcases hb1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hb2 with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> linarith
  have hP_lt : ∀ p : Fin 2 → B, e₂ (p 0) < e₂ (p 1) → p ∈ P := by
    intro p hlt_p
    let uQ : ℚ := (2 * e₂ (p 0) + e₂ (p 1)) / 3
    let vQ : ℚ := (e₂ (p 0) + 2 * e₂ (p 1)) / 3
    obtain ⟨w, hw_gt, hw_ord, g₂, hg₂0, hg₂1, hw_eq⟩ :=
      gadget_pick_above hgc e₁ e₂ hlt₁ (p 0) (p 1) ![uQ, vQ]
        (Fin.strictMono_iff_lt_succ.mpr fun i => by fin_cases i; dsimp [uQ, vQ]; linarith).injective
        (fun i => by fin_cases i <;> dsimp [uQ, vQ] <;> constructor <;> linarith)
    obtain ⟨α₁, hα₁⟩ := orderIso_between_injective_same_order ![0, 1, 2] ![e₂ (p 0), uQ, vQ]
      (fun i j => by
        fin_cases i <;> fin_cases j <;> dsimp [uQ, vQ] <;>
          first | exact iff_of_true (by linarith) (by linarith)
                | exact iff_of_false (by linarith) (by linarith))
    obtain ⟨α₂, hα₂⟩ := orderIso_between_injective_same_order ![0, 1, 2] ![uQ, vQ, e₂ (p 1)]
      (fun i j => by
        fin_cases i <;> fin_cases j <;> dsimp [uQ, vQ] <;>
          first | exact iff_of_true (by linarith) (by linarith)
                | exact iff_of_false (by linarith) (by linarith))
    refine ⟨w 0, w 1, hS₁_lo _ ⟨g₂.comp (orderIsoToEquiv α₁), ?_⟩ ?_,
      hS₂_lo _ ⟨g₂.comp (orderIsoToEquiv α₂), ?_⟩ ?_⟩
    · ext i; fin_cases i
      · change e₂ (p 0) = g₂ (α₁ 0)
        have h0 : α₁ 0 = e₂ (p 0) := (congrFun hα₁ 0).symm; rw [h0, hg₂0]
      · change e₂ (w 0) = g₂ (α₁ 1)
        have h1 : α₁ 1 = uQ := (congrFun hα₁ 1).symm; rw [h1]; exact hw_eq 0
      · change e₂ (w 1) = g₂ (α₁ 2)
        have h2 : α₁ 2 = vQ := (congrFun hα₁ 2).symm; rw [h2]; exact hw_eq 1
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij
      · exact (hw_gt 0).1
      · exact (hw_gt 1).1
      · exact hw_ord 0 1 (by decide)
    · ext i; fin_cases i
      · change e₂ (w 0) = g₂ (α₂ 0)
        have h0 : α₂ 0 = uQ := (congrFun hα₂ 0).symm; rw [h0]; exact hw_eq 0
      · change e₂ (w 1) = g₂ (α₂ 1)
        have h1 : α₂ 1 = vQ := (congrFun hα₂ 1).symm; rw [h1]; exact hw_eq 1
      · change e₂ (p 1) = g₂ (α₂ 2)
        have h2 : α₂ 2 = e₂ (p 1) := (congrFun hα₂ 2).symm; rw [h2, hg₂1]
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp [π₂] at hij
      · exact hw_ord 0 1 (by decide)
      · exact (hw_gt 0).2
      · exact (hw_gt 1).2
  have hP_rev : ∀ p p' : Fin 2 → B,
      e₂ (p 1) < e₂ (p 0) → e₂ (p' 1) < e₂ (p' 0) → p ∈ P → p' ∈ P := by
    rintro p p' hgt hgt' ⟨u, v, h1', h2'⟩
    have hu1 := (hS₁_up _ h1').2; have hu2 := (hS₂_up _ h2').2
    have hp0_u : e₁ (p 0) < e₁ u := hu1 0 1 (by decide)
    have hu_v : e₁ u < e₁ v := hu1 1 2 (by decide)
    have hp1_u : e₁ (p 1) < e₁ u := hu2 2 0 (by decide)
    obtain ⟨α, hα0, hα1⟩ := exists_orderIso_pair_rev hgt hgt'
    obtain ⟨w, hw_gt, hw_ord, g₂, hg₂0, hg₂1, hw_eq⟩ :=
      gadget_pick_above hgc e₁ e₂ hlt₁ (p' 0) (p' 1) ![α (e₂ u), α (e₂ v)]
        (fun i j h => by
          fin_cases i <;> fin_cases j <;> try rfl
          · exact absurd (congrArg e₁ (e₂.toEquiv.injective (α.injective h))) hu_v.ne
          · exact absurd (congrArg e₁ (e₂.toEquiv.injective (α.injective h))) hu_v.ne')
        (fun i => by
          fin_cases i
          · exact ⟨ne_of_orderIso_eq e₂.toEquiv.injective hα0 hp0_u,
              ne_of_orderIso_eq e₂.toEquiv.injective hα1 hp1_u⟩
          · exact ⟨ne_of_orderIso_eq e₂.toEquiv.injective hα0 (hp0_u.trans hu_v),
              ne_of_orderIso_eq e₂.toEquiv.injective hα1 (hp1_u.trans hu_v)⟩)
    let h₂ : ℚ ≃[L₂] ℚ := g₂.comp (orderIsoToEquiv α)
    refine ⟨w 0, w 1, hS₁_sh _ _ h1' ⟨h₂, ?_⟩ ?_, hS₂_sh _ _ h2' ⟨h₂, ?_⟩ ?_⟩
    · ext i; fin_cases i
      · change e₂ (p' 0) = g₂ (α (e₂ (p 0))); rw [hα0, hg₂0]
      · change e₂ (w 0) = g₂ (α (e₂ u)); exact hw_eq 0
      · change e₂ (w 1) = g₂ (α (e₂ v)); exact hw_eq 1
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij
      · exact (hw_gt 0).1
      · exact (hw_gt 1).1
      · exact hw_ord 0 1 (by decide)
    · ext i; fin_cases i
      · change e₂ (w 0) = g₂ (α (e₂ u)); exact hw_eq 0
      · change e₂ (w 1) = g₂ (α (e₂ v)); exact hw_eq 1
      · change e₂ (p' 1) = g₂ (α (e₂ (p 1))); rw [hα1, hg₂1]
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp [π₂] at hij
      · exact hw_ord 0 1 (by decide)
      · exact (hw_gt 0).2
      · exact (hw_gt 1).2
  have hnm := gadget_not_mono_of_forbid hgc e₁ e₂ hlt₁ fun g₂ => by
    have hpol :=
      hbetw.isPolymorphism le_rfl (isStructurePolymorphism_of_equiv (liftEquivAddNe g₂))
    have hres := hpol (fun _ => ![0, 1, 2]) (fun _ => Or.inl ⟨by norm_num, by norm_num⟩)
    change (g₂ 0 < g₂ 1 ∧ g₂ 1 < g₂ 2) ∨ (g₂ 2 < g₂ 1 ∧ g₂ 1 < g₂ 0) at hres
    constructor
    · rintro ⟨h1, h2, _⟩; rcases hres with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> linarith
    · rintro ⟨_, h2, h3⟩; rcases hres with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> linarith
  exact gadget_finish hgc e₁ e₂ P hP_pp hP_ne hP_lt hP_rev hnm.1 hnm.2

private theorem gadget_case_sep
    [L₁.IsRelational] [L₂.IsRelational] [IsTemporalStructure L₁] [IsTemporalStructure L₂]
    (hgc : IsGenericCombination L₁ L₂ ℚ ℚ B)
    (e₁ : @Language.Equiv L₁ B ℚ (leftReduct L₁ L₂ B) st₁)
    (e₂ : @Language.Equiv L₂ B ℚ (rightReduct L₁ L₂ B) st₂)
    (hlt₁ : IsPPDefinable L₁ ℚ relLt)
    (hsep : @IsPPDefinable (AddNeLang L₂) ℚ (addNeStructure L₂) (Fin 4) relSep) :
    (IsPPDefinable (L₁.sum L₂) B {p : Fin 2 → B | e₂ (p 0) < e₂ (p 1)} ∧
      ∀ g : ℚ ≃[L₂] ℚ, ∀ a b : ℚ, a < b → g a < g b) ∨
    IsPPDefinable (L₁.sum L₂) B {p : Fin 2 → B | p 0 ≠ p 1} := by
  let _ : L₁.Structure B := leftReduct L₁ L₂ B
  let _ : L₂.Structure B := rightReduct L₁ L₂ B
  let _ : (AddNeLang L₂).Structure ℚ := addNeStructure L₂
  let π₁ : Equiv.Perm (Fin 4) := Equiv.refl (Fin 4)
  let π₂ : Equiv.Perm (Fin 4) :=
    { toFun := ![1, 2, 3, 0], invFun := ![3, 0, 1, 2],
      left_inv := fun i => by fin_cases i <;> rfl,
      right_inv := fun i => by fin_cases i <;> rfl }
  obtain ⟨S₁, hS₁_pp, hS₁_up, hS₁_lo, hS₁_sh⟩ :=
    exists_ppDef_orbit_lt1 hgc e₁ e₂ hlt₁ hsep ![0, 2, 1, 3]
      (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩)
      (fun i j h => by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h) π₁
  obtain ⟨S₂, hS₂_pp, hS₂_up, hS₂_lo, hS₂_sh⟩ :=
    exists_ppDef_orbit_lt1 hgc e₁ e₂ hlt₁ hsep ![2, 0, 3, 1]
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩))))
      (fun i j h => by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h) π₂
  let P : Set (Fin 2 → B) :=
    {p | ∃ u v w : B, ![p 0, u, v, w] ∈ S₁ ∧ ![u, v, w, p 1] ∈ S₂}
  have hP_pp : IsPPDefinable (L₁.sum L₂) B P := by
    have h1 := hS₁_pp.preimage_comp (W := Fin 2 ⊕ Fin 3)
      ![Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inr 2]
    have h2 := hS₂_pp.preimage_comp (W := Fin 2 ⊕ Fin 3)
      ![Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inl 1]
    convert (h1.inter h2).exists_fin using 1
    ext p; simp only [P, Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨u, v, w, h1', h2'⟩
      exact ⟨![u, v, w], by convert h1' using 1; ext i; fin_cases i <;> rfl,
        by convert h2' using 1; ext i; fin_cases i <;> rfl⟩
    · rintro ⟨z, h1', h2'⟩
      exact ⟨z 0, z 1, z 2, by convert h1' using 1; ext i; fin_cases i <;> rfl,
        by convert h2' using 1; ext i; fin_cases i <;> rfl⟩
  have hP_ne : ∀ p : Fin 2 → B, p ∈ P → e₂ (p 0) ≠ e₂ (p 1) := by
    rintro p ⟨u, v, w, h1', h2'⟩ heq
    have hs1 := (hS₁_up _ h1').1; have hs2 := (hS₂_up _ h2').1
    rw [mem_relSep_iff] at hs1 hs2
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at hs1 hs2
    rw [heq] at hs1
    rcases hs1 with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ |
      ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
      rcases hs2 with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ |
        ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;> linarith
  have hP_lt : ∀ p : Fin 2 → B, e₂ (p 0) < e₂ (p 1) → p ∈ P := by
    intro p hlt_p
    let vQ : ℚ := (e₂ (p 0) + e₂ (p 1)) / 2
    let uQ : ℚ := e₂ (p 1) + 1
    let wQ : ℚ := e₂ (p 1) + 2
    obtain ⟨z, hz_gt, hz_ord, g₂, hg₂0, hg₂1, hz_eq⟩ :=
      gadget_pick_above hgc e₁ e₂ hlt₁ (p 0) (p 1) ![uQ, vQ, wQ]
        (fun i j h => by
          by_cases hij : i = j
          · exact hij
          · exfalso
            fin_cases i <;> fin_cases j <;>
              first | exact hij rfl | (dsimp [uQ, vQ, wQ] at h; linarith))
        (fun i => by fin_cases i <;> dsimp [uQ, vQ, wQ] <;> constructor <;> linarith)
    obtain ⟨α₁, hα₁⟩ := orderIso_between_injective_same_order
      ![0, 2, 1, 3] ![e₂ (p 0), uQ, vQ, wQ]
      (fun i j => by
        fin_cases i <;> fin_cases j <;> dsimp [uQ, vQ, wQ] <;>
          first | exact iff_of_true (by linarith) (by linarith)
                | exact iff_of_false (by linarith) (by linarith))
    obtain ⟨α₂, hα₂⟩ := orderIso_between_injective_same_order
      ![2, 0, 3, 1] ![uQ, vQ, wQ, e₂ (p 1)]
      (fun i j => by
        fin_cases i <;> fin_cases j <;> dsimp [uQ, vQ, wQ] <;>
          first | exact iff_of_true (by linarith) (by linarith)
                | exact iff_of_false (by linarith) (by linarith))
    refine ⟨z 0, z 1, z 2, hS₁_lo _ ⟨g₂.comp (orderIsoToEquiv α₁), ?_⟩ ?_,
      hS₂_lo _ ⟨g₂.comp (orderIsoToEquiv α₂), ?_⟩ ?_⟩
    · ext i; fin_cases i
      · change e₂ (p 0) = g₂ (α₁ 0)
        have h0 : α₁ 0 = e₂ (p 0) := (congrFun hα₁ 0).symm; rw [h0, hg₂0]
      · change e₂ (z 0) = g₂ (α₁ 2)
        have h1 : α₁ 2 = uQ := (congrFun hα₁ 1).symm; rw [h1]; exact hz_eq 0
      · change e₂ (z 1) = g₂ (α₁ 1)
        have h2 : α₁ 1 = vQ := (congrFun hα₁ 2).symm; rw [h2]; exact hz_eq 1
      · change e₂ (z 2) = g₂ (α₁ 3)
        have h3 : α₁ 3 = wQ := (congrFun hα₁ 3).symm; rw [h3]; exact hz_eq 2
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp [π₁] at hij
      · exact (hz_gt 0).1
      · exact (hz_gt 1).1
      · exact (hz_gt 2).1
      · exact hz_ord 0 1 (by decide)
      · exact hz_ord 0 2 (by decide)
      · exact hz_ord 1 2 (by decide)
    · ext i; fin_cases i
      · change e₂ (z 0) = g₂ (α₂ 2)
        have h0 : α₂ 2 = uQ := (congrFun hα₂ 0).symm; rw [h0]; exact hz_eq 0
      · change e₂ (z 1) = g₂ (α₂ 0)
        have h1 : α₂ 0 = vQ := (congrFun hα₂ 1).symm; rw [h1]; exact hz_eq 1
      · change e₂ (z 2) = g₂ (α₂ 3)
        have h2 : α₂ 3 = wQ := (congrFun hα₂ 2).symm; rw [h2]; exact hz_eq 2
      · change e₂ (p 1) = g₂ (α₂ 1)
        have h3 : α₂ 1 = e₂ (p 1) := (congrFun hα₂ 3).symm; rw [h3, hg₂1]
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp [π₂] at hij
      · exact hz_ord 0 1 (by decide)
      · exact hz_ord 0 2 (by decide)
      · exact hz_ord 1 2 (by decide)
      · exact (hz_gt 0).2
      · exact (hz_gt 1).2
      · exact (hz_gt 2).2
  have hP_rev : ∀ p p' : Fin 2 → B,
      e₂ (p 1) < e₂ (p 0) → e₂ (p' 1) < e₂ (p' 0) → p ∈ P → p' ∈ P := by
    rintro p p' hgt hgt' ⟨u, v, w, h1', h2'⟩
    have hu1 := (hS₁_up _ h1').2; have hu2 := (hS₂_up _ h2').2
    have hp0_u : e₁ (p 0) < e₁ u := hu1 0 1 (by decide)
    have hu_v : e₁ u < e₁ v := hu1 1 2 (by decide)
    have hv_w : e₁ v < e₁ w := hu1 2 3 (by decide)
    have hp1_u : e₁ (p 1) < e₁ u := hu2 3 0 (by decide)
    obtain ⟨α, hα0, hα1⟩ := exists_orderIso_pair_rev hgt hgt'
    obtain ⟨z, hz_gt, hz_ord, g₂, hg₂0, hg₂1, hz_eq⟩ :=
      gadget_pick_above hgc e₁ e₂ hlt₁ (p' 0) (p' 1) ![α (e₂ u), α (e₂ v), α (e₂ w)]
        (fun i j h => by
          fin_cases i <;> fin_cases j <;> try rfl
          · exact absurd (congrArg e₁ (e₂.toEquiv.injective (α.injective h))) hu_v.ne
          · exact absurd (congrArg e₁ (e₂.toEquiv.injective (α.injective h)))
              (hu_v.trans hv_w).ne
          · exact absurd (congrArg e₁ (e₂.toEquiv.injective (α.injective h))) hu_v.ne'
          · exact absurd (congrArg e₁ (e₂.toEquiv.injective (α.injective h))) hv_w.ne
          · exact absurd (congrArg e₁ (e₂.toEquiv.injective (α.injective h)))
              (hu_v.trans hv_w).ne'
          · exact absurd (congrArg e₁ (e₂.toEquiv.injective (α.injective h))) hv_w.ne')
        (fun i => by
          fin_cases i
          · exact ⟨ne_of_orderIso_eq e₂.toEquiv.injective hα0 hp0_u,
              ne_of_orderIso_eq e₂.toEquiv.injective hα1 hp1_u⟩
          · exact ⟨ne_of_orderIso_eq e₂.toEquiv.injective hα0 (hp0_u.trans hu_v),
              ne_of_orderIso_eq e₂.toEquiv.injective hα1 (hp1_u.trans hu_v)⟩
          · exact ⟨ne_of_orderIso_eq e₂.toEquiv.injective hα0 ((hp0_u.trans hu_v).trans hv_w),
              ne_of_orderIso_eq e₂.toEquiv.injective hα1 ((hp1_u.trans hu_v).trans hv_w)⟩)
    let h₂ : ℚ ≃[L₂] ℚ := g₂.comp (orderIsoToEquiv α)
    refine ⟨z 0, z 1, z 2, hS₁_sh _ _ h1' ⟨h₂, ?_⟩ ?_, hS₂_sh _ _ h2' ⟨h₂, ?_⟩ ?_⟩
    · ext i; fin_cases i
      · change e₂ (p' 0) = g₂ (α (e₂ (p 0))); rw [hα0, hg₂0]
      · change e₂ (z 0) = g₂ (α (e₂ u)); exact hz_eq 0
      · change e₂ (z 1) = g₂ (α (e₂ v)); exact hz_eq 1
      · change e₂ (z 2) = g₂ (α (e₂ w)); exact hz_eq 2
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp [π₁] at hij
      · exact (hz_gt 0).1
      · exact (hz_gt 1).1
      · exact (hz_gt 2).1
      · exact hz_ord 0 1 (by decide)
      · exact hz_ord 0 2 (by decide)
      · exact hz_ord 1 2 (by decide)
    · ext i; fin_cases i
      · change e₂ (z 0) = g₂ (α (e₂ u)); exact hz_eq 0
      · change e₂ (z 1) = g₂ (α (e₂ v)); exact hz_eq 1
      · change e₂ (z 2) = g₂ (α (e₂ w)); exact hz_eq 2
      · change e₂ (p' 1) = g₂ (α (e₂ (p 1))); rw [hα1, hg₂1]
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp [π₂] at hij
      · exact hz_ord 0 1 (by decide)
      · exact hz_ord 0 2 (by decide)
      · exact hz_ord 1 2 (by decide)
      · exact (hz_gt 0).2
      · exact (hz_gt 1).2
      · exact (hz_gt 2).2
  have hnm := gadget_not_mono_of_forbid hgc e₁ e₂ hlt₁ fun g₂ => by
    have hpol :=
      hsep.isPolymorphism le_rfl (isStructurePolymorphism_of_equiv (liftEquivAddNe g₂))
    have hres := hpol (fun _ => ![0, 2, 1, 3])
      (fun _ => Or.inl ⟨by norm_num, by norm_num, by norm_num⟩)
    change (g₂ 0 < g₂ 1 ∧ g₂ 1 < g₂ 2 ∧ g₂ 2 < g₂ 3) ∨
      (g₂ 2 < g₂ 1 ∧ g₂ 1 < g₂ 0 ∧ g₂ 0 < g₂ 3) ∨
      (g₂ 0 < g₂ 3 ∧ g₂ 3 < g₂ 2 ∧ g₂ 2 < g₂ 1) ∨
      (g₂ 2 < g₂ 3 ∧ g₂ 3 < g₂ 0 ∧ g₂ 0 < g₂ 1) ∨
      (g₂ 1 < g₂ 0 ∧ g₂ 0 < g₂ 3 ∧ g₂ 3 < g₂ 2) ∨
      (g₂ 1 < g₂ 2 ∧ g₂ 2 < g₂ 3 ∧ g₂ 3 < g₂ 0) ∨
      (g₂ 3 < g₂ 0 ∧ g₂ 0 < g₂ 1 ∧ g₂ 1 < g₂ 2) ∨
      (g₂ 3 < g₂ 2 ∧ g₂ 2 < g₂ 1 ∧ g₂ 1 < g₂ 0) at hres
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases hres with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ |
        ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> linarith
    · rintro ⟨h1, h2, h3⟩
      rcases hres with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ |
        ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> linarith
  exact gadget_finish hgc e₁ e₂ P hP_pp hP_ne hP_lt hP_rev hnm.1 hnm.2

end GadgetHelpers

/-- **Four-gadget lemma (`LMCS-Revision.tex:1963–2035`, with single-orbit collapse repair).**
If `(L₁, ℚ)` pp-defines `<₁` and `(L₂, ℚ)` is not preserved by all permutations, then the generic
combination `B` pp-defines either `<₂` (with `<₂` invariant under `Aut(L₂, ℚ)`) or `≠`. -/
theorem exists_ppDef_lt_or_ne_in_genericCombination
    (L₁ L₂ : Language.{0, 0}) [L₁.IsRelational] [L₂.IsRelational]
    [st₁ : Language.Structure L₁ ℚ] [st₂ : Language.Structure L₂ ℚ]
    [ht₁ : IsTemporalStructure L₁] [ht₂ : IsTemporalStructure L₂]
    {B : Type} [stB : (L₁.sum L₂).Structure B]
    (hgc : IsGenericCombination L₁ L₂ ℚ ℚ B)
    (e₁ : @Language.Equiv L₁ B ℚ (leftReduct L₁ L₂ B) st₁)
    (e₂ : @Language.Equiv L₂ B ℚ (rightReduct L₁ L₂ B) st₂)
    (hlt₁ : IsPPDefinable L₁ ℚ relLt)
    (hnperm₂ : ¬IsPreservedByAllPermutations L₂ ℚ) :
    (IsPPDefinable (L₁.sum L₂) B {p : Fin 2 → B | e₂ (p 0) < e₂ (p 1)} ∧
      ∀ g : ℚ ≃[L₂] ℚ, ∀ a b : ℚ, a < b → g a < g b) ∨
    IsPPDefinable (L₁.sum L₂) B {p : Fin 2 → B | p 0 ≠ p 1} := by
  let _ : (AddNeLang L₂).IsRelational := addNeIsRelational L₂
  let _ : (AddNeLang L₂).Structure ℚ := addNeStructure L₂
  let _ : IsTemporalStructure (AddNeLang L₂) := isTemporalStructure_addNe L₂
  rcases temporal_endomorphism_classification (AddNeLang L₂) with
    hconst | hlt | hcycl | hbetw | hsep | hperm
  · exact absurd hconst not_hasConstantEndomorphism_addNe
  · exact gadget_case_lt hgc e₁ e₂ hlt₁ hlt
  · exact gadget_case_cycl hgc e₁ e₂ hlt₁ hcycl
  · exact gadget_case_betw hgc e₁ e₂ hlt₁ hbetw
  · exact gadget_case_sep hgc e₁ e₂ hlt₁ hsep
  · exact absurd hperm (not_permInv_addNe hnperm₂)

end SingleOrbitCollapseAndFourGadgets

end Papers.arxiv_2012_05682
