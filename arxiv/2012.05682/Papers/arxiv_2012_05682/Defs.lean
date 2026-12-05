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

public import PaperLib.ModelTheory.TypeSpace.RyllNardzewski
public import PaperLib.ModelTheory.UniversalAlgebra.PolymorphismClone
public import PaperLib.ModelTheory.Fraisse.GenericCombinationExistence
public import PaperLib.Logic.Temporal.Operations
public import PaperLib.Logic.Temporal.NormalForms
public import PaperLib.Logic.Temporal.LinearNormalForms
public import PaperLib.Logic.Temporal.GeneratingSets
public import PaperLib.Logic.Temporal.ClassificationPillar
public import PaperLib.Computability.Complexity.TemporalCSPPillar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Definitions, Preliminaries, and Tractable Combinations (`arXiv:2012.05682`, §§1–3)

This module formalizes the foundational definitions, preliminary recalls, examples, and Section 3
polynomial-time combination results of Bodirsky, Greiner, and Rydval (*Tractable Combinations of
Temporal CSPs*, `arXiv:2012.05682`, `LMCS` 18(2:11), 2022):

* **Section 1**: cross prevention (`IsCrossPreventionFormula`, `CanPreventCrosses`, Definition 1.2)
  with the examples $(\mathbb{Q}; <)$ and $(\mathbb{N}; E, N)$, plus Question 1.5
  (`HighlySetTransitiveCloneCountabilityQuestion`).
* **Section 2**: 1-to-1 recalls of Theorems 2.2–2.10 (`thm:ryll`, `thm:InvPol`,
  `thm:existenceGenericComb`, `thm:end`, `thm:mixedmx`, `thm:bod-kara`, `thm:foundational2`,
  `thm:SNF_base`, `thm:gen-pp`) together with Example 2.1 (`(ℚ; <, R^{\min}_\le)` in `P`, while
  `(ℚ; <, R^{\min}_\le, ≠)` is `NPComplete`).
* **Section 3**: disequality independence (`thm:indep`), cardinality compatibility, Example 3.4
  (a non-stably-infinite theory cardinality-compatible with itself), Theorem 3.5 (`thm:P`), and
  Example 3.6 (polynomial-time combination of `(ℚ; <₁, ≤₁)` and `(ℚ; <₂, ≤₂)`).
-/

public section

namespace Papers.arxiv_2012_05682

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Logic.PL Cslib.Complexity
open Turing.MultiTapeTM PaperLib.ModelTheory PaperLib.UniversalAlgebra
open PaperLib.Temporal PaperLib.CSP

universe u v u₁ v₁ u₂ v₂ w w₁ w₂

section Section1Definitions

/-- **Definition 1.2 (`def:preventCrosses`, `LMCS-Revision.tex:355–363`).**
A primitive positive 4-ary formula `φ(x, y, u, v)` is a *cross prevention formula* of `M` if:
1. `φ(x, y, u, v) ∧ x = y ∧ u ≠ v ∧ x ≠ u ∧ x ≠ v` is satisfiable in `M`;
2. `φ(x, y, u, v) ∧ x ≠ y ∧ u = v ∧ x ≠ u ∧ y ≠ u` is satisfiable in `M`;
3. `φ(x, y, u, v) ∧ x = y ∧ u = v` is not satisfiable in `M`. -/
@[expose] def IsCrossPreventionFormula {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (φ : PPFormula L (Fin 4)) : Prop :=
  (∃ x y u v : M, φ.Realize M ![x, y, u, v] ∧ x = y ∧ u ≠ v ∧ x ≠ u ∧ x ≠ v) ∧
  (∃ x y u v : M, φ.Realize M ![x, y, u, v] ∧ x ≠ y ∧ u = v ∧ x ≠ u ∧ y ≠ u) ∧
  (¬∃ x y u v : M, φ.Realize M ![x, y, u, v] ∧ x = y ∧ u = v)

/-- **Definition 1.2 (`def:preventCrosses`).**
A structure `M` *can prevent crosses* if it admits a cross prevention formula. -/
@[expose] def CanPreventCrosses (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∃ φ : PPFormula L (Fin 4), IsCrossPreventionFormula (L := L) (M := M) φ

/-- Example after Definition 1.2 (`LMCS-Revision.tex:365`): $(\mathbb{Q}; <)$ can prevent crosses,
witnessed by `u < x ∧ y < v`. -/
theorem canPreventCrosses_ratLt : CanPreventCrosses RatLtLang ℚ := by
  let φ : PPFormula RatLtLang (Fin 4) :=
    ⟨0, [.rel RatLtRel.lt ![Sum.inl 2, Sum.inl 0],
         .rel RatLtRel.lt ![Sum.inl 1, Sum.inl 3] ]⟩
  refine ⟨φ, ?_, ?_, ?_⟩
  · refine ⟨0, 0, -1, 1, ⟨Fin.elim0, ?_⟩, rfl, by norm_num, by norm_num, by norm_num⟩
    intro at_ hat
    simp only [φ, List.mem_cons, List.not_mem_nil, or_false] at hat
    rcases hat with rfl | rfl
    · change (-1 : ℚ) < 0; norm_num
    · change (0 : ℚ) < 1; norm_num
  · refine ⟨1, -1, 0, 0, ⟨Fin.elim0, ?_⟩, by norm_num, rfl, by norm_num, by norm_num⟩
    intro at_ hat
    simp only [φ, List.mem_cons, List.not_mem_nil, or_false] at hat
    rcases hat with rfl | rfl
    · change (0 : ℚ) < 1; norm_num
    · change (-1 : ℚ) < 0; norm_num
  · rintro ⟨x, y, u, v, ⟨_, hsat⟩, rfl, rfl⟩
    have h1 : u < x := hsat (.rel RatLtRel.lt ![Sum.inl 2, Sum.inl 0]) (by simp [φ])
    have h2 : x < u := hsat (.rel RatLtRel.lt ![Sum.inl 1, Sum.inl 3]) (by simp [φ])
    exact lt_asymm h1 h2

/-- Relation symbols for the example structure $(\mathbb{N}; E, N)$ (`LMCS-Revision.tex:365`). -/
inductive PairsEquivRel : ℕ → Type where
  /-- Equivalence relation with all classes of size 2 (`a / 2 = b / 2`). -/
  | equiv : PairsEquivRel 2
  /-- Complement of `equiv` (`a / 2 ≠ b / 2`). -/
  | nequiv : PairsEquivRel 2
  deriving DecidableEq

/-- Signature of $(\mathbb{N}; E, N)$. -/
@[expose] def PairsEquivLang : Language.{0, 0} where
  Functions _ := Empty
  Relations := PairsEquivRel

instance : PairsEquivLang.IsRelational := fun _ => Empty.instIsEmpty

/-- The structure $(\mathbb{N}; E, N)$ where `E` has 2-element classes `{2k, 2k+1}` and `N` is its
complement. -/
instance pairsEquivStructure : PairsEquivLang.Structure ℕ where
  funMap f := isEmptyElim f
  RelMap
    | .equiv, x => x 0 / 2 = x 1 / 2
    | .nequiv, x => x 0 / 2 ≠ x 1 / 2

/-- Example after Definition 1.2 (`LMCS-Revision.tex:365`): $(\mathbb{N}; E, N)$ can prevent
crosses, witnessed by `E(x, u) ∧ N(y, v)`. -/
theorem canPreventCrosses_pairsEquiv : CanPreventCrosses PairsEquivLang ℕ := by
  let φ : PPFormula PairsEquivLang (Fin 4) :=
    ⟨0, [.rel PairsEquivRel.equiv ![Sum.inl 0, Sum.inl 2],
         .rel PairsEquivRel.nequiv ![Sum.inl 1, Sum.inl 3] ]⟩
  refine ⟨φ, ?_, ?_, ?_⟩
  · refine ⟨0, 0, 1, 2, ⟨Fin.elim0, ?_⟩, rfl, by decide, by decide, by decide⟩
    intro at_ hat
    simp only [φ, List.mem_cons, List.not_mem_nil, or_false] at hat
    rcases hat with rfl | rfl
    · change 0 / 2 = 1 / 2; decide
    · change 0 / 2 ≠ 2 / 2; decide
  · refine ⟨0, 2, 1, 1, ⟨Fin.elim0, ?_⟩, by decide, rfl, by decide, by decide⟩
    intro at_ hat
    simp only [φ, List.mem_cons, List.not_mem_nil, or_false] at hat
    rcases hat with rfl | rfl
    · change 0 / 2 = 1 / 2; decide
    · change 2 / 2 ≠ 1 / 2; decide
  · rintro ⟨x, y, u, v, ⟨_, hsat⟩, rfl, rfl⟩
    have h1 : x / 2 = u / 2 :=
      hsat (.rel PairsEquivRel.equiv ![Sum.inl 0, Sum.inl 2]) (by simp [φ])
    have h2 : x / 2 ≠ u / 2 :=
      hsat (.rel PairsEquivRel.nequiv ![Sum.inl 1, Sum.inl 3]) (by simp [φ])
    exact h2 h1

/-- A permutation group `G` on `B` is *highly set-transitive* (`LMCS-Revision.tex:411`) if any two
finite subsets of `B` of the same cardinality are mapped to one another by some `g ∈ G`. -/
@[expose] def IsHighlySetTransitivePermGroup {B : Type*} (G : Set (Equiv.Perm B)) : Prop :=
  ∀ S₁ S₂ : Finset B, S₁.card = S₂.card → ∃ g ∈ G, g '' (S₁ : Set B) = (S₂ : Set B)

/-- A locally closed clone on `B` is *highly set-transitive* (`LMCS-Revision.tex:411`) if it
contains a highly set-transitive permutation group. -/
@[expose] def IsHighlySetTransitiveClone {B : Type*} (F : OpFamily B) : Prop :=
  IsLocallyClosed F ∧
  ∃ G : Set (Equiv.Perm B), IsHighlySetTransitivePermGroup G ∧
    ∀ g ∈ G, (fun x : Fin 1 → B => g (x 0)) ∈ F 1

/-- **Question 1.5 (`quest:lattice`, `LMCS-Revision.tex:423–425`).**
Are there only countably many locally closed highly set-transitive clones over a fixed countably
infinite set that do not contain a binary injective operation? -/
@[expose] def HighlySetTransitiveCloneCountabilityQuestion : Prop :=
  Set.Countable {F : OpFamily ℕ | IsHighlySetTransitiveClone F ∧ ¬∃ f ∈ F 2, Function.Injective f}

end Section1Definitions

section Section2Recalls

/-- **Theorem 2.2 (`thm:ryll`, Engeler–Ryll-Nardzewski–Svenonius, `LMCS-Revision.tex:516–523`).**
-/
theorem ryll_nardzewski_tfae (L : Language.{u, v}) [hrel : L.IsRelational]
    [Countable (Σ l, L.Relations l)] (M : Type w) [L.Structure M] [Countable M] [Infinite M] :
    List.TFAE [
      IsOmegaCategorical L M,
      ∀ n : ℕ, Finite ((L.completeTheory M).CompleteType (Fin n)),
      ∀ (n : ℕ) (R : Set (Fin n → M)), IsAutInvariant L R ↔ (∅ : Set M).Definable L R,
      HasFinitelyManyOrbits L M
    ] := by
  let _ : IsEmpty (Σ l, L.Functions l) := ⟨fun p => (hrel p.1).false p.2⟩
  exact ryllNardzewski_tfae

/-- **Theorem 2.3 (`thm:InvPol`, Bodirsky–Nešetřil, `LMCS-Revision.tex:541–543`).** -/
theorem inv_pol_iff_ppDefinable (L : Language.{u, v}) [L.IsRelational]
    [Countable (Σ l, L.Relations l)] (M : Type w) [L.Structure M]
    (hcat : IsOmegaCategorical L M) {n : ℕ} (R : Set (Fin n → M)) :
    IsPPDefinable L M R ↔
      ∀ ⦃m : ℕ⦄, 1 ≤ m → ∀ f : (Fin m → M) → M,
        IsStructurePolymorphism L f → IsPolymorphism f R :=
  bodirsky_nesetril_iff hcat R

/-- Relation symbols for Example 2.1 (`(ℚ; <, R^{\min}_\le)`). -/
inductive RMinLeRel : ℕ → Type where
  | lt : RMinLeRel 2
  | rMinLe : RMinLeRel 3
  deriving DecidableEq

/-- Signature of $(\mathbb{Q}; <, R^{\min}_\le)$. -/
@[expose] def RMinLeLang : Language.{0, 0} where
  Functions _ := Empty
  Relations := RMinLeRel

instance : RMinLeLang.IsRelational := fun _ => Empty.instIsEmpty

instance : Finite (AtomSym RMinLeLang) := by
  let f : AtomSym RMinLeLang → Fin 4
    | .falsum => 0 | .eq => 1 | .rel _ .lt => 2 | .rel _ .rMinLe => 3
  refine Finite.of_injective f fun a b hab => ?_
  cases a with
  | falsum =>
    cases b with
    | falsum => rfl
    | eq => simp [f] at hab
    | rel _ r => cases r <;> simp [f] at hab
  | eq =>
    cases b with
    | falsum => simp [f] at hab
    | eq => rfl
    | rel _ r => cases r <;> simp [f] at hab
  | rel _ r1 =>
    cases r1 <;> cases b with
    | falsum => simp [f] at hab | eq => simp [f] at hab
    | rel _ r2 => cases r2 <;> simp [f] at hab; rfl

/-- Canonical structure $(\mathbb{Q}; <, R^{\min}_\le)$ of Example 2.1. -/
instance rMinLeStructure : RMinLeLang.Structure ℚ where
  funMap f := isEmptyElim f
  RelMap
    | .lt, x => x 0 < x 1
    | .rMinLe, x => x 1 ≤ x 0 ∨ x 2 ≤ x 0

theorem isTemporalStructure_rMinLe : IsTemporalStructure RMinLeLang :=
  ⟨fun {k} r => by
    cases r with
    | lt => exact isTemporalRelation_relLt
    | rMinLe => exact isTemporalRelation_relRMinLe⟩

/-- Relation symbols for Example 2.1 with disequality (`(ℚ; <, R^{\min}_\le, ≠)`). -/
inductive RMinLeNeRel : ℕ → Type where
  | lt : RMinLeNeRel 2
  | rMinLe : RMinLeNeRel 3
  | ne : RMinLeNeRel 2
  deriving DecidableEq

/-- Signature of $(\mathbb{Q}; <, R^{\min}_\le, \neq)$. -/
@[expose] def RMinLeNeLang : Language.{0, 0} where
  Functions _ := Empty
  Relations := RMinLeNeRel

instance : RMinLeNeLang.IsRelational := fun _ => Empty.instIsEmpty

instance : Finite (AtomSym RMinLeNeLang) := by
  let f : AtomSym RMinLeNeLang → Fin 5
    | .falsum => 0 | .eq => 1 | .rel _ .lt => 2 | .rel _ .rMinLe => 3 | .rel _ .ne => 4
  refine Finite.of_injective f fun a b hab => ?_
  cases a with
  | falsum =>
    cases b with
    | falsum => rfl
    | eq => simp [f] at hab
    | rel _ r => cases r <;> simp [f] at hab
  | eq =>
    cases b with
    | falsum => simp [f] at hab
    | eq => rfl
    | rel _ r => cases r <;> simp [f] at hab
  | rel _ r1 =>
    cases r1 <;> cases b with
    | falsum => simp [f] at hab | eq => simp [f] at hab
    | rel _ r2 => cases r2 <;> simp [f] at hab; rfl

/-- Canonical structure $(\mathbb{Q}; <, R^{\min}_\le, \neq)$ of Example 2.1. -/
instance rMinLeNeStructure : RMinLeNeLang.Structure ℚ where
  funMap f := isEmptyElim f
  RelMap
    | .lt, x => x 0 < x 1
    | .rMinLe, x => x 1 ≤ x 0 ∨ x 2 ≤ x 0
    | .ne, x => x 0 ≠ x 1

theorem isTemporalStructure_rMinLeNe : IsTemporalStructure RMinLeNeLang :=
  ⟨fun {k} r => by
    cases r with
    | lt => exact isTemporalRelation_relLt
    | rMinLe => exact isTemporalRelation_relRMinLe
    | ne => exact isTemporalRelation_relNe⟩

/-- **Example 2.1 (tractable half, `LMCS-Revision.tex:585–590`).**
`CSP(ℚ; <, R^{\min}_\le)` lies in `P` because it is preserved by `opMin`. -/
theorem example_rMinLe_mem_P (enc : AtomSym RMinLeLang ↪ List Bool) :
    StructureCSP RMinLeLang ℚ ∈ P (encCSP enc encNat) := by
  let _ : IsTemporalStructure RMinLeLang := isTemporalStructure_rMinLe
  refine temporal_csp_mem_P_of_canonical_polymorphism RMinLeLang enc (Or.inr (Or.inl ?_))
  rw [isStructurePolymorphism_iff_forall_rel]
  intro k r
  cases r with
  | lt => exact isPolymorphism_opMin_relLt
  | rMinLe =>
    intro ts hts
    have h0 : ts 0 1 ≤ ts 0 0 ∨ ts 0 2 ≤ ts 0 0 := hts 0
    have h1 : ts 1 1 ≤ ts 1 0 ∨ ts 1 2 ≤ ts 1 0 := hts 1
    change min (ts 0 1) (ts 1 1) ≤ min (ts 0 0) (ts 1 0) ∨
      min (ts 0 2) (ts 1 2) ≤ min (ts 0 0) (ts 1 0)
    rcases le_total (ts 0 0) (ts 1 0) with hle | hle
    · rw [min_eq_left hle]
      rcases h0 with h | h
      · exact Or.inl ((min_le_left _ _).trans h)
      · exact Or.inr ((min_le_left _ _).trans h)
    · rw [min_eq_right hle]
      rcases h1 with h | h
      · exact Or.inl ((min_le_right _ _).trans h)
      · exact Or.inr ((min_le_right _ _).trans h)

/-- **Example 2.1 (NP-complete half, `LMCS-Revision.tex:585–590`).**
Adding `≠` to `(ℚ; <, R^{\min}_\le)` yields an `NPComplete` CSP because none of the constant
operations or canonical polymorphisms $\min, \mathrm{mi}, \mathrm{mx}, \mathrm{ll}$ and their
duals preserve `(ℚ; <, R^{\min}_\le, ≠)`. -/
theorem example_rMinLeNe_npComplete (enc : AtomSym RMinLeNeLang ↪ List Bool) :
    NPComplete (encCSP enc encNat) (StructureCSP RMinLeNeLang ℚ) := by
  let _ : IsTemporalStructure RMinLeNeLang := isTemporalStructure_rMinLeNe
  refine temporal_csp_npComplete_of_not_canonical_polymorphism RMinLeNeLang enc
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨c, hc⟩
    have h := (isStructurePolymorphism_iff_forall_rel (L := RMinLeNeLang)).mp hc RMinLeNeRel.lt
      (fun _ => ![0, 1]) (fun _ => by change (0 : ℚ) < 1; norm_num)
    exact lt_irrefl c h
  · intro hmin
    have h := (isStructurePolymorphism_iff_forall_rel (L := RMinLeNeLang)).mp hmin RMinLeNeRel.ne
      ![![0, 1], ![1, 0] ] (fun j => by fin_cases j <;> change _ ≠ _ <;> norm_num)
    have heq : opMin ![0, 1] = opMin ![1, 0] := by simp [opMin_eq]
    exact h heq
  · intro hmi
    let M : Fin 2 → Fin 3 → ℚ := ![![0, 0, 1], ![0, 1, 0] ]
    have h := (isStructurePolymorphism_iff_forall_rel (L := RMinLeNeLang)).mp hmi RMinLeNeRel.rMinLe
      M (fun j => by
        fin_cases j
        · left; change (0 : ℚ) ≤ 0; norm_num
        · right; change (0 : ℚ) ≤ 0; norm_num)
    have h' : opMi ![0, 1] ≤ opMi ![0, 0] ∨ opMi ![1, 0] ≤ opMi ![0, 0] := by
      have c0 : (fun j : Fin 2 => M j 0) = ![0, 0] := by ext j; fin_cases j <;> rfl
      have c1 : (fun j : Fin 2 => M j 1) = ![0, 1] := by ext j; fin_cases j <;> rfl
      have c2 : (fun j : Fin 2 => M j 2) = ![1, 0] := by ext j; fin_cases j <;> rfl
      change opMi (fun j => M j 1) ≤ opMi (fun j => M j 0) ∨
        opMi (fun j => M j 2) ≤ opMi (fun j => M j 0) at h
      rwa [c0, c1, c2] at h
    rw [opMi_zero_zero, opMi_zero_one, opMi_one_zero] at h'
    rcases h' with h' | h' <;> norm_num at h'
  · intro hmx
    let M : Fin 2 → Fin 3 → ℚ := ![![0, 0, 1], ![1, 0, 1] ]
    have h := (isStructurePolymorphism_iff_forall_rel (L := RMinLeNeLang)).mp hmx RMinLeNeRel.rMinLe
      M (fun j => by
        fin_cases j
        · left; change (0 : ℚ) ≤ 0; norm_num
        · left; change (0 : ℚ) ≤ 1; norm_num)
    have h' : opMx ![0, 0] ≤ opMx ![0, 1] ∨ opMx ![1, 1] ≤ opMx ![0, 1] := by
      have c0 : (fun j : Fin 2 => M j 0) = ![0, 1] := by ext j; fin_cases j <;> rfl
      have c1 : (fun j : Fin 2 => M j 1) = ![0, 0] := by ext j; fin_cases j <;> rfl
      have c2 : (fun j : Fin 2 => M j 2) = ![1, 1] := by ext j; fin_cases j <;> rfl
      change opMx (fun j => M j 1) ≤ opMx (fun j => M j 0) ∨
        opMx (fun j => M j 2) ≤ opMx (fun j => M j 0) at h
      rwa [c0, c1, c2] at h
    have h1 : opMx ![0, 1] < opMx ![0, 0] := by
      rw [opMx_lt_iff]
      exact ⟨Or.inr ⟨by norm_num, by simp [mxRank_eq]⟩,
        by rintro (h | ⟨_, h⟩) <;> simp [mxRank_eq] at h⟩
    have h2 : opMx ![0, 1] < opMx ![1, 1] := by
      rw [opMx_lt_iff]
      exact ⟨Or.inl (by norm_num), by rintro (h | ⟨h, _⟩) <;> norm_num at h⟩
    rcases h' with h' | h' <;> linarith
  · intro hll
    let M : Fin 2 → Fin 3 → ℚ := ![![0, 0, 1], ![1, 2, 0] ]
    have h := (isStructurePolymorphism_iff_forall_rel (L := RMinLeNeLang)).mp hll RMinLeNeRel.rMinLe
      M (fun j => by
        fin_cases j
        · left; change (0 : ℚ) ≤ 0; norm_num
        · right; change (0 : ℚ) ≤ 1; norm_num)
    have h' : opLl ![0, 2] ≤ opLl ![0, 1] ∨ opLl ![1, 0] ≤ opLl ![0, 1] := by
      have c0 : (fun j : Fin 2 => M j 0) = ![0, 1] := by ext j; fin_cases j <;> rfl
      have c1 : (fun j : Fin 2 => M j 1) = ![0, 2] := by ext j; fin_cases j <;> rfl
      have c2 : (fun j : Fin 2 => M j 2) = ![1, 0] := by ext j; fin_cases j <;> rfl
      change opLl (fun j => M j 1) ≤ opLl (fun j => M j 0) ∨
        opLl (fun j => M j 2) ≤ opLl (fun j => M j 0) at h
      rwa [c0, c1, c2] at h
    have h1 : opLl ![0, 1] < opLl ![0, 2] := by
      rw [opLl_lt_iff]
      right; left; exact ⟨by norm_num, rfl, by norm_num⟩
    have h2 : opLl ![0, 1] < opLl ![1, 0] := by
      rw [opLl_lt_iff]
      left; exact ⟨by norm_num, by norm_num⟩
    rcases h' with h' | h' <;> linarith
  · intro hdmin
    let M : Fin 2 → Fin 3 → ℚ := ![![0, 0, 1], ![0, 1, 0] ]
    have h := (isStructurePolymorphism_iff_forall_rel (L := RMinLeNeLang)).mp hdmin
      RMinLeNeRel.rMinLe M (fun j => by
        fin_cases j
        · left; change (0 : ℚ) ≤ 0; norm_num
        · right; change (0 : ℚ) ≤ 0; norm_num)
    have h' : dualOp opMin ![0, 1] ≤ dualOp opMin ![0, 0] ∨
        dualOp opMin ![1, 0] ≤ dualOp opMin ![0, 0] := by
      have c0 : (fun j : Fin 2 => M j 0) = ![0, 0] := by ext j; fin_cases j <;> rfl
      have c1 : (fun j : Fin 2 => M j 1) = ![0, 1] := by ext j; fin_cases j <;> rfl
      have c2 : (fun j : Fin 2 => M j 2) = ![1, 0] := by ext j; fin_cases j <;> rfl
      change dualOp opMin (fun j => M j 1) ≤ dualOp opMin (fun j => M j 0) ∨
        dualOp opMin (fun j => M j 2) ≤ dualOp opMin (fun j => M j 0) at h
      rwa [c0, c1, c2] at h
    have h1 : dualOp opMin ![0, 0] < dualOp opMin ![0, 1] := by
      simp [dualOp_eq, opMin_eq]
    have h2 : dualOp opMin ![0, 0] < dualOp opMin ![1, 0] := by
      simp [dualOp_eq, opMin_eq]
    rcases h' with h' | h' <;> linarith
  · intro hdmi
    let M : Fin 2 → Fin 3 → ℚ := ![![0, 0, 1], ![0, 1, 0] ]
    have h := (isStructurePolymorphism_iff_forall_rel (L := RMinLeNeLang)).mp hdmi
      RMinLeNeRel.rMinLe M (fun j => by
        fin_cases j
        · left; change (0 : ℚ) ≤ 0; norm_num
        · right; change (0 : ℚ) ≤ 0; norm_num)
    have h' : dualOp opMi ![0, 1] ≤ dualOp opMi ![0, 0] ∨
        dualOp opMi ![1, 0] ≤ dualOp opMi ![0, 0] := by
      have c0 : (fun j : Fin 2 => M j 0) = ![0, 0] := by ext j; fin_cases j <;> rfl
      have c1 : (fun j : Fin 2 => M j 1) = ![0, 1] := by ext j; fin_cases j <;> rfl
      have c2 : (fun j : Fin 2 => M j 2) = ![1, 0] := by ext j; fin_cases j <;> rfl
      change dualOp opMi (fun j => M j 1) ≤ dualOp opMi (fun j => M j 0) ∨
        dualOp opMi (fun j => M j 2) ≤ dualOp opMi (fun j => M j 0) at h
      rwa [c0, c1, c2] at h
    have h1 : opMi ![0, -1] < opMi ![0, 0] := by
      rw [opMi_lt_iff]
      exact ⟨Or.inl (by norm_num), by rintro (h | ⟨h, _⟩) <;> norm_num at h⟩
    have h2 : opMi ![-1, 0] < opMi ![0, 0] := by
      rw [opMi_lt_iff]
      exact ⟨Or.inl (by norm_num), by rintro (h | ⟨h, _⟩) <;> norm_num at h⟩
    simp only [dualOp_eq] at h'
    have heq1 : (fun i : Fin 2 => -((![0, 1] : Fin 2 → ℚ) i)) = ![0, -1] := by
      ext i; fin_cases i <;> norm_num
    have heq2 : (fun i : Fin 2 => -((![1, 0] : Fin 2 → ℚ) i)) = ![-1, 0] := by
      ext i; fin_cases i <;> norm_num
    have heq0 : (fun i : Fin 2 => -((![0, 0] : Fin 2 → ℚ) i)) = ![0, 0] := by
      ext i; fin_cases i <;> norm_num
    rw [heq1, heq2, heq0] at h'
    rcases h' with h' | h' <;> linarith
  · intro hdmx
    let M : Fin 2 → Fin 3 → ℚ := ![![0, 0, 1], ![0, 1, 0] ]
    have h := (isStructurePolymorphism_iff_forall_rel (L := RMinLeNeLang)).mp hdmx
      RMinLeNeRel.rMinLe M (fun j => by
        fin_cases j
        · left; change (0 : ℚ) ≤ 0; norm_num
        · right; change (0 : ℚ) ≤ 0; norm_num)
    have h' : dualOp opMx ![0, 1] ≤ dualOp opMx ![0, 0] ∨
        dualOp opMx ![1, 0] ≤ dualOp opMx ![0, 0] := by
      have c0 : (fun j : Fin 2 => M j 0) = ![0, 0] := by ext j; fin_cases j <;> rfl
      have c1 : (fun j : Fin 2 => M j 1) = ![0, 1] := by ext j; fin_cases j <;> rfl
      have c2 : (fun j : Fin 2 => M j 2) = ![1, 0] := by ext j; fin_cases j <;> rfl
      change dualOp opMx (fun j => M j 1) ≤ dualOp opMx (fun j => M j 0) ∨
        dualOp opMx (fun j => M j 2) ≤ dualOp opMx (fun j => M j 0) at h
      rwa [c0, c1, c2] at h
    have h1 : opMx ![0, -1] < opMx ![0, 0] := by
      rw [opMx_lt_iff]
      exact ⟨Or.inl (by norm_num), by rintro (h | ⟨h, _⟩) <;> norm_num at h⟩
    have h2 : opMx ![-1, 0] < opMx ![0, 0] := by
      rw [opMx_lt_iff]
      exact ⟨Or.inl (by norm_num), by rintro (h | ⟨h, _⟩) <;> norm_num at h⟩
    simp only [dualOp_eq] at h'
    have heq1 : (fun i : Fin 2 => -((![0, 1] : Fin 2 → ℚ) i)) = ![0, -1] := by
      ext i; fin_cases i <;> norm_num
    have heq2 : (fun i : Fin 2 => -((![1, 0] : Fin 2 → ℚ) i)) = ![-1, 0] := by
      ext i; fin_cases i <;> norm_num
    have heq0 : (fun i : Fin 2 => -((![0, 0] : Fin 2 → ℚ) i)) = ![0, 0] := by
      ext i; fin_cases i <;> norm_num
    rw [heq1, heq2, heq0] at h'
    rcases h' with h' | h' <;> linarith
  · intro hdll
    let M : Fin 2 → Fin 3 → ℚ := ![![0, 0, 1], ![0, 1, 0] ]
    have h := (isStructurePolymorphism_iff_forall_rel (L := RMinLeNeLang)).mp hdll
      RMinLeNeRel.rMinLe M (fun j => by
        fin_cases j
        · left; change (0 : ℚ) ≤ 0; norm_num
        · right; change (0 : ℚ) ≤ 0; norm_num)
    have h' : dualOp opLl ![0, 1] ≤ dualOp opLl ![0, 0] ∨
        dualOp opLl ![1, 0] ≤ dualOp opLl ![0, 0] := by
      have c0 : (fun j : Fin 2 => M j 0) = ![0, 0] := by ext j; fin_cases j <;> rfl
      have c1 : (fun j : Fin 2 => M j 1) = ![0, 1] := by ext j; fin_cases j <;> rfl
      have c2 : (fun j : Fin 2 => M j 2) = ![1, 0] := by ext j; fin_cases j <;> rfl
      change dualOp opLl (fun j => M j 1) ≤ dualOp opLl (fun j => M j 0) ∨
        dualOp opLl (fun j => M j 2) ≤ dualOp opLl (fun j => M j 0) at h
      rwa [c0, c1, c2] at h
    have h1 : opLl ![0, -1] < opLl ![0, 0] := by
      rw [opLl_lt_iff]
      right; left; exact ⟨by norm_num, rfl, by norm_num⟩
    have h2 : opLl ![-1, 0] < opLl ![0, 0] := by
      rw [opLl_lt_iff]
      left; exact ⟨by norm_num, by norm_num⟩
    simp only [dualOp_eq] at h'
    have heq1 : (fun i : Fin 2 => -((![0, 1] : Fin 2 → ℚ) i)) = ![0, -1] := by
      ext i; fin_cases i <;> norm_num
    have heq2 : (fun i : Fin 2 => -((![1, 0] : Fin 2 → ℚ) i)) = ![-1, 0] := by
      ext i; fin_cases i <;> norm_num
    have heq0 : (fun i : Fin 2 => -((![0, 0] : Fin 2 → ℚ) i)) = ![0, 0] := by
      ext i; fin_cases i <;> norm_num
    rw [heq1, heq2, heq0] at h'
    rcases h' with h' | h' <;> linarith

/-- **Theorem 2.4 (`thm:existenceGenericComb`, `LMCS-Revision.tex:625–629`).** -/
theorem existence_generic_combination {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    [L₁.IsRelational] [L₂.IsRelational]
    [Countable (Σ l, L₁.Relations l)] [Countable (Σ l, L₂.Relations l)]
    (M₁ : Type w₁) [L₁.Structure M₁] (M₂ : Type w₂) [L₂.Structure M₂]
    (hcat₁ : IsOmegaCategorical L₁ M₁) (hcat₂ : IsOmegaCategorical L₂ M₂) :
    (∃ (B : Type (max w₁ w₂)) (_ : (L₁.sum L₂).Structure B),
        IsGenericCombination L₁ L₂ M₁ M₂ B) ↔
      (HasNoAlgebraicity L₁ M₁ ∧ HasNoAlgebraicity L₂ M₂) ∨
      (¬HasNoAlgebraicity L₁ M₁ ∧ IsPreservedByAllPermutations L₂ M₂) ∨
      (¬HasNoAlgebraicity L₂ M₂ ∧ IsPreservedByAllPermutations L₁ M₁) :=
  exists_isGenericCombination_iff M₁ M₂ hcat₁ hcat₂

/-- **Theorem 2.5 (`thm:end`, Bodirsky–Kára Theorem 20, `LMCS-Revision.tex:653–662`).** -/
theorem temporal_endomorphism_dichotomy (L : Language.{u, v}) [L.IsRelational] [L.Structure ℚ]
    [IsTemporalStructure L] :
    HasConstantEndomorphism L ℚ ∨
    IsPPDefinable L ℚ relLt ∨ IsPPDefinable L ℚ relCycl ∨
    IsPPDefinable L ℚ relBetw ∨ IsPPDefinable L ℚ relSep ∨
    IsPreservedByAllPermutations L ℚ :=
  temporal_endomorphism_classification L

/-- **Theorem 2.6 (`thm:mixedmx`, Part 1, `LMCS-Revision.tex:695–699`).** -/
theorem mixedmx_clone_eq_pol_X {m : ℕ} (f : (Fin m → ℚ) → ℚ) :
    f ∈ localClosure (cloneGenerated (opWithOrderAut opMx)) m ↔ IsPolymorphism f relX :=
  mem_localClosure_opMx_iff_isPolymorphism_relX f

/-- **Theorem 2.6 (`thm:mixedmx`, Part 2, `LMCS-Revision.tex:700`).** -/
theorem mixedmx_dichotomy (L : Language.{u, v}) [L.IsRelational] [L.Structure ℚ]
    [IsTemporalStructure L] (hmx : IsStructurePolymorphism L opMx) :
    IsPPDefinable L ℚ relX ∨ HasConstantEndomorphism L ℚ ∨ IsStructurePolymorphism L opMin :=
  mx_preserved_temporal_dichotomy L hmx

/-- **Theorem 2.7 (`thm:bod-kara`, tractable branch, `LMCS-Revision.tex:737–744`).** -/
theorem bodirsky_kara_dichotomy_P (L : Language.{0, 0}) [L.IsRelational] [Finite (AtomSym L)]
    [L.Structure ℚ] [IsTemporalStructure L] (enc : AtomSym L ↪ List Bool)
    (h : HasConstantEndomorphism L ℚ ∨
      IsStructurePolymorphism L opMin ∨ IsStructurePolymorphism L opMi ∨
      IsStructurePolymorphism L opMx ∨ IsStructurePolymorphism L opLl ∨
      IsStructurePolymorphism L (dualOp opMin) ∨ IsStructurePolymorphism L (dualOp opMi) ∨
      IsStructurePolymorphism L (dualOp opMx) ∨ IsStructurePolymorphism L (dualOp opLl)) :
    StructureCSP L ℚ ∈ P (encCSP enc encNat) :=
  temporal_csp_mem_P_of_canonical_polymorphism L enc h

/-- **Theorem 2.7 (`thm:bod-kara`, NP-complete branch, `LMCS-Revision.tex:737–744`).** -/
theorem bodirsky_kara_dichotomy_npComplete (L : Language.{0, 0}) [L.IsRelational]
    [Finite (AtomSym L)] [L.Structure ℚ] [IsTemporalStructure L] (enc : AtomSym L ↪ List Bool)
    (hconst : ¬HasConstantEndomorphism L ℚ)
    (hmin : ¬IsStructurePolymorphism L opMin) (hmi : ¬IsStructurePolymorphism L opMi)
    (hmx : ¬IsStructurePolymorphism L opMx) (hll : ¬IsStructurePolymorphism L opLl)
    (hdmin : ¬IsStructurePolymorphism L (dualOp opMin))
    (hdmi : ¬IsStructurePolymorphism L (dualOp opMi))
    (hdmx : ¬IsStructurePolymorphism L (dualOp opMx))
    (hdll : ¬IsStructurePolymorphism L (dualOp opLl)) :
    NPComplete (encCSP enc encNat) (StructureCSP L ℚ) :=
  temporal_csp_npComplete_of_not_canonical_polymorphism L enc hconst hmin hmi hmx hll
    hdmin hdmi hdmx hdll

/-- **Theorem 2.8 (`thm:foundational2`, `LMCS-Revision.tex:755–760`).** -/
theorem pp_dichotomy_T3_or_canonical {L : Language.{u, v}} [L.IsRelational] [L.Structure ℚ]
    (hexp : IsFOExpansionOfRatLt L) (hpp : IsStructurePolymorphism L opPp) :
    IsPPDefinable L ℚ relT3 ∨ IsStructurePolymorphism L opMi ∨
    IsStructurePolymorphism L opMx ∨ IsStructurePolymorphism L opMin :=
  pp_preserved_temporal_dichotomy hexp hpp

/-- **Theorem 2.9 (`thm:SNF_base`, item 1, `LMCS-Revision.tex:770–775`).** -/
theorem snf_opPp {n : ℕ} [NeZero n] (R : Set (Fin n → ℚ)) :
    (IsTemporalRelation R ∧ IsPolymorphism opPp R) ↔
      ∃ cs : List (PpClause n), R = {a | ∀ c ∈ cs, c.Eval a} :=
  isPolymorphism_opPp_iff_ppClauses R

/-- **Theorem 2.9 (`thm:SNF_base`, item 2, `LMCS-Revision.tex:777–782`).** -/
theorem snf_opMin {n : ℕ} [NeZero n] (R : Set (Fin n → ℚ)) :
    (IsTemporalRelation R ∧ IsPolymorphism opMin R) ↔
      ∃ cs : List (MinClause n), R = {a | ∀ c ∈ cs, c.Eval a} :=
  isPolymorphism_opMin_iff_minClauses R

/-- **Theorem 2.9 (`thm:SNF_base`, item 3, `LMCS-Revision.tex:784–788`).** -/
theorem snf_opMi {n : ℕ} [NeZero n] (R : Set (Fin n → ℚ)) :
    (IsTemporalRelation R ∧ IsPolymorphism opMi R) ↔
      ∃ cs : List (MiClause n), R = {a | ∀ c ∈ cs, c.Eval a} :=
  isPolymorphism_opMi_iff_miClauses R

/-- **Theorem 2.9 (`thm:SNF_base`, item 4, `LMCS-Revision.tex:791–802`).** -/
theorem snf_opMx {n : ℕ} [NeZero n] (R : Set (Fin n → ℚ)) :
    (IsTemporalRelation R ∧ IsPolymorphism opMx R) ↔
      ∃ W : ∀ I : Finset (Fin n), I.Nonempty → Submodule (ZMod 2) (I → ZMod 2),
        R = {t | ∀ (I : Finset (Fin n)) (hI : I.Nonempty),
          @minIndicator I _ hI.to_subtype (fun i : I => t i.1) ∈ W I hI} :=
  isPolymorphism_opMx_iff_chiZero_subspace R

/-- **Theorem 2.9 (`thm:SNF_base`, item 5, `LMCS-Revision.tex:804–809`).** -/
theorem snf_opLl {n : ℕ} [NeZero n] (R : Set (Fin n → ℚ)) :
    (IsTemporalRelation R ∧ IsPolymorphism opLl R) ↔
      ∃ cs : List (LlClause n), R = {a | ∀ c ∈ cs, c.Eval a} :=
  isPolymorphism_opLl_iff_llClauses R

/-- **Theorem 2.10 (`thm:gen-pp`, `LMCS-Revision.tex:850–857`).** -/
theorem generating_set_opPp {n : ℕ} [NeZero n] (R : Set (Fin n → ℚ)) :
    (IsTemporalRelation R ∧ IsPolymorphism opPp R) ↔
      @IsPPDefinable PpGenLang ℚ ppGenStructure (Fin n) R :=
  isPolymorphism_opPp_iff_isPPDefinable_ppGen R

end Section2Recalls

section Section3Combinations

/-- **Definition 3.1 (`def:independence`, `LMCS-Revision.tex:865–867`).** -/
public abbrev DiseqIndependent (L : Language.{u, v}) (T : L.Theory) : Prop :=
  IsDiseqIndependent L T

/-- **Proposition 3.2 (`thm:indep`, `LMCS-Revision.tex:870–872`).**
For every structure `M` with a binary injective polymorphism, `≠` is independent from `Th(M)`. -/
theorem diseqIndependent_of_binaryInjectivePolymorphism {L : Language.{u, v}} {M : Type w}
    [Nonempty M] [L.Structure M] (hbin : HasBinaryInjectivePolymorphism L M) :
    DiseqIndependent L (L.completeTheory M) :=
  isDiseqIndependent_of_hasBinaryInjectivePolymorphism hbin

/-- **Definition 3.3 (`LMCS-Revision.tex:876–880`).** -/
public abbrev CardinalityCompatible {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    (T₁ : L₁.Theory) (T₂ : L₂.Theory) : Prop :=
  AreCardinalityCompatible T₁ T₂

/-- Relation symbol for Example 3.4 (`LMCS-Revision.tex:887–889`). -/
inductive SingletonPredRel : ℕ → Type where
  | q : SingletonPredRel 1
  deriving DecidableEq

/-- Signature of Example 3.4 containing a single unary relation symbol `Q`. -/
@[expose] def SingletonPredLang : Language.{0, 0} where
  Functions _ := Empty
  Relations := SingletonPredRel

instance : SingletonPredLang.IsRelational := fun _ => Empty.instIsEmpty

/-- The theory `T = {∀ x y, ¬Q(x) ∨ x = y}` of Example 3.4 (`LMCS-Revision.tex:887–889`). -/
@[expose] def singletonPredTheory : SingletonPredLang.Theory :=
  {∀' ∀' ((Relations.boundedFormula SingletonPredRel.q ![Term.var (Sum.inr 0)]).imp
    (Term.var (Sum.inr 0) =' Term.var (Sum.inr 1)))}

/-- **Example 3.4 (`LMCS-Revision.tex:887–889`).**
`T = {∀ x y, Q(x) → x = y}` has an infinite model (`Q = ∅`), forces every model of `T ∪ {∃ x, Q(x)}`
to have cardinality `1` (hence is not stably infinite), and is cardinality compatible with itself.
-/
theorem example_singletonPredTheory :
    (∃ (M : Type) (_ : Infinite M) (_ : SingletonPredLang.Structure M), M ⊨ singletonPredTheory) ∧
    (∀ (M : Type) [SingletonPredLang.Structure M], M ⊨ singletonPredTheory →
      (∃ x : M, Structure.RelMap (L := SingletonPredLang) SingletonPredRel.q ![x]) →
        Subsingleton M) ∧
    CardinalityCompatible singletonPredTheory singletonPredTheory := by
  have hmod_iff : ∀ (M : Type) [SingletonPredLang.Structure M],
      M ⊨ singletonPredTheory ↔
        ∀ x y : M, Structure.RelMap (L := SingletonPredLang) SingletonPredRel.q ![x] → x = y := by
    intro M _
    simp only [singletonPredTheory, Theory.model_singleton_iff, Sentence.Realize,
      Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      Relations.boundedFormula, BoundedFormula.realize_bdEqual,
      Term.realize_var, Sum.elim_inr]
    constructor
    · intro h x y hx
      have h' := h x y
      change Structure.RelMap (L := SingletonPredLang) SingletonPredRel.q
          (fun i => Term.realize (Sum.elim (default : Empty → M) (Fin.snoc (Fin.snoc default x) y))
            ((![Term.var (Sum.inr (0 : Fin 2))] :
              Fin 1 → SingletonPredLang.Term (Empty ⊕ Fin 2)) i)) → x = y at h'
      have hvec : (fun i : Fin 1 =>
          Term.realize (Sum.elim (default : Empty → M) (Fin.snoc (Fin.snoc default x) y))
            ((![Term.var (Sum.inr (0 : Fin 2))] :
              Fin 1 → SingletonPredLang.Term (Empty ⊕ Fin 2)) i)) = ![x] := by
        ext i; fin_cases i; rfl
      rw [hvec] at h'
      exact h' hx
    · intro h x y hx
      change Structure.RelMap (L := SingletonPredLang) SingletonPredRel.q
          (fun i => Term.realize (Sum.elim (default : Empty → M) (Fin.snoc (Fin.snoc default x) y))
            ((![Term.var (Sum.inr (0 : Fin 2))] :
              Fin 1 → SingletonPredLang.Term (Empty ⊕ Fin 2)) i)) at hx
      have hvec : (fun i : Fin 1 =>
          Term.realize (Sum.elim (default : Empty → M) (Fin.snoc (Fin.snoc default x) y))
            ((![Term.var (Sum.inr (0 : Fin 2))] :
              Fin 1 → SingletonPredLang.Term (Empty ⊕ Fin 2)) i)) = ![x] := by
        ext i; fin_cases i; rfl
      rw [hvec] at hx
      exact h x y hx
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨ℕ, inferInstance,
      { funMap := fun f => isEmptyElim f, RelMap := fun _ _ => False }, ?_⟩
    rw [hmod_iff]
    intro _ _ h; exact False.elim h
  · intro M _ hM ⟨x, hx⟩
    have hall := (hmod_iff M).mp hM
    refine ⟨fun a b => ?_⟩
    exact (hall x a hx).symm.trans (hall x b hx)
  · intro F₁ F₂ hF₁ hF₂
    obtain ⟨M₁, hne₁, st₁, hM₁, σ₁, hσ₁⟩ := exists_model_of_mem_theoryCSP hF₁
    obtain ⟨M₂, hne₂, st₂, hM₂, σ₂, hσ₂⟩ := exists_model_of_mem_theoryCSP hF₂
    have hall₁ := (hmod_iff M₁).mp hM₁
    have hall₂ := (hmod_iff M₂).mp hM₂
    by_cases hq₁ : ∃ c ∈ F₁, c.rel = .rel 1 SingletonPredRel.q
    · obtain ⟨c, hc, hrel⟩ := hq₁
      obtain ⟨h1, hqx⟩ := (constraintHolds_of_rel_rel hrel).mp (hσ₁ c hc)
      have hqx' : Structure.RelMap (L := SingletonPredLang) SingletonPredRel.q
          ![σ₁ (c.scope[0]'(by omega))] := by
        convert hqx using 1; ext i; fin_cases i; rfl
      have hsub₁ : Subsingleton M₁ := ⟨fun a b =>
        (hall₁ _ a hqx').symm.trans (hall₁ _ b hqx')⟩
      let stPUnit : SingletonPredLang.Structure PUnit :=
        { funMap := fun f => isEmptyElim f
          RelMap := fun r _ => match r with
            | .q => True }
      have hModU : @Theory.Model SingletonPredLang PUnit stPUnit singletonPredTheory := by
        rw [hmod_iff]; intro a b _; exact Subsingleton.elim a b
      have hsatU : @InstanceSatisfied SingletonPredLang PUnit stPUnit (fun _ => PUnit.unit) F₂ := by
        intro d hd
        have hd₂ := hσ₂ d hd
        cases hr : d.rel with
        | falsum => exact False.elim ((constraintHolds_of_rel_falsum hr).mp hd₂)
        | eq =>
          rw [constraintHolds_of_rel_eq hr] at hd₂ ⊢
          exact ⟨hd₂.1, rfl⟩
        | rel k r =>
          cases r
          rw [constraintHolds_of_rel_rel hr] at hd₂ ⊢
          exact ⟨hd₂.1, trivial⟩
      let e₁ : M₁ ≃ PUnit :=
        { toFun := fun _ => PUnit.unit
          invFun := fun _ => Classical.arbitrary M₁
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ }
      exact ⟨M₁, PUnit, hne₁, inferInstance, st₁, stPUnit, ⟨e₁⟩, hM₁, hModU,
        ⟨σ₁, hσ₁⟩, ⟨fun _ => PUnit.unit, hsatU⟩⟩
    · by_cases hq₂ : ∃ c ∈ F₂, c.rel = .rel 1 SingletonPredRel.q
      · obtain ⟨c, hc, hrel⟩ := hq₂
        obtain ⟨h2, hqx⟩ := (constraintHolds_of_rel_rel hrel).mp (hσ₂ c hc)
        have hqx' : Structure.RelMap (L := SingletonPredLang) SingletonPredRel.q
            ![σ₂ (c.scope[0]'(by omega))] := by
          convert hqx using 1; ext i; fin_cases i; rfl
        have hsub₂ : Subsingleton M₂ := ⟨fun a b =>
          (hall₂ _ a hqx').symm.trans (hall₂ _ b hqx')⟩
        let stPUnit : SingletonPredLang.Structure PUnit :=
          { funMap := fun f => isEmptyElim f
            RelMap := fun r _ => match r with | .q => True }
        have hModU : @Theory.Model SingletonPredLang PUnit stPUnit singletonPredTheory := by
          rw [hmod_iff]; intro a b _; exact Subsingleton.elim a b
        have hsatU : @InstanceSatisfied SingletonPredLang PUnit stPUnit
            (fun _ => PUnit.unit) F₁ := by
          intro d hd
          have hd₁ := hσ₁ d hd
          cases hr : d.rel with
          | falsum => exact False.elim ((constraintHolds_of_rel_falsum hr).mp hd₁)
          | eq =>
            rw [constraintHolds_of_rel_eq hr] at hd₁ ⊢
            exact ⟨hd₁.1, rfl⟩
          | rel k r =>
            cases r
            exact False.elim (hq₁ ⟨d, hd, hr⟩)
        let e₂ : PUnit ≃ M₂ :=
          { toFun := fun _ => Classical.arbitrary M₂
            invFun := fun _ => PUnit.unit
            left_inv := fun _ => Subsingleton.elim _ _
            right_inv := fun _ => Subsingleton.elim _ _ }
        exact ⟨PUnit, M₂, inferInstance, hne₂, stPUnit, st₂, ⟨e₂⟩, hModU, hM₂,
          ⟨fun _ => PUnit.unit, hsatU⟩, ⟨σ₂, hσ₂⟩⟩
      · let stPUnit : SingletonPredLang.Structure PUnit :=
          { funMap := fun f => isEmptyElim f, RelMap := fun _ _ => False }
        have hModU : @Theory.Model SingletonPredLang PUnit stPUnit singletonPredTheory := by
          rw [hmod_iff]; intro _ _ h; exact False.elim h
        have hsatU₁ : @InstanceSatisfied SingletonPredLang PUnit stPUnit
            (fun _ => PUnit.unit) F₁ := by
          intro d hd
          have hd₁ := hσ₁ d hd
          cases hr : d.rel with
          | falsum => exact False.elim ((constraintHolds_of_rel_falsum hr).mp hd₁)
          | eq => rw [constraintHolds_of_rel_eq hr] at hd₁ ⊢; exact ⟨hd₁.1, rfl⟩
          | rel k r => cases r; exact False.elim (hq₁ ⟨d, hd, hr⟩)
        have hsatU₂ : @InstanceSatisfied SingletonPredLang PUnit stPUnit
            (fun _ => PUnit.unit) F₂ := by
          intro d hd
          have hd₂ := hσ₂ d hd
          cases hr : d.rel with
          | falsum => exact False.elim ((constraintHolds_of_rel_falsum hr).mp hd₂)
          | eq => rw [constraintHolds_of_rel_eq hr] at hd₂ ⊢; exact ⟨hd₂.1, rfl⟩
          | rel k r => cases r; exact False.elim (hq₂ ⟨d, hd, hr⟩)
        exact ⟨PUnit, PUnit, inferInstance, inferInstance, stPUnit, stPUnit,
          ⟨Equiv.refl PUnit⟩, hModU, hModU,
          ⟨fun _ => PUnit.unit, hsatU₁⟩, ⟨fun _ => PUnit.unit, hsatU₂⟩⟩

/-- **Theorem 3.5 (`thm:P`, `LMCS-Revision.tex:894–896`).**
Let `T₁` and `T₂` be cardinality-compatible theories over finite disjoint relational signatures
with polynomial-time tractable CSPs, disequality independence, and existential positive definitions
of `≠`. Then `CSP(T₁ ∪ T₂)` is polynomial-time tractable. -/
theorem tractable_combination_of_diseqIndependent {L₁ L₂ : Language.{0, 0}}
    [Finite (AtomSym L₁)] [Finite (AtomSym L₂)]
    (enc₁ : AtomSym L₁ ↪ List Bool) (enc₂ : AtomSym L₂ ↪ List Bool)
    (enc₁₂ : AtomSym (L₁.sum L₂) ↪ List Bool)
    {T₁ : L₁.Theory} {T₂ : L₂.Theory}
    (hcompat : CardinalityCompatible T₁ T₂)
    (hP₁ : TheoryCSP L₁ T₁ ∈ P (encCSP enc₁ encNat))
    (hP₂ : TheoryCSP L₂ T₂ ∈ P (encCSP enc₂ encNat))
    (hind₁ : DiseqIndependent L₁ T₁) (hind₂ : DiseqIndependent L₂ T₂)
    (hep₁ : HasEPDefOfNe L₁ T₁) (hep₂ : HasEPDefOfNe L₂ T₂) :
    TheoryCSP (L₁.sum L₂) (unionOfTheories T₁ T₂) ∈ P (encCSP enc₁₂ encNat) :=
  theoryCSP_union_mem_P enc₁ enc₂ enc₁₂ hcompat hP₁ hP₂ hind₁ hind₂ hep₁ hep₂

/-- Relation symbols for Example 3.6 (`(ℚ; <, ≤)`). -/
inductive RatLtLeRel : ℕ → Type where
  | lt : RatLtLeRel 2
  | le : RatLtLeRel 2
  deriving DecidableEq

/-- Signature of $(\mathbb{Q}; <, \leq)$. -/
@[expose] def RatLtLeLang : Language.{0, 0} where
  Functions _ := Empty
  Relations := RatLtLeRel

instance : RatLtLeLang.IsRelational := fun _ => Empty.instIsEmpty

instance : Finite (AtomSym RatLtLeLang) := by
  let f : AtomSym RatLtLeLang → Fin 4
    | .falsum => 0 | .eq => 1 | .rel _ .lt => 2 | .rel _ .le => 3
  refine Finite.of_injective f fun a b hab => ?_
  cases a with
  | falsum =>
    cases b with
    | falsum => rfl
    | eq => simp [f] at hab
    | rel _ r => cases r <;> simp [f] at hab
  | eq =>
    cases b with
    | falsum => simp [f] at hab
    | eq => rfl
    | rel _ r => cases r <;> simp [f] at hab
  | rel _ r1 =>
    cases r1 <;> cases b with
    | falsum => simp [f] at hab | eq => simp [f] at hab
    | rel _ r2 => cases r2 <;> simp [f] at hab; rfl

/-- Canonical structure $(\mathbb{Q}; <, \leq)$ of Example 3.6. -/
instance ratLtLeStructure : RatLtLeLang.Structure ℚ where
  funMap f := isEmptyElim f
  RelMap
    | .lt, x => x 0 < x 1
    | .le, x => x 0 ≤ x 1

theorem isTemporalStructure_ratLtLe : IsTemporalStructure RatLtLeLang :=
  ⟨fun {k} r => by
    cases r with
    | lt => exact isTemporalRelation_relLt
    | le => exact isTemporalRelation_relLe⟩

/-- **Example 3.6 (`LMCS-Revision.tex:922–928`).**
The disjoint union of two copies of `Th(ℚ; <, ≤)` has a polynomial-time tractable CSP by
Theorem 3.5 (`thm:P`), since `opLl` puts `CSP(ℚ; <, ≤)` in `P`, `opLex` makes `≠` independent,
and `x < y ∨ y < x` gives an existential positive definition of `≠`. -/
theorem example_ratLtLe_union_mem_P (enc : AtomSym RatLtLeLang ↪ List Bool)
    (enc₁₂ : AtomSym (RatLtLeLang.sum RatLtLeLang) ↪ List Bool) :
    TheoryCSP (RatLtLeLang.sum RatLtLeLang)
      (unionOfTheories (RatLtLeLang.completeTheory ℚ) (RatLtLeLang.completeTheory ℚ)) ∈
      P (encCSP enc₁₂ encNat) := by
  let _ : IsTemporalStructure RatLtLeLang := isTemporalStructure_ratLtLe
  have hP : TheoryCSP RatLtLeLang (RatLtLeLang.completeTheory ℚ) ∈ P (encCSP enc encNat) := by
    rw [← structureCSP_eq_theoryCSP_completeTheory]
    refine temporal_csp_mem_P_of_canonical_polymorphism RatLtLeLang enc
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
    rw [isStructurePolymorphism_iff_forall_rel]
    intro k r
    cases r with
    | lt => exact isPolymorphism_opLl_relLt
    | le =>
      intro ts hts
      change opLl (fun j => ts j 0) ≤ opLl (fun j => ts j 1)
      rw [opLl_le_iff]
      have h0 : ts 0 0 ≤ ts 0 1 := hts 0
      have h1 : ts 1 0 ≤ ts 1 1 := hts 1
      rcases lt_or_eq_of_le h0 with h0lt | h0eq
      · by_cases hp : ts 0 0 ≤ 0
        · exact Or.inr (Or.inl ⟨hp, h0lt⟩)
        · push Not at hp
          rcases lt_or_eq_of_le h1 with h1lt | h1eq
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, hp.trans h0lt, h1lt⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hp, h1eq, h0lt⟩)))
      · rcases lt_or_eq_of_le h1 with h1lt | h1eq
        · by_cases hp : ts 0 0 ≤ 0
          · exact Or.inr (Or.inr (Or.inl ⟨hp, h0eq, h1lt⟩))
          · push Not at hp
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, by change 0 < ts 0 1; linarith, h1lt⟩)))
        · exact Or.inl (by ext j; fin_cases j <;> assumption)
  have hbin : HasBinaryInjectivePolymorphism RatLtLeLang ℚ :=
    ⟨opLex, injective_opLex,
      (isStructurePolymorphism_iff_forall_rel (L := RatLtLeLang) (f := opLex)).mpr
        fun {k} r => by
          cases r with
          | lt => exact isPolymorphism_opLex_relLt
          | le =>
            intro ts hts
            change opLex (fun j => ts j 0) ≤ opLex (fun j => ts j 1)
            rw [opLex_le_iff]
            have h0 : ts 0 0 ≤ ts 0 1 := hts 0
            have h1 : ts 1 0 ≤ ts 1 1 := hts 1
            rcases lt_or_eq_of_le h0 with h0lt | h0eq
            · exact Or.inr (Or.inl h0lt)
            · rcases lt_or_eq_of_le h1 with h1lt | h1eq
              · exact Or.inr (Or.inr ⟨h0eq, h1lt⟩)
              · exact Or.inl (by ext j; fin_cases j <;> assumption)⟩
  have hind : DiseqIndependent RatLtLeLang (RatLtLeLang.completeTheory ℚ) :=
    diseqIndependent_of_binaryInjectivePolymorphism hbin
  have hep : HasEPDefOfNe RatLtLeLang (RatLtLeLang.completeTheory ℚ) := by
    refine ⟨[⟨0, [.rel RatLtLeRel.lt ![Sum.inl 0, Sum.inl 1] ]⟩,
             ⟨0, [.rel RatLtLeRel.lt ![Sum.inl 1, Sum.inl 0] ]⟩], ?_⟩
    intro M _ _ hM a b
    have hlt_or : ∀ x y : M, x ≠ y ↔
        Structure.RelMap (L := RatLtLeLang) RatLtLeRel.lt ![x, y] ∨
          Structure.RelMap (L := RatLtLeLang) RatLtLeRel.lt ![y, x] := by
      let φ : RatLtLeLang.Sentence :=
        ∀' ∀' ((Term.var (Sum.inr 0) =' Term.var (Sum.inr 1)).not.iff
          ((Relations.boundedFormula RatLtLeRel.lt ![Term.var (Sum.inr 0), Term.var (Sum.inr 1)]) ⊔
           (Relations.boundedFormula RatLtLeRel.lt ![Term.var (Sum.inr 1), Term.var (Sum.inr 0)])))
      have hQ : ℚ ⊨ φ := by
        simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
          BoundedFormula.realize_iff, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
          BoundedFormula.realize_sup, Relations.boundedFormula, Term.realize_var, Sum.elim_inr]
        intro x y
        change x ≠ y ↔ x < y ∨ y < x
        exact ne_iff_lt_or_gt
      have hMφ : M ⊨ φ := (@Theory.model_iff RatLtLeLang M _ _).mp hM φ hQ
      simp only [φ, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
        BoundedFormula.realize_iff, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
        BoundedFormula.realize_sup, Relations.boundedFormula, Term.realize_var,
        Sum.elim_inr] at hMφ
      intro x y
      have hxy := hMφ x y
      change x ≠ y ↔
          Structure.RelMap (L := RatLtLeLang) RatLtLeRel.lt
            (fun i => Term.realize (Sum.elim (default : Empty → M)
              (Fin.snoc (Fin.snoc default x) y))
              ((![Term.var (Sum.inr (0 : Fin 2)), Term.var (Sum.inr 1)] :
                Fin 2 → RatLtLeLang.Term (Empty ⊕ Fin 2)) i)) ∨
          Structure.RelMap (L := RatLtLeLang) RatLtLeRel.lt
            (fun i => Term.realize (Sum.elim (default : Empty → M)
              (Fin.snoc (Fin.snoc default x) y))
              ((![Term.var (Sum.inr (1 : Fin 2)), Term.var (Sum.inr 0)] :
                Fin 2 → RatLtLeLang.Term (Empty ⊕ Fin 2)) i)) at hxy
      have hv1 : (fun i : Fin 2 =>
          Term.realize (Sum.elim (default : Empty → M) (Fin.snoc (Fin.snoc default x) y))
            ((![Term.var (Sum.inr (0 : Fin 2)), Term.var (Sum.inr 1)] :
              Fin 2 → RatLtLeLang.Term (Empty ⊕ Fin 2)) i)) = ![x, y] := by
        ext i; fin_cases i <;> rfl
      have hv2 : (fun i : Fin 2 =>
          Term.realize (Sum.elim (default : Empty → M) (Fin.snoc (Fin.snoc default x) y))
            ((![Term.var (Sum.inr (1 : Fin 2)), Term.var (Sum.inr 0)] :
              Fin 2 → RatLtLeLang.Term (Empty ⊕ Fin 2)) i)) = ![y, x] := by
        ext i; fin_cases i <;> rfl
      rw [hv1, hv2] at hxy
      exact hxy
    rw [hlt_or a b]
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
      PPFormula.realize_iff]
    constructor
    · rintro (h | h)
      · left; exact ⟨Fin.elim0, fun at_ hat => by
          subst hat
          change Structure.RelMap (L := RatLtLeLang) RatLtLeRel.lt
            (Sum.elim ![a, b] Fin.elim0 ∘ ![Sum.inl 0, Sum.inl 1])
          convert h using 1; ext i; fin_cases i <;> rfl⟩
      · right; exact ⟨Fin.elim0, fun at_ hat => by
          subst hat
          change Structure.RelMap (L := RatLtLeLang) RatLtLeRel.lt
            (Sum.elim ![a, b] Fin.elim0 ∘ ![Sum.inl 1, Sum.inl 0])
          convert h using 1; ext i; fin_cases i <;> rfl⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩)
      · left
        have h' : Structure.RelMap (L := RatLtLeLang) RatLtLeRel.lt
            (Sum.elim ![a, b] _ ∘ ![Sum.inl 0, Sum.inl 1]) := h _ rfl
        convert h' using 1; ext i; fin_cases i <;> rfl
      · right
        have h' : Structure.RelMap (L := RatLtLeLang) RatLtLeRel.lt
            (Sum.elim ![a, b] _ ∘ ![Sum.inl 1, Sum.inl 0]) := h _ rfl
        convert h' using 1; ext i; fin_cases i <;> rfl
  have hcompat : CardinalityCompatible (RatLtLeLang.completeTheory ℚ)
      (RatLtLeLang.completeTheory ℚ) :=
    areCardinalityCompatible_completeTheory_of_equiv (Equiv.refl ℚ)
  exact tractable_combination_of_diseqIndependent enc enc enc₁₂ hcompat hP hP hind hind hep hep

end Section3Combinations

end Papers.arxiv_2012_05682
