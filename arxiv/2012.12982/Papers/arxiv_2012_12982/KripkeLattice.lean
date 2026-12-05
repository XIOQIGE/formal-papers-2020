module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaia Belardinelli, Rasmus K. Rendsvig,
   "Awareness Logic: A Kripke-based Rendition of the Heifetz-Meier-Schipper Model",
   arXiv:2012.12982 (v1), https://arxiv.org/abs/2012.12982v1, DOI:
   https://doi.org/10.1007/978-3-030-65840-3_3. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Logic.Modal.Defs
public import PaperLib.Logic.NeighborhoodModal.Semantics
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.Hom.Basic

import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order

/-!
# Kripke Lattice Structures and Awareness Maps

Formalization of Section 3 of Gaia Belardinelli and Rasmus K. Rendsvig, *Awareness Logic: A
Kripke-based Rendition of the Heifetz-Meier-Schipper Model* (`arXiv:2012.12982v1`), proved under
standard Lean axioms.

Given a nonempty multi-agent Kripke structure $\mathtt{K} = (W, R, V)$ over a full set of atomic
propositions $At$, every subset $X \subseteq At$ induces a restricted Kripke structure
$\mathtt{K}_X = (W_X, R_X, V_X)$ on tagged worlds $w_X = (w, X)$ whose world carriers $W_X$ are
nonempty and pairwise disjoint across distinct vocabularies. Ordering the family
$\mathcal{K}(\mathtt{K}) = \{\mathtt{K}_X\}_{X \subseteq At}$ by inclusion of atomic vocabularies
yields a complete lattice order-isomorphic to $\mathcal{P}(At)$. Equipping the disjoint union
$\Omega_{\mathsf{L}} = \bigcup \mathcal{K}(\mathtt{K})$ with agent-indexed awareness maps $\pi_a$
satisfying Downwards (**D**), Introspective Idempotence (**II**), and No Surprises (**NS**)
defines a Kripke lattice structure (`KripkeLattice`). We prove fixed-point and reflexive
idempotence properties of awareness maps, characterize awareness maps via vocabulary profiles
monotonic along accessibility, and construct the concrete Buyer-Owner firm trading example
together with an analysis of unreachable restriction components.

## Main declarations

- `Papers.arxiv_2012_12982.KripkeFor`, `Papers.arxiv_2012_12982.FullKripke`,
  `Papers.arxiv_2012_12982.KripkeFor.infoCell`: Kripke structures over a vocabulary subset
  $At' \subseteq At$, full-vocabulary Kripke structures, and epistemic information cells $I_a(w)$.
- `Papers.arxiv_2012_12982.LatticeWorld`, `Papers.arxiv_2012_12982.restrictedWorldSet`,
  `Papers.arxiv_2012_12982.restrictKripke`, `Papers.arxiv_2012_12982.RestrictedKripke`,
  `Papers.arxiv_2012_12982.mkRestrictedKripke`, `Papers.arxiv_2012_12982.latticeInfoCell`:
  vocabulary-tagged worlds $w_X = (w, X)$, restricted Kripke structures $\mathtt{K}_X$, ambient
  records on `LatticeWorld K`, and restricted information cells $I_a(w_X)$.
- `Papers.arxiv_2012_12982.restrictionSet`, `Papers.arxiv_2012_12982.restrictionSetOrderIso`,
  `Papers.arxiv_2012_12982.instCompleteLatticeRestrictionSet`: the restriction lattice
  $(\mathcal{K}(\mathtt{K}), \trianglelefteqslant)$ and its order isomorphism with `Set At`.
- `Papers.arxiv_2012_12982.IsAwarenessMap`, `Papers.arxiv_2012_12982.KripkeLattice`:
  awareness maps satisfying **D**, **II**, and **NS**, fixed-point and idempotence theorems, and
  bundled Kripke lattice structures.
- `Papers.arxiv_2012_12982.buyerOwnerKLM`,
  `Papers.arxiv_2012_12982.buyerOwnerKLM_lawsuit_unreachable`,
  `Papers.arxiv_2012_12982.no_owner_awarenessMap_fig2_drop`: concrete two-agent, two-atom
  Buyer-Owner Kripke lattice structure, unreachability of $\mathtt{K}_{\{\ell\}}$ from
  $(i, \ell)$, and incompatibility of the drawn Owner drop arrow from $\mathtt{K}_{\{i\}}$ to
  $\mathtt{K}_\emptyset$.

## Source correspondence

-  (`main.tex`, lines 532-797): Section 3 overview and remarks.
-  (`main.tex`, lines 535-543): `KripkeFor`, `FullKripke`,
  `KripkeFor.infoCell`.
-  (`main.tex`, lines 559-575): `LatticeWorld`,
  `restrictedWorldSet`, `restrictKripke`, `RestrictedKripke`, `mkRestrictedKripke`,
  `latticeInfoCell`.
-  (`main.tex`, lines 580-586): `restrictionSet`,
  `restrictionSetOrderIso`, `instCompleteLatticeRestrictionSet`.
- , , ,
   (`main.tex`, lines 606-624, 750-772): `IsAwarenessMap`,
  `IsAwarenessMap.apply_mem_infoCell_eq_self`, `IsAwarenessMap.idempotent_of_refl`,
  `KripkeLattice`.
- ,  (`main.tex`, lines 626-748,
  785-796): `FirmAgent`, `FirmAtom`, `FirmWorld`, `buyerOwnerBase`, `buyerOwnerKLM`,
  `buyerOwner_lawsuit_mem_restrictionSet`, `buyerOwnerKLM_lawsuit_unreachable`.

## Formalization Notes

In  (`main.tex`, lines 686-688 and 698-699), the diagram draws dotted
Owner awareness self-loops at the three top worlds in $\mathtt{K}_{\{i,\ell\}}$ alongside dotted
arrows from the two $\neg i$ worlds in $\mathtt{K}_{\{i\}}$ down to $\mathtt{K}_\emptyset$. Under
Owner's universal accessibility relation on the three worlds, Introspective Idempotence (**II**)
and No Surprises (**NS**) force any awareness map fixing $((i, \ell), \{i, \ell\})$ to fix every
tagged world (`no_owner_awarenessMap_fig2_drop`). In `buyerOwnerKLM`, Owner is given full
awareness across all worlds while Buyer retains unawareness of $\ell$ at $\neg i$ worlds.
-/

public section

namespace Papers.arxiv_2012_12982

open MultiModal

universe u v w

/-! ### Kripke Structures for Subsets of Atoms -/

/-- A multi-agent Kripke structure $\mathtt{K} = (W, R, V)$ over a vocabulary subset
$At' \subseteq At$, extending a nonempty `MultiModal.KripkeFrame` with an atomic valuation
$V : At' \to \mathcal{P}(W)$. -/
structure KripkeFor (Ag : Type u) {At : Type v} (At' : Set At)
    extends MultiModal.KripkeFrame.{u, w} Ag where
  /-- Valuation assigning to each atom in $At'$ the set of worlds where it holds. -/
  val : At' → Set World

/-- A multi-agent Kripke structure over the full atomic vocabulary `Set.univ : Set At`. -/
abbrev FullKripke (Ag : Type u) (At : Type v) :=
  KripkeFor.{u, v, w} Ag (Set.univ : Set At)

namespace FullKripke

variable {Ag : Type u} {At : Type v}

/-- Construct a `FullKripke` structure from an accessibility map and a valuation on `At`. -/
@[expose]
def ofVal {W : Type w} [Nonempty W] (rel : Ag → SetRel W W) (val : At → Set W) :
    FullKripke.{u, v, w} Ag At where
  World := W
  rel := rel
  val p := val p.1

/-- Atomic valuation on `At` extracted from a full-vocabulary Kripke structure. -/
def valAt (K : FullKripke.{u, v, w} Ag At) (p : At) : Set K.World :=
  K.val ⟨p, trivial⟩

lemma valAt_def (K : FullKripke.{u, v, w} Ag At) (p : At) :
    K.valAt p = K.val ⟨p, trivial⟩ := by rfl

@[simp] theorem ofVal_world {W : Type w} [Nonempty W]
    (rel : Ag → SetRel W W) (val : At → Set W) :
    (ofVal rel val).World = W := by rfl

@[simp] theorem ofVal_rel {W : Type w} [Nonempty W]
    (rel : Ag → SetRel W W) (val : At → Set W) :
    (ofVal rel val).rel = rel := by rfl

@[simp, grind =] theorem valAt_ofVal {W : Type w} [Nonempty W]
    (rel : Ag → SetRel W W) (val : At → Set W) (p : At) :
    (ofVal rel val).valAt p = val p := by rfl

@[simp, grind =] theorem val_eq_valAt (K : FullKripke.{u, v, w} Ag At)
    (p : (Set.univ : Set At)) : K.val p = K.valAt p.1 := by
  cases p; rfl

end FullKripke

namespace KripkeFor

variable {Ag : Type u} {At : Type v} {At' : Set At}

/-- The epistemic information cell $I_a(w) = \{v \in W \mid (w, v) \in R_a\}$ of agent `a` at
world `w`. -/
def infoCell (K : KripkeFor.{u, v, w} Ag At') (a : Ag) (w : K.World) : Set K.World :=
  (K.rel a).succ w

lemma infoCell_def (K : KripkeFor.{u, v, w} Ag At') (a : Ag) (w : K.World) :
    K.infoCell a w = (K.rel a).succ w := by rfl

@[simp, grind =] theorem mem_infoCell_iff {K : KripkeFor.{u, v, w} Ag At'}
    {a : Ag} {w v : K.World} : v ∈ K.infoCell a w ↔ (w, v) ∈ K.rel a :=
  SetRel.mem_succ_iff

/-- Predicate asserting that every agent's accessibility relation in `K` is reflexive. -/
def HasReflRel (K : KripkeFor.{u, v, w} Ag At') : Prop :=
  ∀ (a : Ag) (w : K.World), (w, w) ∈ K.rel a

lemma hasReflRel_def (K : KripkeFor.{u, v, w} Ag At') :
    K.HasReflRel = ∀ (a : Ag) (w : K.World), (w, w) ∈ K.rel a := by rfl

@[simp, grind =] theorem hasReflRel_iff {K : KripkeFor.{u, v, w} Ag At'} :
    K.HasReflRel ↔ ∀ (a : Ag) (w : K.World), (w, w) ∈ K.rel a := Iff.rfl

/-- Predicate asserting that every agent's accessibility relation in `K` is serial. -/
def HasSerialRel (K : KripkeFor.{u, v, w} Ag At') : Prop :=
  ∀ (a : Ag) (w : K.World), (K.infoCell a w).Nonempty

lemma hasSerialRel_def (K : KripkeFor.{u, v, w} Ag At') :
    K.HasSerialRel = ∀ (a : Ag) (w : K.World), (K.infoCell a w).Nonempty := by rfl

@[simp, grind =] theorem hasSerialRel_iff {K : KripkeFor.{u, v, w} Ag At'} :
    K.HasSerialRel ↔ ∀ (a : Ag) (w : K.World), (K.infoCell a w).Nonempty := Iff.rfl

/-- Predicate asserting that every agent's accessibility relation in `K` is an equivalence
relation. -/
def HasEquivRel (K : KripkeFor.{u, v, w} Ag At') : Prop :=
  ∀ a : Ag, Equivalence (fun w v : K.World ↦ (w, v) ∈ K.rel a)

lemma hasEquivRel_def (K : KripkeFor.{u, v, w} Ag At') :
    K.HasEquivRel = ∀ a : Ag, Equivalence (fun w v : K.World ↦ (w, v) ∈ K.rel a) := by rfl

@[simp, grind =] theorem hasEquivRel_iff {K : KripkeFor.{u, v, w} Ag At'} :
    K.HasEquivRel ↔ ∀ a : Ag, Equivalence (fun w v : K.World ↦ (w, v) ∈ K.rel a) := Iff.rfl

/-- Reflexive accessibility implies serial accessibility. -/
theorem HasReflRel.hasSerialRel {K : KripkeFor.{u, v, w} Ag At'} (h : K.HasReflRel) :
    K.HasSerialRel :=
  fun a w ↦ ⟨w, mem_infoCell_iff.mpr (h a w)⟩

/-- Equivalence accessibility implies reflexive accessibility. -/
theorem HasEquivRel.hasReflRel {K : KripkeFor.{u, v, w} Ag At'} (h : K.HasEquivRel) :
    K.HasReflRel :=
  fun a w ↦ (h a).refl w

/-- Equivalence accessibility implies serial accessibility. -/
theorem HasEquivRel.hasSerialRel {K : KripkeFor.{u, v, w} Ag At'} (h : K.HasEquivRel) :
    K.HasSerialRel :=
  h.hasReflRel.hasSerialRel

/-- Under equivalence accessibility, any world in $I_a(w)$ shares the same information cell
$I_a(v) = I_a(w)$. -/
theorem HasEquivRel.infoCell_eq_of_mem {K : KripkeFor.{u, v, w} Ag At'}
    (h : K.HasEquivRel) {a : Ag} {w v : K.World} (hv : v ∈ K.infoCell a w) :
    K.infoCell a v = K.infoCell a w := by
  rw [mem_infoCell_iff] at hv
  ext u
  simp only [mem_infoCell_iff]
  exact ⟨fun hvu ↦ (h a).trans hv hvu, fun hwu ↦ (h a).trans ((h a).symm hv) hwu⟩

end KripkeFor

/-! ### Restricted Kripke Structures and Tagged Worlds -/

section RestrictedStructures

variable {Ag : Type u} {At : Type v}

/-- Ambient carrier $\Omega_{\mathsf{L}} = W \times \mathcal{P}(At)$ of tagged worlds
$w_X = (w, X)$ across all vocabulary restrictions of a full Kripke structure `K`. -/
abbrev LatticeWorld (K : FullKripke.{u, v, w} Ag At) : Type (max v w) :=
  K.World × Set At

/-- Set of tagged worlds $W_X = \{(w, X) \mid w \in W\}$ belonging to vocabulary
$X \subseteq At$. -/
def restrictedWorldSet (K : FullKripke.{u, v, w} Ag At) (X : Set At) : Set (LatticeWorld K) :=
  { u | u.2 = X }

lemma restrictedWorldSet_def (K : FullKripke.{u, v, w} Ag At) (X : Set At) :
    restrictedWorldSet K X = { u | u.2 = X } := by rfl

@[simp, grind =]
theorem mem_restrictedWorldSet_iff {K : FullKripke.{u, v, w} Ag At}
    {u : LatticeWorld K} {X : Set At} :
    u ∈ restrictedWorldSet K X ↔ u.2 = X := by rfl

/-- Every restricted world set $W_X$ is the range of $w \mapsto (w, X)$. -/
theorem restrictedWorldSet_eq_range (K : FullKripke.{u, v, w} Ag At) (X : Set At) :
    restrictedWorldSet K X = Set.range (fun w : K.World ↦ (w, X)) := by
  ext ⟨w, Y⟩
  simp [eq_comm]

/-- Every restricted world set $W_X$ is nonempty because the underlying world carrier $W$ is
nonempty. -/
theorem restrictedWorldSet_nonempty (K : FullKripke.{u, v, w} Ag At) (X : Set At) :
    (restrictedWorldSet K X).Nonempty :=
  let ⟨w⟩ := K.nonempty
  ⟨(w, X), mem_restrictedWorldSet_iff.mpr rfl⟩

/-- Nonemptiness instance on the subtype of restricted worlds $W_X$. -/
instance instNonemptyRestrictedWorldSet (K : FullKripke.{u, v, w} Ag At) (X : Set At) :
    Nonempty (restrictedWorldSet K X) :=
  (restrictedWorldSet_nonempty K X).to_subtype

/-- Distinct atomic vocabularies $X \neq Y$ have disjoint restricted world sets $W_X$ and
$W_Y$. -/
theorem restrictedWorldSet_disjoint (K : FullKripke.{u, v, w} Ag At)
    {X Y : Set At} (h : X ≠ Y) :
    Disjoint (restrictedWorldSet K X) (restrictedWorldSet K Y) := by
  rw [Set.disjoint_left]
  intro u huX huY
  rw [mem_restrictedWorldSet_iff] at huX huY
  exact h (huX.symm.trans huY)

/-- Distinct vocabularies determine distinct restricted world sets because $W$ is nonempty. -/
theorem restrictedWorldSet_injective (K : FullKripke.{u, v, w} Ag At) :
    Function.Injective (restrictedWorldSet K) := by
  intro X Y hXY
  obtain ⟨w⟩ := K.nonempty
  have hw : (w, X) ∈ restrictedWorldSet K Y := hXY ▸ mem_restrictedWorldSet_iff.mpr rfl
  exact mem_restrictedWorldSet_iff.mp hw

/-- The restricted world sets $W_X$ cover the entire ambient space `LatticeWorld K`. -/
@[simp]
theorem iUnion_restrictedWorldSet (K : FullKripke.{u, v, w} Ag At) :
    (⋃ X : Set At, restrictedWorldSet K X) = Set.univ := by
  ext u
  simp

/-- Canonical bijection $w \mapsto (w, X)$ between base worlds `K.World` and $W_X$. -/
def worldEquivRestrictedWorldSet (K : FullKripke.{u, v, w} Ag At) (X : Set At) :
    K.World ≃ restrictedWorldSet K X where
  toFun w := ⟨(w, X), mem_restrictedWorldSet_iff.mpr rfl⟩
  invFun u := u.1.1
  left_inv _ := rfl
  right_inv u := Subtype.ext (Prod.ext rfl (mem_restrictedWorldSet_iff.mp u.2).symm)

@[simp, grind =]
theorem worldEquivRestrictedWorldSet_apply (K : FullKripke.{u, v, w} Ag At)
    (X : Set At) (w : K.World) :
    (worldEquivRestrictedWorldSet K X w : LatticeWorld K) = (w, X) := by rfl

@[simp, grind =]
theorem worldEquivRestrictedWorldSet_symm_apply (K : FullKripke.{u, v, w} Ag At)
    (X : Set At) (u : restrictedWorldSet K X) :
    (worldEquivRestrictedWorldSet K X).symm u = u.1.1 := by rfl

/-- Restricted Kripke structure $\mathtt{K}_X = (W_X, R_X, V_X)$ over vocabulary $X \subseteq At$
induced by a full Kripke structure `K`. -/
@[expose]
def restrictKripke (K : FullKripke.{u, v, w} Ag At) (X : Set At) :
    KripkeFor.{u, v, max v w} Ag X where
  World := restrictedWorldSet K X
  rel a := { q | (q.1.1.1, q.2.1.1) ∈ K.rel a }
  val p := { u | u.1.1 ∈ K.valAt p.1 }

lemma restrictKripke_world (K : FullKripke.{u, v, w} Ag At) (X : Set At) :
    (restrictKripke K X).World = restrictedWorldSet K X := by rfl

@[simp, grind =]
theorem mem_restrictKripke_rel_iff {K : FullKripke.{u, v, w} Ag At} {X : Set At} {a : Ag}
    {u v : (restrictKripke K X).World} :
    (u, v) ∈ (restrictKripke K X).rel a ↔ (u.1.1, v.1.1) ∈ K.rel a :=
  Iff.rfl

@[simp, grind =]
theorem mem_restrictKripke_val_iff {K : FullKripke.{u, v, w} Ag At} {X : Set At} {p : X}
    {u : (restrictKripke K X).World} :
    u ∈ (restrictKripke K X).val p ↔ u.1.1 ∈ K.valAt p.1 :=
  Iff.rfl

/-- Membership in the information cell of `restrictKripke K X` reduces to base accessibility. -/
@[grind =]
theorem mem_restrictKripke_infoCell_iff {K : FullKripke.{u, v, w} Ag At} {X : Set At} {a : Ag}
    {u v : (restrictKripke K X).World} :
    v ∈ (restrictKripke K X).infoCell a u ↔ (u.1.1, v.1.1) ∈ K.rel a := by
  simp [KripkeFor.mem_infoCell_iff]

/-- Reflexivity of accessibility is preserved and reflected by vocabulary restriction. -/
theorem restrictKripke_hasReflRel_iff (K : FullKripke.{u, v, w} Ag At) (X : Set At) :
    (restrictKripke K X).HasReflRel ↔ K.HasReflRel := by
  simp only [KripkeFor.hasReflRel_iff, mem_restrictKripke_rel_iff]
  exact ⟨fun h a w ↦ h a ⟨(w, X), mem_restrictedWorldSet_iff.mpr rfl⟩, fun h a u ↦ h a u.1.1⟩

/-- Seriality of accessibility is preserved and reflected by vocabulary restriction. -/
theorem restrictKripke_hasSerialRel_iff (K : FullKripke.{u, v, w} Ag At) (X : Set At) :
    (restrictKripke K X).HasSerialRel ↔ K.HasSerialRel := by
  simp only [KripkeFor.hasSerialRel_iff]
  constructor
  · intro h a w
    obtain ⟨v, hv⟩ := h a ⟨(w, X), mem_restrictedWorldSet_iff.mpr rfl⟩
    exact ⟨v.1.1, KripkeFor.mem_infoCell_iff.mpr (mem_restrictKripke_infoCell_iff.mp hv)⟩
  · intro h a u
    obtain ⟨v, hv⟩ := h a u.1.1
    refine ⟨⟨(v, X), mem_restrictedWorldSet_iff.mpr rfl⟩, ?_⟩
    exact mem_restrictKripke_infoCell_iff.mpr (KripkeFor.mem_infoCell_iff.mp hv)

/-- Equivalence of accessibility relations is preserved and reflected by restriction. -/
theorem restrictKripke_hasEquivRel_iff (K : FullKripke.{u, v, w} Ag At) (X : Set At) :
    (restrictKripke K X).HasEquivRel ↔ K.HasEquivRel := by
  simp only [KripkeFor.hasEquivRel_iff, mem_restrictKripke_rel_iff]
  constructor
  · intro h a
    let mkX : K.World → (restrictKripke K X).World :=
      fun w ↦ ⟨(w, X), mem_restrictedWorldSet_iff.mpr rfl⟩
    refine ⟨fun w ↦ (h a).refl (mkX w), ?_, ?_⟩
    · intro w v hwv
      exact (h a).symm (x := mkX w) (y := mkX v) hwv
    · intro w v u hwv hvu
      exact (h a).trans (x := mkX w) (y := mkX v) (z := mkX u) hwv hvu
  · intro h a
    exact ⟨fun u ↦ (h a).refl u.1.1, fun hwv ↦ (h a).symm hwv, fun hwv hvu ↦ (h a).trans hwv hvu⟩

/-- Ambient representation of a restricted Kripke structure inside `LatticeWorld K`, enabling all
restrictions $\{\mathtt{K}_X\}_{X \subseteq At}$ to inhabit a single carrier type and form the
set $\mathcal{K}(\mathtt{K})$. -/
@[ext]
structure RestrictedKripke (K : FullKripke.{u, v, w} Ag At) : Type (max u v w) where
  /-- Vocabulary subset $X \subseteq At$ of the restricted structure. -/
  atoms : Set At
  /-- World carrier $W_X \subseteq \Omega_{\mathsf{L}}$ of the restricted structure. -/
  worlds : Set (LatticeWorld K)
  /-- Restricted accessibility relations $R_{Xa}$ on $\Omega_{\mathsf{L}}$. -/
  rel : Ag → SetRel (LatticeWorld K) (LatticeWorld K)
  /-- Restricted atomic valuation $V_X$ extended by emptiness outside `atoms` and `worlds`. -/
  val : At → Set (LatticeWorld K)

/-- Ambient restricted Kripke structure $\mathtt{K}_X$ associated to vocabulary
$X \subseteq At$. -/
def mkRestrictedKripke (K : FullKripke.{u, v, w} Ag At) (X : Set At) : RestrictedKripke K where
  atoms := X
  worlds := restrictedWorldSet K X
  rel a := { q | q.1.2 = X ∧ q.2.2 = X ∧ (q.1.1, q.2.1) ∈ K.rel a }
  val p := { u | p ∈ X ∧ u.2 = X ∧ u.1 ∈ K.valAt p }

lemma mkRestrictedKripke_def (K : FullKripke.{u, v, w} Ag At) (X : Set At) :
    mkRestrictedKripke K X =
      { atoms := X
        worlds := restrictedWorldSet K X
        rel := fun a ↦ { q | q.1.2 = X ∧ q.2.2 = X ∧ (q.1.1, q.2.1) ∈ K.rel a }
        val := fun p ↦ { u | p ∈ X ∧ u.2 = X ∧ u.1 ∈ K.valAt p } } := by rfl

@[simp, grind =] theorem mkRestrictedKripke_atoms (K : FullKripke.{u, v, w} Ag At) (X : Set At) :
    (mkRestrictedKripke K X).atoms = X := by rfl

@[simp, grind =] theorem mkRestrictedKripke_worlds (K : FullKripke.{u, v, w} Ag At) (X : Set At) :
    (mkRestrictedKripke K X).worlds = restrictedWorldSet K X := by rfl

@[simp, grind =] theorem mem_mkRestrictedKripke_rel_iff {K : FullKripke.{u, v, w} Ag At}
    {X : Set At} {a : Ag} {u v : LatticeWorld K} :
    (u, v) ∈ (mkRestrictedKripke K X).rel a ↔
      u.2 = X ∧ v.2 = X ∧ (u.1, v.1) ∈ K.rel a := by rfl

@[simp, grind =] theorem mem_mkRestrictedKripke_val_iff {K : FullKripke.{u, v, w} Ag At}
    {X : Set At} {p : At} {u : LatticeWorld K} :
    u ∈ (mkRestrictedKripke K X).val p ↔
      p ∈ X ∧ u.2 = X ∧ u.1 ∈ K.valAt p := by rfl

/-- Mapping a subset $X \subseteq At$ to its restricted structure $\mathtt{K}_X$ is injective. -/
theorem mkRestrictedKripke_injective (K : FullKripke.{u, v, w} Ag At) :
    Function.Injective (mkRestrictedKripke K) := by
  intro X Y h; simpa using congrArg RestrictedKripke.atoms h

/-- Ambient information cell $I_a(w_X) = \{v_X \in W_X \mid (w, v) \in R_a\}$ of agent `a` at a
tagged world `u = (w, X)` in `LatticeWorld K`. -/
def latticeInfoCell (K : FullKripke.{u, v, w} Ag At) (a : Ag) (u : LatticeWorld K) :
    Set (LatticeWorld K) :=
  { v : LatticeWorld K | v.2 = u.2 ∧ (u.1, v.1) ∈ K.rel a }

lemma latticeInfoCell_def (K : FullKripke.{u, v, w} Ag At) (a : Ag) (u : LatticeWorld K) :
    latticeInfoCell K a u = { v : LatticeWorld K | v.2 = u.2 ∧ (u.1, v.1) ∈ K.rel a } := by rfl

@[simp, grind =] theorem mem_latticeInfoCell_iff {K : FullKripke.{u, v, w} Ag At}
    {a : Ag} {u v : LatticeWorld K} :
    v ∈ latticeInfoCell K a u ↔ v.2 = u.2 ∧ (u.1, v.1) ∈ K.rel a := by rfl

/-- Every world in $I_a(w_X)$ belongs to the same restricted world set $W_X$. -/
theorem latticeInfoCell_subset_restrictedWorldSet (K : FullKripke.{u, v, w} Ag At)
    (a : Ag) (u : LatticeWorld K) :
    latticeInfoCell K a u ⊆ restrictedWorldSet K u.2 :=
  fun _ hv ↦ mem_restrictedWorldSet_iff.mpr (mem_latticeInfoCell_iff.mp hv).1

/-- The ambient information cell $I_a(u)$ agrees with the successor set of $u$ in
`mkRestrictedKripke K u.2`. -/
theorem latticeInfoCell_eq_succ_mkRestrictedKripke (K : FullKripke.{u, v, w} Ag At)
    (a : Ag) (u : LatticeWorld K) :
    latticeInfoCell K a u = ((mkRestrictedKripke K u.2).rel a).succ u := by
  ext v; simp [SetRel.mem_succ_iff]

/-- Bridge between subtype information cells `(restrictKripke K X).infoCell` and ambient
`latticeInfoCell`. -/
theorem coe_mem_latticeInfoCell_iff {K : FullKripke.{u, v, w} Ag At} {X : Set At} {a : Ag}
    {u v : (restrictKripke K X).World} :
    v.1 ∈ latticeInfoCell K a u.1 ↔ v ∈ (restrictKripke K X).infoCell a u := by
  have hu : u.1.2 = X := mem_restrictedWorldSet_iff.mp u.2
  have hv : v.1.2 = X := mem_restrictedWorldSet_iff.mp v.2
  simp [mem_latticeInfoCell_iff, hu, hv]

/-- Image of `(restrictKripke K X).infoCell a u` in `LatticeWorld K` equals `latticeInfoCell`. -/
theorem image_coe_restrictKripke_infoCell (K : FullKripke.{u, v, w} Ag At) (X : Set At) (a : Ag)
    (u : (restrictKripke K X).World) :
    (fun v : (restrictKripke K X).World ↦ v.1) '' (restrictKripke K X).infoCell a u =
      latticeInfoCell K a u.1 := by
  have hu : u.1.2 = X := mem_restrictedWorldSet_iff.mp u.2
  ext v
  constructor
  · rintro ⟨v', hv', rfl⟩
    have hvX : v'.1.2 = X := mem_restrictedWorldSet_iff.mp v'.2
    exact mem_latticeInfoCell_iff.mpr ⟨hvX.trans hu.symm, mem_restrictKripke_infoCell_iff.mp hv'⟩
  · intro hv
    rcases mem_latticeInfoCell_iff.mp hv with ⟨hvX, hrel⟩
    refine ⟨⟨v, mem_restrictedWorldSet_iff.mpr (hvX.trans hu)⟩, ?_, rfl⟩
    exact mem_restrictKripke_infoCell_iff.mpr hrel

/-- Under reflexive accessibility, every tagged world belongs to its own ambient cell. -/
theorem KripkeFor.HasReflRel.self_mem_latticeInfoCell {K : FullKripke.{u, v, w} Ag At}
    (h : K.HasReflRel) (a : Ag) (u : LatticeWorld K) :
    u ∈ latticeInfoCell K a u :=
  mem_latticeInfoCell_iff.mpr ⟨rfl, h a u.1⟩

/-- Under equivalence accessibility, any $v \in I_a(u)$ satisfies $I_a(v) = I_a(u)$. -/
theorem KripkeFor.HasEquivRel.latticeInfoCell_eq_of_mem {K : FullKripke.{u, v, w} Ag At}
    (h : K.HasEquivRel) {a : Ag} {u v : LatticeWorld K}
    (hv : v ∈ latticeInfoCell K a u) :
    latticeInfoCell K a v = latticeInfoCell K a u := by
  rcases mem_latticeInfoCell_iff.mp hv with ⟨hvu, hrel⟩
  ext z
  simp only [mem_latticeInfoCell_iff]
  refine ⟨fun ⟨hzv, hvz⟩ ↦ ⟨hzv.trans hvu, (h a).trans hrel hvz⟩, ?_⟩
  rintro ⟨hzu, huz⟩
  exact ⟨hzu.trans hvu.symm, (h a).trans ((h a).symm hrel) huz⟩

end RestrictedStructures

/-! ### Restriction Lattice -/

section RestrictionLattice

variable {Ag : Type u} {At : Type v}

/-- The family $\mathcal{K}(\mathtt{K}) = \{\mathtt{K}_X \mid X \subseteq At\}$ of all vocabulary
restrictions of `K`. -/
def restrictionSet (K : FullKripke.{u, v, w} Ag At) : Set (RestrictedKripke K) :=
  Set.range (mkRestrictedKripke K)

lemma restrictionSet_def (K : FullKripke.{u, v, w} Ag At) :
    restrictionSet K = Set.range (mkRestrictedKripke K) := by rfl

@[simp, grind =] theorem mem_restrictionSet_iff {K : FullKripke.{u, v, w} Ag At}
    {M : RestrictedKripke K} :
    M ∈ restrictionSet K ↔ ∃ X : Set At, mkRestrictedKripke K X = M := by rfl

/-- Every restriction $\mathtt{K}_X$ belongs to $\mathcal{K}(\mathtt{K})$. -/
theorem mkRestrictedKripke_mem_restrictionSet (K : FullKripke.{u, v, w} Ag At) (X : Set At) :
    mkRestrictedKripke K X ∈ restrictionSet K := ⟨X, rfl⟩

/-- Every element $M \in \mathcal{K}(\mathtt{K})$ is reconstructed from its atomic vocabulary
`M.atoms`. -/
theorem mkRestrictedKripke_atoms_of_mem {K : FullKripke.{u, v, w} Ag At} {M : RestrictedKripke K}
    (hM : M ∈ restrictionSet K) : mkRestrictedKripke K M.atoms = M := by
  rcases mem_restrictionSet_iff.mp hM with ⟨X, rfl⟩; simp

/-- The union of world sets across all structures in $\mathcal{K}(\mathtt{K})$ is the entire
tagged-world carrier `LatticeWorld K`. -/
theorem biUnion_worlds_restrictionSet (K : FullKripke.{u, v, w} Ag At) :
    (⋃ M ∈ restrictionSet K, M.worlds) = Set.univ := by
  ext u
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨mkRestrictedKripke K u.2, mkRestrictedKripke_mem_restrictionSet K u.2, by simp⟩

/-- Inclusion preorder $\mathtt{K}_X \trianglelefteqslant \mathtt{K}_Y \iff X \subseteq Y$ on
ambient restricted Kripke structures. -/
instance instPreorderRestrictedKripke (K : FullKripke.{u, v, w} Ag At) :
    Preorder (RestrictedKripke K) :=
  Preorder.lift RestrictedKripke.atoms

theorem RestrictedKripke.le_iff {K : FullKripke.{u, v, w} Ag At} {M₁ M₂ : RestrictedKripke K} :
    M₁ ≤ M₂ ↔ M₁.atoms ⊆ M₂.atoms := by rfl

theorem RestrictedKripke.lt_iff {K : FullKripke.{u, v, w} Ag At} {M₁ M₂ : RestrictedKripke K} :
    M₁ < M₂ ↔ M₁.atoms ⊂ M₂.atoms := by rfl

@[simp, grind =] theorem mkRestrictedKripke_le_iff {K : FullKripke.{u, v, w} Ag At}
    {X Y : Set At} : mkRestrictedKripke K X ≤ mkRestrictedKripke K Y ↔ X ⊆ Y := by
  simp [RestrictedKripke.le_iff]

@[simp, grind =] theorem mkRestrictedKripke_lt_iff {K : FullKripke.{u, v, w} Ag At}
    {X Y : Set At} : mkRestrictedKripke K X < mkRestrictedKripke K Y ↔ X ⊂ Y := by
  simp [RestrictedKripke.lt_iff]

/-- Canonical order isomorphism $X \mapsto \mathtt{K}_X$ between `Set At` and the restriction
lattice $\mathcal{K}(\mathtt{K})$. -/
def restrictionSetOrderIso (K : FullKripke.{u, v, w} Ag At) : Set At ≃o restrictionSet K where
  toFun X := ⟨mkRestrictedKripke K X, mkRestrictedKripke_mem_restrictionSet K X⟩
  invFun M := M.1.atoms
  left_inv _ := rfl
  right_inv M := Subtype.ext (mkRestrictedKripke_atoms_of_mem M.2)
  map_rel_iff' := Iff.rfl

@[simp, grind =] theorem restrictionSetOrderIso_apply_coe (K : FullKripke.{u, v, w} Ag At)
    (X : Set At) :
    (restrictionSetOrderIso K X : RestrictedKripke K) = mkRestrictedKripke K X := by rfl

@[simp, grind =] theorem restrictionSetOrderIso_symm_apply (K : FullKripke.{u, v, w} Ag At)
    (M : restrictionSet K) : (restrictionSetOrderIso K).symm M = M.1.atoms := by rfl

/-- Top element $\mathtt{K}_{At}$ of the restriction lattice $\mathcal{K}(\mathtt{K})$. -/
instance instTopRestrictionSet (K : FullKripke.{u, v, w} Ag At) : Top (restrictionSet K) where
  top := restrictionSetOrderIso K Set.univ

/-- Bottom element $\mathtt{K}_\emptyset$ of the restriction lattice $\mathcal{K}(\mathtt{K})$. -/
instance instBotRestrictionSet (K : FullKripke.{u, v, w} Ag At) : Bot (restrictionSet K) where
  bot := restrictionSetOrderIso K ∅

/-- Binary join $\mathtt{K}_X \sqcup \mathtt{K}_Y = \mathtt{K}_{X \cup Y}$ on
$\mathcal{K}(\mathtt{K})$. -/
instance instMaxRestrictionSet (K : FullKripke.{u, v, w} Ag At) : Max (restrictionSet K) where
  max M₁ M₂ := restrictionSetOrderIso K (M₁.1.atoms ∪ M₂.1.atoms)

/-- Binary meet $\mathtt{K}_X \sqcap \mathtt{K}_Y = \mathtt{K}_{X \cap Y}$ on
$\mathcal{K}(\mathtt{K})$. -/
instance instMinRestrictionSet (K : FullKripke.{u, v, w} Ag At) : Min (restrictionSet K) where
  min M₁ M₂ := restrictionSetOrderIso K (M₁.1.atoms ∩ M₂.1.atoms)

/-- Arbitrary supremum on $\mathcal{K}(\mathtt{K})$ given by union of atomic vocabularies. -/
instance instSupSetRestrictionSet (K : FullKripke.{u, v, w} Ag At) :
    SupSet (restrictionSet K) where
  sSup S := restrictionSetOrderIso K (⨆ M ∈ S, M.1.atoms)

/-- Arbitrary infimum on $\mathcal{K}(\mathtt{K})$ given by intersection of vocabularies. -/
instance instInfSetRestrictionSet (K : FullKripke.{u, v, w} Ag At) :
    InfSet (restrictionSet K) where
  sInf S := restrictionSetOrderIso K (⨅ M ∈ S, M.1.atoms)

/-- Complete lattice structure on $(\mathcal{K}(\mathtt{K}), \trianglelefteqslant)$ induced by
subset inclusion of atomic vocabularies. -/
instance instCompleteLatticeRestrictionSet (K : FullKripke.{u, v, w} Ag At) :
    CompleteLattice (restrictionSet K) :=
  (restrictionSetOrderIso K).symm.injective.completeLattice (restrictionSetOrderIso K).symm
    (fun {_ _} ↦ by rfl) (fun {_ _} ↦ by rfl) (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)
    (fun _ ↦ by rfl) (fun _ ↦ by rfl) (by rfl) (by rfl)

@[simp, grind =] theorem restrictionSet_top_coe (K : FullKripke.{u, v, w} Ag At) :
    ((⊤ : restrictionSet K) : RestrictedKripke K) = mkRestrictedKripke K Set.univ := by rfl

@[simp, grind =] theorem restrictionSet_bot_coe (K : FullKripke.{u, v, w} Ag At) :
    ((⊥ : restrictionSet K) : RestrictedKripke K) = mkRestrictedKripke K ∅ := by rfl

@[simp, grind =] theorem restrictionSet_sup_coe (K : FullKripke.{u, v, w} Ag At)
    (M₁ M₂ : restrictionSet K) :
    ((M₁ ⊔ M₂ : restrictionSet K) : RestrictedKripke K) =
      mkRestrictedKripke K (M₁.1.atoms ∪ M₂.1.atoms) := by rfl

@[simp, grind =] theorem restrictionSet_inf_coe (K : FullKripke.{u, v, w} Ag At)
    (M₁ M₂ : restrictionSet K) :
    ((M₁ ⊓ M₂ : restrictionSet K) : RestrictedKripke K) =
      mkRestrictedKripke K (M₁.1.atoms ∩ M₂.1.atoms) := by rfl

@[simp, grind =] theorem restrictionSet_sSup_coe (K : FullKripke.{u, v, w} Ag At)
    (S : Set (restrictionSet K)) :
    ((sSup S : restrictionSet K) : RestrictedKripke K) =
      mkRestrictedKripke K (⋃ M ∈ S, M.1.atoms) := by rfl

@[simp, grind =] theorem restrictionSet_sInf_coe (K : FullKripke.{u, v, w} Ag At)
    (S : Set (restrictionSet K)) :
    ((sInf S : restrictionSet K) : RestrictedKripke K) =
      mkRestrictedKripke K (⋂ M ∈ S, M.1.atoms) := by rfl

end RestrictionLattice

/-! ### Awareness Maps and Kripke Lattice Structures -/

/-- Predicate asserting that $\pi_a : \Omega_{\mathsf{L}} \to \Omega_{\mathsf{L}}$ is an awareness
map for agent `a` over the restriction lattice of `K`, satisfying Downwards (**D**), Introspective
Idempotence (**II**), and No Surprises (**NS**). -/
structure IsAwarenessMap {Ag : Type u} {At : Type v}
    (K : FullKripke.{u, v, w} Ag At) (a : Ag)
    (πa : LatticeWorld K → LatticeWorld K) : Prop where
  /-- Downwards (**D**): $\pi_a(w, X) = (w, Y)$ for some vocabulary $Y \subseteq X$. -/
  downwards : ∀ (w : K.World) (X : Set At), ∃ Y ⊆ X, πa (w, X) = (w, Y)
  /-- Introspective Idempotence (**II**): if $\pi_a(w, X) = (w, Y)$, then $\pi_a$ maps every
  world $v \in I_a(w, Y)$ to some world $u \in I_a(w, Y)$. -/
  intro_idem : ∀ (w : K.World) (X Y : Set At), πa (w, X) = (w, Y) →
    ∀ v ∈ latticeInfoCell K a (w, Y), ∃ u ∈ latticeInfoCell K a (w, Y), πa v = u
  /-- No Surprises (**NS**): if $\pi_a(w, X) = (w, Z)$, then $\pi_a(w, Y) = (w, Y \cap Z)$ for
  all $Y \subseteq X$. -/
  no_surprises : ∀ (w : K.World) (X Z : Set At), πa (w, X) = (w, Z) →
    ∀ Y ⊆ X, πa (w, Y) = (w, Y ∩ Z)

theorem isAwarenessMap_iff {Ag : Type u} {At : Type v}
    {K : FullKripke.{u, v, w} Ag At} {a : Ag} {πa : LatticeWorld K → LatticeWorld K} :
    IsAwarenessMap K a πa ↔
      (∀ (w : K.World) (X : Set At), ∃ Y ⊆ X, πa (w, X) = (w, Y)) ∧
      (∀ (w : K.World) (X Y : Set At), πa (w, X) = (w, Y) →
        ∀ v ∈ latticeInfoCell K a (w, Y), ∃ u ∈ latticeInfoCell K a (w, Y), πa v = u) ∧
      (∀ (w : K.World) (X Z : Set At), πa (w, X) = (w, Z) →
        ∀ Y ⊆ X, πa (w, Y) = (w, Y ∩ Z)) :=
  ⟨fun h ↦ ⟨h.downwards, h.intro_idem, h.no_surprises⟩, fun ⟨hd, hii, hns⟩ ↦ ⟨hd, hii, hns⟩⟩

namespace IsAwarenessMap

variable {Ag : Type u} {At : Type v} {K : FullKripke.{u, v, w} Ag At} {a : Ag}
  {πa : LatticeWorld K → LatticeWorld K}

/-- Downwards (**D**) implies that an awareness map preserves the base world $w \in W$. -/
theorem fst_apply (hπ : IsAwarenessMap K a πa) (u : LatticeWorld K) : (πa u).1 = u.1 := by
  obtain ⟨Y, _, hY⟩ := hπ.downwards u.1 u.2
  rw [Prod.mk.eta] at hY; rw [hY]

/-- Downwards (**D**) implies that the awareness vocabulary at $u$ is a subset of `u.2`. -/
theorem snd_subset (hπ : IsAwarenessMap K a πa) (u : LatticeWorld K) : (πa u).2 ⊆ u.2 := by
  obtain ⟨Y, hYX, hY⟩ := hπ.downwards u.1 u.2
  rw [Prod.mk.eta] at hY; simpa [hY] using hYX

/-- Decomposition of $\pi_a(w, X)$ into $(w, (\pi_a(w, X)).2)$. -/
theorem apply_eq_self_snd (hπ : IsAwarenessMap K a πa) (w : K.World) (X : Set At) :
    πa (w, X) = (w, (πa (w, X)).2) :=
  Prod.ext (hπ.fst_apply (w, X)) rfl

/-- Decomposition of $\pi_a(u)$ into `(u.1, (πa u).2)`. -/
theorem apply_eq_fst_snd (hπ : IsAwarenessMap K a πa) (u : LatticeWorld K) :
    πa u = (u.1, (πa u).2) :=
  Prod.ext (hπ.fst_apply u) rfl

/-- Every awareness map fixes tagged worlds over the empty vocabulary $\emptyset$. -/
theorem apply_empty (hπ : IsAwarenessMap K a πa) (w : K.World) : πa (w, ∅) = (w, ∅) := by
  have hsub : (πa (w, ∅)).2 ⊆ ∅ := hπ.snd_subset (w, ∅)
  rw [Set.subset_empty_iff] at hsub
  exact (hπ.apply_eq_self_snd w ∅).trans (congrArg (Prod.mk w) hsub)

/-- By No Surprises (**NS**), $\pi_a(w, X)$ is determined by $\pi_a(w, At)$ via intersection. -/
theorem apply_eq_inter_univ (hπ : IsAwarenessMap K a πa) (w : K.World) (X : Set At) :
    πa (w, X) = (w, X ∩ (πa (w, Set.univ)).2) :=
  hπ.no_surprises w Set.univ (πa (w, Set.univ)).2
    (hπ.apply_eq_self_snd w Set.univ) X (Set.subset_univ X)

/-- By No Surprises (**NS**), the vocabulary of $\pi_a(w, X)$ equals
$X \cap (\pi_a(w, At)).2$. -/
theorem snd_eq_inter_univ (hπ : IsAwarenessMap K a πa) (w : K.World) (X : Set At) :
    (πa (w, X)).2 = X ∩ (πa (w, Set.univ)).2 :=
  congrArg Prod.snd (hπ.apply_eq_inter_univ w X)

/-- Combining Introspective Idempotence (**II**) and Downwards (**D**), if $\pi_a(w, X) = (w, Y)$,
then every world $v \in I_a(w, Y)$ is a fixed point of $\pi_a$. -/
theorem apply_mem_infoCell_eq_self (hπ : IsAwarenessMap K a πa)
    {w : K.World} {X Y : Set At} (hY : πa (w, X) = (w, Y))
    {v : LatticeWorld K} (hv : v ∈ latticeInfoCell K a (w, Y)) : πa v = v := by
  obtain ⟨u, hu, hπv⟩ := hπ.intro_idem w X Y hY v hv
  have hfst : u.1 = v.1 := by rw [← hπv]; exact hπ.fst_apply v
  have hsnd : u.2 = v.2 :=
    (mem_latticeInfoCell_iff.mp hu).1.trans (mem_latticeInfoCell_iff.mp hv).1.symm
  exact hπv.trans (Prod.ext hfst hsnd)

/-- Every world in the information cell $I_a(\pi_a(u))$ is fixed by $\pi_a$. -/
theorem apply_eq_self_of_mem_infoCell_apply (hπ : IsAwarenessMap K a πa)
    {u v : LatticeWorld K} (hv : v ∈ latticeInfoCell K a (πa u)) : πa v = v :=
  hπ.apply_mem_infoCell_eq_self (hπ.apply_eq_fst_snd u)
    (by simpa [← hπ.apply_eq_fst_snd u] using hv)

/-- If agent `a`'s accessibility relation is reflexive, then $\pi_a$ is idempotent:
$\pi_a(\pi_a(u)) = \pi_a(u)$ for every $u \in \Omega_{\mathsf{L}}$. -/
theorem idempotent_of_refl (hπ : IsAwarenessMap K a πa)
    (hrefl : ∀ w : K.World, (w, w) ∈ K.rel a) (u : LatticeWorld K) : πa (πa u) = πa u :=
  hπ.apply_eq_self_of_mem_infoCell_apply (mem_latticeInfoCell_iff.mpr ⟨rfl, hrefl (πa u).1⟩)

end IsAwarenessMap

/-- The identity map on `LatticeWorld K` is an awareness map for every agent `a`. -/
theorem isAwarenessMap_id {Ag : Type u} {At : Type v}
    (K : FullKripke.{u, v, w} Ag At) (a : Ag) : IsAwarenessMap K a id where
  downwards _ X := ⟨X, Set.Subset.rfl, rfl⟩
  intro_idem _ _ _ _ v hv := ⟨v, hv, rfl⟩
  no_surprises _ _ _ hZ Y hYX := by cases hZ; simp [Set.inter_eq_self_of_subset_left hYX]

/-- Characterization of awareness maps generated by a top-level vocabulary profile
$A : W \to \mathcal{P}(At)$: the map $(w, X) \mapsto (w, X \cap A(w))$ satisfies **D**, **II**,
and **NS** if and only if $A(w) \subseteq A(v)$ whenever $(w, v) \in R_a$. -/
theorem isAwarenessMap_inter_iff {Ag : Type u} {At : Type v}
    (K : FullKripke.{u, v, w} Ag At) (a : Ag) (A : K.World → Set At) :
    IsAwarenessMap K a (fun u ↦ (u.1, u.2 ∩ A u.1)) ↔
      ∀ w v : K.World, (w, v) ∈ K.rel a → A w ⊆ A v := by
  constructor
  · intro hπ w v hwv
    have hv : (v, A w) ∈ latticeInfoCell K a (w, A w) := mem_latticeInfoCell_iff.mpr ⟨rfl, hwv⟩
    have hY : (w, (Set.univ : Set At) ∩ A w) = (w, A w) := by simp
    have hfix := hπ.apply_mem_infoCell_eq_self (X := Set.univ) hY hv
    exact Set.inter_eq_left.mp (congrArg Prod.snd hfix)
  · intro hmono
    refine ⟨fun w X ↦ ⟨X ∩ A w, Set.inter_subset_left, rfl⟩, ?_, ?_⟩
    · rintro w X Y hY ⟨v, Y'⟩ hv
      rcases mem_latticeInfoCell_iff.mp hv with ⟨hY', hwv⟩
      dsimp at hY'; rcases hY' with rfl
      simp only [Prod.mk.injEq, true_and] at hY
      refine ⟨(v, Y'), mem_latticeInfoCell_iff.mpr ⟨rfl, hwv⟩, Prod.ext rfl ?_⟩
      have hsub : Y' ⊆ A v := hY ▸ Set.inter_subset_right.trans (hmono w v hwv)
      exact Set.inter_eq_self_of_subset_left hsub
    · intro w X Z hZ Y hYX
      simp only [Prod.mk.injEq, true_and] at hZ
      rw [← hZ, ← Set.inter_assoc, Set.inter_eq_self_of_subset_left hYX]

/-- A Kripke lattice structure $\mathsf{K} = (\mathcal{K}(\mathtt{K}), \trianglelefteqslant, \pi)$
over agents `Ag` and atomic propositions `At`, consisting of a base Kripke structure `base` for
`At` and an agent-indexed family of awareness maps `awareMap`. -/
structure KripkeLattice (Ag : Type u) (At : Type v) : Type (max u v (w + 1)) where
  /-- Underlying full-vocabulary Kripke structure $\mathtt{K} = (W, R, V)$. -/
  base : FullKripke.{u, v, w} Ag At
  /-- Agent-indexed awareness map $\pi_a : \Omega_{\mathsf{L}} \to \Omega_{\mathsf{L}}$. -/
  awareMap : Ag → LatticeWorld base → LatticeWorld base
  /-- Proof that every $\pi_a$ satisfies **D**, **II**, and **NS**. -/
  isAwarenessMap : ∀ a : Ag, IsAwarenessMap base a (awareMap a)

namespace KripkeLattice

variable {Ag : Type u} {At : Type v}

/-- Predicate asserting that every agent's accessibility relation in `KL.base` is reflexive. -/
def HasReflRel (KL : KripkeLattice.{u, v, w} Ag At) : Prop := KL.base.HasReflRel

lemma hasReflRel_def (KL : KripkeLattice.{u, v, w} Ag At) :
    KL.HasReflRel = KL.base.HasReflRel := by rfl

@[simp, grind =] theorem hasReflRel_iff {KL : KripkeLattice.{u, v, w} Ag At} :
    KL.HasReflRel ↔ KL.base.HasReflRel := by rfl

/-- Predicate asserting that every agent's accessibility relation in `KL.base` is serial. -/
def HasSerialRel (KL : KripkeLattice.{u, v, w} Ag At) : Prop := KL.base.HasSerialRel

lemma hasSerialRel_def (KL : KripkeLattice.{u, v, w} Ag At) :
    KL.HasSerialRel = KL.base.HasSerialRel := by rfl

@[simp, grind =] theorem hasSerialRel_iff {KL : KripkeLattice.{u, v, w} Ag At} :
    KL.HasSerialRel ↔ KL.base.HasSerialRel := by rfl

/-- Predicate defining the class $\boldsymbol{KLM}_{EQ}$ of Kripke lattice structures whose base
accessibility relations are equivalence relations for all agents. -/
def HasEquivRel (KL : KripkeLattice.{u, v, w} Ag At) : Prop := KL.base.HasEquivRel

lemma hasEquivRel_def (KL : KripkeLattice.{u, v, w} Ag At) :
    KL.HasEquivRel = KL.base.HasEquivRel := by rfl

@[simp, grind =] theorem hasEquivRel_iff {KL : KripkeLattice.{u, v, w} Ag At} :
    KL.HasEquivRel ↔ KL.base.HasEquivRel := by rfl

@[simp, grind =] theorem awareMap_fst (KL : KripkeLattice.{u, v, w} Ag At) (a : Ag)
    (u : LatticeWorld KL.base) : (KL.awareMap a u).1 = u.1 :=
  (KL.isAwarenessMap a).fst_apply u

theorem awareMap_snd_subset (KL : KripkeLattice.{u, v, w} Ag At) (a : Ag)
    (u : LatticeWorld KL.base) : (KL.awareMap a u).2 ⊆ u.2 :=
  (KL.isAwarenessMap a).snd_subset u

@[simp, grind =] theorem awareMap_empty (KL : KripkeLattice.{u, v, w} Ag At) (a : Ag)
    (w : KL.base.World) : KL.awareMap a (w, ∅) = (w, ∅) :=
  (KL.isAwarenessMap a).apply_empty w

theorem awareMap_snd_eq_inter_univ (KL : KripkeLattice.{u, v, w} Ag At) (a : Ag)
    (w : KL.base.World) (X : Set At) :
    (KL.awareMap a (w, X)).2 = X ∩ (KL.awareMap a (w, Set.univ)).2 :=
  (KL.isAwarenessMap a).snd_eq_inter_univ w X

theorem awareMap_eq_self_of_mem_infoCell (KL : KripkeLattice.{u, v, w} Ag At)
    {a : Ag} {u v : LatticeWorld KL.base}
    (hv : v ∈ latticeInfoCell KL.base a (KL.awareMap a u)) : KL.awareMap a v = v :=
  (KL.isAwarenessMap a).apply_eq_self_of_mem_infoCell_apply hv

theorem awareMap_idem_of_hasReflRel (KL : KripkeLattice.{u, v, w} Ag At)
    (h : KL.HasReflRel) (a : Ag) (u : LatticeWorld KL.base) :
    KL.awareMap a (KL.awareMap a u) = KL.awareMap a u :=
  (KL.isAwarenessMap a).idempotent_of_refl (hasReflRel_iff.mp h a) u

theorem awareMap_idem_of_hasEquivRel (KL : KripkeLattice.{u, v, w} Ag At)
    (h : KL.HasEquivRel) (a : Ag) (u : LatticeWorld KL.base) :
    KL.awareMap a (KL.awareMap a u) = KL.awareMap a u :=
  KL.awareMap_idem_of_hasReflRel (hasReflRel_iff.mpr (hasEquivRel_iff.mp h).hasReflRel) a u

/-- Multi-step epistemic-awareness reachability in a Kripke lattice structure, generated by
awareness-map transitions $u \mapsto \pi_a(u)$ and restricted epistemic transitions
$u \mapsto v \in I_a(u)$. -/
inductive Reachable (KL : KripkeLattice.{u, v, w} Ag At) :
    LatticeWorld KL.base → LatticeWorld KL.base → Prop
  /-- Reflexive zero-step reachability. -/
  | refl (u : LatticeWorld KL.base) : Reachable KL u u
  /-- Single awareness transition $u \mapsto \pi_a(u)$ followed by further reachability. -/
  | aware {u z : LatticeWorld KL.base} (a : Ag) :
      Reachable KL (KL.awareMap a u) z → Reachable KL u z
  /-- Single epistemic transition to $v \in I_a(u)$ followed by further reachability. -/
  | info {u v z : LatticeWorld KL.base} (a : Ag) :
      v ∈ latticeInfoCell KL.base a u → Reachable KL v z → Reachable KL u z

end KripkeLattice

/-! ### Concrete Buyer-Owner Kripke Lattice Structure -/

/-- The two agents in the firm-trading scenario: `buyer` and `owner`. -/
inductive FirmAgent : Type
  /-- The prospective buyer of the firm. -/
  | buyer
  /-- The current owner of the firm. -/
  | owner
  deriving DecidableEq

/-- Finite enumeration of `FirmAgent`. -/
instance instFintypeFirmAgent : Fintype FirmAgent where
  elems := {.buyer, .owner}
  complete := by rintro (_ | _) <;> simp

/-- Nonemptiness of `FirmAgent`. -/
instance instNonemptyFirmAgent : Nonempty FirmAgent := ⟨.buyer⟩

/-- The two atomic propositions in the firm-trading scenario: a value-raising `innovation` ($i$)
and a value-lowering `lawsuit` ($\ell$). -/
inductive FirmAtom : Type
  /-- Value-raising innovation $i$. -/
  | innovation
  /-- Value-lowering lawsuit $\ell$. -/
  | lawsuit
  deriving DecidableEq

/-- Finite enumeration of `FirmAtom`. -/
instance instFintypeFirmAtom : Fintype FirmAtom where
  elems := {.innovation, .lawsuit}
  complete := by rintro (_ | _) <;> simp

/-- Nonemptiness of `FirmAtom`. -/
instance instNonemptyFirmAtom : Nonempty FirmAtom := ⟨.innovation⟩

/-- The three base worlds in the firm-trading Kripke structure: `(i, ℓ)`, `(¬i, ℓ)`, and
`(¬i, ¬ℓ)`. -/
inductive FirmWorld : Type
  /-- Both innovation $i$ and lawsuit $\ell$ occur. -/
  | il
  /-- Innovation $i$ does not occur, while lawsuit $\ell$ occurs. -/
  | ni_l
  /-- Neither innovation $i$ nor lawsuit $\ell$ occurs. -/
  | ni_nl
  deriving DecidableEq

/-- Finite enumeration of `FirmWorld`. -/
instance instFintypeFirmWorld : Fintype FirmWorld where
  elems := {.il, .ni_l, .ni_nl}
  complete := by rintro (_ | _ | _) <;> simp

/-- Nonemptiness of `FirmWorld`. -/
instance instNonemptyFirmWorld : Nonempty FirmWorld := ⟨.il⟩

/-- Accessibility relations for Buyer (partitioning `{il}` from `{ni_l, ni_nl}`) and Owner
(universal uncertainty across all three worlds). -/
def buyerOwnerRel : FirmAgent → SetRel FirmWorld FirmWorld
  | .buyer => { q | q.1 = .il ↔ q.2 = .il }
  | .owner => Set.univ

/-- Atomic valuation on `FirmWorld`: `innovation` holds at `il`, while `lawsuit` holds at `il` and
`ni_l`. -/
def buyerOwnerVal : FirmAtom → Set FirmWorld
  | .innovation => {.il}
  | .lawsuit => {.il, .ni_l}

/-- Underlying full-vocabulary Kripke structure $\mathtt{K}$ for the Buyer-Owner firm example. -/
abbrev buyerOwnerBase : FullKripke FirmAgent FirmAtom where
  World := FirmWorld
  rel := buyerOwnerRel
  val p := buyerOwnerVal p.1

/-- Top-level awareness vocabulary profile for each agent and world in `buyerOwnerBase`: Buyer is
fully aware at `il` and aware only of `{innovation}` at `ni_l` and `ni_nl`, whereas Owner has full
awareness across all three worlds. -/
def buyerOwnerVocab : FirmAgent → FirmWorld → Set FirmAtom
  | .buyer, .il => Set.univ
  | .buyer, .ni_l => {.innovation}
  | .buyer, .ni_nl => {.innovation}
  | .owner, _ => Set.univ

/-- Verification that `buyerOwnerVocab` induces an awareness map for each agent in
`buyerOwnerBase`. -/
theorem buyerOwner_isAwarenessMap (a : FirmAgent) :
    IsAwarenessMap buyerOwnerBase a (fun u ↦ (u.1, u.2 ∩ buyerOwnerVocab a u.1)) := by
  rw [isAwarenessMap_inter_iff]
  cases a with
  | buyer =>
    intro w v hwv
    cases w <;> cases v <;> simp_all [buyerOwnerBase, buyerOwnerRel, buyerOwnerVocab]
  | owner =>
    intro _ _ _; simp [buyerOwnerVocab]

/-- Concrete Kripke lattice structure for the Buyer-Owner firm-trading scenario. -/
abbrev buyerOwnerKLM : KripkeLattice FirmAgent FirmAtom where
  base := buyerOwnerBase
  awareMap a u := (u.1, u.2 ∩ buyerOwnerVocab a u.1)
  isAwarenessMap := buyerOwner_isAwarenessMap

/-- Both Buyer and Owner have equivalence accessibility relations in `buyerOwnerKLM`. -/
theorem buyerOwnerKLM_hasEquivRel : buyerOwnerKLM.HasEquivRel := by
  rw [KripkeLattice.hasEquivRel_iff, KripkeFor.hasEquivRel_iff]
  intro a
  cases a with
  | buyer => exact ⟨fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  | owner => exact ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- At `(.ni_l, Set.univ)`, Buyer is unaware of `lawsuit` ($\pi_{\mathrm{buyer}}$ projects to
`{.innovation}`), while Buyer's objective implicit uncertainty about `lawsuit` is non-trivial. -/
theorem buyerOwnerKLM_buyer_unaware_lawsuit_at_ni_l :
    buyerOwnerKLM.awareMap .buyer (.ni_l, Set.univ) = (.ni_l, {.innovation}) ∧
      FirmWorld.ni_l ∈ buyerOwnerBase.valAt .lawsuit ∧
      FirmWorld.ni_nl ∈ buyerOwnerBase.infoCell .buyer .ni_l ∧
      FirmWorld.ni_nl ∉ buyerOwnerBase.valAt .lawsuit := by
  simp [buyerOwnerVocab, FullKripke.valAt_def, KripkeFor.infoCell_def,
    buyerOwnerVal, buyerOwnerRel]

/-- The lawsuit-only restriction $\mathtt{K}_{\{\ell\}}$ belongs by definition to the restriction
lattice $\mathcal{K}(\mathtt{K})$ of `buyerOwnerBase`. -/
theorem buyerOwner_lawsuit_mem_restrictionSet :
    mkRestrictedKripke buyerOwnerBase {.lawsuit} ∈ restrictionSet buyerOwnerBase :=
  mkRestrictedKripke_mem_restrictionSet buyerOwnerBase {.lawsuit}

private lemma buyerOwnerKLM_reachable_vocab_invariant {u z : LatticeWorld buyerOwnerKLM.base}
    (hreach : buyerOwnerKLM.Reachable u z) :
    u.2 = Set.univ ∨ u.2 = {.innovation} → z.2 = Set.univ ∨ z.2 = {.innovation} := by
  induction hreach with
  | refl _ => exact id
  | @aware u _ a _ ih =>
    rcases u with ⟨w, X⟩
    rintro (rfl | rfl) <;> apply ih <;> cases a <;> cases w <;> simp [buyerOwnerVocab]
  | @info _ _ _ _ hv _ ih =>
    intro hu
    rcases mem_latticeInfoCell_iff.mp hv with ⟨hvu, _⟩
    exact ih (hvu ▸ hu)

/-- From the actual top world `(.il, Set.univ)`, no world in the restricted structure
$\mathtt{K}_{\{\ell\}}$ is reachable by any sequence of epistemic and awareness steps in
`buyerOwnerKLM`. -/
theorem buyerOwnerKLM_lawsuit_unreachable {u : LatticeWorld buyerOwnerBase}
    (hu : u ∈ restrictedWorldSet buyerOwnerBase {.lawsuit}) :
    ¬ buyerOwnerKLM.Reachable (.il, Set.univ) u := by
  intro hreach
  have hinv := buyerOwnerKLM_reachable_vocab_invariant hreach (Or.inl rfl)
  rw [mem_restrictedWorldSet_iff] at hu
  rcases hinv with htop | hinnov
  · have hmem : FirmAtom.innovation ∈ ({.lawsuit} : Set FirmAtom) := by
      rw [← hu, htop]
      trivial
    simp at hmem
  · have hmem : FirmAtom.lawsuit ∈ ({.innovation} : Set FirmAtom) := by
      rw [← hinnov, hu]
      simp
    simp at hmem

/-- Over `buyerOwnerBase`, no Owner awareness map satisfying Downwards, Introspective Idempotence,
and No Surprises can simultaneously fix `(.il, Set.univ)` and map `(.ni_l, {.innovation})` down to
`(.ni_l, ∅)`. -/
theorem no_owner_awarenessMap_fig2_drop
    (πo : LatticeWorld buyerOwnerBase → LatticeWorld buyerOwnerBase)
    (hπ : IsAwarenessMap buyerOwnerBase .owner πo)
    (hil : πo (.il, Set.univ) = (.il, Set.univ)) :
    πo (.ni_l, {.innovation}) ≠ (.ni_l, ∅) := by
  have hmem : (.ni_l, (Set.univ : Set FirmAtom)) ∈
      latticeInfoCell buyerOwnerBase .owner (.il, Set.univ) :=
    mem_latticeInfoCell_iff.mpr ⟨rfl, trivial⟩
  have hni_top : πo (.ni_l, Set.univ) = (.ni_l, Set.univ) :=
    hπ.apply_mem_infoCell_eq_self hil hmem
  have hni_innov : πo (.ni_l, {.innovation}) = (.ni_l, {.innovation}) := by
    simpa using hπ.no_surprises .ni_l Set.univ Set.univ hni_top
      {.innovation} (Set.subset_univ _)
  rw [hni_innov]
  intro hEq
  have hsnd : ({.innovation} : Set FirmAtom) = ∅ := congrArg Prod.snd hEq
  have hmem' : FirmAtom.innovation ∈ (∅ : Set FirmAtom) := hsnd ▸ Set.mem_singleton _
  exact Set.notMem_empty _ hmem'

end Papers.arxiv_2012_12982

end
