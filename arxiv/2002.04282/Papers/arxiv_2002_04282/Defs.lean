module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis Bès, Christian Choffrut, "Theories
   of real addition with and without a predicate for integers", arXiv:2002.04282 (v1),
   https://arxiv.org/abs/2002.04282, DOI: https://doi.org/10.23638/LMCS-17(2:18)2021. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.ModelTheory.Definability

/-!
# First-Order Languages, Structures, and Definability

Foundational first-order signatures, canonical structures on $\mathbb{R}$ and $\mathbb{Z}$,
parameter-free definability predicates, and formula-substitution reductions for Alexis Bès and
Christian Choffrut, *"Theories of real addition with and without a predicate for integers"*
(`arXiv:2002.04282v1`), under standard Lean axioms.

## Main declarations

- `pureAddOrderLang`, `smallLang`, `pureLargeLang`, `largeLang`, `relExpansionLang`: the
  first-order signatures $\{+, <\}$, $\{+, <, 1\}$, $\{+, <, \mathbb{Z}\}$,
  $\{+, <, 1, \mathbb{Z}\}$, and $\{+, <, 1, \mathcal{X}_n\}$, together with their canonical
  structures on $\mathbb{R}$ and $\mathbb{Z}$.
- `IsSmallDefinable`, `IsLargeDefinable`, `IsIntOrderDefinable`, `IsRelExpansionDefinable`:
  parameter-free first-order definability in $\langle \mathbb{R}, +, <, 1 \rangle$,
  $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$, $\langle \mathbb{Z}, +, < \rangle$, and
  $\langle \mathbb{R}, +, <, 1, X \rangle$.
- `IsRelExpansionDefinable.isSmallDefinable`, `IsRelExpansionDefinable.isLargeDefinable`,
  `IsRelExpansionDefinable.trans`, `isRelExpansionDefinable_of_isLargeDefinable_of_intRealSet`,
  `exists_largeLang_sentence_iff_relExpansion_sentence`: formula-substitution closure and sentence
  translation across $\{+, <, 1\}$, $\{+, <, 1, \mathbb{Z}\}$, and $\{+, <, 1, \mathcal{X}_n\}$.
- `isIntOrderDefinable_iff_definable_pureAddOrderLang`,
  `isLargeDefinable_iff_definable_pureLargeLang`: equivalence of adding the constant $1$ on
  $\langle \mathbb{Z}, +, < \rangle$ and on $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$.

## Source correspondence

- Section 2 (`\label{sec:prelim}`): logical conventions and signatures
  $\langle \mathbb{R}, +, <, 1 \rangle$ and $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$.
- Section 6.2 (`\label{ss:decidability}`) & Section 7 (`\label{sec:no-intermediate-structure}`):
  relational expansion signature $\{+, <, 1, \mathcal{X}_n\}$ and formula substitution.
-/

public section

namespace Papers.arxiv_2002_04282

open FirstOrder FirstOrder.Language Set

/-! ### Section 1: First-Order Signatures, Structures, and Definability -/

/-- Function symbols for the pure additive signature $\{+\}$. -/
inductive PureAddOrderFunc : ℕ → Type
  | add : PureAddOrderFunc 2
  deriving DecidableEq

/-- Function symbols for the additive signature $\{+, 1\}$. -/
inductive SmallLangFunc : ℕ → Type
  | one : SmallLangFunc 0
  | add : SmallLangFunc 2
  deriving DecidableEq

/-- Relation symbols for the strict order signature $\{<\}$. -/
inductive OrderLtRel : ℕ → Type
  | lt : OrderLtRel 2
  deriving DecidableEq

/-- Relation symbols for the mixed real-integer signature $\{<, \mathbb{Z}\}$. -/
inductive LargeLangRel : ℕ → Type
  | lt : LargeLangRel 2
  | isInt : LargeLangRel 1
  deriving DecidableEq

/-- Relation symbols for the relational expansion signature $\{<, \mathcal{X}_n\}$. -/
inductive RelExpansionRel (n : ℕ) : ℕ → Type
  | lt : RelExpansionRel n 2
  | relX : RelExpansionRel n n

/-- The first-order language $\{+, <\}$ of ordered additive groups without a constant for $1$. -/
abbrev pureAddOrderLang : FirstOrder.Language where
  Functions := PureAddOrderFunc
  Relations := OrderLtRel

/-- The first-order language $\{+, <, 1\}$ of $\langle \mathbb{R}, +, <, 1 \rangle$. -/
abbrev smallLang : FirstOrder.Language where
  Functions := SmallLangFunc
  Relations := OrderLtRel

/-- The first-order language $\{+, <, 1, \mathbb{Z}\}$ of
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$. -/
abbrev largeLang : FirstOrder.Language where
  Functions := SmallLangFunc
  Relations := LargeLangRel

/-- The expanded first-order language $\{+, <, 1, \mathcal{X}_n\}$ with an $n$-ary relation symbol
$\mathcal{X}_n$. -/
abbrev relExpansionLang (n : ℕ) : FirstOrder.Language where
  Functions := SmallLangFunc
  Relations := RelExpansionRel n

/-- Inclusion homomorphism of first-order languages from `pureAddOrderLang` to `smallLang`. -/
@[expose] def pureToSmallLHom : pureAddOrderLang →ᴸ smallLang where
  onFunction | _, .add => .add
  onRelation | _, .lt => .lt

/-- Inclusion homomorphism of first-order languages from `smallLang` to `largeLang`. -/
@[expose] def smallToLargeLHom : smallLang →ᴸ largeLang where
  onFunction | _, f => f
  onRelation | _, .lt => .lt

/-- Inclusion homomorphism of first-order languages from `smallLang` to `relExpansionLang n`. -/
@[expose] def smallToRelExpansionLHom (n : ℕ) : smallLang →ᴸ relExpansionLang n where
  onFunction | _, f => f
  onRelation | _, .lt => .lt

/-- Canonical `pureAddOrderLang`-structure on any type equipped with `+` and `<`. -/
instance instPureAddOrderLangStructure {M : Type*} [Add M] [LT M] :
    pureAddOrderLang.Structure M where
  funMap | .add, v => v 0 + v 1
  RelMap | .lt, v => v 0 < v 1

/-- Canonical `smallLang`-structure on any type equipped with `+`, `1`, and `<`. -/
instance instSmallLangStructure {M : Type*} [Add M] [One M] [LT M] :
    smallLang.Structure M where
  funMap
    | .one, _ => 1
    | .add, v => v 0 + v 1
  RelMap | .lt, v => v 0 < v 1

/-- The canonical `smallLang`-structure $\langle \mathbb{R}, +, <, 1 \rangle$ on $\mathbb{R}$. -/
abbrev instSmallLangStructureReal : smallLang.Structure ℝ := inferInstance

/-- The canonical `smallLang`-structure $\langle \mathbb{Z}, +, <, 1 \rangle$ on $\mathbb{Z}$. -/
abbrev instSmallLangStructureInt : smallLang.Structure ℤ := inferInstance

/-- The canonical `largeLang`-structure $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$ on
$\mathbb{R}$, interpreting `isInt` as membership in the image of $\mathbb{Z} \to \mathbb{R}$. -/
instance instLargeLangStructureReal : largeLang.Structure ℝ where
  funMap
    | .one, _ => 1
    | .add, v => v 0 + v 1
  RelMap
    | .lt, v => v 0 < v 1
    | .isInt, v => ∃ z : ℤ, v 0 = (z : ℝ)

/-- The `relExpansionLang n`-structure $\langle \mathbb{R}, +, <, 1, X \rangle$ on $\mathbb{R}$
expanding $\langle \mathbb{R}, +, <, 1 \rangle$ by $X \subseteq \mathbb{R}^n$. -/
@[expose, instance_reducible]
def relExpansionStructure {n : ℕ} (X : Set (Fin n → ℝ)) : (relExpansionLang n).Structure ℝ where
  funMap
    | .one, _ => 1
    | .add, v => v 0 + v 1
  RelMap
    | .lt, v => v 0 < v 1
    | .relX, v => v ∈ X

@[simp]
lemma pureAddOrderLang_funMap_add {M : Type*} [Add M] [LT M] (v : Fin 2 → M) :
    Structure.funMap (L := pureAddOrderLang) PureAddOrderFunc.add v = v 0 + v 1 := rfl

@[simp]
lemma pureAddOrderLang_relMap_lt {M : Type*} [Add M] [LT M] (v : Fin 2 → M) :
    Structure.RelMap (L := pureAddOrderLang) OrderLtRel.lt v ↔ v 0 < v 1 := Iff.rfl

@[simp]
lemma smallLang_funMap_one {M : Type*} [Add M] [One M] [LT M] (v : Fin 0 → M) :
    Structure.funMap (L := smallLang) SmallLangFunc.one v = 1 := rfl

@[simp]
lemma smallLang_funMap_add {M : Type*} [Add M] [One M] [LT M] (v : Fin 2 → M) :
    Structure.funMap (L := smallLang) SmallLangFunc.add v = v 0 + v 1 := rfl

@[simp]
lemma smallLang_relMap_lt {M : Type*} [Add M] [One M] [LT M] (v : Fin 2 → M) :
    Structure.RelMap (L := smallLang) OrderLtRel.lt v ↔ v 0 < v 1 := Iff.rfl

@[simp]
lemma largeLang_funMap_one (v : Fin 0 → ℝ) :
    Structure.funMap (L := largeLang) SmallLangFunc.one v = (1 : ℝ) := rfl

@[simp]
lemma largeLang_funMap_add (v : Fin 2 → ℝ) :
    Structure.funMap (L := largeLang) SmallLangFunc.add v = v 0 + v 1 := rfl

@[simp]
lemma largeLang_relMap_lt (v : Fin 2 → ℝ) :
    Structure.RelMap (L := largeLang) LargeLangRel.lt v ↔ v 0 < v 1 := Iff.rfl

@[simp]
lemma largeLang_relMap_isInt (v : Fin 1 → ℝ) :
    Structure.RelMap (L := largeLang) LargeLangRel.isInt v ↔ ∃ z : ℤ, v 0 = (z : ℝ) := Iff.rfl

/-- `smallLang` is an expansion of `pureAddOrderLang` on any type with `+`, `1`, and `<`. -/
instance instIsExpansionOnPureToSmall {M : Type*} [Add M] [One M] [LT M] :
    pureToSmallLHom.IsExpansionOn M where
  map_onFunction | .add, _ => rfl
  map_onRelation | .lt, _ => rfl

/-- `largeLang` is an expansion of `smallLang` on $\mathbb{R}$. -/
instance instIsExpansionOnSmallToLargeReal : smallToLargeLHom.IsExpansionOn ℝ where
  map_onFunction
    | .one, _ => rfl
    | .add, _ => rfl
  map_onRelation | .lt, _ => rfl

/-- For every $X \subseteq \mathbb{R}^n$, `relExpansionStructure X` is an expansion of the
canonical `smallLang`-structure on $\mathbb{R}$ along `smallToRelExpansionLHom n`. -/
lemma isExpansionOn_smallToRelExpansion {n : ℕ} (X : Set (Fin n → ℝ)) :
    @LHom.IsExpansionOn smallLang (relExpansionLang n) (smallToRelExpansionLHom n) ℝ
      instSmallLangStructure (relExpansionStructure X) := by
  let _ : (relExpansionLang n).Structure ℝ := relExpansionStructure X
  refine ⟨fun f _ ↦ by cases f <;> rfl, fun R _ ↦ by cases R; rfl⟩

/-- Parameter-free first-order definability in $\langle \mathbb{R}, +, <, 1 \rangle$. -/
def IsSmallDefinable {n : ℕ} (X : Set (Fin n → ℝ)) : Prop :=
  (∅ : Set ℝ).Definable smallLang X

/-- Parameter-free first-order definability in $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$. -/
def IsLargeDefinable {n : ℕ} (X : Set (Fin n → ℝ)) : Prop :=
  (∅ : Set ℝ).Definable largeLang X

/-- Parameter-free first-order definability in $\langle \mathbb{Z}, +, < \rangle$. -/
def IsIntOrderDefinable {n : ℕ} (X : Set (Fin n → ℤ)) : Prop :=
  (∅ : Set ℤ).Definable smallLang X

/-- Parameter-free first-order definability of $Y \subseteq \mathbb{R}^m$ in
$\langle \mathbb{R}, +, <, 1, X \rangle$. -/
def IsRelExpansionDefinable {n m : ℕ} (X : Set (Fin n → ℝ)) (Y : Set (Fin m → ℝ)) : Prop :=
  @Set.Definable ℝ (∅ : Set ℝ) (relExpansionLang n) (relExpansionStructure X) (Fin m) Y

/-- The unary relation $\mathbb{Z} \subseteq \mathbb{R}^1$ of integer points in $\mathbb{R}$. -/
def intRealSet : Set (Fin 1 → ℝ) := {x | ∃ z : ℤ, x 0 = (z : ℝ)}

lemma intRealSet_def : intRealSet = {x : Fin 1 → ℝ | ∃ z : ℤ, x 0 = (z : ℝ)} := by rfl

@[simp, grind =]
lemma mem_intRealSet_iff {x : Fin 1 → ℝ} : x ∈ intRealSet ↔ ∃ z : ℤ, x 0 = (z : ℝ) := by rfl

lemma isSmallDefinable_def {n : ℕ} (X : Set (Fin n → ℝ)) :
    IsSmallDefinable X = (∅ : Set ℝ).Definable smallLang X := by rfl

lemma isLargeDefinable_def {n : ℕ} (X : Set (Fin n → ℝ)) :
    IsLargeDefinable X = (∅ : Set ℝ).Definable largeLang X := by rfl

lemma isIntOrderDefinable_def {n : ℕ} (X : Set (Fin n → ℤ)) :
    IsIntOrderDefinable X = (∅ : Set ℤ).Definable smallLang X := by rfl

lemma isRelExpansionDefinable_def {n m : ℕ} (X : Set (Fin n → ℝ)) (Y : Set (Fin m → ℝ)) :
    IsRelExpansionDefinable X Y =
      @Set.Definable ℝ (∅ : Set ℝ) (relExpansionLang n) (relExpansionStructure X) (Fin m) Y := by
  rfl

@[grind =]
lemma isSmallDefinable_iff {n : ℕ} {X : Set (Fin n → ℝ)} :
    IsSmallDefinable X ↔ ∃ φ : smallLang.Formula (Fin n), X = Set.ofPred φ.Realize :=
  Set.empty_definable_iff

@[grind =]
lemma isLargeDefinable_iff {n : ℕ} {X : Set (Fin n → ℝ)} :
    IsLargeDefinable X ↔ ∃ φ : largeLang.Formula (Fin n), X = Set.ofPred φ.Realize :=
  Set.empty_definable_iff

@[grind =]
lemma isIntOrderDefinable_iff {n : ℕ} {X : Set (Fin n → ℤ)} :
    IsIntOrderDefinable X ↔ ∃ φ : smallLang.Formula (Fin n), X = Set.ofPred φ.Realize :=
  Set.empty_definable_iff

@[grind =]
lemma isRelExpansionDefinable_iff {n m : ℕ} {X : Set (Fin n → ℝ)} {Y : Set (Fin m → ℝ)} :
    IsRelExpansionDefinable X Y ↔
      ∃ φ : (relExpansionLang n).Formula (Fin m),
        Y = Set.ofPred (@Formula.Realize (relExpansionLang n) ℝ (relExpansionStructure X) _ φ) := by
  let _ : (relExpansionLang n).Structure ℝ := relExpansionStructure X
  exact Set.empty_definable_iff

/-- `intRealSet` is definable in `largeLang`. -/
lemma isLargeDefinable_intRealSet : IsLargeDefinable intRealSet := by
  rw [isLargeDefinable_iff]
  refine ⟨Relations.formula₁ (L := largeLang) LargeLangRel.isInt (.var 0), ?_⟩
  ext x
  simp [intRealSet, Formula.realize_rel₁]

/-- Every relation $X \subseteq \mathbb{R}^n$ is tautologically definable in
$\langle \mathbb{R}, +, <, 1, X \rangle$. -/
lemma isRelExpansionDefinable_self {n : ℕ} (X : Set (Fin n → ℝ)) :
    IsRelExpansionDefinable X X := by
  let _ : (relExpansionLang n).Structure ℝ := relExpansionStructure X
  rw [isRelExpansionDefinable_iff]
  refine ⟨Relations.formula (L := relExpansionLang n) (RelExpansionRel.relX (n := n))
    (fun i ↦ .var i), ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Formula.Realize]
  change v ∈ X ↔ (fun i ↦ v i) ∈ X
  rfl

/-! ### Basic Closure Properties of Definable Sets -/

@[simp] lemma isSmallDefinable_empty {n : ℕ} : IsSmallDefinable (∅ : Set (Fin n → ℝ)) :=
  Set.definable_empty

@[simp] lemma isSmallDefinable_univ {n : ℕ} : IsSmallDefinable (Set.univ : Set (Fin n → ℝ)) :=
  Set.definable_univ

lemma IsSmallDefinable.union {n : ℕ} {X Y : Set (Fin n → ℝ)}
    (hX : IsSmallDefinable X) (hY : IsSmallDefinable Y) : IsSmallDefinable (X ∪ Y) :=
  Set.Definable.union hX hY

lemma IsSmallDefinable.inter {n : ℕ} {X Y : Set (Fin n → ℝ)}
    (hX : IsSmallDefinable X) (hY : IsSmallDefinable Y) : IsSmallDefinable (X ∩ Y) :=
  Set.Definable.inter hX hY

lemma IsSmallDefinable.compl {n : ℕ} {X : Set (Fin n → ℝ)} (hX : IsSmallDefinable X) :
    IsSmallDefinable Xᶜ := Set.Definable.compl hX

lemma IsSmallDefinable.sdiff {n : ℕ} {X Y : Set (Fin n → ℝ)}
    (hX : IsSmallDefinable X) (hY : IsSmallDefinable Y) : IsSmallDefinable (X \ Y) :=
  Set.Definable.sdiff hX hY

lemma isSmallDefinable_biUnion_finset {n : ℕ} {ι : Type*} {f : ι → Set (Fin n → ℝ)}
    (hf : ∀ i, IsSmallDefinable (f i)) (s : Finset ι) : IsSmallDefinable (⋃ i ∈ s, f i) :=
  Set.definable_biUnion_finset hf s

lemma isSmallDefinable_biInter_finset {n : ℕ} {ι : Type*} {f : ι → Set (Fin n → ℝ)}
    (hf : ∀ i, IsSmallDefinable (f i)) (s : Finset ι) : IsSmallDefinable (⋂ i ∈ s, f i) :=
  Set.definable_biInter_finset hf s

lemma isSmallDefinable_iUnion_of_finite {n : ℕ} {ι : Type*} [Finite ι] {f : ι → Set (Fin n → ℝ)}
    (hf : ∀ i, IsSmallDefinable (f i)) : IsSmallDefinable (⋃ i, f i) :=
  Set.definable_iUnion_of_finite hf

lemma isSmallDefinable_iInter_of_finite {n : ℕ} {ι : Type*} [Finite ι] {f : ι → Set (Fin n → ℝ)}
    (hf : ∀ i, IsSmallDefinable (f i)) : IsSmallDefinable (⋂ i, f i) :=
  Set.definable_iInter_of_finite hf

lemma IsSmallDefinable.preimage_comp {n m : ℕ} (f : Fin n → Fin m) {X : Set (Fin n → ℝ)}
    (hX : IsSmallDefinable X) : IsSmallDefinable ((fun g : Fin m → ℝ ↦ g ∘ f) ⁻¹' X) :=
  Set.Definable.preimage_comp f hX

lemma IsSmallDefinable.image_comp {n m : ℕ} (f : Fin n → Fin m) {X : Set (Fin m → ℝ)}
    (hX : IsSmallDefinable X) : IsSmallDefinable ((fun g : Fin m → ℝ ↦ g ∘ f) '' X) :=
  Set.Definable.image_comp hX f

@[simp] lemma isLargeDefinable_empty {n : ℕ} : IsLargeDefinable (∅ : Set (Fin n → ℝ)) :=
  Set.definable_empty

@[simp] lemma isLargeDefinable_univ {n : ℕ} : IsLargeDefinable (Set.univ : Set (Fin n → ℝ)) :=
  Set.definable_univ

lemma IsLargeDefinable.union {n : ℕ} {X Y : Set (Fin n → ℝ)}
    (hX : IsLargeDefinable X) (hY : IsLargeDefinable Y) : IsLargeDefinable (X ∪ Y) :=
  Set.Definable.union hX hY

lemma IsLargeDefinable.inter {n : ℕ} {X Y : Set (Fin n → ℝ)}
    (hX : IsLargeDefinable X) (hY : IsLargeDefinable Y) : IsLargeDefinable (X ∩ Y) :=
  Set.Definable.inter hX hY

lemma IsLargeDefinable.compl {n : ℕ} {X : Set (Fin n → ℝ)} (hX : IsLargeDefinable X) :
    IsLargeDefinable Xᶜ := Set.Definable.compl hX

lemma IsLargeDefinable.sdiff {n : ℕ} {X Y : Set (Fin n → ℝ)}
    (hX : IsLargeDefinable X) (hY : IsLargeDefinable Y) : IsLargeDefinable (X \ Y) :=
  Set.Definable.sdiff hX hY

lemma isLargeDefinable_biUnion_finset {n : ℕ} {ι : Type*} {f : ι → Set (Fin n → ℝ)}
    (hf : ∀ i, IsLargeDefinable (f i)) (s : Finset ι) : IsLargeDefinable (⋃ i ∈ s, f i) :=
  Set.definable_biUnion_finset hf s

lemma isLargeDefinable_biInter_finset {n : ℕ} {ι : Type*} {f : ι → Set (Fin n → ℝ)}
    (hf : ∀ i, IsLargeDefinable (f i)) (s : Finset ι) : IsLargeDefinable (⋂ i ∈ s, f i) :=
  Set.definable_biInter_finset hf s

lemma isLargeDefinable_iUnion_of_finite {n : ℕ} {ι : Type*} [Finite ι] {f : ι → Set (Fin n → ℝ)}
    (hf : ∀ i, IsLargeDefinable (f i)) : IsLargeDefinable (⋃ i, f i) :=
  Set.definable_iUnion_of_finite hf

lemma isLargeDefinable_iInter_of_finite {n : ℕ} {ι : Type*} [Finite ι] {f : ι → Set (Fin n → ℝ)}
    (hf : ∀ i, IsLargeDefinable (f i)) : IsLargeDefinable (⋂ i, f i) :=
  Set.definable_iInter_of_finite hf

lemma IsLargeDefinable.preimage_comp {n m : ℕ} (f : Fin n → Fin m) {X : Set (Fin n → ℝ)}
    (hX : IsLargeDefinable X) : IsLargeDefinable ((fun g : Fin m → ℝ ↦ g ∘ f) ⁻¹' X) :=
  Set.Definable.preimage_comp f hX

lemma IsLargeDefinable.image_comp {n m : ℕ} (f : Fin n → Fin m) {X : Set (Fin m → ℝ)}
    (hX : IsLargeDefinable X) : IsLargeDefinable ((fun g : Fin m → ℝ ↦ g ∘ f) '' X) :=
  Set.Definable.image_comp hX f

@[simp] lemma isIntOrderDefinable_empty {n : ℕ} : IsIntOrderDefinable (∅ : Set (Fin n → ℤ)) :=
  Set.definable_empty

@[simp] lemma isIntOrderDefinable_univ {n : ℕ} :
    IsIntOrderDefinable (Set.univ : Set (Fin n → ℤ)) := Set.definable_univ

lemma IsIntOrderDefinable.union {n : ℕ} {X Y : Set (Fin n → ℤ)}
    (hX : IsIntOrderDefinable X) (hY : IsIntOrderDefinable Y) : IsIntOrderDefinable (X ∪ Y) :=
  Set.Definable.union hX hY

lemma IsIntOrderDefinable.inter {n : ℕ} {X Y : Set (Fin n → ℤ)}
    (hX : IsIntOrderDefinable X) (hY : IsIntOrderDefinable Y) : IsIntOrderDefinable (X ∩ Y) :=
  Set.Definable.inter hX hY

lemma IsIntOrderDefinable.compl {n : ℕ} {X : Set (Fin n → ℤ)} (hX : IsIntOrderDefinable X) :
    IsIntOrderDefinable Xᶜ := Set.Definable.compl hX

lemma IsIntOrderDefinable.sdiff {n : ℕ} {X Y : Set (Fin n → ℤ)}
    (hX : IsIntOrderDefinable X) (hY : IsIntOrderDefinable Y) : IsIntOrderDefinable (X \ Y) :=
  Set.Definable.sdiff hX hY

lemma isIntOrderDefinable_biUnion_finset {n : ℕ} {ι : Type*} {f : ι → Set (Fin n → ℤ)}
    (hf : ∀ i, IsIntOrderDefinable (f i)) (s : Finset ι) :
    IsIntOrderDefinable (⋃ i ∈ s, f i) :=
  Set.definable_biUnion_finset hf s

lemma isIntOrderDefinable_biInter_finset {n : ℕ} {ι : Type*} {f : ι → Set (Fin n → ℤ)}
    (hf : ∀ i, IsIntOrderDefinable (f i)) (s : Finset ι) :
    IsIntOrderDefinable (⋂ i ∈ s, f i) :=
  Set.definable_biInter_finset hf s

lemma isIntOrderDefinable_iUnion_of_finite {n : ℕ} {ι : Type*} [Finite ι] {f : ι → Set (Fin n → ℤ)}
    (hf : ∀ i, IsIntOrderDefinable (f i)) : IsIntOrderDefinable (⋃ i, f i) :=
  Set.definable_iUnion_of_finite hf

lemma isIntOrderDefinable_iInter_of_finite {n : ℕ} {ι : Type*} [Finite ι] {f : ι → Set (Fin n → ℤ)}
    (hf : ∀ i, IsIntOrderDefinable (f i)) : IsIntOrderDefinable (⋂ i, f i) :=
  Set.definable_iInter_of_finite hf

lemma IsIntOrderDefinable.preimage_comp {n m : ℕ} (f : Fin n → Fin m) {X : Set (Fin n → ℤ)}
    (hX : IsIntOrderDefinable X) : IsIntOrderDefinable ((fun g : Fin m → ℤ ↦ g ∘ f) ⁻¹' X) :=
  Set.Definable.preimage_comp f hX

lemma IsIntOrderDefinable.image_comp {n m : ℕ} (f : Fin n → Fin m) {X : Set (Fin m → ℤ)}
    (hX : IsIntOrderDefinable X) : IsIntOrderDefinable ((fun g : Fin m → ℤ ↦ g ∘ f) '' X) :=
  Set.Definable.image_comp hX f

@[simp] lemma isRelExpansionDefinable_empty {n m : ℕ} (X : Set (Fin n → ℝ)) :
    IsRelExpansionDefinable X (∅ : Set (Fin m → ℝ)) := by
  let _ : (relExpansionLang n).Structure ℝ := relExpansionStructure X
  exact Set.definable_empty

@[simp] lemma isRelExpansionDefinable_univ {n m : ℕ} (X : Set (Fin n → ℝ)) :
    IsRelExpansionDefinable X (Set.univ : Set (Fin m → ℝ)) := by
  let _ : (relExpansionLang n).Structure ℝ := relExpansionStructure X
  exact Set.definable_univ

lemma IsRelExpansionDefinable.union {n m : ℕ} {X : Set (Fin n → ℝ)} {Y Z : Set (Fin m → ℝ)}
    (hY : IsRelExpansionDefinable X Y) (hZ : IsRelExpansionDefinable X Z) :
    IsRelExpansionDefinable X (Y ∪ Z) := by
  let _ : (relExpansionLang n).Structure ℝ := relExpansionStructure X
  exact Set.Definable.union hY hZ

lemma IsRelExpansionDefinable.inter {n m : ℕ} {X : Set (Fin n → ℝ)} {Y Z : Set (Fin m → ℝ)}
    (hY : IsRelExpansionDefinable X Y) (hZ : IsRelExpansionDefinable X Z) :
    IsRelExpansionDefinable X (Y ∩ Z) := by
  let _ : (relExpansionLang n).Structure ℝ := relExpansionStructure X
  exact Set.Definable.inter hY hZ

lemma IsRelExpansionDefinable.compl {n m : ℕ} {X : Set (Fin n → ℝ)} {Y : Set (Fin m → ℝ)}
    (hY : IsRelExpansionDefinable X Y) : IsRelExpansionDefinable X Yᶜ := by
  let _ : (relExpansionLang n).Structure ℝ := relExpansionStructure X
  exact Set.Definable.compl hY

lemma IsRelExpansionDefinable.sdiff {n m : ℕ} {X : Set (Fin n → ℝ)} {Y Z : Set (Fin m → ℝ)}
    (hY : IsRelExpansionDefinable X Y) (hZ : IsRelExpansionDefinable X Z) :
    IsRelExpansionDefinable X (Y \ Z) := by
  let _ : (relExpansionLang n).Structure ℝ := relExpansionStructure X
  exact Set.Definable.sdiff hY hZ

lemma IsRelExpansionDefinable.preimage_comp {n m k : ℕ} {X : Set (Fin n → ℝ)}
    (f : Fin m → Fin k) {Y : Set (Fin m → ℝ)} (hY : IsRelExpansionDefinable X Y) :
    IsRelExpansionDefinable X ((fun g : Fin k → ℝ ↦ g ∘ f) ⁻¹' Y) := by
  let _ : (relExpansionLang n).Structure ℝ := relExpansionStructure X
  exact Set.Definable.preimage_comp f hY

lemma IsRelExpansionDefinable.image_comp {n m k : ℕ} {X : Set (Fin n → ℝ)}
    (f : Fin m → Fin k) {Y : Set (Fin k → ℝ)} (hY : IsRelExpansionDefinable X Y) :
    IsRelExpansionDefinable X ((fun g : Fin k → ℝ ↦ g ∘ f) '' Y) := by
  let _ : (relExpansionLang n).Structure ℝ := relExpansionStructure X
  exact Set.Definable.image_comp hY f

/-- Every $\langle \mathbb{R}, +, <, 1 \rangle$-definable relation is
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable. -/
lemma IsSmallDefinable.isLargeDefinable {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsSmallDefinable X) : IsLargeDefinable X :=
  hX.map_expansion smallToLargeLHom

/-- Every $\langle \mathbb{R}, +, <, 1 \rangle$-definable relation $Y \subseteq \mathbb{R}^m$ is
definable in $\langle \mathbb{R}, +, <, 1, X \rangle$ for any $X \subseteq \mathbb{R}^n$. -/
lemma IsSmallDefinable.isRelExpansionDefinable {n m : ℕ} (X : Set (Fin n → ℝ))
    {Y : Set (Fin m → ℝ)} (hY : IsSmallDefinable Y) : IsRelExpansionDefinable X Y := by
  let _ : (relExpansionLang n).Structure ℝ := relExpansionStructure X
  have _ : (smallToRelExpansionLHom n).IsExpansionOn ℝ := isExpansionOn_smallToRelExpansion X
  exact hY.map_expansion (smallToRelExpansionLHom n)

private def substFormulaInBounded {L : FirstOrder.Language} {α : Type*} {n k : ℕ}
    (ψ : L.Formula (Fin n)) (ts : Fin n → L.Term (α ⊕ Fin k)) : L.BoundedFormula α k :=
  ((ψ.subst ts).relabel id).castLE (Nat.add_zero k).le

private lemma realize_substFormulaInBounded {L : FirstOrder.Language} {M : Type*} [L.Structure M]
    {α : Type*} {n k : ℕ} (ψ : L.Formula (Fin n)) (ts : Fin n → L.Term (α ⊕ Fin k))
    (v : α → M) (xs : Fin k → M) :
    (substFormulaInBounded ψ ts).Realize v xs ↔
      ψ.Realize (fun i ↦ (ts i).realize (Sum.elim v xs)) := by
  rw [substFormulaInBounded, BoundedFormula.realize_castLE_of_eq (Nat.add_zero k),
    BoundedFormula.realize_relabel, BoundedFormula.realize_subst, Formula.Realize]
  refine iff_of_eq (congr (congr rfl ?_) (Subsingleton.elim _ _))
  funext i
  refine congr (congr rfl ?_) rfl
  funext x
  rcases x with a | j
  · rfl
  · simp [Fin.castAdd]

private def relExpansionTermToSmall {n : ℕ} {β : Type*} :
    (relExpansionLang n).Term β → smallLang.Term β
  | .var a => .var a
  | .func f ts => .func f (fun i ↦ relExpansionTermToSmall (ts i))

private lemma realize_relExpansionTermToSmall {L : FirstOrder.Language} [L.Structure ℝ]
    (ι : smallLang →ᴸ L) [ι.IsExpansionOn ℝ] {n : ℕ} (X : Set (Fin n → ℝ))
    {β : Type*} (t : (relExpansionLang n).Term β) (w : β → ℝ) :
    (ι.onTerm (relExpansionTermToSmall t)).realize w =
      @Term.realize (relExpansionLang n) ℝ (relExpansionStructure X) β w t := by
  rw [LHom.realize_onTerm]
  induction t with
  | var a => rfl
  | func f ts ih =>
    cases f with
    | one => rfl
    | add => exact congr (congr rfl (ih 0)) (ih 1)

private def substRelXAtom {L : FirstOrder.Language} (ι : smallLang →ᴸ L) {n : ℕ}
    (ψ : L.Formula (Fin n)) {α : Type*} {k l : ℕ}
    (R : RelExpansionRel n l) (ts : Fin l → (relExpansionLang n).Term (α ⊕ Fin k)) :
    L.BoundedFormula α k :=
  @RelExpansionRel.casesOn n
    (fun m _ ↦ (Fin m → (relExpansionLang n).Term (α ⊕ Fin k)) → L.BoundedFormula α k)
    l R
    (fun ts ↦
      (ι.onRelation OrderLtRel.lt).boundedFormula
        (fun i ↦ ι.onTerm (relExpansionTermToSmall (ts i))))
    (fun ts ↦
      substFormulaInBounded ψ (fun i ↦ ι.onTerm (relExpansionTermToSmall (ts i))))
    ts

private def substRelXBoundedFormula {L : FirstOrder.Language} (ι : smallLang →ᴸ L) {n : ℕ}
    (ψ : L.Formula (Fin n)) {α : Type*} :
    ∀ {k : ℕ}, (relExpansionLang n).BoundedFormula α k → L.BoundedFormula α k
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ =>
      .equal (ι.onTerm (relExpansionTermToSmall t₁)) (ι.onTerm (relExpansionTermToSmall t₂))
  | _, .rel R ts => substRelXAtom ι ψ R ts
  | _, .imp f₁ f₂ => (substRelXBoundedFormula ι ψ f₁).imp (substRelXBoundedFormula ι ψ f₂)
  | _, .all f => (substRelXBoundedFormula ι ψ f).all

private lemma realize_substRelXBoundedFormula {L : FirstOrder.Language} [L.Structure ℝ]
    (ι : smallLang →ᴸ L) [ι.IsExpansionOn ℝ] {n : ℕ} {X : Set (Fin n → ℝ)}
    (ψ : L.Formula (Fin n)) (hψ : X = Set.ofPred ψ.Realize) {α : Type*} {k : ℕ}
    (φ : (relExpansionLang n).BoundedFormula α k) (v : α → ℝ) (xs : Fin k → ℝ) :
    (substRelXBoundedFormula ι ψ φ).Realize v xs ↔
      @BoundedFormula.Realize (relExpansionLang n) ℝ (relExpansionStructure X) α k φ v xs := by
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    change (ι.onTerm (relExpansionTermToSmall t₁)).realize (Sum.elim v xs) =
        (ι.onTerm (relExpansionTermToSmall t₂)).realize (Sum.elim v xs) ↔ _
    rw [realize_relExpansionTermToSmall ι X t₁, realize_relExpansionTermToSmall ι X t₂]
    rfl
  | rel R ts =>
    cases R with
    | lt =>
      change Structure.RelMap (ι.onRelation OrderLtRel.lt) _ ↔ _
      rw [LHom.IsExpansionOn.map_onRelation]
      change (ι.onTerm (relExpansionTermToSmall (ts 0))).realize (Sum.elim v xs) <
          (ι.onTerm (relExpansionTermToSmall (ts 1))).realize (Sum.elim v xs) ↔ _
      rw [realize_relExpansionTermToSmall ι X (ts 0), realize_relExpansionTermToSmall ι X (ts 1)]
      rfl
    | relX =>
      change (substFormulaInBounded ψ _).Realize v xs ↔
        (fun i ↦ @Term.realize (relExpansionLang n) ℝ (relExpansionStructure X) _
          (Sum.elim v xs) (ts i)) ∈ X
      rw [realize_substFormulaInBounded]
      have hts : (fun i ↦ (ι.onTerm (relExpansionTermToSmall (ts i))).realize (Sum.elim v xs)) =
          (fun i ↦ @Term.realize (relExpansionLang n) ℝ (relExpansionStructure X) _
            (Sum.elim v xs) (ts i)) := by
        funext i
        exact realize_relExpansionTermToSmall ι X (ts i) (Sum.elim v xs)
      rw [hts, hψ, Set.mem_ofPred_eq]
  | imp f₁ f₂ ih₁ ih₂ => exact imp_congr (ih₁ xs) (ih₂ xs)
  | all f ih => exact forall_congr' fun a ↦ ih (Fin.snoc xs a)

/-- If $X \subseteq \mathbb{R}^n$ is $\langle \mathbb{R}, +, <, 1 \rangle$-definable and
$Y \subseteq \mathbb{R}^m$ is definable in $\langle \mathbb{R}, +, <, 1, X \rangle$, then $Y$ is
$\langle \mathbb{R}, +, <, 1 \rangle$-definable. -/
lemma IsRelExpansionDefinable.isSmallDefinable {n m : ℕ} {X : Set (Fin n → ℝ)}
    {Y : Set (Fin m → ℝ)} (hX : IsSmallDefinable X) (hY : IsRelExpansionDefinable X Y) :
    IsSmallDefinable Y := by
  let _ : (relExpansionLang n).Structure ℝ := relExpansionStructure X
  rw [isSmallDefinable_iff] at hX ⊢
  rw [isRelExpansionDefinable_iff] at hY
  rcases hX with ⟨ψ, hψ⟩
  rcases hY with ⟨φ, rfl⟩
  refine ⟨substRelXBoundedFormula (LHom.id smallLang) ψ φ, ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq]
  rw [← Formula.boundedFormula_realize_eq_realize φ v default,
    ← Formula.boundedFormula_realize_eq_realize _ v default]
  exact (realize_substRelXBoundedFormula (LHom.id smallLang) ψ hψ φ v default).symm

/-- If $X \subseteq \mathbb{R}^n$ is $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable and
$Y \subseteq \mathbb{R}^m$ is definable in $\langle \mathbb{R}, +, <, 1, X \rangle$, then $Y$ is
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable. -/
lemma IsRelExpansionDefinable.isLargeDefinable {n m : ℕ} {X : Set (Fin n → ℝ)}
    {Y : Set (Fin m → ℝ)} (hX : IsLargeDefinable X) (hY : IsRelExpansionDefinable X Y) :
    IsLargeDefinable Y := by
  let _ : (relExpansionLang n).Structure ℝ := relExpansionStructure X
  rw [isLargeDefinable_iff] at hX ⊢
  rw [isRelExpansionDefinable_iff] at hY
  rcases hX with ⟨ψ, hψ⟩
  rcases hY with ⟨φ, rfl⟩
  refine ⟨substRelXBoundedFormula smallToLargeLHom ψ φ, ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq]
  rw [← Formula.boundedFormula_realize_eq_realize φ v default,
    ← Formula.boundedFormula_realize_eq_realize _ v default]
  exact (realize_substRelXBoundedFormula smallToLargeLHom ψ hψ φ v default).symm

/-- Transitivity of parameter-free definability across relational expansions: if $Y$ is definable
in $\langle \mathbb{R}, +, <, 1, X \rangle$ and $Z$ is definable in
$\langle \mathbb{R}, +, <, 1, Y \rangle$, then $Z$ is definable in
$\langle \mathbb{R}, +, <, 1, X \rangle$. -/
lemma IsRelExpansionDefinable.trans {n m k : ℕ} {X : Set (Fin n → ℝ)}
    {Y : Set (Fin m → ℝ)} {Z : Set (Fin k → ℝ)}
    (hXY : IsRelExpansionDefinable X Y) (hYZ : IsRelExpansionDefinable Y Z) :
    IsRelExpansionDefinable X Z := by
  rw [isRelExpansionDefinable_iff] at hXY hYZ ⊢
  rcases hXY with ⟨ψ, hψ⟩
  rcases hYZ with ⟨φ, rfl⟩
  let _ : (relExpansionLang n).Structure ℝ := relExpansionStructure X
  have _ : (smallToRelExpansionLHom n).IsExpansionOn ℝ := isExpansionOn_smallToRelExpansion X
  refine ⟨substRelXBoundedFormula (smallToRelExpansionLHom n) ψ φ, ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq]
  rw [← @Formula.boundedFormula_realize_eq_realize (relExpansionLang m) ℝ
      (relExpansionStructure Y) _ φ v default,
    ← @Formula.boundedFormula_realize_eq_realize (relExpansionLang n) ℝ
      (relExpansionStructure X) _ _ v default]
  exact (@realize_substRelXBoundedFormula (relExpansionLang n) (relExpansionStructure X)
    (smallToRelExpansionLHom n) (isExpansionOn_smallToRelExpansion X)
    m Y ψ hψ _ 0 φ v default).symm

private def largeToRelExpOneLHom : largeLang →ᴸ relExpansionLang 1 where
  onFunction | _, f => f
  onRelation
    | _, .lt => .lt
    | _, .isInt => .relX

/-- If $\mathbb{Z}$ (`intRealSet`) is definable in $\langle \mathbb{R}, +, <, 1, X \rangle$, then
every $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable relation $Y \subseteq \mathbb{R}^m$
is definable in $\langle \mathbb{R}, +, <, 1, X \rangle$. -/
lemma isRelExpansionDefinable_of_isLargeDefinable_of_intRealSet {n m : ℕ}
    {X : Set (Fin n → ℝ)} {Y : Set (Fin m → ℝ)}
    (hZ : IsRelExpansionDefinable X intRealSet) (hY : IsLargeDefinable Y) :
    IsRelExpansionDefinable X Y := by
  have hZY : IsRelExpansionDefinable intRealSet Y := by
    let _ : (relExpansionLang 1).Structure ℝ := relExpansionStructure intRealSet
    have hexp : largeToRelExpOneLHom.IsExpansionOn ℝ :=
      ⟨fun f _ ↦ by cases f <;> rfl, fun R _ ↦ by cases R <;> rfl⟩
    exact hY.map_expansion largeToRelExpOneLHom
  exact hZ.trans hZY

/-- Syntactic translation of any `{+, <, 1, \mathcal{X}_n}`-sentence $\psi$ along a `largeLang`
formula $\varphi$ defining $X \subseteq \mathbb{R}^n$. -/
def substRelXSentenceToLarge {n : ℕ} (φ : largeLang.Formula (Fin n))
    (ψ : (relExpansionLang n).Sentence) : largeLang.Sentence :=
  substRelXBoundedFormula smallToLargeLHom φ ψ

/-- Semantic equivalence of `substRelXSentenceToLarge`: `ℝ ⊨ substRelXSentenceToLarge φ ψ` holds if
and only if $\langle \mathbb{R}, +, <, 1, X \rangle \models \psi$ for
$X = \{x \mid \varphi(x)\}$. -/
theorem realize_substRelXSentenceToLarge {n : ℕ} (φ : largeLang.Formula (Fin n))
    (ψ : (relExpansionLang n).Sentence) :
    (ℝ ⊨ substRelXSentenceToLarge φ ψ) ↔
      @Sentence.Realize (relExpansionLang n) ℝ
        (relExpansionStructure (Set.ofPred (φ.Realize (M := ℝ)))) ψ := by
  let X : Set (Fin n → ℝ) := Set.ofPred (φ.Realize (M := ℝ))
  let _ : (relExpansionLang n).Structure ℝ := relExpansionStructure X
  let v0 : Empty → ℝ := Empty.elim
  let xs0 : Fin 0 → ℝ := Fin.elim0
  have h1 : (ℝ ⊨ substRelXSentenceToLarge φ ψ) ↔
      (substRelXBoundedFormula smallToLargeLHom φ ψ).Realize v0 xs0 := by
    rw [substRelXSentenceToLarge, Sentence.Realize,
      ← Formula.boundedFormula_realize_eq_realize _ _ xs0]
    exact iff_of_eq (congr (congr rfl (Subsingleton.elim _ _)) rfl)
  have h2 : @Sentence.Realize (relExpansionLang n) ℝ (relExpansionStructure X) ψ ↔
      @BoundedFormula.Realize (relExpansionLang n) ℝ (relExpansionStructure X) _ 0 ψ v0 xs0 := by
    rw [Sentence.Realize, ← Formula.boundedFormula_realize_eq_realize ψ _ xs0]
    exact iff_of_eq (congr (congr rfl (Subsingleton.elim _ _)) rfl)
  rw [h1, h2]
  exact realize_substRelXBoundedFormula smallToLargeLHom φ rfl ψ v0 xs0

/-- If $X \subseteq \mathbb{R}^n$ is $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-definable, then
every sentence $\psi$ of $\{+, <, 1, \mathcal{X}_n\}$ translates to a sentence $\Gamma$ of
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$ that holds in $\mathbb{R}$ if and only if $\psi$
holds in $\langle \mathbb{R}, +, <, 1, X \rangle$. -/
theorem exists_largeLang_sentence_iff_relExpansion_sentence {n : ℕ} {X : Set (Fin n → ℝ)}
    (hX : IsLargeDefinable X) (ψ : (relExpansionLang n).Sentence) :
    ∃ Γ : largeLang.Sentence,
      (ℝ ⊨ Γ) ↔ @Sentence.Realize (relExpansionLang n) ℝ (relExpansionStructure X) ψ := by
  rw [isLargeDefinable_iff] at hX
  rcases hX with ⟨φ, rfl⟩
  exact ⟨substRelXSentenceToLarge φ ψ, realize_substRelXSentenceToLarge φ ψ⟩

/-! ### Equivalence of $\langle \mathbb{Z}, +, <, 1 \rangle$-Definability and
$\langle \mathbb{Z}, +, < \rangle$-Definability -/

private def smallTermToPure {α : Type*} :
    smallLang.Term α → pureAddOrderLang.Term (Unit ⊕ α)
  | .var a => .var (.inr a)
  | .func .one _ => .var (.inl ())
  | .func .add ts => .func .add (fun i ↦ smallTermToPure (ts i))

private lemma realize_smallTermToPure {M : Type*} [Add M] [One M] [LT M] {α : Type*}
    (t : smallLang.Term α) (v : α → M) :
    (smallTermToPure t).realize (Sum.elim (fun _ ↦ (1 : M)) v) = t.realize v := by
  induction t with
  | var a => rfl
  | func f ts ih =>
    cases f with
    | one => rfl
    | add => simp [smallTermToPure, Term.realize, ih]

private def smallBoundedToPure {α : Type*} {k : ℕ} (φ : smallLang.BoundedFormula α k) :
    pureAddOrderLang.BoundedFormula (Unit ⊕ α) k :=
  φ.mapTermRel (g := id)
    (fun k t ↦ (smallTermToPure t).relabel (Equiv.sumAssoc Unit α (Fin k)).symm)
    (fun _ R ↦ R)
    (fun _ ↦ id)

private lemma realize_smallBoundedToPure {M : Type*} [Add M] [One M] [LT M] {α : Type*} {k : ℕ}
    (φ : smallLang.BoundedFormula α k) (v : α → M) (xs : Fin k → M) :
    (smallBoundedToPure φ).Realize (Sum.elim (fun _ ↦ (1 : M)) v) xs ↔ φ.Realize v xs := by
  refine BoundedFormula.realize_mapTermRel_id (L := smallLang) (L' := pureAddOrderLang)
    (fun k t xs' ↦ ?_) (fun _ _ _ ↦ rfl)
  rw [Term.realize_relabel, ← realize_smallTermToPure t (Sum.elim v xs')]
  refine congr (congr rfl (funext fun x ↦ ?_)) rfl
  rcases x with a | (a | i) <;> rfl

private def isOnePureFormula : pureAddOrderLang.Formula Unit :=
  let u0 : pureAddOrderLang.Term (Unit ⊕ Fin 0) := .var (.inl ())
  let u1 : pureAddOrderLang.Term (Unit ⊕ Fin 1) := .var (.inl ())
  let w1 : pureAddOrderLang.Term (Unit ⊕ Fin 1) := .var (.inr 0)
  (Relations.boundedFormula₂ (L := pureAddOrderLang) OrderLtRel.lt u0
      (Functions.apply₂ (L := pureAddOrderLang) PureAddOrderFunc.add u0 u0)) ⊓
    (Relations.boundedFormula₂ (L := pureAddOrderLang) OrderLtRel.lt w1
        (Functions.apply₂ (L := pureAddOrderLang) PureAddOrderFunc.add w1 w1) ⟹
      ∼(Relations.boundedFormula₂ (L := pureAddOrderLang) OrderLtRel.lt w1 u1)).all

private lemma realize_isOnePureFormula (u : Unit → ℤ) :
    isOnePureFormula.Realize u ↔ u () = 1 := by
  rw [← Formula.boundedFormula_realize_eq_realize isOnePureFormula u default]
  simp only [isOnePureFormula, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, BoundedFormula.realize_rel₂,
    Term.realize_functions_apply₂, Term.realize_var, Sum.elim_inl, Sum.elim_inr,
    pureAddOrderLang_funMap_add, pureAddOrderLang_relMap_lt, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hsnoc : ∀ w : ℤ, (Fin.snoc (default : Fin 0 → ℤ) w : Fin 1 → ℤ) 0 = w :=
    fun w ↦ @Fin.snoc_last 0 (fun _ ↦ ℤ) w default
  simp only [hsnoc]
  constructor
  · rintro ⟨hpos, hmin⟩
    have h1 : ¬((1 : ℤ) < u ()) := hmin 1 (by omega)
    omega
  · intro hu
    rw [hu]
    refine ⟨by omega, fun w hw ↦ by omega⟩

/-- On $\mathbb{Z}$, parameter-free definability in $\{+, <, 1\}$ (`IsIntOrderDefinable`) is
equivalent to parameter-free definability in $\{+, <\}$ (`pureAddOrderLang`), since $1$ is the
unique smallest element satisfying $u < u + u$. -/
theorem isIntOrderDefinable_iff_definable_pureAddOrderLang {n : ℕ} {X : Set (Fin n → ℤ)} :
    IsIntOrderDefinable X ↔ (∅ : Set ℤ).Definable pureAddOrderLang X := by
  constructor
  · rw [isIntOrderDefinable_iff, Set.empty_definable_iff]
    rintro ⟨φ, rfl⟩
    let ψ : pureAddOrderLang.Formula (Fin n ⊕ Unit) :=
      (isOnePureFormula.relabel Sum.inr) ⊓
        (Formula.relabel (Equiv.sumComm Unit (Fin n)) (smallBoundedToPure φ))
    refine ⟨ψ.iExs Unit, ?_⟩
    ext v
    simp only [Set.mem_ofPred_eq, Formula.realize_iExs, ψ, Formula.realize_inf,
      Formula.realize_relabel, realize_isOnePureFormula]
    constructor
    · intro hv
      refine ⟨fun _ ↦ 1, rfl, ?_⟩
      have hre : Sum.elim v (fun _ : Unit ↦ (1 : ℤ)) ∘ Equiv.sumComm Unit (Fin n) =
          Sum.elim (fun _ : Unit ↦ (1 : ℤ)) v := by ext (u | i) <;> rfl
      rw [hre, ← Formula.boundedFormula_realize_eq_realize _ _ default,
        realize_smallBoundedToPure, Formula.boundedFormula_realize_eq_realize]
      exact hv
    · rintro ⟨u, hu, hφ⟩
      have hu' : u = fun _ ↦ (1 : ℤ) := funext fun () ↦ hu
      subst hu'
      have hre : Sum.elim v (fun _ : Unit ↦ (1 : ℤ)) ∘ Equiv.sumComm Unit (Fin n) =
          Sum.elim (fun _ : Unit ↦ (1 : ℤ)) v := by ext (u | i) <;> rfl
      rw [hre, ← Formula.boundedFormula_realize_eq_realize _ _ default,
        realize_smallBoundedToPure, Formula.boundedFormula_realize_eq_realize] at hφ
      exact hφ
  · intro h
    exact h.map_expansion pureToSmallLHom

/-! ### Equivalence of $\langle \mathbb{R}, +, <, 1, \mathbb{Z} \rangle$-Definability and
$\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$-Definability -/

/-- The pure mixed real-integer first-order language $\{+, <, \mathbb{Z}\}$ without a constant
symbol for $1$, matching the literal signature $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$ of
the paper. -/
abbrev pureLargeLang : FirstOrder.Language where
  Functions := PureAddOrderFunc
  Relations := LargeLangRel

/-- Inclusion homomorphism of first-order languages from `pureLargeLang` to `largeLang`. -/
@[expose] def pureLargeToLargeLHom : pureLargeLang →ᴸ largeLang where
  onFunction | _, .add => .add
  onRelation | _, R => R

/-- The canonical `pureLargeLang`-structure $\langle \mathbb{R}, +, <, \mathbb{Z} \rangle$ on
$\mathbb{R}$. -/
instance instPureLargeLangStructureReal : pureLargeLang.Structure ℝ where
  funMap | .add, v => v 0 + v 1
  RelMap
    | .lt, v => v 0 < v 1
    | .isInt, v => ∃ z : ℤ, v 0 = (z : ℝ)

@[simp]
lemma pureLargeLang_funMap_add (v : Fin 2 → ℝ) :
    Structure.funMap (L := pureLargeLang) PureAddOrderFunc.add v = v 0 + v 1 := rfl

@[simp]
lemma pureLargeLang_relMap_lt (v : Fin 2 → ℝ) :
    Structure.RelMap (L := pureLargeLang) LargeLangRel.lt v ↔ v 0 < v 1 := Iff.rfl

@[simp]
lemma pureLargeLang_relMap_isInt (v : Fin 1 → ℝ) :
    Structure.RelMap (L := pureLargeLang) LargeLangRel.isInt v ↔ ∃ z : ℤ, v 0 = (z : ℝ) := Iff.rfl

instance instIsExpansionOnPureLargeToLargeReal : pureLargeToLargeLHom.IsExpansionOn ℝ where
  map_onFunction f _ := by cases f; rfl
  map_onRelation R _ := by cases R <;> rfl

private def largeTermToPureLarge {α : Type*} :
    largeLang.Term α → pureLargeLang.Term (Unit ⊕ α)
  | .var a => .var (.inr a)
  | .func .one _ => .var (.inl ())
  | .func .add ts => .func .add (fun i ↦ largeTermToPureLarge (ts i))

private lemma realize_largeTermToPureLarge {α : Type*} (t : largeLang.Term α) (v : α → ℝ) :
    (largeTermToPureLarge t).realize (Sum.elim (fun _ ↦ (1 : ℝ)) v) = t.realize v := by
  induction t with
  | var a => rfl
  | func f ts ih =>
    cases f with
    | one => rfl
    | add => simp [largeTermToPureLarge, Term.realize, ih]

private def largeBoundedToPureLarge {α : Type*} {k : ℕ} (φ : largeLang.BoundedFormula α k) :
    pureLargeLang.BoundedFormula (Unit ⊕ α) k :=
  φ.mapTermRel (g := id)
    (fun k t ↦ (largeTermToPureLarge t).relabel (Equiv.sumAssoc Unit α (Fin k)).symm)
    (fun _ R ↦ R)
    (fun _ ↦ id)

private lemma realize_largeBoundedToPureLarge {α : Type*} {k : ℕ}
    (φ : largeLang.BoundedFormula α k) (v : α → ℝ) (xs : Fin k → ℝ) :
    (largeBoundedToPureLarge φ).Realize (Sum.elim (fun _ ↦ (1 : ℝ)) v) xs ↔ φ.Realize v xs := by
  refine BoundedFormula.realize_mapTermRel_id (L := largeLang) (L' := pureLargeLang)
    (fun k t xs' ↦ ?_) (fun _ R _ ↦ by cases R <;> rfl)
  rw [Term.realize_relabel, ← realize_largeTermToPureLarge t (Sum.elim v xs')]
  refine congr (congr rfl (funext fun x ↦ ?_)) rfl
  rcases x with a | (a | i) <;> rfl

private def isOnePureLargeFormula : pureLargeLang.Formula Unit :=
  let u0 : pureLargeLang.Term (Unit ⊕ Fin 0) := .var (.inl ())
  let u1 : pureLargeLang.Term (Unit ⊕ Fin 1) := .var (.inl ())
  let w1 : pureLargeLang.Term (Unit ⊕ Fin 1) := .var (.inr 0)
  (Relations.boundedFormula₁ (L := pureLargeLang) LargeLangRel.isInt u0 ⊓
    Relations.boundedFormula₂ (L := pureLargeLang) LargeLangRel.lt u0
      (Functions.apply₂ (L := pureLargeLang) PureAddOrderFunc.add u0 u0)) ⊓
    ((Relations.boundedFormula₁ (L := pureLargeLang) LargeLangRel.isInt w1 ⊓
        Relations.boundedFormula₂ (L := pureLargeLang) LargeLangRel.lt w1
          (Functions.apply₂ (L := pureLargeLang) PureAddOrderFunc.add w1 w1)) ⟹
      ∼(Relations.boundedFormula₂ (L := pureLargeLang) LargeLangRel.lt w1 u1)).all

private lemma realize_isOnePureLargeFormula (u : Unit → ℝ) :
    isOnePureLargeFormula.Realize u ↔ u () = 1 := by
  rw [← Formula.boundedFormula_realize_eq_realize isOnePureLargeFormula u default]
  simp only [isOnePureLargeFormula, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, BoundedFormula.realize_rel₁,
    BoundedFormula.realize_rel₂, Term.realize_functions_apply₂, Term.realize_var, Sum.elim_inl,
    Sum.elim_inr, pureLargeLang_funMap_add, pureLargeLang_relMap_lt, pureLargeLang_relMap_isInt,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hsnoc : ∀ w : ℝ, (Fin.snoc (default : Fin 0 → ℝ) w : Fin 1 → ℝ) 0 = w :=
    fun w ↦ @Fin.snoc_last 0 (fun _ ↦ ℝ) w default
  simp only [hsnoc]
  constructor
  · rintro ⟨⟨⟨z, hz⟩, hpos⟩, hmin⟩
    have hz_pos : 0 < z := by
      have : (0 : ℝ) < (z : ℝ) := by linarith
      exact_mod_cast this
    have hnot1 : ¬((1 : ℝ) < u ()) := hmin 1 ⟨⟨1, by norm_num⟩, by norm_num⟩
    have hz_le : z ≤ 1 := by
      have : (z : ℝ) ≤ (1 : ℝ) := by linarith
      exact_mod_cast this
    have hz1 : z = 1 := by omega
    simp [hz, hz1]
  · intro hu
    rw [hu]
    refine ⟨⟨⟨1, by norm_num⟩, by norm_num⟩, ?_⟩
    rintro w ⟨⟨k, rfl⟩, hkpos⟩
    have hk_pos : 0 < k := by
      have : (0 : ℝ) < (k : ℝ) := by linarith
      exact_mod_cast this
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
    linarith

/-- On $\mathbb{R}$, parameter-free definability in $\{+, <, 1, \mathbb{Z}\}$ (`IsLargeDefinable`)
is equivalent to parameter-free definability in $\{+, <, \mathbb{Z}\}$ (`pureLargeLang`), since $1$
is the unique smallest positive integer (satisfying $\mathbb{Z}(u) \land u < u + u$ and minimal
with this property). -/
theorem isLargeDefinable_iff_definable_pureLargeLang {n : ℕ} {X : Set (Fin n → ℝ)} :
    IsLargeDefinable X ↔ (∅ : Set ℝ).Definable pureLargeLang X := by
  constructor
  · rw [isLargeDefinable_iff, Set.empty_definable_iff]
    rintro ⟨φ, rfl⟩
    let ψ : pureLargeLang.Formula (Fin n ⊕ Unit) :=
      (isOnePureLargeFormula.relabel Sum.inr) ⊓
        (Formula.relabel (Equiv.sumComm Unit (Fin n)) (largeBoundedToPureLarge φ))
    refine ⟨ψ.iExs Unit, ?_⟩
    ext v
    simp only [Set.mem_ofPred_eq, Formula.realize_iExs, ψ, Formula.realize_inf,
      Formula.realize_relabel, realize_isOnePureLargeFormula]
    constructor
    · intro hv
      refine ⟨fun _ ↦ 1, rfl, ?_⟩
      have hre : Sum.elim v (fun _ : Unit ↦ (1 : ℝ)) ∘ Equiv.sumComm Unit (Fin n) =
          Sum.elim (fun _ : Unit ↦ (1 : ℝ)) v := by ext (u | i) <;> rfl
      rw [hre, ← Formula.boundedFormula_realize_eq_realize _ _ default,
        realize_largeBoundedToPureLarge, Formula.boundedFormula_realize_eq_realize]
      exact hv
    · rintro ⟨u, hu, hφ⟩
      have hu' : u = fun _ ↦ (1 : ℝ) := funext fun () ↦ hu
      subst hu'
      have hre : Sum.elim v (fun _ : Unit ↦ (1 : ℝ)) ∘ Equiv.sumComm Unit (Fin n) =
          Sum.elim (fun _ : Unit ↦ (1 : ℝ)) v := by ext (u | i) <;> rfl
      rw [hre, ← Formula.boundedFormula_realize_eq_realize _ _ default,
        realize_largeBoundedToPureLarge, Formula.boundedFormula_realize_eq_realize] at hφ
      exact hφ
  · intro h
    exact h.map_expansion pureLargeToLargeLHom

end Papers.arxiv_2002_04282
