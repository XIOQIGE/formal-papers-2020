module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ciarán Dunne, J. B. Wells, Fairouz
   Kamareddine, "Adding an Abstraction Barrier to ZF Set Theory", arXiv:2005.13954,
   https://arxiv.org/abs/2005.13954. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_13954.ZF
import Mathlib.Tactic.FinCases

/-!
# Zermelo-Fraenkel Set Theory with Ordered Pairs (ZFP)

This module formalizes Section 3 (`sec:zfp`, `sec:defin-axioms-zfp`) of Ciarán Dunne,
J. B. Wells, and Fairouz Kamareddine,
*Adding an Abstraction Barrier to ZF Set Theory* (`arXiv:2005.13954`).

## Main definitions

* `zfpS1ExtensionalityDesc` – `zfpS6FoundationDesc`: Set axioms **S1–S6** of Definition 3.1.
* `zfpP1PairEmptyDesc` – `zfpP5PairExtDesc`: Ordered-pair axioms **P1–P5** of Definition 3.1.
* `ZFP`: The first-order theory of ZFP in language `L_ZFP` (Definition 3.1).
* `zfpIsPair`, `zfpIsSet`, `zfpSubset`, `zfpEmpty`, `zfpPair`: Semantic notions in any `N ⊨ ZFP`.

## Main results

* `zfpPair_inj`, `not_zfpMem_zfpPair`, `zfpIsSet_of_mem`: Characteristic properties of primitive
  ordered pairs and the abstraction barrier separating sets from ordered pairs.
* `zfp_set_pair`, `zfp_specification`, `zfp_cart_prod`: **Lemma 3.2**
  (`lem:zfp-derived-properties`: Unordered/Set Pairing `set_pair`, Specification `spec`, and
  Cartesian Product Existence `cart_prod`), proved in every model `N ⊨ ZFP` (along with
  sentence-level counterparts).
* `zfpCartProdRawTerm_empty_undefined` and `zfpCartProdSetTerm_defined`: Formalization note on
  the empty Cartesian product definite description at L938–940 (`ι x` vs. `ι_Set x`).
-/

public section

namespace Papers.arxiv_2005_13954

open FirstOrder Language

/-! ### Helper Bounded Quantifiers for ZFP `DescFormula` -/

/-- Bounded universal membership quantifier `∀ b ∈ X : φ` in ZFP (`DescFormula`). -/
def zfpAllMem {n : ℕ} (X : DescTerm ZfpRel n)
    (φ : DescFormula ZfpRel (n + 1)) : DescFormula ZfpRel n :=
  DescFormula.all ((DescFormula.zfpMem (.var 0) X.shift).imp φ)

/-- Bounded existential membership quantifier `∃ b ∈ X : φ` in ZFP (`DescFormula`). -/
def zfpExMem {n : ℕ} (X : DescTerm ZfpRel n)
    (φ : DescFormula ZfpRel (n + 1)) : DescFormula ZfpRel n :=
  DescFormula.ex (DescFormula.and (DescFormula.zfpMem (.var 0) X.shift) φ)

@[simp]
theorem realize_zfpAllMem_var {M : Type*} [L_ZFP.Structure M] {n : ℕ} (i : Fin n)
    (φ : DescFormula ZfpRel (n + 1)) (v : Fin n → M) :
    (zfpAllMem (.var i) φ).Realize v ↔ ∀ x : M, zfpMem x (v i) → φ.Realize (Fin.cons x v) := by
  simp [zfpAllMem]

@[simp]
theorem realize_zfpExMem_var {M : Type*} [L_ZFP.Structure M] {n : ℕ} (i : Fin n)
    (φ : DescFormula ZfpRel (n + 1)) (v : Fin n → M) :
    (zfpExMem (.var i) φ).Realize v ↔ ∃ x : M, zfpMem x (v i) ∧ φ.Realize (Fin.cons x v) := by
  simp [zfpExMem]

/-! ### Definition 3.1: Axioms of ZFP (Section 3.1, L951–1012) -/

/-- **Definition 3.1, S1 (Set Extensionality, `set_ext`)**:
`∀_Set x, y : (∀ a : a ∈ x ↔ a ∈ y) → x = y`. -/
def zfpS1ExtensionalityDesc : DescFormula ZfpRel 0 :=
  zfpAllSetDesc (zfpAllSetDesc
    ((DescFormula.all (DescFormula.iff
      (DescFormula.zfpMem (.var 0) (.var 2))
      (DescFormula.zfpMem (.var 0) (.var 1)))).imp
      (DescFormula.eq (.var 1) (.var 0))))

/-- **Definition 3.1, S2 (Union, `union`)**:
`∀_Set x : ∃ y : ∀ a : a ∈ y ↔ (∃ z ∈ x : a ∈ z)`. -/
def zfpS2UnionDesc : DescFormula ZfpRel 0 :=
  zfpAllSetDesc (DescFormula.ex (DescFormula.all
    (DescFormula.iff
      (DescFormula.zfpMem (.var 0) (.var 1))
      (zfpExMem (.var 2) (DescFormula.zfpMem (.var 1) (.var 0))))))

/-- **Definition 3.1, S3 (Power Set, `power`)**:
`∀_Set x : ∃ y : ∀ z : z ∈ y ↔ z ⊆ x`. -/
def zfpS3PowerSetDesc : DescFormula ZfpRel 0 :=
  zfpAllSetDesc (DescFormula.ex (DescFormula.all
    (DescFormula.iff
      (DescFormula.zfpMem (.var 0) (.var 1))
      (zfpSubsetDesc (.var 0) (.var 2)))))

/-- **Definition 3.1, S4 (Infinity, `inf`)**:
`∃ y : (∃_Set z ∈ y : ∀ b : b ∉ z) ∧ (∀ x ∈ y : ∃ s ∈ y : ∀ c : c ∈ s ↔ (c ∈ x ∨ c = x))`. -/
def zfpS4InfinityDesc : DescFormula ZfpRel 0 :=
  DescFormula.ex (DescFormula.and
    (zfpExSetDesc (DescFormula.and
      (DescFormula.zfpMem (.var 0) (.var 1))
      (DescFormula.all (DescFormula.zfpNotMem (.var 0) (.var 1)))))
    (zfpAllMem (.var 0) (zfpExMem (.var 1) (DescFormula.all
      (DescFormula.iff
        (DescFormula.zfpMem (.var 0) (.var 1))
        (DescFormula.or
          (DescFormula.zfpMem (.var 0) (.var 2))
          (DescFormula.eq (.var 0) (.var 2))))))))

/-- **Definition 3.1, S5 (Replacement, `rep`)** for any formula `φ` with free variables
`![a, b, c₁, c₂]`:
`∀ c₁, c₂, x : (∀ a ∈ x : ∃! b : φ) → (∃_Set y : ∀ b : b ∈ y ↔ ∃ a ∈ x : φ)`. -/
def zfpS5ReplacementDesc (φ : DescFormula ZfpRel 4) : DescFormula ZfpRel 0 :=
  DescFormula.all (DescFormula.all (DescFormula.all
    ((zfpAllMem (.var 0) (DescFormula.exUnique (φ.map ![1, 0, 4, 3]))).imp
      (zfpExSetDesc (DescFormula.all
        (DescFormula.iff
          (DescFormula.zfpMem (.var 0) (.var 1))
          (zfpExMem (.var 2) (φ.map ![0, 1, 5, 4]))))))))

/-- **Definition 3.1, S6 (Foundation, `found`)**:
`∀_Set x : x = ∅ ∨ (∃ a ∈ x : ¬ ∃ b ∈ x : b π₁ a ∨ b π₂ a ∨ b ∈ a)`. -/
def zfpS6FoundationDesc : DescFormula ZfpRel 0 :=
  zfpAllSetDesc (DescFormula.or
    (DescFormula.eq (.var 0) zfpEmptyTerm)
    (zfpExMem (.var 0)
      (zfpExMem (.var 1)
        (DescFormula.or (DescFormula.zfpProj1 (.var 0) (.var 1))
          (DescFormula.or (DescFormula.zfpProj2 (.var 0) (.var 1))
            (DescFormula.zfpMem (.var 0) (.var 1))))).not))

/-- **Definition 3.1, P1 (Ordered Pair Emptiness, `ax:pair-empty`)**:
`∀_Pair p : ∀ a : a ∉ p`. -/
def zfpP1PairEmptyDesc : DescFormula ZfpRel 0 :=
  zfpAllPairDesc (DescFormula.all (DescFormula.zfpNotMem (.var 0) (.var 1)))

/-- **Definition 3.1, P2 (Ordered Pair Formation, `pair_form`)**:
`∀ a, b : ∃ p : a π₁ p ∧ b π₂ p`. -/
def zfpP2PairFormDesc : DescFormula ZfpRel 0 :=
  DescFormula.all (DescFormula.all (DescFormula.ex
    (DescFormula.and
      (DescFormula.zfpProj1 (.var 2) (.var 0))
      (DescFormula.zfpProj2 (.var 1) (.var 0)))))

/-- **Definition 3.1, P3 (Projection Both-Or-Neither, `proj_ex`)**:
`∀ p : (∃ a : a π₁ p) ↔ (∃ b : b π₂ p)`. -/
def zfpP3ProjBothOrNeitherDesc : DescFormula ZfpRel 0 :=
  DescFormula.all (DescFormula.iff
    (DescFormula.ex (DescFormula.zfpProj1 (.var 0) (.var 1)))
    (DescFormula.ex (DescFormula.zfpProj2 (.var 0) (.var 1))))

/-- **Definition 3.1, P4 (Projection Uniqueness, `ax:pair-uniq`)**:
`∀_Pair p : (∃! a : a π₁ p) ∧ (∃! b : b π₂ p)`. -/
def zfpP4ProjUniqueDesc : DescFormula ZfpRel 0 :=
  zfpAllPairDesc (DescFormula.and
    (DescFormula.exUnique (DescFormula.zfpProj1 (.var 0) (.var 1)))
    (DescFormula.exUnique (DescFormula.zfpProj2 (.var 0) (.var 1))))

/-- **Definition 3.1, P5 (Ordered Pair Extensionality, `pair_ext`)**:
`∀_Pair p, q : (∀ a : (a π₁ p ↔ a π₁ q) ∧ (a π₂ p ↔ a π₂ q)) → p = q`. -/
def zfpP5PairExtDesc : DescFormula ZfpRel 0 :=
  zfpAllPairDesc (zfpAllPairDesc
    ((DescFormula.all (DescFormula.and
      (DescFormula.iff
        (DescFormula.zfpProj1 (.var 0) (.var 2))
        (DescFormula.zfpProj1 (.var 0) (.var 1)))
      (DescFormula.iff
        (DescFormula.zfpProj2 (.var 0) (.var 2))
        (DescFormula.zfpProj2 (.var 0) (.var 1))))).imp
      (DescFormula.eq (.var 1) (.var 0))))

/-- **Definition 3.1**: The first-order theory `ZFP` in language `L_ZFP`, consisting of the
eliminated sentences of **S1–S4**, **S6**, **P1–P5**, and all instances of the 2-parameter
Replacement schema **S5**. -/
@[expose] noncomputable def ZFP : L_ZFP.Theory :=
  { elimSentence zfpS1ExtensionalityDesc,
    elimSentence zfpS2UnionDesc,
    elimSentence zfpS3PowerSetDesc,
    elimSentence zfpS4InfinityDesc,
    elimSentence zfpS6FoundationDesc,
    elimSentence zfpP1PairEmptyDesc,
    elimSentence zfpP2PairFormDesc,
    elimSentence zfpP3ProjBothOrNeitherDesc,
    elimSentence zfpP4ProjUniqueDesc,
    elimSentence zfpP5PairExtDesc } ∪
  Set.range (fun φ : DescFormula ZfpRel 4 ↦ elimSentence (zfpS5ReplacementDesc φ))

/-! ### Semantic Characterizations of ZFP Predicates and Axioms -/

section ZFPAxiomSemantics

variable {N : Type*} [L_ZFP.Structure N]

/-- Semantic predicate `Pair(q) := ∃ b, b π₁ q` in an `L_ZFP`-structure. -/
@[expose] def zfpIsPair (q : N) : Prop :=
  ∃ b : N, zfpProj1 b q

/-- Semantic predicate `Set(x) := ¬Pair(x)` in an `L_ZFP`-structure. -/
@[expose] def zfpIsSet (x : N) : Prop :=
  ¬ zfpIsPair x

/-- Semantic ZFP subset relation `x ⊆ y := Set(x) ∧ Set(y) ∧ ∀ c ∈ x, c ∈ y`. -/
@[expose] def zfpSubset (x y : N) : Prop :=
  zfpIsSet x ∧ zfpIsSet y ∧ ∀ c : N, zfpMem c x → zfpMem c y

theorem zfpIsPair_iff {q : N} : zfpIsPair q ↔ ∃ b : N, zfpProj1 b q :=
  Iff.rfl

theorem zfpIsSet_iff {x : N} : zfpIsSet x ↔ ¬ zfpIsPair x :=
  Iff.rfl

theorem zfpIsPair_of_not_isSet {x : N} (h : ¬ zfpIsSet x) : zfpIsPair x :=
  not_not.1 h

theorem zfpSubset_iff {x y : N} :
    zfpSubset x y ↔ zfpIsSet x ∧ zfpIsSet y ∧ ∀ c : N, zfpMem c x → zfpMem c y :=
  Iff.rfl

private theorem finCons_two' {n : ℕ} {α : Type*} (a b c : α) (v : Fin n → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c v)) : Fin (n + 3) → α) 2 = c :=
  rfl

private theorem finCons_three' {n : ℕ} {α : Type*} (a b c d : α) (v : Fin n → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d v))) : Fin (n + 4) → α) 3 = d :=
  rfl

theorem models_zfpS1 :
    zfpS1ExtensionalityDesc.Models N ↔
      ∀ x y : N, zfpIsSet x → zfpIsSet y →
        (∀ a : N, zfpMem a x ↔ zfpMem a y) → x = y := by
  simp only [DescFormula.models_eq, zfpS1ExtensionalityDesc, realize_zfpAllSetDesc,
    DescFormula.realize_imp, DescFormula.realize_all, DescFormula.realize_iff,
    DescFormula.realize_zfpMem_var, DescFormula.realize_eq_var, Fin.cons_zero, Fin.cons_one,
    finCons_two', zfpIsSet, zfpIsPair]
  exact ⟨fun h x y hx hy ↦ h x hx y hy, fun h x hx y hy ↦ h x y hx hy⟩

theorem models_zfpS2 :
    zfpS2UnionDesc.Models N ↔
      ∀ x : N, zfpIsSet x →
        ∃ y : N, ∀ a : N, zfpMem a y ↔ ∃ z : N, zfpMem z x ∧ zfpMem a z := by
  simp [DescFormula.models_eq, zfpS2UnionDesc, zfpIsSet, zfpIsPair, finCons_two']

theorem models_zfpS3 :
    zfpS3PowerSetDesc.Models N ↔
      ∀ x : N, zfpIsSet x →
        ∃ y : N, ∀ z : N, zfpMem z y ↔ zfpSubset z x := by
  simp [DescFormula.models_eq, zfpS3PowerSetDesc, zfpSubset, zfpIsSet, zfpIsPair, finCons_two']

theorem models_zfpS4 :
    zfpS4InfinityDesc.Models N ↔
      ∃ y : N, (∃ z : N, zfpIsSet z ∧ zfpMem z y ∧ ∀ b : N, ¬ zfpMem b z) ∧
        (∀ x : N, zfpMem x y → ∃ s : N, zfpMem s y ∧
          ∀ c : N, zfpMem c s ↔ zfpMem c x ∨ c = x) := by
  simp [DescFormula.models_eq, zfpS4InfinityDesc, zfpIsSet, zfpIsPair, finCons_two']

theorem models_zfpS5 (φ : DescFormula ZfpRel 4) :
    (zfpS5ReplacementDesc φ).Models N ↔
      ∀ c₁ c₂ x : N,
        (∀ a : N, zfpMem a x → ∃! b : N, φ.Realize ![a, b, c₁, c₂]) →
        ∃ y : N, zfpIsSet y ∧
          ∀ b : N, zfpMem b y ↔ ∃ a : N, zfpMem a x ∧ φ.Realize ![a, b, c₁, c₂] := by
  simp only [DescFormula.models_eq, zfpS5ReplacementDesc, DescFormula.realize_all,
    DescFormula.realize_imp, DescFormula.realize_exUnique, DescFormula.realize_iff,
    DescFormula.realize_zfpMem_var, realize_zfpAllMem_var, realize_zfpExSetDesc,
    realize_zfpExMem_var, DescFormula.realize_map, Fin.cons_zero, Fin.cons_one, finCons_two']
  refine forall_congr' fun c₁ ↦ forall_congr' fun c₂ ↦ forall_congr' fun x ↦ ?_
  have h1 : ∀ a b : N,
      (Fin.cons b (Fin.cons a (Fin.cons x (Fin.cons c₂ (Fin.cons c₁ Fin.elim0)))) ∘
        ![1, 0, 4, 3]) = ![a, b, c₁, c₂] := fun a b ↦ by
    funext i; fin_cases i <;> rfl
  have h2 : ∀ y b a : N,
      (Fin.cons a (Fin.cons b (Fin.cons y (Fin.cons x (Fin.cons c₂ (Fin.cons c₁ Fin.elim0))))) ∘
        ![0, 1, 5, 4]) = ![a, b, c₁, c₂] := fun y b a ↦ by
    funext i; fin_cases i <;> rfl
  simp_rw [h1, h2]
  rfl

theorem models_zfpS6 :
    zfpS6FoundationDesc.Models N ↔
      ∀ x : N, zfpIsSet x →
        (match evalTerm (zfpEmptyTerm (n := 1)) ![x] with
         | some e => x = e
         | none => False) ∨
        (∃ a : N, zfpMem a x ∧
          ¬ ∃ b : N, zfpMem b x ∧ (zfpProj1 b a ∨ zfpProj2 b a ∨ zfpMem b a)) := by
  simp only [DescFormula.models_eq, zfpS6FoundationDesc, realize_zfpAllSetDesc,
    DescFormula.realize_or, DescFormula.realize_eq, evalTerm_var, Fin.cons_zero,
    realize_zfpExMem_var, DescFormula.realize_not, DescFormula.realize_zfpProj1_var,
    DescFormula.realize_zfpProj2_var, DescFormula.realize_zfpMem_var, Fin.cons_one]
  refine forall_congr' fun x ↦ imp_congr_right fun _ ↦ or_congr_left ?_
  have hvec : Fin.cons x (Fin.elim0 : Fin 0 → N) = ![x] := by
    funext i; fin_cases i; rfl
  rw [hvec]
  cases evalTerm (zfpEmptyTerm (n := 1)) ![x] <;> rfl

theorem models_zfpP1 :
    zfpP1PairEmptyDesc.Models N ↔
      ∀ p : N, zfpIsPair p → ∀ a : N, ¬ zfpMem a p := by
  simp [DescFormula.models_eq, zfpP1PairEmptyDesc, zfpIsPair]

theorem models_zfpP2 :
    zfpP2PairFormDesc.Models N ↔
      ∀ a b : N, ∃ p : N, zfpProj1 a p ∧ zfpProj2 b p := by
  simp [DescFormula.models_eq, zfpP2PairFormDesc, finCons_two']

theorem models_zfpP3 :
    zfpP3ProjBothOrNeitherDesc.Models N ↔
      ∀ p : N, (∃ a : N, zfpProj1 a p) ↔ (∃ b : N, zfpProj2 b p) := by
  simp [DescFormula.models_eq, zfpP3ProjBothOrNeitherDesc]

theorem models_zfpP4 :
    zfpP4ProjUniqueDesc.Models N ↔
      ∀ p : N, zfpIsPair p →
        (∃! a : N, zfpProj1 a p) ∧ (∃! b : N, zfpProj2 b p) := by
  simp [DescFormula.models_eq, zfpP4ProjUniqueDesc, zfpIsPair]

theorem models_zfpP5 :
    zfpP5PairExtDesc.Models N ↔
      ∀ p q : N, zfpIsPair p → zfpIsPair q →
        (∀ a : N, (zfpProj1 a p ↔ zfpProj1 a q) ∧ (zfpProj2 a p ↔ zfpProj2 a q)) → p = q := by
  simp only [DescFormula.models_eq, zfpP5PairExtDesc, realize_zfpAllPairDesc,
    DescFormula.realize_imp, DescFormula.realize_all, DescFormula.realize_and,
    DescFormula.realize_iff, DescFormula.realize_zfpProj1_var, DescFormula.realize_zfpProj2_var,
    DescFormula.realize_eq_var, Fin.cons_zero, Fin.cons_one, finCons_two', zfpIsPair]
  exact ⟨fun h p q hp hq ↦ h p hp q hq, fun h p hp q hq ↦ h p q hp hq⟩

end ZFPAxiomSemantics

/-! ### Working Inside an Arbitrary Model `N ⊨ ZFP` -/

section ZFPModel

variable {N : Type*} [L_ZFP.Structure N] [hZFP : N ⊨ ZFP]

theorem zfp_ext {x y : N} (hx : zfpIsSet x) (hy : zfpIsSet y)
    (h : ∀ a : N, zfpMem a x ↔ zfpMem a y) : x = y := by
  have hax : N ⊨ elimSentence zfpS1ExtensionalityDesc :=
    Theory.realize_sentence_of_mem ZFP (Or.inl (by simp))
  exact models_zfpS1.1 ((models_elimSentence _).1 hax) x y hx hy h

theorem zfp_union_exists {x : N} (hx : zfpIsSet x) :
    ∃ y : N, ∀ a : N, zfpMem a y ↔ ∃ z : N, zfpMem z x ∧ zfpMem a z := by
  have hax : N ⊨ elimSentence zfpS2UnionDesc :=
    Theory.realize_sentence_of_mem ZFP (Or.inl (by simp))
  exact models_zfpS2.1 ((models_elimSentence _).1 hax) x hx

theorem zfp_powerset_exists {x : N} (hx : zfpIsSet x) :
    ∃ y : N, ∀ z : N, zfpMem z y ↔ zfpSubset z x := by
  have hax : N ⊨ elimSentence zfpS3PowerSetDesc :=
    Theory.realize_sentence_of_mem ZFP (Or.inl (by simp))
  exact models_zfpS3.1 ((models_elimSentence _).1 hax) x hx

theorem zfp_infinity_exists :
    ∃ y : N, (∃ z : N, zfpIsSet z ∧ zfpMem z y ∧ ∀ b : N, ¬ zfpMem b z) ∧
      (∀ x : N, zfpMem x y → ∃ s : N, zfpMem s y ∧
        ∀ c : N, zfpMem c s ↔ zfpMem c x ∨ c = x) := by
  have hax : N ⊨ elimSentence zfpS4InfinityDesc :=
    Theory.realize_sentence_of_mem ZFP (Or.inl (by simp))
  exact models_zfpS4.1 ((models_elimSentence _).1 hax)

theorem zfp_replacement_desc (φ : DescFormula ZfpRel 4) (c₁ c₂ x : N)
    (hfun : ∀ a : N, zfpMem a x → ∃! b : N, φ.Realize ![a, b, c₁, c₂]) :
    ∃ y : N, zfpIsSet y ∧
      ∀ b : N, zfpMem b y ↔ ∃ a : N, zfpMem a x ∧ φ.Realize ![a, b, c₁, c₂] := by
  have hax : N ⊨ elimSentence (zfpS5ReplacementDesc φ) :=
    Theory.realize_sentence_of_mem ZFP (Or.inr ⟨φ, rfl⟩)
  exact (models_zfpS5 φ).1 ((models_elimSentence _).1 hax) c₁ c₂ x hfun

theorem zfp_replacement_fo (φ : L_ZFP.Formula (Fin 4)) (c₁ c₂ x : N)
    (hfun : ∀ a : N, zfpMem a x → ∃! b : N, φ.Realize ![a, b, c₁, c₂]) :
    ∃ y : N, zfpIsSet y ∧
      ∀ b : N, zfpMem b y ↔ ∃ a : N, zfpMem a x ∧ φ.Realize ![a, b, c₁, c₂] := by
  have h := zfp_replacement_desc (ofFOFormula φ) c₁ c₂ x
    (by simpa [realize_ofFOFormula] using hfun)
  simpa [realize_ofFOFormula] using h

theorem zfp_pair_empty {p : N} (hp : zfpIsPair p) (a : N) : ¬ zfpMem a p := by
  have hax : N ⊨ elimSentence zfpP1PairEmptyDesc :=
    Theory.realize_sentence_of_mem ZFP (Or.inl (by simp))
  exact models_zfpP1.1 ((models_elimSentence _).1 hax) p hp a

theorem zfp_pair_form (a b : N) : ∃ p : N, zfpProj1 a p ∧ zfpProj2 b p := by
  have hax : N ⊨ elimSentence zfpP2PairFormDesc :=
    Theory.realize_sentence_of_mem ZFP (Or.inl (by simp))
  exact models_zfpP2.1 ((models_elimSentence _).1 hax) a b

theorem zfp_proj_both_or_neither (p : N) :
    (∃ a : N, zfpProj1 a p) ↔ (∃ b : N, zfpProj2 b p) := by
  have hax : N ⊨ elimSentence zfpP3ProjBothOrNeitherDesc :=
    Theory.realize_sentence_of_mem ZFP (Or.inl (by simp))
  exact models_zfpP3.1 ((models_elimSentence _).1 hax) p

theorem zfp_proj_unique {p : N} (hp : zfpIsPair p) :
    (∃! a : N, zfpProj1 a p) ∧ (∃! b : N, zfpProj2 b p) := by
  have hax : N ⊨ elimSentence zfpP4ProjUniqueDesc :=
    Theory.realize_sentence_of_mem ZFP (Or.inl (by simp))
  exact models_zfpP4.1 ((models_elimSentence _).1 hax) p hp

theorem zfp_pair_ext {p q : N} (hp : zfpIsPair p) (hq : zfpIsPair q)
    (h : ∀ a : N, (zfpProj1 a p ↔ zfpProj1 a q) ∧ (zfpProj2 a p ↔ zfpProj2 a q)) :
    p = q := by
  have hax : N ⊨ elimSentence zfpP5PairExtDesc :=
    Theory.realize_sentence_of_mem ZFP (Or.inl (by simp))
  exact models_zfpP5.1 ((models_elimSentence _).1 hax) p q hp hq h

/-- Any object in `N ⊨ ZFP` containing a set member must be a set (by **P1**). -/
theorem zfpIsSet_of_mem {a x : N} (h : zfpMem a x) : zfpIsSet x :=
  fun hp ↦ zfp_pair_empty hp a h

/-- Sets have neither first nor second projections (by definition and **P3**). -/
theorem not_zfpProj_of_isSet {x : N} (hx : zfpIsSet x) (a : N) :
    ¬ zfpProj1 a x ∧ ¬ zfpProj2 a x :=
  ⟨fun h1 ↦ hx ⟨a, h1⟩, fun h2 ↦ hx ((zfp_proj_both_or_neither x).2 ⟨a, h2⟩)⟩

/-- Empty set existence and uniqueness in `N ⊨ ZFP` (from **S4** and **S1**). -/
theorem zfp_empty_existsUnique :
    ∃! e : N, zfpIsSet e ∧ ∀ a : N, ¬ zfpMem a e := by
  obtain ⟨_, ⟨z, hzset, _, hzemp⟩, _⟩ := zfp_infinity_exists (N := N)
  refine ⟨z, ⟨hzset, hzemp⟩, fun y ⟨hyset, hyemp⟩ ↦ zfp_ext hyset hzset fun a ↦ ?_⟩
  simp [hyemp a, hzemp a]

/-- Any model of ZFP is nonempty (witnessed by the empty set). -/
theorem zfp_nonempty : Nonempty N :=
  let ⟨e, _⟩ := zfp_empty_existsUnique (N := N); ⟨e⟩

end ZFPModel

/-- The unique empty set `∅` in `N ⊨ ZFP`. -/
noncomputable def zfpEmpty (N : Type*) [L_ZFP.Structure N] [N ⊨ ZFP] : N :=
  (zfp_empty_existsUnique (N := N)).choose

section ZFPModelOps

variable {N : Type*} [L_ZFP.Structure N] [hZFP : N ⊨ ZFP]

theorem zfpIsSet_zfpEmpty : zfpIsSet (zfpEmpty N) :=
  (zfp_empty_existsUnique (N := N)).choose_spec.1.1

@[simp]
theorem not_zfpMem_zfpEmpty (a : N) : ¬ zfpMem a (zfpEmpty N) :=
  (zfp_empty_existsUnique (N := N)).choose_spec.1.2 a

theorem eq_zfpEmpty_of_isSet {x : N} (hx : zfpIsSet x) (hemp : ∀ a : N, ¬ zfpMem a x) :
    x = zfpEmpty N :=
  zfp_ext hx zfpIsSet_zfpEmpty fun a ↦ by simp [hemp a]

theorem evalTerm_zfpEmptyTerm {n : ℕ} (v : Fin n → N) :
    evalTerm (zfpEmptyTerm (n := n)) v = some (zfpEmpty N) :=
  evalTerm_zfpEmptyTerm_eq_some v zfpIsSet_zfpEmpty not_zfpMem_zfpEmpty
    (fun _ hy hno ↦ eq_zfpEmpty_of_isSet hy hno)

/-- Existence and uniqueness of the primitive ordered pair `(a, b)` in `N ⊨ ZFP`
(from **P2**, **P4**, **P5**). -/
theorem zfp_pair_existsUnique (a b : N) :
    ∃! p : N, zfpProj1 a p ∧ zfpProj2 b p := by
  obtain ⟨p, hp1, hp2⟩ := zfp_pair_form a b
  refine ⟨p, ⟨hp1, hp2⟩, fun q ⟨hq1, hq2⟩ ↦ ?_⟩
  have hp : zfpIsPair p := ⟨a, hp1⟩
  have hq : zfpIsPair q := ⟨a, hq1⟩
  obtain ⟨⟨_, _, hpu1⟩, ⟨_, _, hpu2⟩⟩ := zfp_proj_unique hp
  obtain ⟨⟨_, _, hqu1⟩, ⟨_, _, hqu2⟩⟩ := zfp_proj_unique hq
  refine zfp_pair_ext hq hp fun c ↦ ⟨?_, ?_⟩
  · constructor
    · intro hc; have : c = a := (hqu1 c hc).trans (hqu1 a hq1).symm; rwa [this]
    · intro hc; have : c = a := (hpu1 c hc).trans (hpu1 a hp1).symm; rwa [this]
  · constructor
    · intro hc; have : c = b := (hqu2 c hc).trans (hqu2 b hq2).symm; rwa [this]
    · intro hc; have : c = b := (hpu2 c hc).trans (hpu2 b hp2).symm; rwa [this]

/-- The unique primitive ordered pair `(a, b)` in `N ⊨ ZFP`. -/
noncomputable def zfpPair (a b : N) : N :=
  (zfp_pair_existsUnique a b).choose

theorem zfpProj1_zfpPair (a b : N) : zfpProj1 a (zfpPair a b) :=
  (zfp_pair_existsUnique a b).choose_spec.1.1

theorem zfpProj2_zfpPair (a b : N) : zfpProj2 b (zfpPair a b) :=
  (zfp_pair_existsUnique a b).choose_spec.1.2

theorem zfpIsPair_zfpPair (a b : N) : zfpIsPair (zfpPair a b) :=
  ⟨a, zfpProj1_zfpPair a b⟩

theorem eq_zfpPair_iff {a b p : N} :
    p = zfpPair a b ↔ zfpProj1 a p ∧ zfpProj2 b p := by
  constructor
  · rintro rfl; exact ⟨zfpProj1_zfpPair a b, zfpProj2_zfpPair a b⟩
  · intro h; exact (zfp_pair_existsUnique a b).choose_spec.2 p h

/-- Characteristic property of primitive ordered pairs in `N ⊨ ZFP`:
`(a, b) = (c, d) ↔ a = c ∧ b = d`. -/
theorem zfpPair_inj {a b c d : N} :
    zfpPair a b = zfpPair c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    obtain ⟨⟨_, _, hu1⟩, ⟨_, _, hu2⟩⟩ := zfp_proj_unique (zfpIsPair_zfpPair c d)
    have h1 : zfpProj1 a (zfpPair c d) := h ▸ zfpProj1_zfpPair a b
    have h2 : zfpProj2 b (zfpPair c d) := h ▸ zfpProj2_zfpPair a b
    exact ⟨(hu1 a h1).trans (hu1 c (zfpProj1_zfpPair c d)).symm,
      (hu2 b h2).trans (hu2 d (zfpProj2_zfpPair c d)).symm⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- **Abstraction barrier property**: in every model of ZFP, no object is a set member of any
primitive ordered pair (in particular `{a} ∉ (a, b)`, eliminating Kuratowski's accidental
theorem). -/
@[simp]
theorem not_zfpMem_zfpPair (x a b : N) : ¬ zfpMem x (zfpPair a b) :=
  zfp_pair_empty (zfpIsPair_zfpPair a b) x

/-- **Abstraction barrier property**: no set equals any primitive ordered pair. -/
theorem zfp_set_ne_pair {x a b : N} (hx : zfpIsSet x) : x ≠ zfpPair a b :=
  fun h ↦ hx (h ▸ zfpIsPair_zfpPair a b)

/-! ### Lemma 3.2 (`lem:zfp-derived-properties`, L1014–1035) -/

/-- **Lemma 3.2 (1) Unordered/Set Pairing (`set_pair`)**:
`∀ a, b : ∃ x : ∀ c : c ∈ x ↔ (c = a ∨ c = b)` holds in every model `N ⊨ ZFP`. -/
theorem zfp_set_pair (a b : N) :
    ∃ x : N, zfpIsSet x ∧ ∀ c : N, zfpMem c x ↔ c = a ∨ c = b := by
  let e : N := zfpEmpty N
  obtain ⟨p1, hp1⟩ := zfp_powerset_exists (N := N) zfpIsSet_zfpEmpty
  have he_p1 : zfpMem e p1 :=
    (hp1 e).2 ⟨zfpIsSet_zfpEmpty, zfpIsSet_zfpEmpty, fun _ h ↦ absurd h (not_zfpMem_zfpEmpty _)⟩
  have hp1_set : zfpIsSet p1 := zfpIsSet_of_mem he_p1
  obtain ⟨p2, hp2⟩ := zfp_powerset_exists hp1_set
  let isEmp : L_ZFP.Formula (Fin 4) := allF (zfpMemF 0 1).not
  let hasEl : L_ZFP.Formula (Fin 4) := exF (zfpMemF 0 1)
  let φ : L_ZFP.Formula (Fin 4) :=
    (isEmp ⊓ eqF 1 2) ⊔ (hasEl ⊓ eqF 1 3)
  have hφ : ∀ u v : N,
      φ.Realize ![u, v, a, b] ↔
        ((∀ w, ¬ zfpMem w u) ∧ v = a) ∨ ((∃ w, zfpMem w u) ∧ v = b) := by
    intro u v
    simp [φ, isEmp, hasEl]
  have hfun : ∀ u : N, zfpMem u p2 → ∃! v : N, φ.Realize ![u, v, a, b] := by
    intro u _
    by_cases he : ∀ w : N, ¬ zfpMem w u
    · refine ⟨a, (hφ u a).2 (Or.inl ⟨he, rfl⟩), fun v hv ↦ ?_⟩
      rcases (hφ u v).1 hv with ⟨_, rfl⟩ | ⟨⟨w, hw⟩, _⟩
      · rfl
      · exact absurd hw (he w)
    · push Not at he
      refine ⟨b, (hφ u b).2 (Or.inr ⟨he, rfl⟩), fun v hv ↦ ?_⟩
      rcases (hφ u v).1 hv with ⟨hno, _⟩ | ⟨_, rfl⟩
      · rcases he with ⟨w, hw⟩
        exact absurd hw (hno w)
      · rfl
  obtain ⟨y, hyset, hy⟩ := zfp_replacement_fo φ a b p2 hfun
  refine ⟨y, hyset, fun c ↦ ?_⟩
  rw [hy c]
  constructor
  · rintro ⟨u, _, hu⟩
    rcases (hφ u c).1 hu with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (hc | hc)
    · rw [hc]
      refine ⟨e, (hp2 e).2 ⟨zfpIsSet_zfpEmpty, hp1_set, fun _ h ↦ absurd h (not_zfpMem_zfpEmpty _)⟩,
        (hφ e a).2 (Or.inl ⟨not_zfpMem_zfpEmpty, rfl⟩)⟩
    · rw [hc]
      refine ⟨p1, (hp2 p1).2 ⟨hp1_set, hp1_set, fun _ h ↦ h⟩,
        (hφ p1 b).2 (Or.inr ⟨⟨e, he_p1⟩, rfl⟩)⟩

/-- **Lemma 3.2 (2) Specification (`spec`)**:
For every formula `φ` with free variable at most `a`,
`∀ x : ∃_Set y : ∀ a : a ∈ y ↔ (a ∈ x ∧ φ(a))` holds in every model `N ⊨ ZFP`
(in particular for all sets `x`). -/
theorem zfp_specification (φ : DescFormula ZfpRel 1) (x : N) :
    ∃ y : N, zfpIsSet y ∧ ∀ a : N, zfpMem a y ↔ zfpMem a x ∧ φ.Realize ![a] := by
  by_cases hex : ∃ a₀ : N, zfpMem a₀ x ∧ φ.Realize ![a₀]
  · obtain ⟨a₀, ha₀x, ha₀φ⟩ := hex
    let φF : L_ZFP.Formula (Fin 4) := (elimFormula φ).relabel ![0]
    let ψ : L_ZFP.Formula (Fin 4) :=
      (φF ⊓ eqF 1 0) ⊔ (φF.not ⊓ eqF 1 2)
    have hψ : ∀ a b : N,
        ψ.Realize ![a, b, a₀, a₀] ↔
          (φ.Realize ![a] ∧ b = a) ∨ (¬ φ.Realize ![a] ∧ b = a₀) := by
      intro a b
      have hφF : φF.Realize ![a, b, a₀, a₀] ↔ φ.Realize ![a] := by
        simp only [φF, Formula.realize_relabel, realize_elimFormula]
        have hv : (![a, b, a₀, a₀] ∘ ![0] : Fin 1 → N) = ![a] := by
          funext i; fin_cases i; rfl
        rw [hv]
      simp [ψ, hφF]
    have hfun : ∀ a : N, zfpMem a x → ∃! b : N, ψ.Realize ![a, b, a₀, a₀] := by
      intro a _
      by_cases h : φ.Realize ![a]
      · refine ⟨a, (hψ a a).2 (Or.inl ⟨h, rfl⟩), fun b hb ↦ ?_⟩
        rcases (hψ a b).1 hb with ⟨_, rfl⟩ | ⟨hn, _⟩
        · rfl
        · exact absurd h hn
      · refine ⟨a₀, (hψ a a₀).2 (Or.inr ⟨h, rfl⟩), fun b hb ↦ ?_⟩
        rcases (hψ a b).1 hb with ⟨hp, _⟩ | ⟨_, rfl⟩
        · exact absurd hp h
        · rfl
    obtain ⟨y, hyset, hy⟩ := zfp_replacement_fo ψ a₀ a₀ x hfun
    refine ⟨y, hyset, fun a ↦ ?_⟩
    rw [hy a]
    constructor
    · rintro ⟨u, hux, hu⟩
      rcases (hψ u a).1 hu with ⟨hφu, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨hux, hφu⟩
      · exact ⟨ha₀x, ha₀φ⟩
    · rintro ⟨hax, hφa⟩
      exact ⟨a, hax, (hψ a a).2 (Or.inl ⟨hφa, rfl⟩)⟩
  · refine ⟨zfpEmpty N, zfpIsSet_zfpEmpty, fun a ↦ ?_⟩
    simp only [not_zfpMem_zfpEmpty, false_iff]
    intro h
    exact hex ⟨a, h⟩

/-- **Lemma 3.2 (3) Cartesian Product Existence (`cart_prod`)**:
`∀ x, y : ∃_Set z : ∀ p : p ∈ z ↔ (∃ a ∈ x, b ∈ y : a π₁ p ∧ b π₂ p)` holds in every
model `N ⊨ ZFP` via nested Replacement and Union (not relying on any set representation of
ordered pairs). -/
theorem zfp_cart_prod (x y : N) :
    ∃ z : N, zfpIsSet z ∧ ∀ p : N,
      zfpMem p z ↔ ∃ a : N, zfpMem a x ∧ ∃ b : N, zfpMem b y ∧ zfpProj1 a p ∧ zfpProj2 b p := by
  -- Inner Replacement: for each `a`, form the slice `s_a = {(a, b) | b ∈ y}`.
  let innerF : L_ZFP.Formula (Fin 4) := zfpProj1F 2 1 ⊓ zfpProj2F 0 1
  have hslice : ∀ a : N, ∃! s : N, zfpIsSet s ∧
      ∀ p : N, zfpMem p s ↔ ∃ b : N, zfpMem b y ∧ zfpProj1 a p ∧ zfpProj2 b p := by
    intro a
    obtain ⟨s, hsset, hs⟩ := zfp_replacement_fo innerF a a y (fun b _ ↦ by
      simpa [innerF] using zfp_pair_existsUnique a b)
    refine ⟨s, ⟨hsset, fun p ↦ by simpa [innerF] using hs p⟩,
      fun s' ⟨hs'set, hs'⟩ ↦ zfp_ext hs'set hsset fun p ↦ ?_⟩
    rw [hs' p, hs p]
    simp [innerF]
  -- Outer Replacement: collect `F = {s_a | a ∈ x}`.
  let isSet1 : L_ZFP.Formula (Fin 4) := (exF (zfpProj1F 0 2)).not
  let sliceBody : L_ZFP.Formula (Fin 4) :=
    allF ((zfpMemF 0 2).iff
      (exF (zfpMemF 0 4 ⊓ zfpProj1F 2 1 ⊓ zfpProj2F 0 1)))
  let outerF : L_ZFP.Formula (Fin 4) := isSet1 ⊓ sliceBody
  have houter : ∀ a s : N,
      outerF.Realize ![a, s, y, y] ↔
        zfpIsSet s ∧ ∀ p : N, zfpMem p s ↔ ∃ b : N, zfpMem b y ∧ zfpProj1 a p ∧ zfpProj2 b p := by
    intro a s
    simp [outerF, isSet1, sliceBody, zfpIsSet, zfpIsPair, and_assoc]
  obtain ⟨F, hFset, hF⟩ := zfp_replacement_fo outerF y y x (fun a _ ↦ by
    simpa only [houter] using hslice a)
  obtain ⟨z₀, hz₀⟩ := zfp_union_exists hFset
  have hmem : ∀ p : N,
      zfpMem p z₀ ↔ ∃ a : N, zfpMem a x ∧ ∃ b : N, zfpMem b y ∧ zfpProj1 a p ∧ zfpProj2 b p := by
    intro p
    rw [hz₀ p]
    constructor
    · rintro ⟨s, hsF, hps⟩
      obtain ⟨a, hax, has⟩ := (hF s).1 hsF
      obtain ⟨_, hs⟩ := (houter a s).1 has
      obtain ⟨b, hby, hp1, hp2⟩ := (hs p).1 hps
      exact ⟨a, hax, b, hby, hp1, hp2⟩
    · rintro ⟨a, hax, b, hby, hp1, hp2⟩
      obtain ⟨s, ⟨hsset, hs⟩, _⟩ := hslice a
      exact ⟨s, (hF s).2 ⟨a, hax, (houter a s).2 ⟨hsset, hs⟩⟩, (hs p).2 ⟨b, hby, hp1, hp2⟩⟩
  by_cases hne : ∃ p : N, zfpMem p z₀
  · obtain ⟨p₀, hp₀⟩ := hne
    exact ⟨z₀, zfpIsSet_of_mem hp₀, hmem⟩
  · refine ⟨zfpEmpty N, zfpIsSet_zfpEmpty, fun p ↦ ?_⟩
    rw [← hmem p]
    simp only [not_zfpMem_zfpEmpty, false_iff]
    intro hp
    exact hne ⟨p, hp⟩

/-- Sentence-level **Lemma 3.2 (1)**: Unordered/Set Pairing holds in every `N ⊨ ZFP`. -/
theorem zfp_models_set_pair :
    (DescFormula.all (DescFormula.all (DescFormula.ex (DescFormula.all (DescFormula.iff
      (DescFormula.zfpMem (.var 0) (.var 1))
      (DescFormula.or (DescFormula.eq (.var 0) (.var 3))
        (DescFormula.eq (.var 0) (.var 2)))))))).Models N := by
  simp only [DescFormula.models_eq, DescFormula.realize_all, DescFormula.realize_ex,
    DescFormula.realize_iff, DescFormula.realize_zfpMem_var, DescFormula.realize_or,
    DescFormula.realize_eq_var, Fin.cons_zero, Fin.cons_one, finCons_two', finCons_three']
  intro a b
  obtain ⟨x, _, hx⟩ := zfp_set_pair (N := N) a b
  exact ⟨x, hx⟩

/-- Sentence-level **Lemma 3.2 (2)**: Specification holds in every `N ⊨ ZFP`. -/
theorem zfp_models_specification (φ : DescFormula ZfpRel 1) :
    (zfpAllSetDesc (zfpExSetDesc (DescFormula.all (DescFormula.iff
      (DescFormula.zfpMem (.var 0) (.var 1))
      (DescFormula.and (DescFormula.zfpMem (.var 0) (.var 2))
        (φ.map ![0])))))).Models N := by
  simp only [DescFormula.models_eq, realize_zfpAllSetDesc, realize_zfpExSetDesc,
    DescFormula.realize_all, DescFormula.realize_iff, DescFormula.realize_zfpMem_var,
    DescFormula.realize_and, DescFormula.realize_map, Fin.cons_zero, Fin.cons_one, finCons_two']
  intro x _
  obtain ⟨y, hyset, hy⟩ := zfp_specification (N := N) φ x
  refine ⟨y, hyset, fun a ↦ ?_⟩
  have hv : (Fin.cons a (Fin.cons y (Fin.cons x Fin.elim0)) ∘ ![0] : Fin 1 → N) = ![a] := by
    funext i; fin_cases i; rfl
  rw [hv]
  exact hy a

/-- Sentence-level **Lemma 3.2 (3)**: Cartesian Product Existence holds in every `N ⊨ ZFP`. -/
theorem zfp_models_cart_prod :
    (zfpAllSetDesc (zfpAllSetDesc (zfpExSetDesc (DescFormula.all (DescFormula.iff
      (DescFormula.zfpMem (.var 0) (.var 1))
      (zfpExMem (.var 3) (zfpExMem (.var 3)
        (DescFormula.and
          (DescFormula.zfpProj1 (.var 1) (.var 2))
          (DescFormula.zfpProj2 (.var 0) (.var 2)))))))))).Models N := by
  simp only [DescFormula.models_eq, realize_zfpAllSetDesc, realize_zfpExSetDesc,
    DescFormula.realize_all, DescFormula.realize_iff, DescFormula.realize_zfpMem_var,
    realize_zfpExMem_var, DescFormula.realize_and, DescFormula.realize_zfpProj1_var,
    DescFormula.realize_zfpProj2_var, Fin.cons_zero, Fin.cons_one, finCons_two', finCons_three']
  intro x _ y _
  exact zfp_cart_prod (N := N) x y

/-! ### Formalization Note on Empty Cartesian Product Definite Description (L938–943) -/

/-- **Formalization note witness (Section 3.1, L938–943)**:
In every model `N ⊨ ZFP`, the unrestricted definite description `zfpCartProdRawTerm ∅ ∅`
(using `ι x` rather than `ι_Set x`, as printed at L940) evaluates to `none` (`⊥`, undefined),
because both `∅` and the ordered pair `(∅, ∅)` have no set members (by **P1**). -/
theorem zfpCartProdRawTerm_empty_undefined :
    evalTerm (zfpCartProdRawTerm (zfpEmptyTerm (n := 0)) (zfpEmptyTerm (n := 0)))
      (Fin.elim0 : Fin 0 → N) = none := by
  refine evalTerm_zfpCartProdRawTerm_eq_none
    (x₁ := zfpEmpty N) (x₂ := zfpPair (zfpEmpty N) (zfpEmpty N))
    (zfp_set_ne_pair zfpIsSet_zfpEmpty) ?_ ?_
  · intro p
    simp only [not_zfpMem_zfpEmpty, evalTerm_zfpEmptyTerm, false_iff]
    rintro ⟨_, hc, _⟩
    exact hc
  · intro p
    simp only [not_zfpMem_zfpPair, evalTerm_zfpEmptyTerm, false_iff]
    rintro ⟨c, hc, _⟩
    exact not_zfpMem_zfpEmpty c hc

/-- **Repair for Section 3.1, L938–940**: restricting the outer definite description of Cartesian
product to sets (`ι_Set x`, `zfpCartProdSetTerm`) makes `∅ × ∅` uniquely defined and equal to `∅`
in every model `N ⊨ ZFP`. -/
theorem zfpCartProdSetTerm_empty_eq :
    evalTerm (zfpCartProdSetTerm (zfpEmptyTerm (n := 0)) (zfpEmptyTerm (n := 0)))
      (Fin.elim0 : Fin 0 → N) = some (zfpEmpty N) := by
  refine evalTerm_zfpCartProdSetTerm_eq_some zfpIsSet_zfpEmpty ?_ ?_
  · intro p
    simp only [not_zfpMem_zfpEmpty, evalTerm_zfpEmptyTerm, false_iff]
    rintro ⟨_, hc, _⟩
    exact hc
  · intro y hyset hy
    refine eq_zfpEmpty_of_isSet hyset fun p hp ↦ ?_
    have hmem := (hy p).1 hp
    rw [evalTerm_zfpEmptyTerm] at hmem
    rcases hmem with ⟨c, hc, _⟩
    exact not_zfpMem_zfpEmpty c hc

end ZFPModelOps

end Papers.arxiv_2005_13954

end
