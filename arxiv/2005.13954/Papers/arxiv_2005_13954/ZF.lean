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

public import Papers.arxiv_2005_13954.Syntax
import Mathlib.Tactic.FinCases

/-!
# Zermelo-Fraenkel Set Theory (ZF), Derived Axioms, and Kuratowski Pairs

This module formalizes Sections 2.2 and 2.3 (`sec:fol-zf`, `sec:ordered-pairs-zf`) of
Ciarán Dunne, J. B. Wells, and Fairouz Kamareddine,
*Adding an Abstraction Barrier to ZF Set Theory* (`arXiv:2005.13954`).

## Main definitions

* `ofBoundedFormula`, `ofFOFormula`: Embedding of Mathlib's `FirstOrder.Language.Formula`
  over `binRelLang R` into `DescFormula R`.
* `zfExtensionalityDesc`, `zfUnionDesc`, `zfPowerSetDesc`, `zfInfinityDesc`,
  `zfReplacementDesc`, `zfFoundationDesc`: Definition 2.1 axioms of ZF in definite-description
  syntax, and `ZF : L_ZF.Theory` as their eliminated first-order theory.
* Semantic set operations in any model `M ⊨ ZF`: `zfEmpty`, `zfSUnion`, `zfPowerset`,
  `zfUPair`, `zfSingleton`, `zfUnion`, `zfSucc`, `zfKPair`, `zfKProj1`, `zfKProj2`,
  `zfProd`, `zfSep`, and `zfReplaceN` ($n$-parameter Replacement via tuple packing).

## Main results

* `realize_ofFOFormula`: Semantic preservation of `ofFOFormula`.
* `zf_empty_exists`, `zf_pairing`, `zf_specification`: Lemma 2.2 (Empty Set, Pairing,
  and Specification derived from Definition 2.1 in every model `M ⊨ ZF`).
* `zfKPair_inj`, `zfKPair_proj_iff`, `zfProd_eq_nested_sUnion`: Section 2.3 Kuratowski ordered
  pair characterization and nested-Replacement Cartesian product identity.
* `zf_replacement_n`, `zf_specification_n`: Arbitrary $n$-parameter Replacement and
  Specification derived from ZF's 2-parameter Replacement schema.
-/

public section

namespace Papers.arxiv_2005_13954

open FirstOrder Language

/-! ### Embedding `FirstOrder.Language.Formula` into `DescFormula` -/

/-- Extracts the variable from a term in a relational language `binRelLang R`. -/
def binRelTermVar {R : Type} {α : Type*} : (binRelLang R).Term α → α
  | .var a => a
  | .func f _ => Empty.elim f

private theorem realize_binRelTermVar {R : Type} {α M : Type*} [(binRelLang R).Structure M]
    (t : (binRelLang R).Term α) (v : α → M) :
    t.realize v = v (binRelTermVar t) := by
  cases t with
  | var _ => rfl
  | func f _ => exact Empty.elim f

/-- Maps `Fin n ⊕ Fin m` into `Fin (m + n)` so that the innermost bound variable `Fin.last m`
becomes `0`, matching `DescFormula`'s de Bruijn convention. -/
def varOfSum {n m : ℕ} : Fin n ⊕ Fin m → Fin (m + n)
  | .inl i => Fin.natAdd m i
  | .inr j => Fin.castAdd n j.rev

private theorem addCases_varOfSum {n m : ℕ} {M : Type*} (v : Fin n → M) (xs : Fin m → M)
    (k : Fin n ⊕ Fin m) :
    Fin.addCases (motive := fun _ ↦ M) (fun j ↦ xs j.rev) v (varOfSum k) = Sum.elim v xs k := by
  cases k with
  | inl i => simp [varOfSum]
  | inr j => simp [varOfSum]

private theorem finCons_addCases_cast {n m : ℕ} {M : Type*} (v : Fin n → M) (xs : Fin m → M)
    (x : M) (p : Fin ((m + 1) + n)) :
    Fin.cons (α := fun _ ↦ M) x (Fin.addCases (motive := fun _ ↦ M) (fun j ↦ xs j.rev) v)
      (p.cast (Nat.succ_add m n)) =
      Fin.addCases (motive := fun _ ↦ M)
        (fun j : Fin (m + 1) ↦ Fin.snoc (α := fun _ ↦ M) xs x j.rev) v p := by
  refine Fin.addCases (m := m + 1) (n := n) ?_ ?_ p
  · intro j
    rw [Fin.addCases_left]
    refine Fin.cases ?_ ?_ j
    · have h0 : (Fin.castAdd n (0 : Fin (m + 1))).cast (Nat.succ_add m n) = 0 := by
        ext; simp
      rw [h0, Fin.cons_zero]
      have hrev : (0 : Fin (m + 1)).rev = Fin.last m := by ext; simp [Fin.rev]
      rw [hrev, Fin.snoc_last]
    · intro k
      have h1 : (Fin.castAdd n k.succ).cast (Nat.succ_add m n) = (Fin.castAdd n k).succ := by
        ext; simp
      rw [h1, Fin.cons_succ, Fin.addCases_left]
      have hrev : k.succ.rev = k.rev.castSucc := by
        ext
        simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
        omega
      rw [hrev, Fin.snoc_castSucc]
  · intro i
    rw [Fin.addCases_right]
    have h2 : (Fin.natAdd (m + 1) i).cast (Nat.succ_add m n) = (Fin.natAdd m i).succ := by
      ext
      simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ]
      omega
    rw [h2, Fin.cons_succ, Fin.addCases_right]

/-- Translates a `FirstOrder.Language.BoundedFormula` in `binRelLang R` to an equivalent
`DescFormula R`. -/
def ofBoundedFormula {R : Type} {n : ℕ} :
    ∀ {m : ℕ}, (binRelLang R).BoundedFormula (Fin n) m → DescFormula R (m + n)
  | _, .falsum => (DescFormula.all (DescFormula.eq (.var 0) (.var 0))).not
  | _, .equal t₁ t₂ =>
      DescFormula.eq (.var (varOfSum (binRelTermVar t₁))) (.var (varOfSum (binRelTermVar t₂)))
  | _, .rel (l := l) r ts =>
      match l, r, ts with
      | 2, r, ts =>
          .atom (.rel r) (.var (varOfSum (binRelTermVar (ts 0))))
            (.var (varOfSum (binRelTermVar (ts 1))))
      | 0, r, _ => Empty.elim r
      | 1, r, _ => Empty.elim r
      | _ + 3, r, _ => Empty.elim r
  | _, .imp φ ψ => .imp (ofBoundedFormula φ) (ofBoundedFormula ψ)
  | m, .all φ => .all ((ofBoundedFormula φ).map (Fin.cast (Nat.succ_add m n)))

/-- Translates a `FirstOrder.Language.Formula` over `binRelLang R` into `DescFormula R`. -/
def ofFOFormula {R : Type} {n : ℕ} (φ : (binRelLang R).Formula (Fin n)) : DescFormula R n :=
  (ofBoundedFormula φ).map (fun i ↦ i.cast (Nat.zero_add n))

private theorem realize_ofBoundedFormula {R : Type} {M : Type*} [(binRelLang R).Structure M]
    {n m : ℕ} (φ : (binRelLang R).BoundedFormula (Fin n) m)
    (v : Fin n → M) (xs : Fin m → M) :
    (ofBoundedFormula φ).Realize
      (Fin.addCases (motive := fun _ ↦ M) (fun j ↦ xs j.rev) v) ↔ φ.Realize v xs := by
  induction φ with
  | falsum =>
      simp [ofBoundedFormula, BoundedFormula.Realize]
  | equal t₁ t₂ =>
      simp only [ofBoundedFormula, DescFormula.realize_eq_var, BoundedFormula.Realize,
        realize_binRelTermVar, addCases_varOfSum]
  | @rel m' l r ts =>
      match l, r, ts with
      | 2, r, ts =>
          simp only [ofBoundedFormula, DescFormula.realize_atom, evalTerm_var,
            BoundedFormula.Realize, addCases_varOfSum]
          have hvec : (fun i : Fin 2 ↦ (ts i).realize (Sum.elim v xs)) =
              ![Sum.elim v xs (binRelTermVar (ts 0)), Sum.elim v xs (binRelTermVar (ts 1))] := by
            funext i
            fin_cases i <;> simp [realize_binRelTermVar]
          rw [hvec]
          exact (evalDescPred_rel (R := R) (r : R) _ _).trans
            (binRel_eq_relMap (R := R) (r : R) _ _)
      | 0, r, _ => exact Empty.elim r
      | 1, r, _ => exact Empty.elim r
      | _ + 3, r, _ => exact Empty.elim r
  | imp φ ψ ihφ ihψ =>
      simp only [ofBoundedFormula, DescFormula.realize_imp, BoundedFormula.Realize]
      rw [ihφ, ihψ]
  | @all m' φ ih =>
      simp only [ofBoundedFormula, DescFormula.realize_all, DescFormula.realize_map,
        BoundedFormula.Realize]
      refine forall_congr' fun x ↦ ?_
      have hfn : (Fin.cons x (Fin.addCases (motive := fun _ ↦ M) (fun j ↦ xs j.rev) v) ∘
          Fin.cast (Nat.succ_add m' n)) =
          Fin.addCases (motive := fun _ ↦ M)
            (fun j : Fin (m' + 1) ↦ Fin.snoc (α := fun _ ↦ M) xs x j.rev) v := by
        funext p
        exact finCons_addCases_cast v xs x p
      rw [hfn]
      exact ih (Fin.snoc (α := fun _ ↦ M) xs x)

/-- Semantic preservation of `ofFOFormula`: every `FirstOrder.Language.Formula` over `binRelLang R`
has the exact same meaning when embedded into `DescFormula R`. -/
@[simp]
theorem realize_ofFOFormula {R : Type} {M : Type*} [(binRelLang R).Structure M]
    {n : ℕ} (φ : (binRelLang R).Formula (Fin n)) (v : Fin n → M) :
    (ofFOFormula φ).Realize v ↔ φ.Realize v := by
  rw [ofFOFormula, DescFormula.realize_map]
  have h := realize_ofBoundedFormula φ v default
  rw [Formula.Realize]
  have hv : (v ∘ fun i : Fin (0 + n) ↦ i.cast (Nat.zero_add n)) =
      Fin.addCases (motive := fun _ ↦ M) (fun j : Fin 0 ↦ (default : Fin 0 → M) j.rev) v := by
    funext i
    refine Fin.addCases (m := 0) (n := n) (fun j ↦ j.elim0) (fun k ↦ ?_) i
    rw [Fin.addCases_right]
    exact congrArg v (by ext; simp)
  rwa [hv]

/-! ### Definition 2.1: Axioms of ZF (Section 2.2, L722–748) -/

/-- **Definition 2.1 (1) Extensionality**:
`∀ x, y : (∀ a : a ∈ x ↔ a ∈ y) → x = y`. -/
def zfExtensionalityDesc : DescFormula Unit 0 :=
  DescFormula.all (DescFormula.all
    ((DescFormula.all (DescFormula.iff (DescFormula.zfMem (.var 0) (.var 2))
      (DescFormula.zfMem (.var 0) (.var 1)))).imp
      (DescFormula.eq (.var 1) (.var 0))))

/-- **Definition 2.1 (2) Union**:
`∀ x : ∃ y : ∀ a : a ∈ y ↔ (∃ z ∈ x : a ∈ z)`. -/
def zfUnionDesc : DescFormula Unit 0 :=
  DescFormula.all (DescFormula.ex (DescFormula.all
    (DescFormula.iff
      (DescFormula.zfMem (.var 0) (.var 1))
      (zfExMem (.var 2) (DescFormula.zfMem (.var 1) (.var 0))))))

/-- **Definition 2.1 (3) Power Set**:
`∀ x : ∃ y : ∀ z : z ∈ y ↔ z ⊆ x`. -/
def zfPowerSetDesc : DescFormula Unit 0 :=
  DescFormula.all (DescFormula.ex (DescFormula.all
    (DescFormula.iff
      (DescFormula.zfMem (.var 0) (.var 1))
      (zfSubsetDesc (.var 0) (.var 2)))))

/-- **Definition 2.1 (4) Infinity (ugly version)**:
`∃ y : (∃ z ∈ y : ∀ b : b ∉ z) ∧ (∀ x ∈ y : ∃ s ∈ y : ∀ c : c ∈ s ↔ (c ∈ x ∨ c = x))`. -/
def zfInfinityDesc : DescFormula Unit 0 :=
  DescFormula.ex (DescFormula.and
    (zfExMem (.var 0) (DescFormula.all (DescFormula.zfNotMem (.var 0) (.var 1))))
    (zfAllMem (.var 0) (zfExMem (.var 1) (DescFormula.all
      (DescFormula.iff
        (DescFormula.zfMem (.var 0) (.var 1))
        (DescFormula.or
          (DescFormula.zfMem (.var 0) (.var 2))
          (DescFormula.eq (.var 0) (.var 2))))))))

/-- **Definition 2.1 (5) Replacement** for any formula `φ` with free variables `![a, b, c₁, c₂]`:
`∀ c₁, c₂, x : (∀ a ∈ x : ∃! b : φ) → (∃ y : ∀ b : b ∈ y ↔ ∃ a ∈ x : φ)`. -/
def zfReplacementDesc (φ : DescFormula Unit 4) : DescFormula Unit 0 :=
  DescFormula.all (DescFormula.all (DescFormula.all
    ((zfAllMem (.var 0) (DescFormula.exUnique (φ.map ![1, 0, 4, 3]))).imp
      (DescFormula.ex (DescFormula.all
        (DescFormula.iff
          (DescFormula.zfMem (.var 0) (.var 1))
          (zfExMem (.var 2) (φ.map ![0, 1, 5, 4]))))))))

/-- **Definition 2.1 (6) Foundation**:
`∀ x : x = ∅ ∨ (∃ y ∈ x : ¬ ∃ b ∈ x : b ∈ y)`. -/
def zfFoundationDesc : DescFormula Unit 0 :=
  DescFormula.all (DescFormula.or
    (DescFormula.eq (.var 0) zfEmptyTerm)
    (zfExMem (.var 0)
      (zfExMem (.var 1) (DescFormula.zfMem (.var 0) (.var 1))).not))

/-- **Definition 2.1**: The first-order theory `ZF` in language `L_ZF`, consisting of the
eliminated sentences of Extensionality, Union, Power Set, Infinity, Foundation, and all
instances of the 2-parameter Replacement schema. -/
@[expose] noncomputable def ZF : L_ZF.Theory :=
  { elimSentence zfExtensionalityDesc,
    elimSentence zfUnionDesc,
    elimSentence zfPowerSetDesc,
    elimSentence zfInfinityDesc,
    elimSentence zfFoundationDesc } ∪
  Set.range (fun φ : DescFormula Unit 4 ↦ elimSentence (zfReplacementDesc φ))

/-! ### Semantic Characterizations of the ZF Axioms -/

section ZFAxiomSemantics

variable {M : Type*} [L_ZF.Structure M]

/-- Subset relation `x ⊆ y` inside an `L_ZF`-structure `M`. -/
@[expose] def zfSubset (x y : M) : Prop :=
  ∀ a : M, zfMem a x → zfMem a y

theorem zfSubset_iff {x y : M} : zfSubset x y ↔ ∀ a : M, zfMem a x → zfMem a y :=
  Iff.rfl

private theorem finCons_two {n : ℕ} {α : Type*} (a b c : α) (v : Fin n → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c v)) : Fin (n + 3) → α) 2 = c :=
  rfl

private theorem finCons_three {n : ℕ} {α : Type*} (a b c d : α) (v : Fin n → α) :
    (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d v))) : Fin (n + 4) → α) 3 = d :=
  rfl

theorem models_zfExtensionality :
    zfExtensionalityDesc.Models M ↔
      ∀ x y : M, (∀ a : M, zfMem a x ↔ zfMem a y) → x = y := by
  simp [DescFormula.models_eq, zfExtensionalityDesc, finCons_two]

theorem models_zfUnion :
    zfUnionDesc.Models M ↔
      ∀ x : M, ∃ y : M, ∀ a : M, zfMem a y ↔ ∃ z : M, zfMem z x ∧ zfMem a z := by
  simp [DescFormula.models_eq, zfUnionDesc, finCons_two]

theorem models_zfPowerSet :
    zfPowerSetDesc.Models M ↔
      ∀ x : M, ∃ y : M, ∀ z : M, zfMem z y ↔ zfSubset z x := by
  simp [DescFormula.models_eq, zfPowerSetDesc, zfSubset, finCons_two]

theorem models_zfInfinity :
    zfInfinityDesc.Models M ↔
      ∃ y : M, (∃ z : M, zfMem z y ∧ ∀ b : M, ¬ zfMem b z) ∧
        (∀ x : M, zfMem x y → ∃ s : M, zfMem s y ∧
          ∀ c : M, zfMem c s ↔ zfMem c x ∨ c = x) := by
  simp [DescFormula.models_eq, zfInfinityDesc, finCons_two]

theorem models_zfReplacement (φ : DescFormula Unit 4) :
    (zfReplacementDesc φ).Models M ↔
      ∀ c₁ c₂ x : M,
        (∀ a : M, zfMem a x → ∃! b : M, φ.Realize ![a, b, c₁, c₂]) →
        ∃ y : M, ∀ b : M, zfMem b y ↔ ∃ a : M, zfMem a x ∧ φ.Realize ![a, b, c₁, c₂] := by
  simp only [DescFormula.models_eq, zfReplacementDesc, DescFormula.realize_all,
    DescFormula.realize_imp, DescFormula.realize_ex, DescFormula.realize_exUnique,
    DescFormula.realize_iff, DescFormula.realize_zfMem_var,
    realize_zfAllMem_var, realize_zfExMem_var, DescFormula.realize_map,
    Fin.cons_zero, Fin.cons_one, finCons_two]
  refine forall_congr' fun c₁ ↦ forall_congr' fun c₂ ↦ forall_congr' fun x ↦ ?_
  have h1 : ∀ a b : M,
      (Fin.cons b (Fin.cons a (Fin.cons x (Fin.cons c₂ (Fin.cons c₁ Fin.elim0)))) ∘
        ![1, 0, 4, 3]) = ![a, b, c₁, c₂] := fun a b ↦ by
    funext i; fin_cases i <;> rfl
  have h2 : ∀ y b a : M,
      (Fin.cons a (Fin.cons b (Fin.cons y (Fin.cons x (Fin.cons c₂ (Fin.cons c₁ Fin.elim0))))) ∘
        ![0, 1, 5, 4]) = ![a, b, c₁, c₂] := fun y b a ↦ by
    funext i; fin_cases i <;> rfl
  simp_rw [h1, h2]

theorem models_zfFoundation :
    zfFoundationDesc.Models M ↔
      ∀ x : M,
        (match evalTerm (zfEmptyTerm (n := 1)) ![x] with
         | some e => x = e
         | none => False) ∨
        (∃ y : M, zfMem y x ∧ ¬ ∃ b : M, zfMem b x ∧ zfMem b y) := by
  simp only [DescFormula.models_eq, zfFoundationDesc, DescFormula.realize_all,
    DescFormula.realize_or, DescFormula.realize_eq, evalTerm_var, Fin.cons_zero,
    realize_zfExMem_var, DescFormula.realize_not, DescFormula.realize_zfMem_var, Fin.cons_one]
  refine forall_congr' fun x ↦ or_congr_left ?_
  have hvec : Fin.cons x (Fin.elim0 : Fin 0 → M) = ![x] := by
    funext i; fin_cases i; rfl
  rw [hvec]
  cases evalTerm (zfEmptyTerm (n := 1)) ![x] <;> rfl

end ZFAxiomSemantics

/-! ### Working Inside an Arbitrary Model `M ⊨ ZF` -/

section ZFModel

variable {M : Type*} [L_ZF.Structure M] [hZF : M ⊨ ZF]

theorem zf_ext {x y : M} (h : ∀ a : M, zfMem a x ↔ zfMem a y) : x = y := by
  have hax : M ⊨ elimSentence zfExtensionalityDesc :=
    Theory.realize_sentence_of_mem ZF (Or.inl (by simp))
  exact models_zfExtensionality.1 ((models_elimSentence _).1 hax) x y h

theorem zf_union_exists (x : M) :
    ∃ y : M, ∀ a : M, zfMem a y ↔ ∃ z : M, zfMem z x ∧ zfMem a z := by
  have hax : M ⊨ elimSentence zfUnionDesc :=
    Theory.realize_sentence_of_mem ZF (Or.inl (by simp))
  exact models_zfUnion.1 ((models_elimSentence _).1 hax) x

theorem zf_powerset_exists (x : M) :
    ∃ y : M, ∀ z : M, zfMem z y ↔ zfSubset z x := by
  have hax : M ⊨ elimSentence zfPowerSetDesc :=
    Theory.realize_sentence_of_mem ZF (Or.inl (by simp))
  exact models_zfPowerSet.1 ((models_elimSentence _).1 hax) x

theorem zf_infinity_exists :
    ∃ y : M, (∃ z : M, zfMem z y ∧ ∀ b : M, ¬ zfMem b z) ∧
      (∀ x : M, zfMem x y → ∃ s : M, zfMem s y ∧
        ∀ c : M, zfMem c s ↔ zfMem c x ∨ c = x) := by
  have hax : M ⊨ elimSentence zfInfinityDesc :=
    Theory.realize_sentence_of_mem ZF (Or.inl (by simp))
  exact models_zfInfinity.1 ((models_elimSentence _).1 hax)

theorem zf_replacement_desc (φ : DescFormula Unit 4) (c₁ c₂ x : M)
    (hfun : ∀ a : M, zfMem a x → ∃! b : M, φ.Realize ![a, b, c₁, c₂]) :
    ∃ y : M, ∀ b : M, zfMem b y ↔ ∃ a : M, zfMem a x ∧ φ.Realize ![a, b, c₁, c₂] := by
  have hax : M ⊨ elimSentence (zfReplacementDesc φ) :=
    Theory.realize_sentence_of_mem ZF (Or.inr ⟨φ, rfl⟩)
  exact (models_zfReplacement φ).1 ((models_elimSentence _).1 hax) c₁ c₂ x hfun

theorem zf_replacement_fo (φ : L_ZF.Formula (Fin 4)) (c₁ c₂ x : M)
    (hfun : ∀ a : M, zfMem a x → ∃! b : M, φ.Realize ![a, b, c₁, c₂]) :
    ∃ y : M, ∀ b : M, zfMem b y ↔ ∃ a : M, zfMem a x ∧ φ.Realize ![a, b, c₁, c₂] := by
  have h := zf_replacement_desc (ofFOFormula φ) c₁ c₂ x
    (by simpa [realize_ofFOFormula] using hfun)
  simpa [realize_ofFOFormula] using h

/-! ### Lemma 2.2: Derived Axioms of ZF (Empty Set, Pairing, Specification) -/

/-- **Lemma 2.2 (1) Empty Set**: `∃ x : ∀ b : b ∉ x`. -/
theorem zf_empty_exists : ∃ x : M, ∀ b : M, ¬ zfMem b x := by
  obtain ⟨_, ⟨z, _, hz⟩, _⟩ := zf_infinity_exists (M := M)
  exact ⟨z, hz⟩

/-- Any model of ZF is nonempty (witnessed by the empty set). -/
theorem zf_nonempty : Nonempty M :=
  let ⟨e, _⟩ := zf_empty_exists (M := M); ⟨e⟩

end ZFModel

/-- The unique empty set in `M ⊨ ZF`. -/
noncomputable def zfEmpty (M : Type*) [L_ZF.Structure M] [M ⊨ ZF] : M :=
  (zf_empty_exists (M := M)).choose

section ZFModelOps

variable {M : Type*} [L_ZF.Structure M] [hZF : M ⊨ ZF]

@[simp]
theorem not_zfMem_zfEmpty (a : M) : ¬ zfMem a (zfEmpty M) :=
  (zf_empty_exists (M := M)).choose_spec a

theorem eq_zfEmpty_iff {x : M} : x = zfEmpty M ↔ ∀ a : M, ¬ zfMem a x := by
  constructor
  · rintro rfl; exact not_zfMem_zfEmpty
  · intro h; exact zf_ext fun a ↦ by simp [h a]

theorem evalTerm_zfEmptyTerm {n : ℕ} (v : Fin n → M) :
    evalTerm (zfEmptyTerm (n := n)) v = some (zfEmpty M) :=
  evalTerm_zfEmptyTerm_eq_some v not_zfMem_zfEmpty (fun _ hy ↦ eq_zfEmpty_iff.2 hy)

/-- Semantic form of **Definition 2.1 (6) Foundation** in `M ⊨ ZF`:
every nonempty set `x` has a `zfMem`-minimal element. -/
theorem zf_foundation (x : M) :
    x = zfEmpty M ∨ ∃ y : M, zfMem y x ∧ ∀ b : M, zfMem b x → ¬ zfMem b y := by
  have hax : M ⊨ elimSentence zfFoundationDesc :=
    Theory.realize_sentence_of_mem ZF (Or.inl (by simp))
  have h := models_zfFoundation.1 ((models_elimSentence _).1 hax) x
  rw [evalTerm_zfEmptyTerm] at h
  simpa only [not_exists, not_and] using h

/-- Prefix union `⋃ x` in `M ⊨ ZF`. -/
noncomputable def zfSUnion (x : M) : M :=
  (zf_union_exists x).choose

@[simp]
theorem zfMem_zfSUnion {a x : M} :
    zfMem a (zfSUnion x) ↔ ∃ z : M, zfMem z x ∧ zfMem a z :=
  (zf_union_exists x).choose_spec a

/-- Power set `P(x)` in `M ⊨ ZF`. -/
noncomputable def zfPowerset (x : M) : M :=
  (zf_powerset_exists x).choose

@[simp]
theorem zfMem_zfPowerset {z x : M} : zfMem z (zfPowerset x) ↔ zfSubset z x :=
  (zf_powerset_exists x).choose_spec z

/-- **Lemma 2.2 (2) Pairing**:
`∀ a, b : ∃ x : ∀ c : c ∈ x ↔ (c = a ∨ c = b)`. -/
theorem zf_pairing (a b : M) :
    ∃ x : M, ∀ c : M, zfMem c x ↔ c = a ∨ c = b := by
  let e : M := zfEmpty M
  let p1 : M := zfPowerset e
  let p2 : M := zfPowerset p1
  -- Formula `φ(u, v, c₁, c₂) := ((∀ w, w ∉ u) ∧ v = c₁) ∨ ((∃ w, w ∈ u) ∧ v = c₂)`
  let isEmp : L_ZF.Formula (Fin 4) := allF (memF 0 1).not
  let hasEl : L_ZF.Formula (Fin 4) := exF (memF 0 1)
  let φ : L_ZF.Formula (Fin 4) :=
    (isEmp ⊓ eqF 1 2) ⊔ (hasEl ⊓ eqF 1 3)
  have hφ : ∀ u v : M,
      φ.Realize ![u, v, a, b] ↔
        ((∀ w, ¬ zfMem w u) ∧ v = a) ∨ ((∃ w, zfMem w u) ∧ v = b) := by
    intro u v
    simp [φ, isEmp, hasEl]
  have hfun : ∀ u : M, zfMem u p2 → ∃! v : M, φ.Realize ![u, v, a, b] := by
    intro u _
    by_cases he : ∀ w : M, ¬ zfMem w u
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
  obtain ⟨y, hy⟩ := zf_replacement_fo φ a b p2 hfun
  refine ⟨y, fun c ↦ ?_⟩
  rw [hy c]
  constructor
  · rintro ⟨u, _, hu⟩
    rcases (hφ u c).1 hu with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (hc | hc)
    · rw [hc]
      refine ⟨e, ?_, (hφ e a).2 (Or.inl ⟨not_zfMem_zfEmpty, rfl⟩)⟩
      rw [zfMem_zfPowerset]
      intro z hz
      exact absurd hz (not_zfMem_zfEmpty z)
    · rw [hc]
      refine ⟨p1, ?_, (hφ p1 b).2 (Or.inr ⟨⟨e, ?_⟩, rfl⟩)⟩
      · rw [zfMem_zfPowerset]; exact fun _ h ↦ h
      · rw [zfMem_zfPowerset]
        intro z hz
        exact absurd hz (not_zfMem_zfEmpty z)

/-- Unordered pair `{a, b}` in `M ⊨ ZF`. -/
noncomputable def zfUPair (a b : M) : M :=
  (zf_pairing a b).choose

@[simp]
theorem zfMem_zfUPair {c a b : M} : zfMem c (zfUPair a b) ↔ c = a ∨ c = b :=
  (zf_pairing a b).choose_spec c

/-- Singleton `{a} := {a, a}` in `M ⊨ ZF`. -/
noncomputable def zfSingleton (a : M) : M :=
  zfUPair a a

@[simp]
theorem zfMem_zfSingleton {c a : M} : zfMem c (zfSingleton a) ↔ c = a := by
  simp [zfSingleton]

/-- Binary union `x ∪ y := ⋃ {x, y}` in `M ⊨ ZF`. -/
noncomputable def zfUnion (x y : M) : M :=
  zfSUnion (zfUPair x y)

@[simp]
theorem zfMem_zfUnion {c x y : M} : zfMem c (zfUnion x y) ↔ zfMem c x ∨ zfMem c y := by
  simp [zfUnion]

/-- Ordinal successor `x⁺ := x ∪ {x}` in `M ⊨ ZF`. -/
noncomputable def zfSucc (x : M) : M :=
  zfUnion x (zfSingleton x)

@[simp]
theorem zfMem_zfSucc {c x : M} : zfMem c (zfSucc x) ↔ zfMem c x ∨ c = x := by
  simp [zfSucc]

/-- **Lemma 2.2 (3) Specification**:
For every formula `φ` with free variable at most `a`,
`∀ x : ∃ y : ∀ a : a ∈ y ↔ (a ∈ x ∧ φ(a))`. -/
theorem zf_specification (φ : DescFormula Unit 1) (x : M) :
    ∃ y : M, ∀ a : M, zfMem a y ↔ zfMem a x ∧ φ.Realize ![a] := by
  by_cases hex : ∃ a₀ : M, zfMem a₀ x ∧ φ.Realize ![a₀]
  · obtain ⟨a₀, ha₀x, ha₀φ⟩ := hex
    let φF : L_ZF.Formula (Fin 4) := (elimFormula φ).relabel ![0]
    let ψ : L_ZF.Formula (Fin 4) :=
      (φF ⊓ eqF 1 0) ⊔ (φF.not ⊓ eqF 1 2)
    have hψ : ∀ a b : M,
        ψ.Realize ![a, b, a₀, a₀] ↔
          (φ.Realize ![a] ∧ b = a) ∨ (¬ φ.Realize ![a] ∧ b = a₀) := by
      intro a b
      have hφF : φF.Realize ![a, b, a₀, a₀] ↔ φ.Realize ![a] := by
        simp only [φF, Formula.realize_relabel, realize_elimFormula]
        have hv : (![a, b, a₀, a₀] ∘ ![0] : Fin 1 → M) = ![a] := by
          funext i; fin_cases i; rfl
        rw [hv]
      simp [ψ, hφF]
    have hfun : ∀ a : M, zfMem a x → ∃! b : M, ψ.Realize ![a, b, a₀, a₀] := by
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
    obtain ⟨y, hy⟩ := zf_replacement_fo ψ a₀ a₀ x hfun
    refine ⟨y, fun a ↦ ?_⟩
    rw [hy a]
    constructor
    · rintro ⟨u, hux, hu⟩
      rcases (hψ u a).1 hu with ⟨hφu, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨hux, hφu⟩
      · exact ⟨ha₀x, ha₀φ⟩
    · rintro ⟨hax, hφa⟩
      exact ⟨a, hax, (hψ a a).2 (Or.inl ⟨hφa, rfl⟩)⟩
  · refine ⟨zfEmpty M, fun a ↦ ?_⟩
    simp only [not_zfMem_zfEmpty, false_iff]
    intro h
    exact hex ⟨a, h⟩

/-- Sentence-level **Lemma 2.2 (1)**: Empty Set holds in every `M ⊨ ZF`. -/
theorem zf_models_emptySet :
    (DescFormula.ex (DescFormula.all (DescFormula.zfNotMem (.var 0) (.var 1)))).Models M := by
  simpa [DescFormula.models_eq] using zf_empty_exists (M := M)

/-- Sentence-level **Lemma 2.2 (2)**: Pairing holds in every `M ⊨ ZF`. -/
theorem zf_models_pairing :
    (DescFormula.all (DescFormula.all (DescFormula.ex (DescFormula.all (DescFormula.iff
      (DescFormula.zfMem (.var 0) (.var 1))
      (DescFormula.or (DescFormula.eq (.var 0) (.var 3))
        (DescFormula.eq (.var 0) (.var 2)))))))).Models M := by
  simpa [DescFormula.models_eq, finCons_two, finCons_three] using
    fun a b ↦ zf_pairing (M := M) a b

/-- Sentence-level **Lemma 2.2 (3)**: Specification holds in every `M ⊨ ZF`. -/
theorem zf_models_specification (φ : DescFormula Unit 1) :
    (DescFormula.all (DescFormula.ex (DescFormula.all (DescFormula.iff
      (DescFormula.zfMem (.var 0) (.var 1))
      (DescFormula.and (DescFormula.zfMem (.var 0) (.var 2))
        (φ.map ![0])))))).Models M := by
  simp only [DescFormula.models_eq, DescFormula.realize_all, DescFormula.realize_ex,
    DescFormula.realize_iff, DescFormula.realize_zfMem_var, DescFormula.realize_and,
    DescFormula.realize_map, Fin.cons_zero, Fin.cons_one, finCons_two]
  intro x
  obtain ⟨y, hy⟩ := zf_specification (M := M) φ x
  refine ⟨y, fun a ↦ ?_⟩
  have hv : (Fin.cons a (Fin.cons y (Fin.cons x Fin.elim0)) ∘ ![0] : Fin 1 → M) = ![a] := by
    funext i; fin_cases i; rfl
  rw [hv]
  exact hy a

/-! ### Section 2.3: Kuratowski Ordered Pairs in ZF -/

/-- Kuratowski ordered pair `⟨a, b⟩ := {{a}, {a, b}}` in `M ⊨ ZF`. -/
noncomputable def zfKPair (a b : M) : M :=
  zfUPair (zfSingleton a) (zfUPair a b)

@[simp]
theorem zfMem_zfKPair {x a b : M} :
    zfMem x (zfKPair a b) ↔ x = zfSingleton a ∨ x = zfUPair a b :=
  zfMem_zfUPair

theorem zfSingleton_inj {a b : M} : zfSingleton a = zfSingleton b ↔ a = b := by
  constructor
  · intro h
    have : zfMem a (zfSingleton b) := h ▸ zfMem_zfSingleton.2 rfl
    exact zfMem_zfSingleton.1 this
  · rintro rfl; rfl

theorem zfUPair_eq_zfSingleton_iff {a b c : M} :
    zfUPair a b = zfSingleton c ↔ a = c ∧ b = c := by
  constructor
  · intro h
    have ha : zfMem a (zfSingleton c) := h ▸ zfMem_zfUPair.2 (Or.inl rfl)
    have hb : zfMem b (zfSingleton c) := h ▸ zfMem_zfUPair.2 (Or.inr rfl)
    exact ⟨zfMem_zfSingleton.1 ha, zfMem_zfSingleton.1 hb⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Characteristic property of Kuratowski ordered pairs in any `M ⊨ ZF`:
`⟨a, b⟩ = ⟨c, d⟩ ↔ a = c ∧ b = d`. -/
theorem zfKPair_inj {a b c d : M} :
    zfKPair a b = zfKPair c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have h1 : zfMem (zfSingleton a) (zfKPair c d) := h ▸ zfMem_zfKPair.2 (Or.inl rfl)
    have hac : a = c := by
      rcases zfMem_zfKPair.1 h1 with hsing | hpair
      · exact zfSingleton_inj.1 hsing
      · exact (zfUPair_eq_zfSingleton_iff.1 hpair.symm).1.symm
    subst hac
    have h2 : zfMem (zfUPair a b) (zfKPair a d) := h ▸ zfMem_zfKPair.2 (Or.inr rfl)
    rcases zfMem_zfKPair.1 h2 with hsing | hpair
    · have hba : b = a := (zfUPair_eq_zfSingleton_iff.1 hsing).2
      subst hba
      have h3 : zfMem (zfUPair b d) (zfKPair b b) := h.symm ▸ zfMem_zfKPair.2 (Or.inr rfl)
      rcases zfMem_zfKPair.1 h3 with hsing' | hpair'
      · exact ⟨rfl, (zfUPair_eq_zfSingleton_iff.1 hsing').2.symm⟩
      · exact ⟨rfl, (zfUPair_eq_zfSingleton_iff.1 hpair').2.symm⟩
    · have hb : zfMem b (zfUPair a d) := hpair ▸ zfMem_zfUPair.2 (Or.inr rfl)
      rcases zfMem_zfUPair.1 hb with rfl | rfl
      · have hd : zfMem d (zfUPair b b) := hpair.symm ▸ zfMem_zfUPair.2 (Or.inr rfl)
        rcases zfMem_zfUPair.1 hd with rfl | rfl <;> exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Kuratowski first-projection relation `a π₁ q := ∀ x ∈ q, a ∈ x` (Section 2.3, L814). -/
def zfKProj1 (a q : M) : Prop :=
  ∀ x : M, zfMem x q → zfMem a x

/-- Kuratowski second-projection relation `b π₂ q := ∃! x ∈ q, b ∈ x` (Section 2.3, L816). -/
def zfKProj2 (b q : M) : Prop :=
  ∃! x : M, zfMem x q ∧ zfMem b x

/-- **Section 2.3 (L830–834)**: For any Kuratowski pair `q = ⟨c, d⟩`, the projection relations
characterize its components: `(a π₁ q ∧ b π₂ q) ↔ q = ⟨a, b⟩`. -/
theorem zfKPair_proj_iff {q : M} (hq : ∃ c d : M, q = zfKPair c d) (a b : M) :
    (zfKProj1 a q ∧ zfKProj2 b q) ↔ q = zfKPair a b := by
  obtain ⟨c, d, rfl⟩ := hq
  have hp1 : zfKProj1 a (zfKPair c d) ↔ a = c := by
    constructor
    · intro h
      have hmem := h (zfSingleton c) (zfMem_zfKPair.2 (Or.inl rfl))
      exact zfMem_zfSingleton.1 hmem
    · rintro rfl x hx
      rcases zfMem_zfKPair.1 hx with rfl | rfl
      · exact zfMem_zfSingleton.2 rfl
      · exact zfMem_zfUPair.2 (Or.inl rfl)
  have hp2 : zfKProj2 b (zfKPair c d) ↔ b = d := by
    constructor
    · rintro ⟨x, ⟨hxq, hbx⟩, huniq⟩
      rcases zfMem_zfKPair.1 hxq with rfl | rfl
      · have hbc : b = c := zfMem_zfSingleton.1 hbx
        subst hbc
        have heq : zfUPair b d = zfSingleton b :=
          huniq (zfUPair b d) ⟨zfMem_zfKPair.2 (Or.inr rfl), zfMem_zfUPair.2 (Or.inl rfl)⟩
        exact (zfUPair_eq_zfSingleton_iff.1 heq).2.symm
      · rcases zfMem_zfUPair.1 hbx with rfl | rfl
        · have heq : zfSingleton b = zfUPair b d :=
            huniq (zfSingleton b) ⟨zfMem_zfKPair.2 (Or.inl rfl), zfMem_zfSingleton.2 rfl⟩
          exact (zfUPair_eq_zfSingleton_iff.1 heq.symm).2.symm
        · rfl
    · rintro rfl
      refine ⟨zfUPair c b, ⟨zfMem_zfKPair.2 (Or.inr rfl), zfMem_zfUPair.2 (Or.inr rfl)⟩,
        fun x ⟨hxq, hbx⟩ ↦ ?_⟩
      rcases zfMem_zfKPair.1 hxq with rfl | rfl
      · have hbc : b = c := zfMem_zfSingleton.1 hbx
        subst hbc; rfl
      · rfl
  rw [hp1, hp2, zfKPair_inj, eq_comm (a := c), eq_comm (a := d)]

/-- Accidental Kuratowski theorem noted in Section 1.2 (L450): `{a} ∈ ⟨a, b⟩` holds in every
model of ZF. -/
theorem zfKPair_accidental_mem (a b : M) : zfMem (zfSingleton a) (zfKPair a b) :=
  zfMem_zfKPair.2 (Or.inl rfl)

/-- Accidental Kuratowski theorem noted in Section 1.2 (L452–455):
`{⟨b, b⟩} = ⟨{b}, {b}⟩` holds in every model of ZF. -/
theorem zfKPair_accidental_eq (b : M) :
    zfSingleton (zfKPair b b) = zfKPair (zfSingleton b) (zfSingleton b) := by
  apply zf_ext
  intro x
  simp only [zfMem_zfSingleton, zfMem_zfKPair]
  constructor
  · rintro rfl
    left
    apply zf_ext; intro y; simp [zfKPair, zfSingleton]
  · rintro (rfl | rfl) <;> (apply zf_ext; intro y; simp [zfKPair, zfSingleton])

/-! ### First-Order Formulas for Basic ZF Operations & Tuple Packing -/

/-- Formula asserting `p = {a, b}` in `L_ZF` over an arbitrary free-variable type `α`. -/
noncomputable def isUPairF {α : Type*} (a b p : α) : L_ZF.Formula α :=
  all₁ ((memF none (some p)).iff (eqF none (some a) ⊔ eqF none (some b)))

/-- Formula asserting `s = {a}` in `L_ZF` over an arbitrary free-variable type `α`. -/
noncomputable def isSingletonF {α : Type*} (a s : α) : L_ZF.Formula α :=
  isUPairF a a s

/-- Formula asserting `p = ⟨a, b⟩` (Kuratowski ordered pair) in `L_ZF` over an arbitrary
free-variable type `α`. -/
noncomputable def isKPairF {α : Type*} (a b p : α) : L_ZF.Formula α :=
  ex₁ (ex₁ (isSingletonF (some (some a)) (some none) ⊓
    isUPairF (some (some a)) (some (some b)) none ⊓
    isUPairF (some none) none (some (some p))))

@[simp]
theorem realize_isUPairF {α : Type*} (a b p : α) (v : α → M) :
    (isUPairF a b p).Realize v ↔ v p = zfUPair (v a) (v b) := by
  simp only [isUPairF, realize_all₁, Formula.realize_iff, realize_memF, Formula.realize_sup,
    realize_eqF, Option.elim'_none, Option.elim'_some]
  constructor
  · intro h; exact zf_ext fun c ↦ by rw [h c, zfMem_zfUPair]
  · rintro h c; rw [h, zfMem_zfUPair]

@[simp]
theorem realize_isSingletonF {α : Type*} (a s : α) (v : α → M) :
    (isSingletonF a s).Realize v ↔ v s = zfSingleton (v a) := by
  simp [isSingletonF, zfSingleton]

@[simp]
theorem realize_isKPairF {α : Type*} (a b p : α) (v : α → M) :
    (isKPairF a b p).Realize v ↔ v p = zfKPair (v a) (v b) := by
  simp only [isKPairF, realize_ex₁, Formula.realize_inf, realize_isSingletonF, realize_isUPairF,
    Option.elim'_none, Option.elim'_some]
  constructor
  · rintro ⟨s, u, ⟨rfl, rfl⟩, hp⟩; exact hp
  · rintro hp; exact ⟨zfSingleton (v a), zfUPair (v a) (v b), ⟨rfl, rfl⟩, hp⟩

/-- Packs a tuple `Fin k → M` into a single nested Kuratowski pair in `M ⊨ ZF`. -/
noncomputable def packTuple : ∀ {k : ℕ}, (Fin k → M) → M
  | 0, _ => zfEmpty M
  | _ + 1, v => zfKPair (v 0) (packTuple (v ∘ Fin.succ))

/-- Unpacks `k` parameters from a single packed Kuratowski tuple variable `Sum.inl ()` in an
arbitrary free-variable context `α`. -/
noncomputable def unpackParams :
    ∀ (k : ℕ) {α : Type*}, L_ZF.Formula (Fin k ⊕ α) → L_ZF.Formula (Unit ⊕ α)
  | 0, _, φ => φ.relabel (Sum.elim Fin.elim0 Sum.inr)
  | k + 1, α, φ =>
      let φ' : L_ZF.Formula (Fin k ⊕ (Unit ⊕ α)) :=
        φ.relabel (Sum.elim (Fin.cases (.inr (.inl ())) Sum.inl) (fun a ↦ .inr (.inr a)))
      let inner : L_ZF.Formula (Unit ⊕ (Unit ⊕ α)) := unpackParams k φ'
      let relab : Unit ⊕ (Unit ⊕ α) → Option (Option (Unit ⊕ α))
        | .inl () => none
        | .inr (.inl ()) => some none
        | .inr (.inr a) => some (some (.inr a))
      ex₁ (ex₁ (isKPairF (some none) none (some (some (.inl ()))) ⊓ inner.relabel relab))

theorem realize_unpackParams {k : ℕ} {α : Type*} (φ : L_ZF.Formula (Fin k ⊕ α))
    (ps : Fin k → M) (vs : α → M) :
    (unpackParams k φ).Realize (Sum.elim (fun _ ↦ packTuple ps) vs) ↔
      φ.Realize (Sum.elim ps vs) := by
  induction k generalizing α with
  | zero =>
      simp only [unpackParams, Formula.realize_relabel]
      exact iff_of_eq (congrArg φ.Realize (by
        funext x
        rcases x with i | a
        · exact i.elim0
        · rfl))
  | succ k ih =>
      simp only [unpackParams, realize_ex₁, Formula.realize_inf, realize_isKPairF,
        Formula.realize_relabel, Option.elim'_none, Option.elim'_some, Sum.elim_inl, packTuple]
      constructor
      · rintro ⟨p₀, rest, hpair, hinner⟩
        obtain ⟨rfl, rfl⟩ := zfKPair_inj.1 hpair.symm
        have h1 : (Option.elim' (packTuple (ps ∘ Fin.succ))
            (Option.elim' (ps 0)
              (Sum.elim (fun _ : Unit ↦ zfKPair (ps 0) (packTuple (ps ∘ Fin.succ))) vs)) ∘
              fun x : Unit ⊕ (Unit ⊕ α) ↦
                match x with
                | .inl () => none
                | .inr (.inl ()) => some none
                | .inr (.inr a) => some (some (.inr a))) =
            Sum.elim (fun _ : Unit ↦ packTuple (ps ∘ Fin.succ))
              (Sum.elim (fun _ : Unit ↦ ps 0) vs) := by
          funext x
          rcases x with ⟨⟩ | (⟨⟩ | a) <;> rfl
        rw [h1, ih, Formula.realize_relabel] at hinner
        have h2 : (Sum.elim (ps ∘ Fin.succ) (Sum.elim (fun _ : Unit ↦ ps 0) vs) ∘
            Sum.elim (Fin.cases (.inr (.inl ())) Sum.inl) (fun a ↦ .inr (.inr a))) =
            Sum.elim ps vs := by
          funext x
          rcases x with i | a
          · refine Fin.cases rfl (fun _ ↦ rfl) i
          · rfl
        rwa [h2] at hinner
      · intro h
        refine ⟨ps 0, packTuple (ps ∘ Fin.succ), rfl, ?_⟩
        have h1 : (Option.elim' (packTuple (ps ∘ Fin.succ))
            (Option.elim' (ps 0)
              (Sum.elim (fun _ : Unit ↦ zfKPair (ps 0) (packTuple (ps ∘ Fin.succ))) vs)) ∘
              fun x : Unit ⊕ (Unit ⊕ α) ↦
                match x with
                | .inl () => none
                | .inr (.inl ()) => some none
                | .inr (.inr a) => some (some (.inr a))) =
            Sum.elim (fun _ : Unit ↦ packTuple (ps ∘ Fin.succ))
              (Sum.elim (fun _ : Unit ↦ ps 0) vs) := by
          funext x
          rcases x with ⟨⟩ | (⟨⟩ | a) <;> rfl
        rw [h1, ih, Formula.realize_relabel]
        have h2 : (Sum.elim (ps ∘ Fin.succ) (Sum.elim (fun _ : Unit ↦ ps 0) vs) ∘
            Sum.elim (Fin.cases (.inr (.inl ())) Sum.inl) (fun a ↦ .inr (.inr a))) =
            Sum.elim ps vs := by
          funext x
          rcases x with i | a
          · refine Fin.cases rfl (fun _ ↦ rfl) i
          · rfl
        rwa [h2]

/-- **Arbitrary `k`-parameter Replacement** derived from ZF's 2-parameter Replacement schema
(Definition 2.1 (5)) via Kuratowski tuple packing. -/
theorem zf_replacement_n {k : ℕ} (φ : L_ZF.Formula (Fin k ⊕ Fin 2)) (ps : Fin k → M) (x : M)
    (hfun : ∀ a : M, zfMem a x → ∃! b : M, φ.Realize (Sum.elim ps ![a, b])) :
    ∃ y : M, ∀ b : M, zfMem b y ↔ ∃ a : M, zfMem a x ∧ φ.Realize (Sum.elim ps ![a, b]) := by
  let ψ : L_ZF.Formula (Fin 4) :=
    (unpackParams k φ).relabel (fun u ↦ match u with
      | .inl () => 2
      | .inr 0 => 0
      | .inr 1 => 1)
  have hψ : ∀ a b : M,
      ψ.Realize ![a, b, packTuple ps, zfEmpty M] ↔ φ.Realize (Sum.elim ps ![a, b]) := by
    intro a b
    rw [Formula.realize_relabel]
    have hcomp : (![a, b, packTuple ps, zfEmpty M] ∘ fun u : Unit ⊕ Fin 2 ↦
        match u with | .inl () => 2 | .inr 0 => 0 | .inr 1 => 1) =
        Sum.elim (fun _ ↦ packTuple ps) ![a, b] := by
      funext u
      rcases u with ⟨⟩ | i
      · rfl
      · fin_cases i <;> rfl
    rw [hcomp, realize_unpackParams]
  obtain ⟨y, hy⟩ := zf_replacement_fo ψ (packTuple ps) (zfEmpty M) x
    (fun a ha ↦ by simpa only [hψ] using hfun a ha)
  exact ⟨y, fun b ↦ by simpa only [hψ] using hy b⟩

/-- **Arbitrary `k`-parameter Specification** derived from `zf_replacement_n`. -/
theorem zf_specification_n {k : ℕ} (φ : L_ZF.Formula (Fin k ⊕ Unit)) (ps : Fin k → M) (x : M) :
    ∃ y : M, ∀ a : M, zfMem a y ↔ zfMem a x ∧ φ.Realize (Sum.elim ps (fun _ ↦ a)) := by
  by_cases hex : ∃ a₀ : M, zfMem a₀ x ∧ φ.Realize (Sum.elim ps (fun _ ↦ a₀))
  · obtain ⟨a₀, ha₀x, ha₀φ⟩ := hex
    let φ' : L_ZF.Formula (Fin (k + 1) ⊕ Fin 2) :=
      φ.relabel (Sum.elim (fun i ↦ .inl i.succ) (fun _ ↦ .inr 0))
    let ψ : L_ZF.Formula (Fin (k + 1) ⊕ Fin 2) :=
      (φ' ⊓ eqF (.inr 1) (.inr 0)) ⊔ (φ'.not ⊓ eqF (.inr 1) (.inl 0))
    have hψ : ∀ a b : M,
        ψ.Realize (Sum.elim (Fin.cons a₀ ps) ![a, b]) ↔
          (φ.Realize (Sum.elim ps (fun _ ↦ a)) ∧ b = a) ∨
          (¬ φ.Realize (Sum.elim ps (fun _ ↦ a)) ∧ b = a₀) := by
      intro a b
      have hφ' : φ'.Realize (Sum.elim (Fin.cons a₀ ps) ![a, b]) ↔
          φ.Realize (Sum.elim ps (fun _ ↦ a)) := by
        rw [Formula.realize_relabel]
        exact iff_of_eq (congrArg φ.Realize (by
          funext u
          rcases u with i | ⟨⟩ <;> rfl))
      simp [ψ, hφ']
    have hfun : ∀ a : M, zfMem a x →
        ∃! b : M, ψ.Realize (Sum.elim (Fin.cons a₀ ps) ![a, b]) := by
      intro a _
      by_cases h : φ.Realize (Sum.elim ps (fun _ ↦ a))
      · refine ⟨a, (hψ a a).2 (Or.inl ⟨h, rfl⟩), fun b hb ↦ ?_⟩
        rcases (hψ a b).1 hb with ⟨_, rfl⟩ | ⟨hn, _⟩
        · rfl
        · exact absurd h hn
      · refine ⟨a₀, (hψ a a₀).2 (Or.inr ⟨h, rfl⟩), fun b hb ↦ ?_⟩
        rcases (hψ a b).1 hb with ⟨hp, _⟩ | ⟨_, rfl⟩
        · exact absurd hp h
        · rfl
    obtain ⟨y, hy⟩ := zf_replacement_n ψ (Fin.cons a₀ ps) x hfun
    refine ⟨y, fun a ↦ ?_⟩
    rw [hy a]
    constructor
    · rintro ⟨u, hux, hu⟩
      rcases (hψ u a).1 hu with ⟨hφu, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨hux, hφu⟩
      · exact ⟨ha₀x, ha₀φ⟩
    · rintro ⟨hax, hφa⟩
      exact ⟨a, hax, (hψ a a).2 (Or.inl ⟨hφa, rfl⟩)⟩
  · refine ⟨zfEmpty M, fun a ↦ ?_⟩
    simp only [not_zfMem_zfEmpty, false_iff]
    intro h
    exact hex ⟨a, h⟩

/-- Cartesian product `A × B` in `M ⊨ ZF`, constructed via nested Replacement exactly as in
Section 2.3 (L860–861). -/
theorem zf_prod_exists (A B : M) :
    ∃ P : M, ∀ p : M, zfMem p P ↔ ∃ c : M, zfMem c A ∧ ∃ d : M, zfMem d B ∧ p = zfKPair c d := by
  -- Inner Replacement formula: given parameter `c` and `d ∈ B`, unique `p = ⟨c, d⟩`.
  let innerF : L_ZF.Formula (Fin 1 ⊕ Fin 2) := isKPairF (.inl 0) (.inr 0) (.inr 1)
  have hslice : ∀ c : M, ∃! z : M, ∀ p : M, zfMem p z ↔ ∃ d : M, zfMem d B ∧ p = zfKPair c d := by
    intro c
    obtain ⟨z, hz⟩ := zf_replacement_n innerF ![c] B (fun d _ ↦ by
      refine ⟨zfKPair c d, ?_, fun p hp ↦ ?_⟩
      · simp [innerF]
      · simpa [innerF] using hp)
    refine ⟨z, fun p ↦ by simpa [innerF] using hz p, fun z' hz' ↦ zf_ext fun p ↦ ?_⟩
    rw [hz' p, hz p]
    simp [innerF]
  -- Outer Replacement formula: given parameter `B` and `c ∈ A`, unique `z = {⟨c, d⟩ | d ∈ B}`.
  let outerF : L_ZF.Formula (Fin 1 ⊕ Fin 2) :=
    all₁ ((memF none (some (.inr 1))).iff
      (ex₁ (memF none (some (some (.inl 0))) ⊓
        isKPairF (some (some (.inr 0))) none (some none))))
  have houter : ∀ c z : M,
      outerF.Realize (Sum.elim ![B] ![c, z]) ↔
        ∀ p : M, zfMem p z ↔ ∃ d : M, zfMem d B ∧ p = zfKPair c d := by
    intro c z
    simp [outerF]
  obtain ⟨F, hF⟩ := zf_replacement_n outerF ![B] A (fun c _ ↦ by
    simpa only [houter] using hslice c)
  refine ⟨zfSUnion F, fun p ↦ ?_⟩
  rw [zfMem_zfSUnion]
  constructor
  · rintro ⟨z, hzF, hpz⟩
    obtain ⟨c, hcA, hcz⟩ := (hF z).1 hzF
    obtain ⟨d, hdB, rfl⟩ := ((houter c z).1 hcz p).1 hpz
    exact ⟨c, hcA, d, hdB, rfl⟩
  · rintro ⟨c, hcA, d, hdB, rfl⟩
    obtain ⟨z, hz, _⟩ := hslice c
    exact ⟨z, (hF z).2 ⟨c, hcA, (houter c z).2 hz⟩, (hz _).2 ⟨d, hdB, rfl⟩⟩

/-- Cartesian product `A × B` in `M ⊨ ZF`. -/
noncomputable def zfProd (A B : M) : M :=
  (zf_prod_exists A B).choose

@[simp]
theorem zfMem_zfProd {p A B : M} :
    zfMem p (zfProd A B) ↔ ∃ c : M, zfMem c A ∧ ∃ d : M, zfMem d B ∧ p = zfKPair c d :=
  (zf_prod_exists A B).choose_spec p

theorem zfKPair_mem_zfProd {a b A B : M} :
    zfMem (zfKPair a b) (zfProd A B) ↔ zfMem a A ∧ zfMem b B := by
  rw [zfMem_zfProd]
  constructor
  · rintro ⟨c, hc, d, hd, h⟩
    obtain ⟨rfl, rfl⟩ := zfKPair_inj.1 h
    exact ⟨hc, hd⟩
  · rintro ⟨ha, hb⟩
    exact ⟨a, ha, b, hb, rfl⟩

/-- **Section 2.3 (L860–861)**: Nested-Replacement characterization of the Cartesian product
`A × B = ⋃ {z | ∃ c ∈ A, z = {⟨c, d⟩ | d ∈ B}}`. -/
theorem zfProd_eq_nested_sUnion (A B F : M)
    (hF : ∀ z : M, zfMem z F ↔ ∃ c : M, zfMem c A ∧
      ∀ p : M, zfMem p z ↔ ∃ d : M, zfMem d B ∧ p = zfKPair c d) :
    zfProd A B = zfSUnion F := by
  apply zf_ext
  intro p
  rw [zfMem_zfProd, zfMem_zfSUnion]
  constructor
  · rintro ⟨c, hcA, d, hdB, rfl⟩
    let innerF : L_ZF.Formula (Fin 1 ⊕ Fin 2) := isKPairF (.inl 0) (.inr 0) (.inr 1)
    obtain ⟨z, hz⟩ := zf_replacement_n innerF ![c] B (fun d' _ ↦
      ⟨zfKPair c d', by simp [innerF], fun q hq ↦ by simpa [innerF] using hq⟩)
    have hz' : ∀ q : M, zfMem q z ↔ ∃ d' : M, zfMem d' B ∧ q = zfKPair c d' :=
      fun q ↦ by simpa [innerF] using hz q
    exact ⟨z, (hF z).2 ⟨c, hcA, hz'⟩, (hz' _).2 ⟨d, hdB, rfl⟩⟩
  · rintro ⟨z, hzF, hpz⟩
    obtain ⟨c, hcA, hcz⟩ := (hF z).1 hzF
    obtain ⟨d, hdB, rfl⟩ := (hcz p).1 hpz
    exact ⟨c, hcA, d, hdB, rfl⟩

/-- Intersection `x ∩ y` in `M ⊨ ZF` via Specification. -/
noncomputable def zfInter (x y : M) : M :=
  (zf_specification_n (memF (.inr ()) (.inl 0)) ![y] x).choose

@[simp]
theorem zfMem_zfInter {a x y : M} : zfMem a (zfInter x y) ↔ zfMem a x ∧ zfMem a y := by
  rw [zfInter]
  simpa using (zf_specification_n (M := M) (memF (.inr ()) (.inl 0)) ![y] x).choose_spec a

/-- Set difference `x \ y` in `M ⊨ ZF` via Specification. -/
noncomputable def zfSdiff (x y : M) : M :=
  (zf_specification_n (memF (.inr ()) (.inl 0)).not ![y] x).choose

@[simp]
theorem zfMem_zfSdiff {a x y : M} : zfMem a (zfSdiff x y) ↔ zfMem a x ∧ ¬ zfMem a y := by
  rw [zfSdiff]
  simpa using (zf_specification_n (M := M) (memF (.inr ()) (.inl 0)).not ![y] x).choose_spec a

/-- Foundation corollary: membership is irreflexive (`a ∉ a`) in every `M ⊨ ZF`. -/
theorem zfMem_irrefl (a : M) : ¬ zfMem a a := by
  intro haa
  rcases zf_foundation (zfSingleton a) with hemp | ⟨y, hy, hmin⟩
  · exact not_zfMem_zfEmpty a (hemp ▸ zfMem_zfSingleton.2 rfl)
  · have hya : y = a := zfMem_zfSingleton.1 hy
    subst hya
    exact hmin y (zfMem_zfSingleton.2 rfl) haa

/-- Foundation corollary: membership is asymmetric (`a ∈ b → b ∉ a`) in every `M ⊨ ZF`. -/
theorem zfMem_asymm {a b : M} (hab : zfMem a b) : ¬ zfMem b a := by
  intro hba
  rcases zf_foundation (zfUPair a b) with hemp | ⟨y, hy, hmin⟩
  · exact not_zfMem_zfEmpty a (hemp ▸ zfMem_zfUPair.2 (Or.inl rfl))
  · rcases zfMem_zfUPair.1 hy with rfl | rfl
    · exact hmin b (zfMem_zfUPair.2 (Or.inr rfl)) hba
    · exact hmin a (zfMem_zfUPair.2 (Or.inl rfl)) hab

/-- Foundation corollary: no membership 3-cycles (`a ∈ b → b ∈ c → c ∉ a`) in `M ⊨ ZF`. -/
theorem zfMem_no_three_cycle {a b c : M} (hab : zfMem a b) (hbc : zfMem b c) : ¬ zfMem c a := by
  intro hca
  let t : M := zfUnion (zfUPair a b) (zfSingleton c)
  rcases zf_foundation t with hemp | ⟨y, hy, hmin⟩
  · exact not_zfMem_zfEmpty a (hemp ▸ zfMem_zfUnion.2 (Or.inl (zfMem_zfUPair.2 (Or.inl rfl))))
  · rcases zfMem_zfUnion.1 hy with hyab | hyc
    · rcases zfMem_zfUPair.1 hyab with rfl | rfl
      · exact hmin c (zfMem_zfUnion.2 (Or.inr (zfMem_zfSingleton.2 rfl))) hca
      · exact hmin a (zfMem_zfUnion.2 (Or.inl (zfMem_zfUPair.2 (Or.inl rfl)))) hab
    · have hyc' : y = c := zfMem_zfSingleton.1 hyc
      subst hyc'
      exact hmin b (zfMem_zfUnion.2 (Or.inl (zfMem_zfUPair.2 (Or.inr rfl)))) hbc

end ZFModelOps

end Papers.arxiv_2005_13954

end
