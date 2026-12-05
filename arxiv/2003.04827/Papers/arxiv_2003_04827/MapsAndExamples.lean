module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David I. Spivak, David Jaz Myers,
   "Dirichlet Polynomials form a Topos", arXiv:2003.04827, https://arxiv.org/abs/2003.04827.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2003_04827.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma

/-!
# Maps and Basic Calculations for Polynomial and Dirichlet Functors

Formalizes the basic computations, zero-content characterizations, morphism counting formulas, and
categorical (co)limits for `PolyCat` and `DirCat` from Spivak and Myers, *Dirichlet Polynomials
form a Topos* (`arXiv:2003.04827`), using standard Lean axioms.

## Main declarations
- Basic evaluations and zero-content: `polyRepr_three_two_card`, `dirRepr_three_two_card`,
  `zeroPowYon_eval_zero_card`, `zeroPowYon_eval_nonempty_isEmpty`, `zeroPowYon_not_iso_zero`,
  `polySum_eval_one_equiv`, `dirSum_eval_zero_equiv`, `dirSum_zeroContent_equiv`, and
  `example21Dir` with `example21Dir_zeroContent_card` and `example21Dir_eval_card`.
- Yoneda and morphism counting: `polyRepr_hom_equiv`, `dirRepr_hom_equiv`, `poly_hom_equiv_pi`,
  `dir_hom_equiv_pi`, `poly_hom_equiv_pi_of_iso`, and `dir_hom_equiv_pi_of_iso`.
- Explicit morphism count examples: `example33P`, `example33Q`, `example33D`, `example33E`, and
  the four exact cardinality formulas `example33_poly_PQ_card`, `example33_poly_QP_card`,
  `example33_dir_DE_card`, `example33_dir_ED_card`.
- Algebraic operations and categorical (co)limits: `polyAdd`, `polyMul`, `dirAdd`, `dirMul`,
  `PolyCat.isInitialZero`, `PolyCat.isTerminalOne`, `PolyCat.polyAddIsColimit`,
  `PolyCat.polyMulIsLimit`, `DirCat.isInitialZero`, `DirCat.isTerminalOne`,
  `DirCat.dirAddIsColimit`, `DirCat.dirMulIsLimit`, and the sum/product decomposition isomorphisms
  `polySum_add_iso`, `polySum_mul_iso`, `dirSum_add_iso`, `dirSum_mul_iso`.

## Source correspondence
- Chapter 2 calculations, `0^y ≇ 0`, `P(1)`, `D(0)`, and Example 2.1 (`DirBndPolyShv.tex`,
  lines 325–371).
- Chapter 3 Lemma 3.2, Example 3.3 (lines 409–411), and Remark 3.4.

## Formalization notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2003_04827

universe u

open CategoryTheory CategoryTheory.Limits Opposite

/-! ### 1. Cardinality calculations, zero-content, and the 3*2^y + 4*0^y example -/

/-- Morphisms in `FintypeCat` are equivalent to functions on the underlying finite types. -/
def fintypeHomEquivFun (A B : FintypeCat.{u}) : (A ⟶ B) ≃ (A → B) where
  toFun f := f
  invFun f := FintypeCat.homMk f
  left_inv _ := FintypeCat.hom_ext _ _ fun _ ↦ rfl
  right_inv _ := rfl

@[simp] lemma fintypeHomEquivFun_apply (A B : FintypeCat.{u}) (f : A ⟶ B) (a : A) :
    fintypeHomEquivFun A B f a = f a := rfl

@[simp] lemma fintypeHomEquivFun_symm_apply (A B : FintypeCat.{u}) (f : A → B) (a : A) :
    (fintypeHomEquivFun A B).symm f a = f a := rfl

@[simp] lemma finZero_card : Nat.card finZero.{u} = 0 := by
  change Nat.card PEmpty.{u + 1} = 0
  exact Nat.card_of_isEmpty

@[simp] lemma finOne_card : Nat.card finOne.{u} = 1 := by
  change Nat.card PUnit.{u + 1} = 1
  exact Nat.card_unique

@[simp] lemma finCard_card (n : ℕ) : Nat.card (finCard.{u} n) = n := by
  change Nat.card (ULift.{u} (Fin n)) = n
  rw [Nat.card_ulift, Nat.card_fin]

/-- The cardinality of `A ⟶ B` in `FintypeCat` is `Nat.card B ^ Nat.card A`. -/
lemma fintypeHom_card (A B : FintypeCat.{u}) : Nat.card (A ⟶ B) = Nat.card B ^ Nat.card A := by
  rw [Nat.card_congr (fintypeHomEquivFun A B), Nat.card_fun]

/-- The cardinality of `y^k(X)` is `|X|^|k|`. -/
lemma polyRepr_card (k X : FintypeCat.{u}) :
    Nat.card ((polyRepr k).obj X) = Nat.card X ^ Nat.card k := by
  simpa [polyRepr_obj] using fintypeHom_card k X

/-- The cardinality of `k^y(X)` is `|k|^|X|`. -/
lemma dirRepr_card (k X : FintypeCat.{u}) :
    Nat.card ((dirRepr k).obj (op X)) = Nat.card k ^ Nat.card X := by
  simpa [dirRepr_obj] using fintypeHom_card X k

/-- Evaluation of the co-representable `y^3` at `2` has cardinality `8`. -/
theorem polyRepr_three_two_card :
    Nat.card ((polyRepr (finCard.{u} 3)).obj (finCard.{u} 2)) = 8 := by
  rw [polyRepr_card, finCard_card, finCard_card]
  norm_num

/-- Evaluation of the contra-representable `3^y` at `2` has cardinality `9`. -/
theorem dirRepr_three_two_card :
    Nat.card ((dirRepr (finCard.{u} 3)).obj (op (finCard.{u} 2))) = 9 := by
  rw [dirRepr_card, finCard_card, finCard_card]
  norm_num

/-- Evaluation of `0^y` at `0` has cardinality `1`. -/
theorem zeroPowYon_eval_zero_card :
    Nat.card (DirCat.zeroPowYon.{u}.obj.obj (op finZero)) = 1 := by
  change Nat.card ((dirRepr finZero.{u}).obj (op finZero.{u})) = 1
  rw [dirRepr_card, finZero_card]
  norm_num

/-- Evaluation of `0^y` at any nonempty finite set `X` is empty. -/
theorem zeroPowYon_eval_nonempty_isEmpty (X : FintypeCat.{u}) [Nonempty X] :
    IsEmpty (DirCat.zeroPowYon.{u}.obj.obj (op X)) := by
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  let g : X ⟶ finZero.{u} := f
  exact PEmpty.elim (g x)

/-- Evaluation of `0^y` at any nonempty finite set `X` has cardinality `0`. -/
lemma zeroPowYon_eval_nonempty_card (X : FintypeCat.{u}) [Nonempty X] :
    Nat.card (DirCat.zeroPowYon.{u}.obj.obj (op X)) = 0 := by
  have := zeroPowYon_eval_nonempty_isEmpty X
  exact Nat.card_of_isEmpty

/-- The Dirichlet functor `0^y` is not isomorphic to the initial Dirichlet functor `0`. -/
theorem zeroPowYon_not_iso_zero : IsEmpty (DirCat.zeroPowYon.{u} ≅ DirCat.zero.{u}) := by
  refine ⟨fun e ↦ ?_⟩
  have f0 : DirCat.zeroPowYon.{u}.obj.obj (op finZero.{u}) := finZeroTo finZero.{u}
  have z := (e.hom.hom.app (op finZero.{u})) f0
  exact PEmpty.elim z.1

/-- Evaluating `∑_{i : I} y^{p i}` at `1` recovers the index set `I`. -/
def polySum_eval_one_equiv {I : FintypeCat.{u}} (p : I → FintypeCat.{u}) :
    (polySum p).obj finOne ≃ I where
  toFun x := x.1
  invFun i := ⟨i, finToOne (p i)⟩
  left_inv x := Sigma.ext rfl (heq_of_eq (finToOne_unique x.2).symm)
  right_inv _ := rfl

lemma polySum_eval_one_equiv_apply {I : FintypeCat.{u}} (p : I → FintypeCat.{u})
    (x : (polySum p).obj finOne) : polySum_eval_one_equiv p x = x.1 := rfl

lemma polySum_eval_one_equiv_symm_apply {I : FintypeCat.{u}} (p : I → FintypeCat.{u})
    (i : I) : (polySum_eval_one_equiv p).symm i = ⟨i, finToOne (p i)⟩ := rfl

/-- The cardinality of `(polySum p)(1)` equals the cardinality of the index set `I`. -/
lemma polySum_eval_one_card {I : FintypeCat.{u}} (p : I → FintypeCat.{u}) :
    Nat.card ((polySum p).obj finOne) = Nat.card I :=
  Nat.card_congr (polySum_eval_one_equiv p)

/-- Evaluating `∑_{i : I} (d i)^y` at `0` recovers the index set `I`. -/
def dirSum_eval_zero_equiv {I : FintypeCat.{u}} (d : I → FintypeCat.{u}) :
    (dirSum d).obj (op finZero) ≃ I where
  toFun x := x.1
  invFun i := ⟨i, finZeroTo (d i)⟩
  left_inv x := Sigma.ext rfl (heq_of_eq (finZeroTo_unique x.2).symm)
  right_inv _ := rfl

lemma dirSum_eval_zero_equiv_apply {I : FintypeCat.{u}} (d : I → FintypeCat.{u})
    (x : (dirSum d).obj (op finZero)) : dirSum_eval_zero_equiv d x = x.1 := rfl

lemma dirSum_eval_zero_equiv_symm_apply {I : FintypeCat.{u}} (d : I → FintypeCat.{u})
    (i : I) : (dirSum_eval_zero_equiv d).symm i = ⟨i, finZeroTo (d i)⟩ := rfl

/-- The cardinality of `(dirSum d)(0)` equals the cardinality of the index set `I`. -/
lemma dirSum_eval_zero_card {I : FintypeCat.{u}} (d : I → FintypeCat.{u}) :
    Nat.card ((dirSum d).obj (op finZero)) = Nat.card I :=
  Nat.card_congr (dirSum_eval_zero_equiv d)

/-- The zero-content set of `∑_{i : I} (d i)^y` consists of indices `i` with `d i` empty. -/
def dirSum_zeroContent_equiv {I : FintypeCat.{u}} (d : I → FintypeCat.{u}) :
    (DirCat.ofSum d).zeroContent ≃ { i : I // IsEmpty (d i) } where
  toFun z := ⟨z.1.1, ⟨fun y ↦ by
    let x : (DirCat.ofSum d).obj.obj (op finOne.{u}) := ⟨z.1.1, finPt y⟩
    have hx : (DirCat.ofSum d).piMap x = z.1 := by
      change (dirSum d).map finZeroToOne.op x = z.1
      refine Sigma.ext rfl (heq_of_eq ?_)
      exact (finZeroToOne_comp (finPt y)).trans (finZeroTo_unique z.1.2).symm
    exact z.2 x hx⟩⟩
  invFun i := ⟨⟨i.1, finZeroTo (d i.1)⟩, fun x hx ↦ by
    change (dirSum d).map finZeroToOne.op x = ⟨i.1, finZeroTo (d i.1)⟩ at hx
    have hidx : x.1 = i.1 := congrArg Sigma.fst hx
    have y : d i.1 := hidx ▸ (x.2 PUnit.unit)
    exact i.2.false y⟩
  left_inv z := Subtype.ext (Sigma.ext rfl (heq_of_eq (finZeroTo_unique z.1.2).symm))
  right_inv _ := Subtype.ext rfl

@[simp] lemma dirSum_zeroContent_equiv_apply {I : FintypeCat.{u}} (d : I → FintypeCat.{u})
    (z : (DirCat.ofSum d).zeroContent) : (dirSum_zeroContent_equiv d z).1 = z.1.1 := rfl

/-- The Dirichlet polynomial `3 * 2^y + 4 * 0^y`. -/
def example21Dir : DirCat.{0} :=
  DirCat.ofSum (I := FintypeCat.of (Fin 3 ⊕ Fin 4))
    (Sum.elim (fun _ ↦ finCard.{0} 2) (fun _ ↦ finZero.{0}))

lemma example21Dir_def :
    example21Dir = DirCat.ofSum (I := FintypeCat.of (Fin 3 ⊕ Fin 4))
      (Sum.elim (fun _ ↦ finCard.{0} 2) (fun _ ↦ finZero.{0})) := rfl

/-- The zero-content cardinality of `3 * 2^y + 4 * 0^y` is `4`. -/
theorem example21Dir_zeroContent_card : Nat.card example21Dir.zeroContent = 4 := by
  let d : FintypeCat.of (Fin 3 ⊕ Fin 4) → FintypeCat.{0} :=
    Sum.elim (fun _ ↦ finCard.{0} 2) (fun _ ↦ finZero.{0})
  have hconv : example21Dir.zeroContent ≃ { i : Fin 3 ⊕ Fin 4 // IsEmpty (d i) } :=
    dirSum_zeroContent_equiv d
  have hfin : { i : Fin 3 ⊕ Fin 4 // IsEmpty (d i) } ≃ Fin 4 :=
    { toFun := fun ⟨i, hi⟩ ↦ match i with
        | Sum.inl _ => False.elim (hi.false (ULift.up (0 : Fin 2)))
        | Sum.inr k => k
      invFun := fun k ↦ ⟨Sum.inr k, ⟨PEmpty.elim⟩⟩
      left_inv := fun ⟨i, hi⟩ ↦ match i with
        | Sum.inl _ => False.elim (hi.false (ULift.up (0 : Fin 2)))
        | Sum.inr _ => rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr (hconv.trans hfin), Nat.card_fin]

/-- Evaluating `3 * 2^y + 4 * 0^y` at `n` gives `7` for `n = 0` and `3 * 2^n` for `n ≥ 1`. -/
theorem example21Dir_eval_card :
    ∀ n : ℕ, Nat.card (example21Dir.obj.obj (op (finCard n))) = if n = 0 then 7 else 3 * 2 ^ n := by
  intro n
  let d : FintypeCat.of (Fin 3 ⊕ Fin 4) → FintypeCat.{0} :=
    Sum.elim (fun _ ↦ finCard.{0} 2) (fun _ ↦ finZero.{0})
  change Nat.card ((i : Fin 3 ⊕ Fin 4) × (finCard.{0} n ⟶ d i)) = _
  rw [Nat.card_sigma, Fintype.sum_sum_type]
  have h1 : (∑ i : Fin 3, Nat.card (finCard.{0} n ⟶ d (Sum.inl i))) = 3 * 2 ^ n := by
    have hterm : ∀ i : Fin 3, Nat.card (finCard.{0} n ⟶ d (Sum.inl i)) = 2 ^ n := fun _ ↦ by
      change Nat.card (finCard.{0} n ⟶ finCard.{0} 2) = 2 ^ n
      rw [fintypeHom_card, finCard_card, finCard_card]
    simp_rw [hterm]
    simp
  have h2 : (∑ i : Fin 4, Nat.card (finCard.{0} n ⟶ d (Sum.inr i))) = 4 * 0 ^ n := by
    have hterm : ∀ i : Fin 4, Nat.card (finCard.{0} n ⟶ d (Sum.inr i)) = 0 ^ n := fun _ ↦ by
      change Nat.card (finCard.{0} n ⟶ finZero.{0}) = 0 ^ n
      rw [fintypeHom_card, finZero_card, finCard_card]
    simp_rw [hterm]
    simp
  rw [h1, h2]
  split_ifs with hn
  · subst hn; norm_num
  · simp [Nat.zero_pow (Nat.pos_of_ne_zero hn)]

/-! ### 2. Yoneda equivalences and morphism counting formulas -/

/-- Yoneda equivalence for a co-representable functor `y^k` in `PolyCat`. -/
def polyRepr_hom_equiv (k : FintypeCat.{u}) (Q : PolyCat.{u}) :
    (PolyCat.ofRepr k ⟶ Q) ≃ Q.obj.obj k where
  toFun α := α.hom.app k (𝟙 k)
  invFun q := ObjectProperty.homMk
    { app := fun _ ↦ FintypeCat.homMk fun f : k ⟶ _ ↦ Q.obj.map f q
      naturality := fun _ _ g ↦ FintypeCat.hom_ext _ _ fun f : k ⟶ _ ↦ by
        change Q.obj.map (f ≫ g) q = Q.obj.map g (Q.obj.map f q)
        rw [Functor.map_comp, FintypeCat.comp_apply] }
  left_inv α := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext X
    apply FintypeCat.hom_ext
    intro f
    have hnat := FunctorToFintypeCat.naturality (polyRepr k) Q.obj α.hom f (𝟙 k)
    have hmap : (polyRepr k).map f (𝟙 k) = f := Category.id_comp f
    exact hnat.symm.trans (congrArg (α.hom.app X) hmap)
  right_inv q := by
    change Q.obj.map (𝟙 k) q = q
    rw [Q.obj.map_id, FintypeCat.id_apply]

@[simp] lemma polyRepr_hom_equiv_apply (k : FintypeCat.{u}) (Q : PolyCat.{u})
    (α : PolyCat.ofRepr k ⟶ Q) : polyRepr_hom_equiv k Q α = α.hom.app k (𝟙 k) := rfl

@[simp] lemma polyRepr_hom_equiv_symm_app_apply (k : FintypeCat.{u}) (Q : PolyCat.{u})
    (q : Q.obj.obj k) (X : FintypeCat.{u}) (f : k ⟶ X) :
    ((polyRepr_hom_equiv k Q).symm q).hom.app X f = Q.obj.map f q := rfl

/-- Yoneda equivalence for a contra-representable functor `k^y` in `DirCat`. -/
def dirRepr_hom_equiv (k : FintypeCat.{u}) (E : DirCat.{u}) :
    (DirCat.ofRepr k ⟶ E) ≃ E.obj.obj (op k) where
  toFun α := α.hom.app (op k) (𝟙 k)
  invFun e := ObjectProperty.homMk
    { app := fun X ↦ FintypeCat.homMk fun f : X.unop ⟶ k ↦ E.obj.map f.op e
      naturality := fun X Y g ↦ FintypeCat.hom_ext _ _ fun f : X.unop ⟶ k ↦ by
        change E.obj.map (g.unop ≫ f).op e = E.obj.map g (E.obj.map f.op e)
        rw [op_comp, E.obj.map_comp, FintypeCat.comp_apply]; rfl }
  left_inv α := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext X
    apply FintypeCat.hom_ext
    intro f
    have hnat := FunctorToFintypeCat.naturality (dirRepr k) E.obj α.hom f.op (𝟙 k)
    have hmap : (dirRepr k).map f.op (𝟙 k) = f := Category.comp_id f
    exact hnat.symm.trans (congrArg (α.hom.app X) hmap)
  right_inv e := by
    change E.obj.map (𝟙 k).op e = e
    rw [op_id, E.obj.map_id, FintypeCat.id_apply]

@[simp] lemma dirRepr_hom_equiv_apply (k : FintypeCat.{u}) (E : DirCat.{u})
    (α : DirCat.ofRepr k ⟶ E) : dirRepr_hom_equiv k E α = α.hom.app (op k) (𝟙 k) := rfl

@[simp] lemma dirRepr_hom_equiv_symm_app_apply (k : FintypeCat.{u}) (E : DirCat.{u})
    (e : E.obj.obj (op k)) (X : FintypeCat.{u}ᵒᵖ) (f : X.unop ⟶ k) :
    ((dirRepr_hom_equiv k E).symm e).hom.app X f = E.obj.map f.op e := rfl

/-- Morphisms out of `∑_{i : I} y^{p i}` in `PolyCat` are equivalent to `∀ i : I, Q(p i)`. -/
def poly_hom_equiv_pi {I : FintypeCat.{u}} (p : I → FintypeCat.{u}) (Q : PolyCat.{u}) :
    (PolyCat.ofSum p ⟶ Q) ≃ ∀ i : I, Q.obj.obj (p i) where
  toFun α i := α.hom.app (p i) ⟨i, 𝟙 (p i)⟩
  invFun q := ObjectProperty.homMk
    { app := fun X ↦ FintypeCat.homMk fun x : (i : I) × (p i ⟶ X) ↦ Q.obj.map x.2 (q x.1)
      naturality := fun _ _ g ↦ FintypeCat.hom_ext _ _ fun x : (i : I) × (p i ⟶ _) ↦ by
        change Q.obj.map (x.2 ≫ g) (q x.1) = Q.obj.map g (Q.obj.map x.2 (q x.1))
        rw [Functor.map_comp, FintypeCat.comp_apply] }
  left_inv α := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext X
    apply FintypeCat.hom_ext
    rintro ⟨i, f⟩
    have hnat := FunctorToFintypeCat.naturality (polySum p) Q.obj α.hom f ⟨i, 𝟙 (p i)⟩
    have hmap : (polySum p).map f ⟨i, 𝟙 (p i)⟩ = ⟨i, f⟩ :=
      Sigma.ext rfl (heq_of_eq (Category.id_comp f))
    exact hnat.symm.trans (congrArg (α.hom.app X) hmap)
  right_inv q := funext fun i ↦ by
    change Q.obj.map (𝟙 (p i)) (q i) = q i
    rw [Q.obj.map_id, FintypeCat.id_apply]

@[simp] lemma poly_hom_equiv_pi_apply {I : FintypeCat.{u}} (p : I → FintypeCat.{u})
    (Q : PolyCat.{u}) (α : PolyCat.ofSum p ⟶ Q) (i : I) :
    poly_hom_equiv_pi p Q α i = α.hom.app (p i) ⟨i, 𝟙 (p i)⟩ := rfl

@[simp] lemma poly_hom_equiv_pi_symm_app_apply {I : FintypeCat.{u}} (p : I → FintypeCat.{u})
    (Q : PolyCat.{u}) (q : ∀ i : I, Q.obj.obj (p i)) (X : FintypeCat.{u})
    (x : (PolyCat.ofSum p).obj.obj X) :
    ((poly_hom_equiv_pi p Q).symm q).hom.app X x = Q.obj.map x.2 (q x.1) := rfl

/-- Morphisms out of `∑_{i : I} (d i)^y` in `DirCat` are equivalent to `∀ i : I, E(d i)`. -/
def dir_hom_equiv_pi {I : FintypeCat.{u}} (d : I → FintypeCat.{u}) (E : DirCat.{u}) :
    (DirCat.ofSum d ⟶ E) ≃ ∀ i : I, E.obj.obj (op (d i)) where
  toFun α i := α.hom.app (op (d i)) ⟨i, 𝟙 (d i)⟩
  invFun e := ObjectProperty.homMk
    { app := fun X ↦ FintypeCat.homMk fun x : (i : I) × (X.unop ⟶ d i) ↦ E.obj.map x.2.op (e x.1)
      naturality := fun _ _ g ↦ FintypeCat.hom_ext _ _ fun x : (i : I) × (_ ⟶ d i) ↦ by
        change E.obj.map (g.unop ≫ x.2).op (e x.1) = E.obj.map g (E.obj.map x.2.op (e x.1))
        rw [op_comp, E.obj.map_comp, FintypeCat.comp_apply]; rfl }
  left_inv α := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext X
    apply FintypeCat.hom_ext
    rintro ⟨i, f⟩
    have hnat := FunctorToFintypeCat.naturality (dirSum d) E.obj α.hom f.op ⟨i, 𝟙 (d i)⟩
    have hmap : (dirSum d).map f.op ⟨i, 𝟙 (d i)⟩ = ⟨i, f⟩ :=
      Sigma.ext rfl (heq_of_eq (Category.comp_id f))
    exact hnat.symm.trans (congrArg (α.hom.app X) hmap)
  right_inv e := funext fun i ↦ by
    change E.obj.map (𝟙 (d i)).op (e i) = e i
    rw [op_id, E.obj.map_id, FintypeCat.id_apply]

@[simp] lemma dir_hom_equiv_pi_apply {I : FintypeCat.{u}} (d : I → FintypeCat.{u})
    (E : DirCat.{u}) (α : DirCat.ofSum d ⟶ E) (i : I) :
    dir_hom_equiv_pi d E α i = α.hom.app (op (d i)) ⟨i, 𝟙 (d i)⟩ := rfl

@[simp] lemma dir_hom_equiv_pi_symm_app_apply {I : FintypeCat.{u}} (d : I → FintypeCat.{u})
    (E : DirCat.{u}) (e : ∀ i : I, E.obj.obj (op (d i))) (X : FintypeCat.{u}ᵒᵖ)
    (x : (DirCat.ofSum d).obj.obj X) :
    ((dir_hom_equiv_pi d E).symm e).hom.app X x = E.obj.map x.2.op (e x.1) := rfl

/-- Morphisms out of an arbitrary `P : PolyCat` presented via `e : P.obj ≅ polySum p`. -/
def poly_hom_equiv_pi_of_iso {P Q : PolyCat.{u}} {I : FintypeCat.{u}} {p : I → FintypeCat.{u}}
    (e : P.obj ≅ polySum p) : (P ⟶ Q) ≃ ∀ i : I, Q.obj.obj (p i) :=
  (Iso.homCongr (ObjectProperty.isoMk IsPolynomialFunctor (Y := PolyCat.ofSum p) e)
    (Iso.refl Q)).trans (poly_hom_equiv_pi p Q)

@[simp] lemma poly_hom_equiv_pi_of_iso_apply {P Q : PolyCat.{u}} {I : FintypeCat.{u}}
    {p : I → FintypeCat.{u}} (e : P.obj ≅ polySum p) (α : P ⟶ Q) (i : I) :
    poly_hom_equiv_pi_of_iso e α i =
      α.hom.app (p i) (e.inv.app (p i) ⟨i, 𝟙 (p i)⟩) := rfl

/-- Morphisms out of an arbitrary `D : DirCat` presented via `e : D.obj ≅ dirSum d`. -/
def dir_hom_equiv_pi_of_iso {D E : DirCat.{u}} {I : FintypeCat.{u}} {d : I → FintypeCat.{u}}
    (e : D.obj ≅ dirSum d) : (D ⟶ E) ≃ ∀ i : I, E.obj.obj (op (d i)) :=
  (Iso.homCongr (ObjectProperty.isoMk IsDirichletFunctor (Y := DirCat.ofSum d) e)
    (Iso.refl E)).trans (dir_hom_equiv_pi d E)

@[simp] lemma dir_hom_equiv_pi_of_iso_apply {D E : DirCat.{u}} {I : FintypeCat.{u}}
    {d : I → FintypeCat.{u}} (e : D.obj ≅ dirSum d) (α : D ⟶ E) (i : I) :
    dir_hom_equiv_pi_of_iso e α i =
      α.hom.app (op (d i)) (e.inv.app (op (d i)) ⟨i, 𝟙 (d i)⟩) := rfl

/-! ### 3. Explicit morphism count examples -/

/-- The polynomial functor `P = 2 * y^2`. -/
def example33P : PolyCat.{0} :=
  PolyCat.ofSum (I := finCard.{0} 2) fun _ ↦ finCard.{0} 2

/-- The polynomial functor `Q = y + 1`. -/
def example33Q : PolyCat.{0} :=
  PolyCat.ofSum (I := FintypeCat.of Bool) fun b ↦ cond b finOne.{0} finZero.{0}

/-- The Dirichlet functor `D = 2 * 2^y`. -/
def example33D : DirCat.{0} :=
  DirCat.ofSum (I := finCard.{0} 2) fun _ ↦ finCard.{0} 2

/-- The Dirichlet functor `E = 1 + 0^y`. -/
def example33E : DirCat.{0} :=
  DirCat.ofSum (I := FintypeCat.of Bool) fun b ↦ cond b finOne.{0} finZero.{0}

lemma example33P_def :
    example33P = PolyCat.ofSum (I := finCard.{0} 2) fun _ ↦ finCard.{0} 2 := rfl

lemma example33Q_def :
    example33Q =
      PolyCat.ofSum (I := FintypeCat.of Bool) fun b ↦ cond b finOne.{0} finZero.{0} := rfl

lemma example33D_def :
    example33D = DirCat.ofSum (I := finCard.{0} 2) fun _ ↦ finCard.{0} 2 := rfl

lemma example33E_def :
    example33E =
      DirCat.ofSum (I := FintypeCat.of Bool) fun b ↦ cond b finOne.{0} finZero.{0} := rfl

/-- There are `9` polynomial morphisms `2 * y^2 ⟶ y + 1`. -/
theorem example33_poly_PQ_card : Nat.card (example33P ⟶ example33Q) = 9 := by
  let p : finCard.{0} 2 → FintypeCat.{0} := fun _ ↦ finCard.{0} 2
  have heq : example33P = PolyCat.ofSum p := rfl
  rw [heq, Nat.card_congr (poly_hom_equiv_pi p example33Q)]
  change Nat.card ((_ : finCard.{0} 2) →
    (b : Bool) × (cond b finOne.{0} finZero.{0} ⟶ finCard.{0} 2)) = 9
  rw [Nat.card_fun, finCard_card, Nat.card_sigma, Fintype.sum_bool]
  simp only [Bool.cond_true, Bool.cond_false, fintypeHom_card, finCard_card, finOne_card,
    finZero_card]
  norm_num

/-- There are `0` polynomial morphisms `y + 1 ⟶ 2 * y^2`. -/
theorem example33_poly_QP_card : Nat.card (example33Q ⟶ example33P) = 0 := by
  let q : FintypeCat.of Bool → FintypeCat.{0} := fun b ↦ cond b finOne.{0} finZero.{0}
  have heq : example33Q = PolyCat.ofSum q := rfl
  rw [heq, Nat.card_congr (poly_hom_equiv_pi q example33P)]
  have hempty : IsEmpty (∀ b : Bool, example33P.obj.obj (q b)) := ⟨fun f ↦ by
    have h0 : example33P.obj.obj (q false) := f false
    have z : PEmpty.{1} := (h0.2 : finCard.{0} 2 ⟶ finZero.{0}) (ULift.up (0 : Fin 2))
    exact z.elim⟩
  exact Nat.card_of_isEmpty

/-- There is `1` Dirichlet morphism `2 * 2^y ⟶ 1 + 0^y`. -/
theorem example33_dir_DE_card : Nat.card (example33D ⟶ example33E) = 1 := by
  let d : finCard.{0} 2 → FintypeCat.{0} := fun _ ↦ finCard.{0} 2
  have heq : example33D = DirCat.ofSum d := rfl
  rw [heq, Nat.card_congr (dir_hom_equiv_pi d example33E)]
  change Nat.card ((_ : finCard.{0} 2) →
    (b : Bool) × (finCard.{0} 2 ⟶ cond b finOne.{0} finZero.{0})) = 1
  rw [Nat.card_fun, finCard_card, Nat.card_sigma, Fintype.sum_bool]
  simp only [Bool.cond_true, Bool.cond_false, fintypeHom_card, finCard_card, finOne_card,
    finZero_card]
  norm_num

/-- There are `8` Dirichlet morphisms `1 + 0^y ⟶ 2 * 2^y`. -/
theorem example33_dir_ED_card : Nat.card (example33E ⟶ example33D) = 8 := by
  let e : FintypeCat.of Bool → FintypeCat.{0} := fun b ↦ cond b finOne.{0} finZero.{0}
  have heq : example33E = DirCat.ofSum e := rfl
  rw [heq, Nat.card_congr (dir_hom_equiv_pi e example33D)]
  rw [Nat.card_pi, Fintype.prod_bool]
  change Nat.card ((_ : ULift.{0} (Fin 2)) × (finOne.{0} ⟶ finCard.{0} 2)) *
    Nat.card ((_ : ULift.{0} (Fin 2)) × (finZero.{0} ⟶ finCard.{0} 2)) = 8
  rw [Nat.card_sigma, Nat.card_sigma, Finset.sum_const, Finset.sum_const, Finset.card_univ,
    Fintype.card_ulift, Fintype.card_fin, fintypeHom_card, fintypeHom_card, finCard_card,
    finOne_card, finZero_card]
  norm_num

/-! ### 4. Sums, products, initial, and terminal objects in `PolyCat` and `DirCat` -/

/-- Pointwise sum of endofunctors on `FintypeCat`. -/
def polyAddFunctor (F G : FintypeCat.{u} ⥤ FintypeCat.{u}) :
    FintypeCat.{u} ⥤ FintypeCat.{u} where
  obj X := FintypeCat.of (F.obj X ⊕ G.obj X)
  map f := FintypeCat.homMk (Sum.map (F.map f) (G.map f))
  map_id X := FintypeCat.hom_ext _ _ fun x ↦ by
    rcases x with a | b
    · change Sum.inl (F.map (𝟙 X) a) = Sum.inl a; simp
    · change Sum.inr (G.map (𝟙 X) b) = Sum.inr b; simp
  map_comp f g := FintypeCat.hom_ext _ _ fun x ↦ by
    rcases x with a | b
    · change Sum.inl (F.map (f ≫ g) a) = Sum.inl (F.map g (F.map f a)); simp
    · change Sum.inr (G.map (f ≫ g) b) = Sum.inr (G.map g (G.map f b)); simp

/-- Pointwise product of endofunctors on `FintypeCat`. -/
def polyMulFunctor (F G : FintypeCat.{u} ⥤ FintypeCat.{u}) :
    FintypeCat.{u} ⥤ FintypeCat.{u} where
  obj X := FintypeCat.of (F.obj X × G.obj X)
  map f := FintypeCat.homMk (Prod.map (F.map f) (G.map f))
  map_id X := FintypeCat.hom_ext _ _ fun ⟨a, b⟩ ↦ by
    change (F.map (𝟙 X) a, G.map (𝟙 X) b) = (a, b); simp
  map_comp f g := FintypeCat.hom_ext _ _ fun ⟨a, b⟩ ↦ by
    change (F.map (f ≫ g) a, G.map (f ≫ g) b) =
      (F.map g (F.map f a), G.map g (G.map f b)); simp

/-- Pointwise sum of presheaves `FintypeCatᵒᵖ ⥤ FintypeCat`. -/
def dirAddFunctor (F G : FintypeCat.{u}ᵒᵖ ⥤ FintypeCat.{u}) :
    FintypeCat.{u}ᵒᵖ ⥤ FintypeCat.{u} where
  obj X := FintypeCat.of (F.obj X ⊕ G.obj X)
  map f := FintypeCat.homMk (Sum.map (F.map f) (G.map f))
  map_id X := FintypeCat.hom_ext _ _ fun x ↦ by
    rcases x with a | b
    · change Sum.inl (F.map (𝟙 X) a) = Sum.inl a; simp
    · change Sum.inr (G.map (𝟙 X) b) = Sum.inr b; simp
  map_comp f g := FintypeCat.hom_ext _ _ fun x ↦ by
    rcases x with a | b
    · change Sum.inl (F.map (f ≫ g) a) = Sum.inl (F.map g (F.map f a)); simp
    · change Sum.inr (G.map (f ≫ g) b) = Sum.inr (G.map g (G.map f b)); simp

/-- Pointwise product of presheaves `FintypeCatᵒᵖ ⥤ FintypeCat`. -/
def dirMulFunctor (F G : FintypeCat.{u}ᵒᵖ ⥤ FintypeCat.{u}) :
    FintypeCat.{u}ᵒᵖ ⥤ FintypeCat.{u} where
  obj X := FintypeCat.of (F.obj X × G.obj X)
  map f := FintypeCat.homMk (Prod.map (F.map f) (G.map f))
  map_id X := FintypeCat.hom_ext _ _ fun ⟨a, b⟩ ↦ by
    change (F.map (𝟙 X) a, G.map (𝟙 X) b) = (a, b); simp
  map_comp f g := FintypeCat.hom_ext _ _ fun ⟨a, b⟩ ↦ by
    change (F.map (f ≫ g) a, G.map (f ≫ g) b) =
      (F.map g (F.map f a), G.map g (G.map f b)); simp

private def polyAddFunctor_iso_of_iso {F₁ F₂ G₁ G₂ : FintypeCat.{u} ⥤ FintypeCat.{u}}
    (eF : F₁ ≅ F₂) (eG : G₁ ≅ G₂) : polyAddFunctor F₁ G₁ ≅ polyAddFunctor F₂ G₂ :=
  NatIso.ofComponents
    (fun X ↦
      { hom := FintypeCat.homMk (X := (polyAddFunctor F₁ G₁).obj X)
          (Y := (polyAddFunctor F₂ G₂).obj X) (Sum.map (eF.hom.app X) (eG.hom.app X))
        inv := FintypeCat.homMk (X := (polyAddFunctor F₂ G₂).obj X)
          (Y := (polyAddFunctor F₁ G₁).obj X) (Sum.map (eF.inv.app X) (eG.inv.app X))
        hom_inv_id := FintypeCat.hom_ext _ _ fun x : F₁.obj X ⊕ G₁.obj X ↦ by
          rcases x with a | b
          · exact congrArg Sum.inl (congrArg (fun m : F₁.obj X ⟶ F₁.obj X ↦ m a)
              (eF.hom_inv_id_app X))
          · exact congrArg Sum.inr (congrArg (fun m : G₁.obj X ⟶ G₁.obj X ↦ m b)
              (eG.hom_inv_id_app X))
        inv_hom_id := FintypeCat.hom_ext _ _ fun x : F₂.obj X ⊕ G₂.obj X ↦ by
          rcases x with a | b
          · exact congrArg Sum.inl (congrArg (fun m : F₂.obj X ⟶ F₂.obj X ↦ m a)
              (eF.inv_hom_id_app X))
          · exact congrArg Sum.inr (congrArg (fun m : G₂.obj X ⟶ G₂.obj X ↦ m b)
              (eG.inv_hom_id_app X)) })
    (fun f ↦ FintypeCat.hom_ext _ _ fun x : F₁.obj _ ⊕ G₁.obj _ ↦ by
      rcases x with a | b
      · exact congrArg Sum.inl (FunctorToFintypeCat.naturality F₁ F₂ eF.hom f a)
      · exact congrArg Sum.inr (FunctorToFintypeCat.naturality G₁ G₂ eG.hom f b))

private def polyMulFunctor_iso_of_iso {F₁ F₂ G₁ G₂ : FintypeCat.{u} ⥤ FintypeCat.{u}}
    (eF : F₁ ≅ F₂) (eG : G₁ ≅ G₂) : polyMulFunctor F₁ G₁ ≅ polyMulFunctor F₂ G₂ :=
  NatIso.ofComponents
    (fun X ↦
      { hom := FintypeCat.homMk (Prod.map (eF.hom.app X) (eG.hom.app X))
        inv := FintypeCat.homMk (Prod.map (eF.inv.app X) (eG.inv.app X))
        hom_inv_id := FintypeCat.hom_ext _ _ fun ⟨a, b⟩ ↦ Prod.ext
          (congrArg (fun m : F₁.obj X ⟶ F₁.obj X ↦ m a) (eF.hom_inv_id_app X))
          (congrArg (fun m : G₁.obj X ⟶ G₁.obj X ↦ m b) (eG.hom_inv_id_app X))
        inv_hom_id := FintypeCat.hom_ext _ _ fun ⟨a, b⟩ ↦ Prod.ext
          (congrArg (fun m : F₂.obj X ⟶ F₂.obj X ↦ m a) (eF.inv_hom_id_app X))
          (congrArg (fun m : G₂.obj X ⟶ G₂.obj X ↦ m b) (eG.inv_hom_id_app X)) })
    (fun f ↦ FintypeCat.hom_ext _ _ fun ⟨a, b⟩ ↦ Prod.ext
      (FunctorToFintypeCat.naturality F₁ F₂ eF.hom f a)
      (FunctorToFintypeCat.naturality G₁ G₂ eG.hom f b))

private def dirAddFunctor_iso_of_iso {F₁ F₂ G₁ G₂ : FintypeCat.{u}ᵒᵖ ⥤ FintypeCat.{u}}
    (eF : F₁ ≅ F₂) (eG : G₁ ≅ G₂) : dirAddFunctor F₁ G₁ ≅ dirAddFunctor F₂ G₂ :=
  NatIso.ofComponents
    (fun X ↦
      { hom := FintypeCat.homMk (X := (dirAddFunctor F₁ G₁).obj X)
          (Y := (dirAddFunctor F₂ G₂).obj X) (Sum.map (eF.hom.app X) (eG.hom.app X))
        inv := FintypeCat.homMk (X := (dirAddFunctor F₂ G₂).obj X)
          (Y := (dirAddFunctor F₁ G₁).obj X) (Sum.map (eF.inv.app X) (eG.inv.app X))
        hom_inv_id := FintypeCat.hom_ext _ _ fun x : F₁.obj X ⊕ G₁.obj X ↦ by
          rcases x with a | b
          · exact congrArg Sum.inl (congrArg (fun m : F₁.obj X ⟶ F₁.obj X ↦ m a)
              (eF.hom_inv_id_app X))
          · exact congrArg Sum.inr (congrArg (fun m : G₁.obj X ⟶ G₁.obj X ↦ m b)
              (eG.hom_inv_id_app X))
        inv_hom_id := FintypeCat.hom_ext _ _ fun x : F₂.obj X ⊕ G₂.obj X ↦ by
          rcases x with a | b
          · exact congrArg Sum.inl (congrArg (fun m : F₂.obj X ⟶ F₂.obj X ↦ m a)
              (eF.inv_hom_id_app X))
          · exact congrArg Sum.inr (congrArg (fun m : G₂.obj X ⟶ G₂.obj X ↦ m b)
              (eG.inv_hom_id_app X)) })
    (fun f ↦ FintypeCat.hom_ext _ _ fun x : F₁.obj _ ⊕ G₁.obj _ ↦ by
      rcases x with a | b
      · exact congrArg Sum.inl (FunctorToFintypeCat.naturality F₁ F₂ eF.hom f a)
      · exact congrArg Sum.inr (FunctorToFintypeCat.naturality G₁ G₂ eG.hom f b))

private def dirMulFunctor_iso_of_iso {F₁ F₂ G₁ G₂ : FintypeCat.{u}ᵒᵖ ⥤ FintypeCat.{u}}
    (eF : F₁ ≅ F₂) (eG : G₁ ≅ G₂) : dirMulFunctor F₁ G₁ ≅ dirMulFunctor F₂ G₂ :=
  NatIso.ofComponents
    (fun X ↦
      { hom := FintypeCat.homMk (Prod.map (eF.hom.app X) (eG.hom.app X))
        inv := FintypeCat.homMk (Prod.map (eF.inv.app X) (eG.inv.app X))
        hom_inv_id := FintypeCat.hom_ext _ _ fun ⟨a, b⟩ ↦ Prod.ext
          (congrArg (fun m : F₁.obj X ⟶ F₁.obj X ↦ m a) (eF.hom_inv_id_app X))
          (congrArg (fun m : G₁.obj X ⟶ G₁.obj X ↦ m b) (eG.hom_inv_id_app X))
        inv_hom_id := FintypeCat.hom_ext _ _ fun ⟨a, b⟩ ↦ Prod.ext
          (congrArg (fun m : F₂.obj X ⟶ F₂.obj X ↦ m a) (eF.inv_hom_id_app X))
          (congrArg (fun m : G₂.obj X ⟶ G₂.obj X ↦ m b) (eG.inv_hom_id_app X)) })
    (fun f ↦ FintypeCat.hom_ext _ _ fun ⟨a, b⟩ ↦ Prod.ext
      (FunctorToFintypeCat.naturality F₁ F₂ eF.hom f a)
      (FunctorToFintypeCat.naturality G₁ G₂ eG.hom f b))

/-- Natural isomorphism `polyAddFunctor (polySum p) (polySum q) ≅ polySum (Sum.elim p q)`. -/
def polySum_add_natIso {I J : FintypeCat.{u}} (p : I → FintypeCat.{u})
    (q : J → FintypeCat.{u}) :
    polyAddFunctor (polySum p) (polySum q) ≅
      polySum (I := FintypeCat.of (I ⊕ J)) (Sum.elim p q) :=
  NatIso.ofComponents
    (fun X ↦
      { hom := FintypeCat.homMk
          (X := (polyAddFunctor (polySum p) (polySum q)).obj X)
          (Y := (polySum (I := FintypeCat.of (I ⊕ J)) (Sum.elim p q)).obj X)
          (Sum.elim (fun x : (i : I) × (p i ⟶ X) ↦ (⟨Sum.inl x.1, x.2⟩ :
            (ij : FintypeCat.of (I ⊕ J)) × (Sum.elim p q ij ⟶ X)))
            (fun y : (j : J) × (q j ⟶ X) ↦ (⟨Sum.inr y.1, y.2⟩ :
              (ij : FintypeCat.of (I ⊕ J)) × (Sum.elim p q ij ⟶ X))))
        inv := FintypeCat.homMk
          (X := (polySum (I := FintypeCat.of (I ⊕ J)) (Sum.elim p q)).obj X)
          (Y := (polyAddFunctor (polySum p) (polySum q)).obj X)
          fun ⟨ij, h⟩ ↦ match ij with
            | Sum.inl i => Sum.inl ⟨i, h⟩
            | Sum.inr j => Sum.inr ⟨j, h⟩
        hom_inv_id := FintypeCat.hom_ext _ _ fun x :
            (polySum p).obj X ⊕ (polySum q).obj X ↦ by
          rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
        inv_hom_id := FintypeCat.hom_ext _ _ fun ⟨ij, _⟩ ↦ by rcases ij with _ | _ <;> rfl })
    (fun _ ↦ FintypeCat.hom_ext _ _ fun x : (polySum p).obj _ ⊕ (polySum q).obj _ ↦ by
      rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl)

/-- Natural isomorphism between `polyMulFunctor (polySum p) (polySum q)` and the corresponding
`polySum` over `I × J`. -/
def polySum_mul_natIso {I J : FintypeCat.{u}} (p : I → FintypeCat.{u})
    (q : J → FintypeCat.{u}) :
    polyMulFunctor (polySum p) (polySum q) ≅
      polySum (I := FintypeCat.of (I × J)) (fun ij ↦ FintypeCat.of (p ij.1 ⊕ q ij.2)) :=
  NatIso.ofComponents
    (fun _ ↦
      { hom := FintypeCat.homMk fun ⟨⟨i, f⟩, ⟨j, g⟩⟩ ↦ ⟨(i, j), FintypeCat.homMk (Sum.elim f g)⟩
        inv := FintypeCat.homMk fun ⟨⟨i, j⟩, h⟩ ↦
          (⟨i, FintypeCat.homMk (h ∘ Sum.inl)⟩, ⟨j, FintypeCat.homMk (h ∘ Sum.inr)⟩)
        hom_inv_id := FintypeCat.hom_ext _ _ fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by
          refine Prod.ext (Sigma.ext rfl (heq_of_eq ?_)) (Sigma.ext rfl (heq_of_eq ?_)) <;>
            exact FintypeCat.hom_ext _ _ fun _ ↦ rfl
        inv_hom_id := FintypeCat.hom_ext _ _ fun ⟨⟨_, _⟩, _⟩ ↦ Sigma.ext rfl (heq_of_eq
          (FintypeCat.hom_ext _ _ fun x ↦ by rcases x with _ | _ <;> rfl)) })
    (fun _ ↦ FintypeCat.hom_ext _ _ fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ Sigma.ext rfl (heq_of_eq
      (FintypeCat.hom_ext _ _ fun x ↦ by rcases x with _ | _ <;> rfl)))

/-- Natural isomorphism `dirAddFunctor (dirSum d) (dirSum e) ≅ dirSum (Sum.elim d e)`. -/
def dirSum_add_natIso {I J : FintypeCat.{u}} (d : I → FintypeCat.{u})
    (e : J → FintypeCat.{u}) :
    dirAddFunctor (dirSum d) (dirSum e) ≅
      dirSum (I := FintypeCat.of (I ⊕ J)) (Sum.elim d e) :=
  NatIso.ofComponents
    (fun X ↦
      { hom := FintypeCat.homMk
          (X := (dirAddFunctor (dirSum d) (dirSum e)).obj X)
          (Y := (dirSum (I := FintypeCat.of (I ⊕ J)) (Sum.elim d e)).obj X)
          (Sum.elim (fun x : (i : I) × (X.unop ⟶ d i) ↦ (⟨Sum.inl x.1, x.2⟩ :
            (ij : FintypeCat.of (I ⊕ J)) × (X.unop ⟶ Sum.elim d e ij)))
            (fun y : (j : J) × (X.unop ⟶ e j) ↦ (⟨Sum.inr y.1, y.2⟩ :
              (ij : FintypeCat.of (I ⊕ J)) × (X.unop ⟶ Sum.elim d e ij))))
        inv := FintypeCat.homMk
          (X := (dirSum (I := FintypeCat.of (I ⊕ J)) (Sum.elim d e)).obj X)
          (Y := (dirAddFunctor (dirSum d) (dirSum e)).obj X)
          fun ⟨ij, h⟩ ↦ match ij with
            | Sum.inl i => Sum.inl ⟨i, h⟩
            | Sum.inr j => Sum.inr ⟨j, h⟩
        hom_inv_id := FintypeCat.hom_ext _ _ fun x :
            (dirSum d).obj X ⊕ (dirSum e).obj X ↦ by
          rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
        inv_hom_id := FintypeCat.hom_ext _ _ fun ⟨ij, _⟩ ↦ by rcases ij with _ | _ <;> rfl })
    (fun _ ↦ FintypeCat.hom_ext _ _ fun x : (dirSum d).obj _ ⊕ (dirSum e).obj _ ↦ by
      rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl)

/-- Natural isomorphism between `dirMulFunctor (dirSum d) (dirSum e)` and the corresponding
`dirSum` over `I × J`. -/
def dirSum_mul_natIso {I J : FintypeCat.{u}} (d : I → FintypeCat.{u})
    (e : J → FintypeCat.{u}) :
    dirMulFunctor (dirSum d) (dirSum e) ≅
      dirSum (I := FintypeCat.of (I × J)) (fun ij ↦ FintypeCat.of (d ij.1 × e ij.2)) :=
  NatIso.ofComponents
    (fun _ ↦
      { hom := FintypeCat.homMk fun ⟨⟨i, f⟩, ⟨j, g⟩⟩ ↦
          ⟨(i, j), FintypeCat.homMk fun x ↦ (f x, g x)⟩
        inv := FintypeCat.homMk fun ⟨⟨i, j⟩, h⟩ ↦
          (⟨i, FintypeCat.homMk fun x ↦ (h x).1⟩, ⟨j, FintypeCat.homMk fun x ↦ (h x).2⟩)
        hom_inv_id := FintypeCat.hom_ext _ _ fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
        inv_hom_id := FintypeCat.hom_ext _ _ fun ⟨⟨_, _⟩, _⟩ ↦ rfl })
    (fun _ ↦ FintypeCat.hom_ext _ _ fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl)

/-- The pointwise sum of two polynomial functors is a polynomial functor. -/
lemma isPolynomialFunctor_polyAddFunctor {P Q : FintypeCat.{u} ⥤ FintypeCat.{u}}
    (hP : IsPolynomialFunctor P) (hQ : IsPolynomialFunctor Q) :
    IsPolynomialFunctor (polyAddFunctor P Q) := by
  obtain ⟨I, p, ⟨eP⟩⟩ := hP
  obtain ⟨J, q, ⟨eQ⟩⟩ := hQ
  exact ⟨FintypeCat.of (I ⊕ J), Sum.elim p q,
    ⟨(polyAddFunctor_iso_of_iso eP eQ).trans (polySum_add_natIso p q)⟩⟩

/-- The pointwise product of two polynomial functors is a polynomial functor. -/
lemma isPolynomialFunctor_polyMulFunctor {P Q : FintypeCat.{u} ⥤ FintypeCat.{u}}
    (hP : IsPolynomialFunctor P) (hQ : IsPolynomialFunctor Q) :
    IsPolynomialFunctor (polyMulFunctor P Q) := by
  obtain ⟨I, p, ⟨eP⟩⟩ := hP
  obtain ⟨J, q, ⟨eQ⟩⟩ := hQ
  exact ⟨FintypeCat.of (I × J), fun ij ↦ FintypeCat.of (p ij.1 ⊕ q ij.2),
    ⟨(polyMulFunctor_iso_of_iso eP eQ).trans (polySum_mul_natIso p q)⟩⟩

/-- The pointwise sum of two Dirichlet functors is a Dirichlet functor. -/
lemma isDirichletFunctor_dirAddFunctor {D E : FintypeCat.{u}ᵒᵖ ⥤ FintypeCat.{u}}
    (hD : IsDirichletFunctor D) (hE : IsDirichletFunctor E) :
    IsDirichletFunctor (dirAddFunctor D E) := by
  obtain ⟨I, d, ⟨eD⟩⟩ := hD
  obtain ⟨J, e, ⟨eE⟩⟩ := hE
  exact ⟨FintypeCat.of (I ⊕ J), Sum.elim d e,
    ⟨(dirAddFunctor_iso_of_iso eD eE).trans (dirSum_add_natIso d e)⟩⟩

/-- The pointwise product of two Dirichlet functors is a Dirichlet functor. -/
lemma isDirichletFunctor_dirMulFunctor {D E : FintypeCat.{u}ᵒᵖ ⥤ FintypeCat.{u}}
    (hD : IsDirichletFunctor D) (hE : IsDirichletFunctor E) :
    IsDirichletFunctor (dirMulFunctor D E) := by
  obtain ⟨I, d, ⟨eD⟩⟩ := hD
  obtain ⟨J, e, ⟨eE⟩⟩ := hE
  exact ⟨FintypeCat.of (I × J), fun ij ↦ FintypeCat.of (d ij.1 × e ij.2),
    ⟨(dirMulFunctor_iso_of_iso eD eE).trans (dirSum_mul_natIso d e)⟩⟩

/-- Algebraic sum `P + Q` of polynomial functors in `PolyCat`. -/
def polyAdd (P Q : PolyCat.{u}) : PolyCat.{u} :=
  ⟨polyAddFunctor P.obj Q.obj, isPolynomialFunctor_polyAddFunctor P.property Q.property⟩

/-- Algebraic product `P × Q` of polynomial functors in `PolyCat`. -/
def polyMul (P Q : PolyCat.{u}) : PolyCat.{u} :=
  ⟨polyMulFunctor P.obj Q.obj, isPolynomialFunctor_polyMulFunctor P.property Q.property⟩

/-- Algebraic sum `D + E` of Dirichlet functors in `DirCat`. -/
def dirAdd (D E : DirCat.{u}) : DirCat.{u} :=
  ⟨dirAddFunctor D.obj E.obj, isDirichletFunctor_dirAddFunctor D.property E.property⟩

/-- Algebraic product `D × E` of Dirichlet functors in `DirCat`. -/
def dirMul (D E : DirCat.{u}) : DirCat.{u} :=
  ⟨dirMulFunctor D.obj E.obj, isDirichletFunctor_dirMulFunctor D.property E.property⟩

/-- The algebraic sum of two sums of co-representables is isomorphic to the combined sum. -/
def polySum_add_iso {I J : FintypeCat.{u}} (p : I → FintypeCat.{u}) (q : J → FintypeCat.{u}) :
    polyAdd (PolyCat.ofSum p) (PolyCat.ofSum q) ≅
      PolyCat.ofSum (I := FintypeCat.of (I ⊕ J)) (Sum.elim p q) :=
  ObjectProperty.isoMk IsPolynomialFunctor
    (X := polyAdd (PolyCat.ofSum p) (PolyCat.ofSum q))
    (Y := PolyCat.ofSum (I := FintypeCat.of (I ⊕ J)) (Sum.elim p q)) (polySum_add_natIso p q)

/-- The algebraic product of two sums of co-representables distributes over exponents via `+`. -/
def polySum_mul_iso {I J : FintypeCat.{u}} (p : I → FintypeCat.{u}) (q : J → FintypeCat.{u}) :
    polyMul (PolyCat.ofSum p) (PolyCat.ofSum q) ≅
      PolyCat.ofSum (I := FintypeCat.of (I × J)) (fun ij ↦ FintypeCat.of (p ij.1 ⊕ q ij.2)) :=
  ObjectProperty.isoMk IsPolynomialFunctor
    (X := polyMul (PolyCat.ofSum p) (PolyCat.ofSum q))
    (Y := PolyCat.ofSum (I := FintypeCat.of (I × J)) (fun ij ↦ FintypeCat.of (p ij.1 ⊕ q ij.2)))
    (polySum_mul_natIso p q)

/-- The algebraic sum of two sums of contra-representables is isomorphic to the combined sum. -/
def dirSum_add_iso {I J : FintypeCat.{u}} (d : I → FintypeCat.{u}) (e : J → FintypeCat.{u}) :
    dirAdd (DirCat.ofSum d) (DirCat.ofSum e) ≅
      DirCat.ofSum (I := FintypeCat.of (I ⊕ J)) (Sum.elim d e) :=
  ObjectProperty.isoMk IsDirichletFunctor
    (X := dirAdd (DirCat.ofSum d) (DirCat.ofSum e))
    (Y := DirCat.ofSum (I := FintypeCat.of (I ⊕ J)) (Sum.elim d e)) (dirSum_add_natIso d e)

/-- The algebraic product of two sums of contra-representables multiplies base objects via `×`. -/
def dirSum_mul_iso {I J : FintypeCat.{u}} (d : I → FintypeCat.{u}) (e : J → FintypeCat.{u}) :
    dirMul (DirCat.ofSum d) (DirCat.ofSum e) ≅
      DirCat.ofSum (I := FintypeCat.of (I × J)) (fun ij ↦ FintypeCat.of (d ij.1 × e ij.2)) :=
  ObjectProperty.isoMk IsDirichletFunctor
    (X := dirMul (DirCat.ofSum d) (DirCat.ofSum e))
    (Y := DirCat.ofSum (I := FintypeCat.of (I × J)) (fun ij ↦ FintypeCat.of (d ij.1 × e ij.2)))
    (dirSum_mul_natIso d e)

/-- The zero polynomial functor `0` is initial in `PolyCat`. -/
def PolyCat.isInitialZero : IsInitial PolyCat.zero.{u} :=
  IsInitial.ofUniqueHom
    (fun _ ↦ ObjectProperty.homMk
      { app := fun _ ↦ FintypeCat.homMk fun x : (_ : PEmpty.{u + 1}) × _ ↦ PEmpty.elim x.1
        naturality := fun _ _ _ ↦ FintypeCat.hom_ext _ _ fun x : (_ : PEmpty.{u + 1}) × _ ↦
          PEmpty.elim x.1 })
    (fun _ _ ↦ ObjectProperty.hom_ext IsPolynomialFunctor (NatTrans.ext (funext fun _ ↦
      FintypeCat.hom_ext _ _ fun x : (_ : PEmpty.{u + 1}) × _ ↦ PEmpty.elim x.1)))

/-- The constant polynomial functor `1` is terminal in `PolyCat`. -/
def PolyCat.isTerminalOne : IsTerminal PolyCat.one.{u} :=
  IsTerminal.ofUniqueHom
    (fun _ ↦ ObjectProperty.homMk
      { app := fun X ↦ FintypeCat.homMk fun _ ↦ ⟨PUnit.unit, finZeroTo X⟩
        naturality := fun _ _ f ↦ FintypeCat.hom_ext _ _ fun _ ↦
          Sigma.ext rfl (heq_of_eq (finZeroTo_comp f).symm) })
    (fun _ m ↦ ObjectProperty.hom_ext IsPolynomialFunctor (NatTrans.ext (funext fun X ↦
      FintypeCat.hom_ext _ _ fun x ↦
        let y : (_ : PUnit.{u + 1}) × (finZero.{u} ⟶ X) := m.hom.app X x
        Sigma.ext (PUnit.ext y.1 PUnit.unit) (heq_of_eq (finZeroTo_unique y.2)))))

/-- Left coprojection `P ⟶ polyAdd P Q` in `PolyCat`. -/
def PolyCat.polyAddInl (P Q : PolyCat.{u}) : P ⟶ polyAdd P Q :=
  ObjectProperty.homMk (X := P) (Y := polyAdd P Q)
    { app := fun X ↦ FintypeCat.homMk (X := P.obj.obj X) (Y := (polyAdd P Q).obj.obj X) Sum.inl
      naturality := fun _ _ _ ↦ rfl }

/-- Right coprojection `Q ⟶ polyAdd P Q` in `PolyCat`. -/
def PolyCat.polyAddInr (P Q : PolyCat.{u}) : Q ⟶ polyAdd P Q :=
  ObjectProperty.homMk (X := Q) (Y := polyAdd P Q)
    { app := fun X ↦ FintypeCat.homMk (X := Q.obj.obj X) (Y := (polyAdd P Q).obj.obj X) Sum.inr
      naturality := fun _ _ _ ↦ rfl }

/-- Copairing `polyAdd P Q ⟶ T` of morphisms out of `P` and `Q` in `PolyCat`. -/
def PolyCat.polyAddDesc {P Q T : PolyCat.{u}} (f : P ⟶ T) (g : Q ⟶ T) : polyAdd P Q ⟶ T :=
  ObjectProperty.homMk (X := polyAdd P Q) (Y := T)
    { app := fun X ↦ FintypeCat.homMk (X := (polyAdd P Q).obj.obj X) (Y := T.obj.obj X)
        (Sum.elim (f.hom.app X) (g.hom.app X))
      naturality := fun _ _ h ↦ FintypeCat.hom_ext _ _ fun z : P.obj.obj _ ⊕ Q.obj.obj _ ↦ by
        rcases z with x | y
        · exact FunctorToFintypeCat.naturality P.obj T.obj f.hom h x
        · exact FunctorToFintypeCat.naturality Q.obj T.obj g.hom h y }

@[simp] lemma PolyCat.polyAddInl_app_apply (P Q : PolyCat.{u}) (X : FintypeCat.{u})
    (x : P.obj.obj X) : (PolyCat.polyAddInl P Q).hom.app X x = Sum.inl x := rfl

@[simp] lemma PolyCat.polyAddInr_app_apply (P Q : PolyCat.{u}) (X : FintypeCat.{u})
    (y : Q.obj.obj X) : (PolyCat.polyAddInr P Q).hom.app X y = Sum.inr y := rfl

@[simp] lemma PolyCat.polyAddDesc_app_inl {P Q T : PolyCat.{u}} (f : P ⟶ T) (g : Q ⟶ T)
    (X : FintypeCat.{u}) (x : P.obj.obj X) :
    (PolyCat.polyAddDesc f g).hom.app X (Sum.inl x) = f.hom.app X x := rfl

@[simp] lemma PolyCat.polyAddDesc_app_inr {P Q T : PolyCat.{u}} (f : P ⟶ T) (g : Q ⟶ T)
    (X : FintypeCat.{u}) (y : Q.obj.obj X) :
    (PolyCat.polyAddDesc f g).hom.app X (Sum.inr y) = g.hom.app X y := rfl

/-- The binary cofan for `polyAdd P Q` in `PolyCat`. -/
def PolyCat.polyAddCofan (P Q : PolyCat.{u}) : BinaryCofan P Q :=
  BinaryCofan.mk (PolyCat.polyAddInl P Q) (PolyCat.polyAddInr P Q)

/-- The pointwise sum `polyAdd P Q` is the categorical coproduct in `PolyCat`. -/
def PolyCat.polyAddIsColimit (P Q : PolyCat.{u}) : IsColimit (PolyCat.polyAddCofan P Q) :=
  BinaryCofan.IsColimit.mk _ PolyCat.polyAddDesc
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ m hm₁ hm₂ ↦ ObjectProperty.hom_ext IsPolynomialFunctor (NatTrans.ext (funext fun X ↦
      FintypeCat.hom_ext _ _ fun z : P.obj.obj X ⊕ Q.obj.obj X ↦ by
        rcases z with x | y
        · exact congrArg (fun α : P ⟶ _ ↦ α.hom.app X x) hm₁
        · exact congrArg (fun α : Q ⟶ _ ↦ α.hom.app X y) hm₂)))

/-- First projection `polyMul P Q ⟶ P` in `PolyCat`. -/
def PolyCat.polyMulFst (P Q : PolyCat.{u}) : polyMul P Q ⟶ P :=
  ObjectProperty.homMk (X := polyMul P Q) (Y := P)
    { app := fun _ ↦ FintypeCat.homMk Prod.fst
      naturality := fun _ _ _ ↦ rfl }

/-- Second projection `polyMul P Q ⟶ Q` in `PolyCat`. -/
def PolyCat.polyMulSnd (P Q : PolyCat.{u}) : polyMul P Q ⟶ Q :=
  ObjectProperty.homMk (X := polyMul P Q) (Y := Q)
    { app := fun _ ↦ FintypeCat.homMk Prod.snd
      naturality := fun _ _ _ ↦ rfl }

/-- Pairing `T ⟶ polyMul P Q` of morphisms into `P` and `Q` in `PolyCat`. -/
def PolyCat.polyMulLift {P Q T : PolyCat.{u}} (f : T ⟶ P) (g : T ⟶ Q) : T ⟶ polyMul P Q :=
  ObjectProperty.homMk (X := T) (Y := polyMul P Q)
    { app := fun X ↦ FintypeCat.homMk fun t ↦ (f.hom.app X t, g.hom.app X t)
      naturality := fun _ _ h ↦ FintypeCat.hom_ext _ _ fun t ↦ Prod.ext
        (FunctorToFintypeCat.naturality T.obj P.obj f.hom h t)
        (FunctorToFintypeCat.naturality T.obj Q.obj g.hom h t) }

@[simp] lemma PolyCat.polyMulFst_app_apply (P Q : PolyCat.{u}) (X : FintypeCat.{u})
    (z : (polyMul P Q).obj.obj X) : (PolyCat.polyMulFst P Q).hom.app X z = z.1 := rfl

@[simp] lemma PolyCat.polyMulSnd_app_apply (P Q : PolyCat.{u}) (X : FintypeCat.{u})
    (z : (polyMul P Q).obj.obj X) : (PolyCat.polyMulSnd P Q).hom.app X z = z.2 := rfl

@[simp] lemma PolyCat.polyMulLift_app_apply {P Q T : PolyCat.{u}} (f : T ⟶ P) (g : T ⟶ Q)
    (X : FintypeCat.{u}) (t : T.obj.obj X) :
    (PolyCat.polyMulLift f g).hom.app X t = (f.hom.app X t, g.hom.app X t) := rfl

/-- The binary fan for `polyMul P Q` in `PolyCat`. -/
def PolyCat.polyMulFan (P Q : PolyCat.{u}) : BinaryFan P Q :=
  BinaryFan.mk (PolyCat.polyMulFst P Q) (PolyCat.polyMulSnd P Q)

/-- The pointwise product `polyMul P Q` is the categorical product in `PolyCat`. -/
def PolyCat.polyMulIsLimit (P Q : PolyCat.{u}) : IsLimit (PolyCat.polyMulFan P Q) :=
  BinaryFan.IsLimit.mk _ PolyCat.polyMulLift
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ _ hm₁ hm₂ ↦ ObjectProperty.hom_ext IsPolynomialFunctor (NatTrans.ext (funext fun X ↦
      FintypeCat.hom_ext _ _ fun t ↦ Prod.ext
        (congrArg (fun α : _ ⟶ P ↦ α.hom.app X t) hm₁)
        (congrArg (fun α : _ ⟶ Q ↦ α.hom.app X t) hm₂))))

/-- The zero Dirichlet functor `0` is initial in `DirCat`. -/
def DirCat.isInitialZero : IsInitial DirCat.zero.{u} :=
  IsInitial.ofUniqueHom
    (fun _ ↦ ObjectProperty.homMk
      { app := fun _ ↦ FintypeCat.homMk fun x : (_ : PEmpty.{u + 1}) × _ ↦ PEmpty.elim x.1
        naturality := fun _ _ _ ↦ FintypeCat.hom_ext _ _ fun x : (_ : PEmpty.{u + 1}) × _ ↦
          PEmpty.elim x.1 })
    (fun _ _ ↦ ObjectProperty.hom_ext IsDirichletFunctor (NatTrans.ext (funext fun _ ↦
      FintypeCat.hom_ext _ _ fun x : (_ : PEmpty.{u + 1}) × _ ↦ PEmpty.elim x.1)))

/-- The constant Dirichlet functor `1 = 1^y` is terminal in `DirCat`. -/
def DirCat.isTerminalOne : IsTerminal DirCat.one.{u} :=
  IsTerminal.ofUniqueHom
    (fun _ ↦ ObjectProperty.homMk
      { app := fun X ↦ FintypeCat.homMk fun _ ↦ ⟨PUnit.unit, finToOne X.unop⟩
        naturality := fun _ _ f ↦ FintypeCat.hom_ext _ _ fun _ ↦
          Sigma.ext rfl (heq_of_eq (comp_finToOne f.unop).symm) })
    (fun _ m ↦ ObjectProperty.hom_ext IsDirichletFunctor (NatTrans.ext (funext fun X ↦
      FintypeCat.hom_ext _ _ fun x ↦
        let y : (_ : PUnit.{u + 1}) × (X.unop ⟶ finOne.{u}) := m.hom.app X x
        Sigma.ext (PUnit.ext y.1 PUnit.unit) (heq_of_eq (finToOne_unique y.2)))))

/-- Left coprojection `D ⟶ dirAdd D E` in `DirCat`. -/
def DirCat.dirAddInl (D E : DirCat.{u}) : D ⟶ dirAdd D E :=
  ObjectProperty.homMk (X := D) (Y := dirAdd D E)
    { app := fun X ↦ FintypeCat.homMk (X := D.obj.obj X) (Y := (dirAdd D E).obj.obj X) Sum.inl
      naturality := fun _ _ _ ↦ rfl }

/-- Right coprojection `E ⟶ dirAdd D E` in `DirCat`. -/
def DirCat.dirAddInr (D E : DirCat.{u}) : E ⟶ dirAdd D E :=
  ObjectProperty.homMk (X := E) (Y := dirAdd D E)
    { app := fun X ↦ FintypeCat.homMk (X := E.obj.obj X) (Y := (dirAdd D E).obj.obj X) Sum.inr
      naturality := fun _ _ _ ↦ rfl }

/-- Copairing `dirAdd D E ⟶ F` of morphisms out of `D` and `E` in `DirCat`. -/
def DirCat.dirAddDesc {D E F : DirCat.{u}} (f : D ⟶ F) (g : E ⟶ F) : dirAdd D E ⟶ F :=
  ObjectProperty.homMk (X := dirAdd D E) (Y := F)
    { app := fun X ↦ FintypeCat.homMk (X := (dirAdd D E).obj.obj X) (Y := F.obj.obj X)
        (Sum.elim (f.hom.app X) (g.hom.app X))
      naturality := fun _ _ h ↦ FintypeCat.hom_ext _ _ fun z : D.obj.obj _ ⊕ E.obj.obj _ ↦ by
        rcases z with x | y
        · exact FunctorToFintypeCat.naturality D.obj F.obj f.hom h x
        · exact FunctorToFintypeCat.naturality E.obj F.obj g.hom h y }

@[simp] lemma DirCat.dirAddInl_app_apply (D E : DirCat.{u}) (X : FintypeCat.{u}ᵒᵖ)
    (x : D.obj.obj X) : (DirCat.dirAddInl D E).hom.app X x = Sum.inl x := rfl

@[simp] lemma DirCat.dirAddInr_app_apply (D E : DirCat.{u}) (X : FintypeCat.{u}ᵒᵖ)
    (y : E.obj.obj X) : (DirCat.dirAddInr D E).hom.app X y = Sum.inr y := rfl

@[simp] lemma DirCat.dirAddDesc_app_inl {D E F : DirCat.{u}} (f : D ⟶ F) (g : E ⟶ F)
    (X : FintypeCat.{u}ᵒᵖ) (x : D.obj.obj X) :
    (DirCat.dirAddDesc f g).hom.app X (Sum.inl x) = f.hom.app X x := rfl

@[simp] lemma DirCat.dirAddDesc_app_inr {D E F : DirCat.{u}} (f : D ⟶ F) (g : E ⟶ F)
    (X : FintypeCat.{u}ᵒᵖ) (y : E.obj.obj X) :
    (DirCat.dirAddDesc f g).hom.app X (Sum.inr y) = g.hom.app X y := rfl

/-- The binary cofan for `dirAdd D E` in `DirCat`. -/
def DirCat.dirAddCofan (D E : DirCat.{u}) : BinaryCofan D E :=
  BinaryCofan.mk (DirCat.dirAddInl D E) (DirCat.dirAddInr D E)

/-- The pointwise sum `dirAdd D E` is the categorical coproduct in `DirCat`. -/
def DirCat.dirAddIsColimit (D E : DirCat.{u}) : IsColimit (DirCat.dirAddCofan D E) :=
  BinaryCofan.IsColimit.mk _ DirCat.dirAddDesc
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ m hm₁ hm₂ ↦ ObjectProperty.hom_ext IsDirichletFunctor (NatTrans.ext (funext fun X ↦
      FintypeCat.hom_ext _ _ fun z : D.obj.obj X ⊕ E.obj.obj X ↦ by
        rcases z with x | y
        · exact congrArg (fun α : D ⟶ _ ↦ α.hom.app X x) hm₁
        · exact congrArg (fun α : E ⟶ _ ↦ α.hom.app X y) hm₂)))

/-- First projection `dirMul D E ⟶ D` in `DirCat`. -/
def DirCat.dirMulFst (D E : DirCat.{u}) : dirMul D E ⟶ D :=
  ObjectProperty.homMk (X := dirMul D E) (Y := D)
    { app := fun _ ↦ FintypeCat.homMk Prod.fst
      naturality := fun _ _ _ ↦ rfl }

/-- Second projection `dirMul D E ⟶ E` in `DirCat`. -/
def DirCat.dirMulSnd (D E : DirCat.{u}) : dirMul D E ⟶ E :=
  ObjectProperty.homMk (X := dirMul D E) (Y := E)
    { app := fun _ ↦ FintypeCat.homMk Prod.snd
      naturality := fun _ _ _ ↦ rfl }

/-- Pairing `F ⟶ dirMul D E` of morphisms into `D` and `E` in `DirCat`. -/
def DirCat.dirMulLift {D E F : DirCat.{u}} (f : F ⟶ D) (g : F ⟶ E) : F ⟶ dirMul D E :=
  ObjectProperty.homMk (X := F) (Y := dirMul D E)
    { app := fun X ↦ FintypeCat.homMk fun t ↦ (f.hom.app X t, g.hom.app X t)
      naturality := fun _ _ h ↦ FintypeCat.hom_ext _ _ fun t ↦ Prod.ext
        (FunctorToFintypeCat.naturality F.obj D.obj f.hom h t)
        (FunctorToFintypeCat.naturality F.obj E.obj g.hom h t) }

@[simp] lemma DirCat.dirMulFst_app_apply (D E : DirCat.{u}) (X : FintypeCat.{u}ᵒᵖ)
    (z : (dirMul D E).obj.obj X) : (DirCat.dirMulFst D E).hom.app X z = z.1 := rfl

@[simp] lemma DirCat.dirMulSnd_app_apply (D E : DirCat.{u}) (X : FintypeCat.{u}ᵒᵖ)
    (z : (dirMul D E).obj.obj X) : (DirCat.dirMulSnd D E).hom.app X z = z.2 := rfl

@[simp] lemma DirCat.dirMulLift_app_apply {D E F : DirCat.{u}} (f : F ⟶ D) (g : F ⟶ E)
    (X : FintypeCat.{u}ᵒᵖ) (t : F.obj.obj X) :
    (DirCat.dirMulLift f g).hom.app X t = (f.hom.app X t, g.hom.app X t) := rfl

/-- The binary fan for `dirMul D E` in `DirCat`. -/
def DirCat.dirMulFan (D E : DirCat.{u}) : BinaryFan D E :=
  BinaryFan.mk (DirCat.dirMulFst D E) (DirCat.dirMulSnd D E)

/-- The pointwise product `dirMul D E` is the categorical product in `DirCat`. -/
def DirCat.dirMulIsLimit (D E : DirCat.{u}) : IsLimit (DirCat.dirMulFan D E) :=
  BinaryFan.IsLimit.mk _ DirCat.dirMulLift
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ _ hm₁ hm₂ ↦ ObjectProperty.hom_ext IsDirichletFunctor (NatTrans.ext (funext fun X ↦
      FintypeCat.hom_ext _ _ fun t ↦ Prod.ext
        (congrArg (fun α : _ ⟶ D ↦ α.hom.app X t) hm₁)
        (congrArg (fun α : _ ⟶ E ↦ α.hom.app X t) hm₂))))

end Papers.arxiv_2003_04827
