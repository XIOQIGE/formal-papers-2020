module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Alvarez-Picallo, Jean-Simon Pacaud
   Lemay, "Cartesian Difference Categories", arXiv:2011.12600, https://arxiv.org/abs/2011.12600,
   DOI: https://doi.org/10.46298/lmcs-17(3:23)2021. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.Grp.Basic
public import Papers.arxiv_2011_12600.Defs
public import Papers.arxiv_2011_12600.LinearMaps
import Mathlib.Tactic.Abel

/-!
# Discrete and Stream Examples of Cartesian Difference Categories

This module formalizes Sections 5.2 and 5.4 of Mario Alvarez-Picallo and Jean-Simon Pacaud Lemay,
*Cartesian Difference Categories* (arXiv:2011.12600, LMCS 17(3):23, 2021), under standard Lean
axioms:

1. **Calculus of finite differences (`AbBar`, Section 5.2)**: the category of abelian groups and
   arbitrary set functions, with identity infinitesimal extension `ε(f) = f` and difference
   combinator `diff f (x, y) = f (x + y) - f x`. We prove it is a Cartesian difference category
   (not a Cartesian differential category), compute its induced action `x + y`, identify its linear
   and `ε`-linear maps as group homomorphisms, and connect `diff` to the finite difference operator
   `Δ(f)(x) = f(x + 1) - f(x)` on `ℤ`.
2. **Stream calculus (`AbStream` and `AbStreamHeadAffine`, Section 5.4)**: causal functions on
   streams `ℕ → G` over abelian groups, with truncation operator `trunc` (`z`) and infinitesimal
   extension `ε(f) = f ≫ trunc`. We formalize `streamDiff`, Remark 5.7 (`naiveDiff`), and document
   two statement discrepancies in Section 5.4 of `arXiv:2011.12600`:
   - In Theorem 5.6, `streamDiff` fails `[C∂.2]` and `[C∂.6]` at index `0` for non-head-affine
     causal maps, and in fact no `CartesianDifferenceCategory` structure exists on the full
     category `AbStream` with `ε(f) = f ≫ trunc`. We prove the exact sharp repair: the wide
     subcategory `AbStreamHeadAffine` of head-affine causal maps is a `CartesianDifferenceCategory`
     with the exact `trunc`, `ε`, and `streamDiff` of Theorem 5.6, and head-affineness is both
     necessary and sufficient for `streamDiff` to satisfy `[C∂.2]`.
   - On `AbStreamHeadAffine`, we prove Proposition 5.8 characterizing linear maps, and resolve the
     `ε`-linearity statement discrepancy at the end of Section 5.4 with a counterexample on `ℤ`
     and the sharp characterization `AbStreamHeadAffine.isEpsLinear_iff`.

## Main declarations

* `Papers.arxiv_2011_12600.AbBar`: category of abelian groups and arbitrary functions, with its
  `CartesianDifferenceCategory` instance, non-CDC counterexamples, linearity characterization, and
  finite difference operator `AbBar.finiteDiff`.
* `Papers.arxiv_2011_12600.IsCausal`, `Papers.arxiv_2011_12600.IsHeadAffine`: causality and
  head-affineness predicates on stream maps.
* `Papers.arxiv_2011_12600.AbStream`: category of abelian groups and arbitrary causal stream
  maps, with `AbStream.trunc`, `InfinitesimalExtension`, `AbStream.streamDiff`,
  `AbStream.naiveDiff`, Theorem 5.6 counterexamples, and `AbStream.no_cartesianDifferenceCategory`.
* `Papers.arxiv_2011_12600.AbStreamHeadAffine`: wide subcategory of head-affine causal stream
  maps, with its `CartesianDifferenceCategory` instance, Proposition 5.8
  (`AbStreamHeadAffine.isCdCLinear_iff`), sharp `ε`-linearity characterization
  (`AbStreamHeadAffine.isEpsLinear_iff`), and `AbStreamHeadAffine.erratum1Counterexample`.
-/

public section

universe u

namespace Papers.arxiv_2011_12600

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

/-! ### 1. Section 5.2: Calculus of finite differences (`AbBar`) -/

/-- The category of abelian groups and arbitrary set functions (not necessarily group
homomorphisms). -/
structure AbBar : Type (u + 1) where
  /-- The underlying abelian group object. -/
  obj : AddCommGrpCat.{u}

namespace AbBar

/-- Coercion of an object of `AbBar` to its underlying carrier type. -/
@[instance_reducible]
instance : CoeSort AbBar.{u} (Type u) := ⟨fun G ↦ G.obj⟩

/-- Every object of `AbBar` carries an `AddCommGroup` structure on its carrier type. -/
@[instance_reducible]
instance instAddCommGroup (G : AbBar.{u}) : AddCommGroup G :=
  inferInstanceAs (AddCommGroup G.obj)

/-- Construct an object of `AbBar` from a type equipped with an `AddCommGroup` structure. -/
abbrev of (G : Type u) [AddCommGroup G] : AbBar.{u} := ⟨AddCommGrpCat.of G⟩

/-- The underlying type of `AbBar.of G` is `G`. -/
theorem coe_of (G : Type u) [AddCommGroup G] : (of G : Type u) = G := by rfl

/-- Category structure on `AbBar` whose morphisms `G ⟶ H` are arbitrary functions `G → H`. -/
@[instance_reducible]
instance instCategory : Category.{u} AbBar.{u} where
  Hom G H := G → H
  id _ := fun x ↦ x
  comp f g := fun x ↦ g (f x)

/-- Evaluation of the identity morphism in `AbBar`. -/
@[simp]
theorem id_apply (G : AbBar.{u}) (x : G) : (𝟙 G : G ⟶ G) x = x := by rfl

/-- Evaluation of morphism composition in `AbBar`. -/
@[simp]
theorem comp_apply {G H K : AbBar.{u}} (f : G ⟶ H) (g : H ⟶ K) (x : G) :
    (f ≫ g) x = g (f x) := by rfl

/-- Chosen terminal limit cone in `AbBar` with vertex `AbBar.of PUnit`. -/
@[expose, instance_reducible]
def terminalLimitCone : Limits.LimitCone (Functor.empty.{0} AbBar.{u}) where
  cone := Limits.asEmptyCone (of PUnit.{u + 1})
  isLimit := Limits.IsTerminal.ofUniqueHom (fun _ _ ↦ PUnit.unit) (fun _ _ ↦ rfl)

/-- Chosen binary product limit cone in `AbBar` with vertex `AbBar.of (G × H)`. -/
@[expose, instance_reducible]
def binaryProductLimitCone (G H : AbBar.{u}) : Limits.LimitCone (Limits.pair G H) where
  cone := Limits.BinaryFan.mk (P := of (G × H)) (fun p ↦ p.1) (fun p ↦ p.2)
  isLimit := Limits.BinaryFan.IsLimit.mk _
    (fun f g x ↦ (f x, g x)) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ _ hf hg ↦ funext fun x ↦ Prod.ext (congrFun hf x) (congrFun hg x))

/-- Cartesian monoidal structure on `AbBar` given by the standard Cartesian product of sets. -/
@[instance_reducible]
instance instCartesianMonoidalCategory : CartesianMonoidalCategory AbBar.{u} :=
  CartesianMonoidalCategory.ofChosenFiniteProducts terminalLimitCone binaryProductLimitCone

/-- Evaluation of the first Cartesian projection in `AbBar`. -/
@[simp]
theorem fst_apply (G H : AbBar.{u}) (p : G × H) : (fst G H : G ⊗ H ⟶ G) p = p.1 := by rfl

/-- Evaluation of the second Cartesian projection in `AbBar`. -/
@[simp]
theorem snd_apply (G H : AbBar.{u}) (p : G × H) : (snd G H : G ⊗ H ⟶ H) p = p.2 := by rfl

/-- Evaluation of Cartesian pairing in `AbBar`. -/
@[simp]
theorem lift_apply {X G H : AbBar.{u}} (f : X ⟶ G) (g : X ⟶ H) (x : X) :
    (lift f g : X ⟶ G ⊗ H) x = (f x, g x) := by rfl

/-- Evaluation of the Cartesian product of morphisms in `AbBar`. -/
@[simp]
theorem tensorHom_apply {G₁ H₁ G₂ H₂ : AbBar.{u}} (f : G₁ ⟶ H₁) (g : G₂ ⟶ H₂) (p : G₁ × G₂) :
    (f ⊗ₘ g : G₁ ⊗ G₂ ⟶ H₁ ⊗ H₂) p = (f p.1, g p.2) := by rfl

/-- Cartesian left-additive structure on `AbBar` given by pointwise addition and zero. -/
@[instance_reducible]
instance instCartesianLeftAdditiveCategory : CartesianLeftAdditiveCategory AbBar.{u} where
  homMonoid G H := inferInstanceAs (AddCommMonoid (G → H))
  comp_add _ _ _ := rfl
  comp_zero _ := rfl
  add_fst _ _ := rfl
  zero_fst := rfl
  add_snd _ _ := rfl
  zero_snd := rfl

/-- Cartesian left-additive group structure on `AbBar` given by pointwise negation and subtraction.
-/
@[instance_reducible]
instance instCartesianLeftAdditiveGroupCategory : CartesianLeftAdditiveGroupCategory AbBar.{u} :=
  CartesianLeftAdditiveGroupCategory.ofHomAddCommGroup
    (fun G H ↦ inferInstanceAs (AddCommGroup (G → H))) (fun _ _ ↦ rfl)

/-- Evaluation of pointwise morphism addition in `AbBar`. -/
theorem add_apply {G H : AbBar.{u}} (f g : G ⟶ H) (x : G) : (f + g) x = f x + g x := by rfl

/-- Evaluation of the zero morphism in `AbBar`. -/
theorem zero_apply {G H : AbBar.{u}} (x : G) : (0 : G ⟶ H) x = 0 := by rfl

/-- Evaluation of pointwise morphism negation in `AbBar`. -/
theorem neg_apply {G H : AbBar.{u}} (f : G ⟶ H) (x : G) : (-f) x = -f x := by rfl

/-- Evaluation of pointwise morphism subtraction in `AbBar`. -/
theorem sub_apply {G H : AbBar.{u}} (f g : G ⟶ H) (x : G) : (f - g) x = f x - g x := by rfl

/-- The identity infinitesimal extension `ε(f) = f` on `AbBar`. -/
@[instance_reducible]
instance instInfinitesimalExtension : InfinitesimalExtension AbBar.{u} :=
  idInfinitesimalExtension AbBar.{u}

/-- The infinitesimal extension on `AbBar` is the identity on morphisms. -/
theorem eps_eq {G H : AbBar.{u}} (f : G ⟶ H) : eps f = f :=
  idInfinitesimalExtension_eps f

/-- Pointwise evaluation of the infinitesimal extension on `AbBar`. -/
theorem eps_apply {G H : AbBar.{u}} (f : G ⟶ H) (x : G) : eps f x = f x :=
  congrFun (eps_eq f) x

/-- Cartesian difference category structure on `AbBar` with finite-difference combinator
`diff f (x, y) = f (x + y) - f x`. -/
instance instCartesianDifferenceCategory : CartesianDifferenceCategory AbBar.{u} where
  diff f p := f (p.1 + p.2) - f p.1
  comp_add_eps x y f := funext fun u ↦ by
    rw [eps_eq, eps_eq]
    change f (x u + y u) = f (x u) + (f (x u + y u) - f (x u)); abel
  diff_add f g := funext fun p ↦ by
    change (f (p.1 + p.2) + g (p.1 + p.2)) - (f p.1 + g p.1) =
      (f (p.1 + p.2) - f p.1) + (g (p.1 + p.2) - g p.1); abel
  diff_zero := funext fun _ ↦ by change (0 : _) - 0 = 0; abel
  diff_eps f := by simp only [eps_eq]
  lift_add_diff x y z f := funext fun u ↦ by
    rw [eps_eq]
    change f (x u + (y u + z u)) - f (x u) =
      (f (x u + y u) - f (x u)) + (f ((x u + y u) + z u) - f (x u + y u))
    rw [add_assoc]; abel
  lift_zero_diff x f := funext fun u ↦ by change f (x u + 0) - f (x u) = 0; simp
  diff_id _ := funext fun p ↦ by change (p.1 + p.2) - p.1 = p.2; abel
  diff_fst _ _ := funext fun p ↦ by change (p.1.1 + p.2.1) - p.1.1 = p.2.1; abel
  diff_snd _ _ := funext fun p ↦ by change (p.1.2 + p.2.2) - p.1.2 = p.2.2; abel
  diff_lift _ _ := funext fun _ ↦ rfl
  diff_comp f g := funext fun p ↦ by
    change g (f (p.1 + p.2)) - g (f p.1) = g (f p.1 + (f (p.1 + p.2) - f p.1)) - g (f p.1)
    rw [add_sub_cancel]
  diff_diff_zero x y z f := funext fun u ↦ by
    rw [eps_eq]
    change (f ((x u + 0) + (y u + z u)) - f (x u + 0)) - (f (x u + y u) - f (x u)) =
      f ((x u + y u) + z u) - f (x u + y u)
    rw [add_zero, add_assoc]; abel
  diff_diff_symm_zero x y z f := funext fun u ↦ by
    change (f ((x u + z u) + (y u + 0)) - f (x u + z u)) - (f (x u + y u) - f (x u)) =
      (f ((x u + y u) + (z u + 0)) - f (x u + y u)) - (f (x u + z u) - f (x u))
    rw [add_zero, add_zero, add_right_comm (x u) (z u) (y u)]; abel

/-- Evaluation of the Cartesian difference combinator on `AbBar`. -/
@[simp]
theorem diff_apply {G H : AbBar.{u}} (f : G ⟶ H) (p : G × G) :
    (diff f : G ⊗ G ⟶ H) p = f (p.1 + p.2) - f p.1 := by rfl

/-- Evaluation of the induced infinitesimal action `actObj G` on `AbBar`: `x ⊕ y = x + y`. -/
theorem actObj_apply (G : AbBar.{u}) (p : G × G) : (actObj G : G ⊗ G ⟶ G) p = p.1 + p.2 := by
  rw [actObj_def, add_apply, fst_apply, eps_apply, snd_apply]

/-- The difference combinator `diff` on `AbBar` is not additive in its second argument, hence is
not a Cartesian differential combinator (witnessed by `f(x) = x * x` on `ℤ`). -/
theorem diff_not_add_second_arg :
    ∃ (f : of ℤ ⟶ of ℤ) (x y z : of ℤ ⟶ of ℤ),
      lift x (y + z) ≫ diff f ≠ lift x y ≫ diff f + lift x z ≫ diff f := by
  refine ⟨fun n ↦ n * n, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1, fun h ↦ ?_⟩
  have h0 := congrFun h 0
  change (0 + (1 + 1) : ℤ) * (0 + (1 + 1)) - 0 * 0 =
    ((0 + 1) * (0 + 1) - 0 * 0) + ((0 + 1) * (0 + 1) - 0 * 0) at h0
  omega

/-- The difference combinator `diff` on `AbBar` fails the sixth Cartesian differential axiom
(witnessed by `f(x) = x * x` on `ℤ`). -/
theorem diff_not_cd6 :
    ∃ (f : of ℤ ⟶ of ℤ) (x y z : of ℤ ⟶ of ℤ),
      lift (lift x y) (lift 0 z) ≫ diff (diff f) ≠ lift x z ≫ diff f := by
  refine ⟨fun n ↦ n * n, fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1, fun h ↦ ?_⟩
  have h0 := congrFun h 0
  change (((0 + 0) + (1 + 1) : ℤ) * ((0 + 0) + (1 + 1)) - (0 + 0) * (0 + 0)) -
      ((0 + 1) * (0 + 1) - 0 * 0) = (0 + 1) * (0 + 1) - 0 * 0 at h0
  omega

/-- A morphism in `AbBar` is linear in the Cartesian difference sense if and only if it preserves
addition and zero (i.e., is a group homomorphism). -/
theorem isCdCLinear_iff_isAddMonoidHom {G H : AbBar.{u}} (f : G ⟶ H) :
    IsCdCLinear f ↔ (∀ x y : G, f (x + y) = f x + f y) ∧ f 0 = 0 := by
  constructor
  · intro hf
    have hdiff : ∀ x y : G, f (x + y) - f x = f y := fun x y ↦ by
      simpa using congrFun hf.diff_eq (x, y)
    refine ⟨fun x y ↦ ?_, by simpa using (hdiff 0 0).symm⟩
    rw [← add_comm (f y), ← sub_eq_iff_eq_add]
    exact hdiff x y
  · rintro ⟨hadd, _⟩
    rw [isCdCLinear_def]
    funext p
    change f (p.1 + p.2) - f p.1 = f p.2
    rw [hadd p.1 p.2]; abel

/-- Equivalent form of `isCdCLinear_iff_isAddMonoidHom` exhibiting an `AddMonoidHom`. -/
theorem isCdCLinear_iff_exists_addMonoidHom {G H : AbBar.{u}} (f : G ⟶ H) :
    IsCdCLinear f ↔ ∃ φ : G →+ H, (f : G → H) = φ := by
  rw [isCdCLinear_iff_isAddMonoidHom]
  exact ⟨fun ⟨hadd, hzero⟩ ↦ ⟨{ toFun := f, map_zero' := hzero, map_add' := hadd }, rfl⟩,
    fun ⟨φ, hφ⟩ ↦ ⟨fun x y ↦ by simp [hφ], by simp [hφ]⟩⟩

/-- Since `ε = id` on `AbBar`, a morphism is `ε`-linear if and only if it is linear. -/
theorem isEpsLinear_iff_isCdCLinear {G H : AbBar.{u}} (f : G ⟶ H) :
    IsEpsLinear f ↔ IsCdCLinear f := by
  rw [isEpsLinear_def, eps_eq]

/-- The classical finite difference operator `Δ(f)(x) = f(x + 1) - f(x)` on `ℤ`. -/
def finiteDiff (f : of ℤ ⟶ of ℤ) : of ℤ ⟶ of ℤ :=
  fun x ↦ f (x + 1) - f x

/-- Evaluation of the finite difference operator `Δ(f)`. -/
@[simp]
theorem finiteDiff_apply (f : of ℤ ⟶ of ℤ) (x : ℤ) : finiteDiff f x = f (x + 1) - f x := by rfl

/-- The finite difference operator `Δ(f)` equals `∂[f]` evaluated at direction `1`. -/
theorem finiteDiff_eq_diff (f : of ℤ ⟶ of ℤ) (x : ℤ) :
    finiteDiff f x = (diff f : of ℤ ⊗ of ℤ ⟶ of ℤ) (x, 1) := by rfl

/-- Categorical form of `finiteDiff_eq_diff`. -/
theorem finiteDiff_eq_lift_diff (f : of ℤ ⟶ of ℤ) :
    finiteDiff f = lift (𝟙 (of ℤ)) (fun _ ↦ (1 : ℤ)) ≫ diff f := by rfl

end AbBar

/-! ### 2. Section 5.4: Causality, head-affineness, and stream helpers -/

/-- A function `f : (ℕ → A) → (ℕ → B)` between streams is *causal* if for every `n : ℕ`, the
`n`-th entry `f a n` depends only on the prefix `(a 0, ..., a n)`. -/
def IsCausal {A B : Type*} (f : (ℕ → A) → (ℕ → B)) : Prop :=
  ∀ (n : ℕ) (a b : ℕ → A), (∀ i ≤ n, a i = b i) → f a n = f b n

/-- Definitional unfolding of `IsCausal`. -/
theorem isCausal_def {A B : Type*} (f : (ℕ → A) → (ℕ → B)) :
    IsCausal f ↔ ∀ (n : ℕ) (a b : ℕ → A), (∀ i ≤ n, a i = b i) → f a n = f b n :=
  Iff.rfl

/-- Prefix characterization of causality: agreeing on `0..n` implies the outputs agree on `0..n`.
-/
theorem isCausal_iff_prefix {A B : Type*} (f : (ℕ → A) → (ℕ → B)) :
    IsCausal f ↔ ∀ (n : ℕ) (a b : ℕ → A), (∀ i ≤ n, a i = b i) → ∀ i ≤ n, f a i = f b i :=
  ⟨fun hf _ a b hab i hi ↦ hf i a b fun j hj ↦ hab j (hj.trans hi),
    fun hf n a b hab ↦ hf n a b hab n le_rfl⟩

/-- The identity stream map is causal. -/
theorem IsCausal.id {A : Type*} : IsCausal (fun a : ℕ → A ↦ a) :=
  fun n _ _ hab ↦ hab n le_rfl

/-- The composition of two causal stream maps is causal. -/
theorem IsCausal.comp {A B C : Type*} {f : (ℕ → A) → (ℕ → B)} {g : (ℕ → B) → (ℕ → C)}
    (hg : IsCausal g) (hf : IsCausal f) : IsCausal (fun a ↦ g (f a)) :=
  fun n a b hab ↦ hg n (f a) (f b) fun i hi ↦ hf i a b fun j hj ↦ hab j (hj.trans hi)

/-- Every constant stream map is causal. -/
theorem IsCausal.const {A B : Type*} (c : ℕ → B) : IsCausal (fun _ : ℕ → A ↦ c) :=
  fun _ _ _ _ ↦ rfl

/-- Pointwise addition of causal stream maps is causal. -/
theorem IsCausal.add {A B : Type*} [Add B] {f g : (ℕ → A) → (ℕ → B)}
    (hf : IsCausal f) (hg : IsCausal g) : IsCausal (fun a ↦ f a + g a) :=
  fun n a b hab ↦ by change f a n + g a n = f b n + g b n; rw [hf n a b hab, hg n a b hab]

/-- Pointwise negation of a causal stream map is causal. -/
theorem IsCausal.neg {A B : Type*} [Neg B] {f : (ℕ → A) → (ℕ → B)}
    (hf : IsCausal f) : IsCausal (fun a ↦ -f a) :=
  fun n a b hab ↦ by change -(f a n) = -(f b n); rw [hf n a b hab]

/-- Pointwise scalar multiplication of a causal stream map is causal. -/
theorem IsCausal.smul {R A B : Type*} [SMul R B] (r : R) {f : (ℕ → A) → (ℕ → B)}
    (hf : IsCausal f) : IsCausal (fun a ↦ r • f a) :=
  fun n a b hab ↦ by change r • f a n = r • f b n; rw [hf n a b hab]

/-- Rutten's stream derivative (dropping the head element) is not causal on `ℤ`. -/
theorem tail_not_causal : ¬ IsCausal (fun (a : ℕ → ℤ) n ↦ a (n + 1)) := by
  intro hc
  let a : ℕ → ℤ := fun _ ↦ 0
  let b : ℕ → ℤ := fun n ↦ if n = 0 then 0 else 1
  have hab : ∀ i ≤ 0, a i = b i := fun i hi ↦ by cases Nat.eq_zero_of_le_zero hi; rfl
  have h0 := hc 0 a b hab
  simp [a, b] at h0

/-- A stream map `f : (ℕ → G) → (ℕ → H)` between abelian groups is *head-affine* if its `0`-th
output entry is affine in the input stream: `f (a + b) 0 + f 0 0 = f a 0 + f b 0`. -/
def IsHeadAffine {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : (ℕ → G) → (ℕ → H)) : Prop :=
  ∀ a b : ℕ → G, f (a + b) 0 + f 0 0 = f a 0 + f b 0

/-- Definitional unfolding of `IsHeadAffine`. -/
theorem isHeadAffine_def {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : (ℕ → G) → (ℕ → H)) :
    IsHeadAffine f ↔ ∀ a b : ℕ → G, f (a + b) 0 + f 0 0 = f a 0 + f b 0 :=
  Iff.rfl

/-- Subtracting the basepoint cancels out of the `0`-th entry of a head-affine map. -/
theorem IsHeadAffine.sub_eq_sub_zero {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {f : (ℕ → G) → (ℕ → H)} (hf : IsHeadAffine f) (a b : ℕ → G) :
    f (a + b) 0 - f a 0 = f b 0 - f 0 0 :=
  sub_eq_sub_iff_add_eq_add.mpr ((hf a b).trans (add_comm _ _))

/-- A causal stream map is head-affine if and only if its `0`-th entry is of the form
`φ (a 0) + c` for a group homomorphism `φ : G →+ H` and constant `c : H`. -/
theorem isHeadAffine_iff_exists_addMonoidHom {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {f : (ℕ → G) → (ℕ → H)} (hc : IsCausal f) :
    IsHeadAffine f ↔ ∃ (φ : G →+ H) (c : H), ∀ a : ℕ → G, f a 0 = φ (a 0) + c := by
  constructor
  · intro hf
    refine ⟨{
      toFun := fun x ↦ f (fun _ ↦ x) 0 - f 0 0
      map_zero' := by change f (0 : ℕ → G) 0 - f 0 0 = 0; abel
      map_add' := fun x y ↦ by
        have h := hf (fun _ ↦ x) (fun _ ↦ y)
        change f (fun _ ↦ x + y) 0 - f 0 0 =
          (f (fun _ ↦ x) 0 - f 0 0) + (f (fun _ ↦ y) 0 - f 0 0)
        have hsum : (fun _ : ℕ ↦ x) + (fun _ : ℕ ↦ y) = (fun _ : ℕ ↦ x + y) := rfl
        rw [hsum] at h; rw [eq_sub_of_add_eq h]; abel }, f 0 0, fun a ↦ ?_⟩
    have h0 : f a 0 = f (fun _ ↦ a 0) 0 :=
      hc 0 a (fun _ ↦ a 0) fun i hi ↦ by cases Nat.eq_zero_of_le_zero hi; rfl
    change f a 0 = (f (fun _ ↦ a 0) 0 - f 0 0) + f 0 0
    rw [h0, sub_add_cancel]
  · rintro ⟨φ, c, hφ⟩ a b
    rw [hφ (a + b), hφ 0, hφ a, hφ b]
    change φ (a 0 + b 0) + c + (φ 0 + c) = φ (a 0) + c + (φ (b 0) + c)
    rw [map_add, map_zero]; abel

/-- Composition of head-affine causal stream maps is head-affine. -/
theorem IsHeadAffine.comp {G H K : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K]
    {f : (ℕ → G) → (ℕ → H)} {g : (ℕ → H) → (ℕ → K)}
    (hg : IsHeadAffine g) (hgc : IsCausal g) (hf : IsHeadAffine f) (hfc : IsCausal f) :
    IsHeadAffine (fun a ↦ g (f a)) := by
  obtain ⟨φ, c, hφ⟩ := (isHeadAffine_iff_exists_addMonoidHom hfc).mp hf
  obtain ⟨ψ, d, hψ⟩ := (isHeadAffine_iff_exists_addMonoidHom hgc).mp hg
  refine (isHeadAffine_iff_exists_addMonoidHom (hgc.comp hfc)).mpr ⟨ψ.comp φ, ψ c + d, fun a ↦ ?_⟩
  rw [hψ (f a), hφ a]; simp [add_assoc]

private def truncFun {G : Type u} [Zero G] (a : ℕ → G) : ℕ → G
  | 0 => 0
  | n + 1 => a (n + 1)

private theorem truncFun_causal {G : Type u} [Zero G] : IsCausal (truncFun (G := G)) :=
  fun n _ _ hab ↦ by cases n with | zero => rfl | succ k => exact hab (k + 1) le_rfl

private theorem truncFun_add {G : Type u} [AddZeroClass G] (a b : ℕ → G) :
    truncFun (a + b) = truncFun a + truncFun b :=
  funext fun n ↦ by cases n with | zero => simp [truncFun] | succ _ => rfl

private theorem truncFun_zero {G : Type u} [Zero G] : truncFun (0 : ℕ → G) = 0 :=
  funext fun n ↦ by cases n <;> rfl

private theorem truncFun_idem {G : Type u} [Zero G] (a : ℕ → G) :
    truncFun (truncFun a) = truncFun a :=
  funext fun n ↦ by cases n <;> rfl

private theorem causal_add_trunc_zero {G H : Type u} [AddZeroClass G]
    {f : (ℕ → G) → (ℕ → H)} (hf : IsCausal f) (a b : ℕ → G) :
    f (a + truncFun b) 0 = f a 0 :=
  hf 0 (a + truncFun b) a fun i hi ↦ by cases Nat.eq_zero_of_le_zero hi; simp [truncFun]

private def streamDiffFun {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    (f : (ℕ → G) → (ℕ → H)) (s : ℕ → G × G) : ℕ → H
  | 0 => f (fun i ↦ (s i).1 + (s i).2) 0 - f (fun i ↦ (s i).1) 0
  | n + 1 => f ((fun i ↦ (s i).1) + truncFun (fun i ↦ (s i).2)) (n + 1) -
      f (fun i ↦ (s i).1) (n + 1)

private theorem streamDiffFun_causal {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {f : (ℕ → G) → (ℕ → H)} (hf : IsCausal f) : IsCausal (streamDiffFun f) := by
  intro n s t hst
  cases n with
  | zero =>
    have h0 : s 0 = t 0 := hst 0 le_rfl
    have h1 : f (fun i ↦ (s i).1 + (s i).2) 0 = f (fun i ↦ (t i).1 + (t i).2) 0 :=
      hf 0 _ _ fun i hi ↦ by cases Nat.eq_zero_of_le_zero hi; rw [h0]
    have h2 : f (fun i ↦ (s i).1) 0 = f (fun i ↦ (t i).1) 0 :=
      hf 0 _ _ fun i hi ↦ by cases Nat.eq_zero_of_le_zero hi; rw [h0]
    change f _ 0 - f _ 0 = f _ 0 - f _ 0; rw [h1, h2]
  | succ k =>
    have h1 : f ((fun i ↦ (s i).1) + truncFun (fun i ↦ (s i).2)) (k + 1) =
        f ((fun i ↦ (t i).1) + truncFun (fun i ↦ (t i).2)) (k + 1) :=
      hf (k + 1) _ _ fun i hi ↦ by
        have hsi := hst i hi
        change (s i).1 + truncFun (fun j ↦ (s j).2) i = (t i).1 + truncFun (fun j ↦ (t j).2) i
        cases i <;> simp [truncFun, hsi]
    have h2 : f (fun i ↦ (s i).1) (k + 1) = f (fun i ↦ (t i).1) (k + 1) :=
      hf (k + 1) _ _ fun i hi ↦ congrArg Prod.fst (hst i hi)
    change f _ (k + 1) - f _ (k + 1) = f _ (k + 1) - f _ (k + 1); rw [h1, h2]

private theorem streamDiffFun_headAffine {G H : Type u} [AddCommGroup G] [AddCommGroup H]
    {f : (ℕ → G) → (ℕ → H)} (hf : IsHeadAffine f) : IsHeadAffine (streamDiffFun f) := by
  intro s t
  let s1 : ℕ → G := fun i ↦ (s i).1; let s2 : ℕ → G := fun i ↦ (s i).2
  let t1 : ℕ → G := fun i ↦ (t i).1; let t2 : ℕ → G := fun i ↦ (t i).2
  change (f ((s1 + t1) + (s2 + t2)) 0 - f (s1 + t1) 0) + (f (0 + 0) 0 - f 0 0) =
    (f (s1 + s2) 0 - f s1 0) + (f (t1 + t2) 0 - f t1 0)
  rw [hf.sub_eq_sub_zero (s1 + t1) (s2 + t2), hf.sub_eq_sub_zero s1 s2,
    hf.sub_eq_sub_zero t1 t2, eq_sub_of_add_eq (hf s2 t2), add_zero]; abel

private theorem streamDiffFun_comp_eq {G H K : Type u} [AddCommGroup G] [AddCommGroup H]
    [AddCommGroup K] {f : (ℕ → G) → (ℕ → H)} {g : (ℕ → H) → (ℕ → K)}
    (hf : IsCausal f) (hg : IsCausal g) (s : ℕ → G × G) (n : ℕ) :
    streamDiffFun (fun a ↦ g (f a)) s n =
      streamDiffFun g (fun i ↦ (f (fun j ↦ (s j).1) i, streamDiffFun f s i)) n := by
  cases n with
  | zero =>
    change g (f (fun i ↦ (s i).1 + (s i).2)) 0 - g (f (fun i ↦ (s i).1)) 0 =
      g (fun i ↦ f (fun j ↦ (s j).1) i + streamDiffFun f s i) 0 - g (f (fun i ↦ (s i).1)) 0
    have h0 : g (f (fun i ↦ (s i).1 + (s i).2)) 0 =
        g (fun i ↦ f (fun j ↦ (s j).1) i + streamDiffFun f s i) 0 :=
      hg 0 _ _ fun i hi ↦ by
        cases Nat.eq_zero_of_le_zero hi
        change f (fun j ↦ (s j).1 + (s j).2) 0 =
          f (fun j ↦ (s j).1) 0 + (f (fun j ↦ (s j).1 + (s j).2) 0 - f (fun j ↦ (s j).1) 0)
        abel
    rw [h0]
  | succ k =>
    change g (f ((fun i ↦ (s i).1) + truncFun (fun i ↦ (s i).2))) (k + 1) -
        g (f (fun i ↦ (s i).1)) (k + 1) =
      g ((fun i ↦ f (fun j ↦ (s j).1) i) + truncFun (streamDiffFun f s)) (k + 1) -
        g (f (fun i ↦ (s i).1)) (k + 1)
    have h1 : g (f ((fun i ↦ (s i).1) + truncFun (fun i ↦ (s i).2))) (k + 1) =
        g ((fun i ↦ f (fun j ↦ (s j).1) i) + truncFun (streamDiffFun f s)) (k + 1) :=
      hg (k + 1) _ _ fun i _ ↦ by
        cases i with
        | zero =>
          change f ((fun j ↦ (s j).1) + truncFun (fun j ↦ (s j).2)) 0 = f (fun j ↦ (s j).1) 0 + 0
          rw [add_zero, causal_add_trunc_zero hf]
        | succ j =>
          change f ((fun l ↦ (s l).1) + truncFun (fun l ↦ (s l).2)) (j + 1) =
            f (fun l ↦ (s l).1) (j + 1) +
              (f ((fun l ↦ (s l).1) + truncFun (fun l ↦ (s l).2)) (j + 1) -
                f (fun l ↦ (s l).1) (j + 1))
          abel
    rw [h1]

/-! ### 3. Section 5.4: The full stream category `AbStream` and Theorem 5.6 discrepancy -/

/-- The category `AbStream` (`\overline{\mathsf{Ab}}^\omega`) whose objects are abelian groups and
whose morphisms `G ⟶ H` are arbitrary causal functions `(ℕ → G) → (ℕ → H)`. -/
structure AbStream : Type (u + 1) where
  /-- The underlying abelian group object. -/
  obj : AddCommGrpCat.{u}

namespace AbStream

/-- Coercion of an object of `AbStream` to its underlying carrier type. -/
@[instance_reducible]
instance : CoeSort AbStream.{u} (Type u) := ⟨fun G ↦ G.obj⟩

/-- Every object of `AbStream` carries an `AddCommGroup` structure on its carrier type. -/
@[instance_reducible]
instance instAddCommGroup (G : AbStream.{u}) : AddCommGroup G :=
  inferInstanceAs (AddCommGroup G.obj)

/-- Construct an object of `AbStream` from a type equipped with an `AddCommGroup` structure. -/
abbrev of (G : Type u) [AddCommGroup G] : AbStream.{u} := ⟨AddCommGrpCat.of G⟩

/-- Morphisms in `AbStream`: causal stream functions `(ℕ → G) → (ℕ → H)`. -/
structure Hom (G H : AbStream.{u}) : Type u where
  /-- The underlying stream function. -/
  toFun : (ℕ → G) → (ℕ → H)
  /-- Causality of the stream function. -/
  causal : IsCausal toFun

/-- Category structure on `AbStream`. -/
@[instance_reducible]
instance instCategory : Category.{u} AbStream.{u} where
  Hom := Hom
  id _ := ⟨fun a ↦ a, IsCausal.id⟩
  comp f g := ⟨fun a ↦ g.toFun (f.toFun a), g.causal.comp f.causal⟩

/-- Function coercion for morphisms in `AbStream`. -/
instance instFunLike (G H : AbStream.{u}) : FunLike (G ⟶ H) (ℕ → G) (ℕ → H) where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

/-- Extensionality for morphisms in `AbStream`. -/
@[ext]
theorem hom_ext {G H : AbStream.{u}} {f g : G ⟶ H}
    (h : ∀ (a : ℕ → G) (n : ℕ), f a n = g a n) : f = g :=
  DFunLike.ext _ _ fun a ↦ funext fun n ↦ h a n

/-- Evaluation of the identity morphism in `AbStream`. -/
@[simp]
theorem id_apply (G : AbStream.{u}) (a : ℕ → G) (n : ℕ) : (𝟙 G : G ⟶ G) a n = a n := by rfl

/-- Evaluation of morphism composition in `AbStream`. -/
@[simp]
theorem comp_apply {G H K : AbStream.{u}} (f : G ⟶ H) (g : H ⟶ K) (a : ℕ → G) (n : ℕ) :
    (f ≫ g) a n = g (f a) n := by rfl

/-- Chosen terminal limit cone in `AbStream` with vertex `AbStream.of PUnit`. -/
@[expose, instance_reducible]
def terminalLimitCone : Limits.LimitCone (Functor.empty.{0} AbStream.{u}) where
  cone := Limits.asEmptyCone (of PUnit.{u + 1})
  isLimit := Limits.IsTerminal.ofUniqueHom
    (fun _ ↦ ⟨fun _ _ ↦ PUnit.unit, IsCausal.const _⟩)
    (fun _ _ ↦ hom_ext fun _ _ ↦ rfl)

/-- Chosen binary product limit cone in `AbStream` with vertex `AbStream.of (G × H)`. -/
@[expose, instance_reducible]
def binaryProductLimitCone (G H : AbStream.{u}) : Limits.LimitCone (Limits.pair G H) where
  cone := Limits.BinaryFan.mk (P := of (G × H))
    ⟨fun s n ↦ (s n).1, (isCausal_def _).mpr fun n _ _ hab ↦ congrArg Prod.fst (hab n le_rfl)⟩
    ⟨fun s n ↦ (s n).2, (isCausal_def _).mpr fun n _ _ hab ↦ congrArg Prod.snd (hab n le_rfl)⟩
  isLimit := Limits.BinaryFan.IsLimit.mk _
    (fun f g ↦ ⟨fun a n ↦ (f a n, g a n), (isCausal_def _).mpr fun n a b hab ↦
      Prod.ext ((isCausal_def _).mp f.causal n a b hab) ((isCausal_def _).mp g.causal n a b hab)⟩)
    (fun _ _ ↦ hom_ext fun _ _ ↦ rfl) (fun _ _ ↦ hom_ext fun _ _ ↦ rfl)
    (fun _ _ _ hf hg ↦ hom_ext fun a n ↦ Prod.ext
      (congrFun (DFunLike.congr_fun hf a) n)
      (congrFun (DFunLike.congr_fun hg a) n))

/-- Cartesian monoidal structure on `AbStream`. -/
@[instance_reducible]
instance instCartesianMonoidalCategory : CartesianMonoidalCategory AbStream.{u} :=
  CartesianMonoidalCategory.ofChosenFiniteProducts terminalLimitCone binaryProductLimitCone

/-- Evaluation of the first Cartesian projection in `AbStream`. -/
@[simp]
theorem fst_apply (G H : AbStream.{u}) (s : ℕ → G × H) (n : ℕ) :
    (fst G H : G ⊗ H ⟶ G) s n = (s n).1 := by rfl

/-- Evaluation of the second Cartesian projection in `AbStream`. -/
@[simp]
theorem snd_apply (G H : AbStream.{u}) (s : ℕ → G × H) (n : ℕ) :
    (snd G H : G ⊗ H ⟶ H) s n = (s n).2 := by rfl

/-- Evaluation of Cartesian pairing in `AbStream`. -/
@[simp]
theorem lift_apply {X G H : AbStream.{u}} (f : X ⟶ G) (g : X ⟶ H) (a : ℕ → X) (n : ℕ) :
    (lift f g : X ⟶ G ⊗ H) a n = (f a n, g a n) := by rfl

/-- Cartesian left-additive structure on `AbStream` given by pointwise addition and zero. -/
@[instance_reducible]
instance instCartesianLeftAdditiveCategory : CartesianLeftAdditiveCategory AbStream.{u} where
  homMonoid _ _ :=
    { add := fun f g ↦ ⟨fun a ↦ f a + g a, f.causal.add g.causal⟩
      add_assoc := fun _ _ _ ↦ hom_ext fun _ _ ↦ add_assoc _ _ _
      zero := ⟨fun _ ↦ 0, IsCausal.const 0⟩
      zero_add := fun _ ↦ hom_ext fun _ _ ↦ zero_add _
      add_zero := fun _ ↦ hom_ext fun _ _ ↦ add_zero _
      nsmul := fun n f ↦ ⟨fun a ↦ n • f a, f.causal.smul n⟩
      nsmul_zero := fun _ ↦ hom_ext fun _ _ ↦ zero_nsmul _
      nsmul_succ := fun n _ ↦ hom_ext fun _ _ ↦ succ_nsmul _ n
      add_comm := fun _ _ ↦ hom_ext fun _ _ ↦ add_comm _ _ }
  comp_add _ _ _ := hom_ext fun _ _ ↦ rfl
  comp_zero _ := hom_ext fun _ _ ↦ rfl
  add_fst _ _ := hom_ext fun _ _ ↦ rfl
  zero_fst := hom_ext fun _ _ ↦ rfl
  add_snd _ _ := hom_ext fun _ _ ↦ rfl
  zero_snd := hom_ext fun _ _ ↦ rfl

/-- Cartesian left-additive group structure on `AbStream`. -/
@[instance_reducible]
instance instCartesianLeftAdditiveGroupCategory : CartesianLeftAdditiveGroupCategory AbStream.{u} :=
  CartesianLeftAdditiveGroupCategory.ofNeg
    (fun f ↦ ⟨fun a ↦ -f a, f.causal.neg⟩) (fun _ ↦ hom_ext fun _ _ ↦ neg_add_cancel _)

/-- Evaluation of morphism addition in `AbStream`. -/
@[simp]
theorem add_apply {G H : AbStream.{u}} (f g : G ⟶ H) (a : ℕ → G) (n : ℕ) :
    (f + g) a n = f a n + g a n := by rfl

/-- Evaluation of the zero morphism in `AbStream`. -/
@[simp]
theorem zero_apply {G H : AbStream.{u}} (a : ℕ → G) (n : ℕ) : (0 : G ⟶ H) a n = 0 := by rfl

/-- Evaluation of morphism negation in `AbStream`. -/
@[simp]
theorem neg_apply {G H : AbStream.{u}} (f : G ⟶ H) (a : ℕ → G) (n : ℕ) : (-f) a n = -f a n := by rfl

/-- Evaluation of morphism subtraction in `AbStream`. -/
@[simp]
theorem sub_apply {G H : AbStream.{u}} (f g : G ⟶ H) (a : ℕ → G) (n : ℕ) :
    (f - g) a n = f a n - g a n := (sub_eq_add_neg _ _).symm

/-- The stream truncation operator `z_G : G ⟶ G`: `(z a)_0 = 0` and
`(z a)_{n + 1} = a_{n + 1}`. -/
def trunc (G : AbStream.{u}) : G ⟶ G := ⟨truncFun, truncFun_causal⟩

/-- The truncation operator annihilates index `0`. -/
@[simp]
theorem trunc_apply_zero (G : AbStream.{u}) (a : ℕ → G) : trunc G a 0 = 0 := by rfl

/-- The truncation operator preserves every positive index `n + 1`. -/
@[simp]
theorem trunc_apply_succ (G : AbStream.{u}) (a : ℕ → G) (n : ℕ) :
    trunc G a (n + 1) = a (n + 1) := by rfl

/-- The truncation operator is idempotent. -/
@[simp]
theorem trunc_comp_trunc (G : AbStream.{u}) : trunc G ≫ trunc G = trunc G :=
  hom_ext fun a n ↦ by cases n <;> rfl

/-- The truncation operator is additive in `AbStream`. -/
theorem isAdditive_trunc (G : AbStream.{u}) : IsAdditive (trunc G) := by
  rw [isAdditive_def]
  exact ⟨fun _ _ ↦ hom_ext fun _ n ↦ by cases n with | zero => simp | succ _ => rfl,
    fun {_} ↦ hom_ext fun _ n ↦ by cases n <;> rfl⟩

/-- Infinitesimal extension on `AbStream` defined by `ε(f) = f ≫ trunc H`. -/
instance instInfinitesimalExtension : InfinitesimalExtension AbStream.{u} where
  eps {G H} f := f ≫ trunc H
  eps_add f g := (isAdditive_trunc _).add_comp f g
  eps_zero := (isAdditive_trunc _).zero_comp
  eps_comp f g := Category.assoc f g (trunc _)
  eps_fst _ _ := hom_ext fun _ n ↦ by cases n <;> rfl
  eps_snd _ _ := hom_ext fun _ n ↦ by cases n <;> rfl

/-- Definitional formula for the infinitesimal extension on `AbStream`. -/
theorem eps_eq_comp_trunc {G H : AbStream.{u}} (f : G ⟶ H) : eps f = f ≫ trunc H := by rfl

/-- Evaluation of `eps f` at index `0`. -/
@[simp]
theorem eps_apply_zero {G H : AbStream.{u}} (f : G ⟶ H) (a : ℕ → G) : eps f a 0 = 0 := by rfl

/-- Evaluation of `eps f` at index `n + 1`. -/
@[simp]
theorem eps_apply_succ {G H : AbStream.{u}} (f : G ⟶ H) (a : ℕ → G) (n : ℕ) :
    eps f a (n + 1) = f a (n + 1) := by rfl

/-- Evaluation of the induced infinitesimal action `actObj G` on `AbStream` at index `0`. -/
theorem actObj_apply_zero (G : AbStream.{u}) (s : ℕ → G × G) :
    (actObj G : G ⊗ G ⟶ G) s 0 = (s 0).1 := by
  rw [actObj_def]; simp

/-- Evaluation of the induced infinitesimal action `actObj G` on `AbStream` at index `n + 1`. -/
theorem actObj_apply_succ (G : AbStream.{u}) (s : ℕ → G × G) (n : ℕ) :
    (actObj G : G ⊗ G ⟶ G) s (n + 1) = (s (n + 1)).1 + (s (n + 1)).2 := by
  rw [actObj_def]; rfl

/-- The causal stream difference operator on `AbStream`:
`streamDiff f (a, b) 0 = f (a + b) 0 - f a 0` and
`streamDiff f (a, b) (n + 1) = f (a + z b) (n + 1) - f a (n + 1)`. -/
def streamDiff {G H : AbStream.{u}} (f : G ⟶ H) : G ⊗ G ⟶ H :=
  ⟨streamDiffFun f, streamDiffFun_causal f.causal⟩

/-- Evaluation of `streamDiff f` at index `0`. -/
@[simp]
theorem streamDiff_apply_zero {G H : AbStream.{u}} (f : G ⟶ H) (s : ℕ → G × G) :
    streamDiff f s 0 = f (fun i ↦ (s i).1 + (s i).2) 0 - f (fun i ↦ (s i).1) 0 := by rfl

/-- Evaluation of `streamDiff f` at index `n + 1`. -/
@[simp]
theorem streamDiff_apply_succ {G H : AbStream.{u}} (f : G ⟶ H) (s : ℕ → G × G) (n : ℕ) :
    streamDiff f s (n + 1) =
      f ((fun i ↦ (s i).1) + trunc G (fun i ↦ (s i).2)) (n + 1) -
        f (fun i ↦ (s i).1) (n + 1) := by rfl

/-- The operator `streamDiff` satisfies the generalized Kock–Lawvere axiom `[C∂.0]`. -/
theorem streamDiff_comp_add_eps {X G H : AbStream.{u}} (x y : X ⟶ G) (f : G ⟶ H) :
    (x + eps y) ≫ f = x ≫ f + eps (lift x y ≫ streamDiff f) := by
  ext a n
  cases n with
  | zero =>
    change f (x a + truncFun (y a)) 0 = f (x a) 0 + 0
    rw [add_zero]
    exact causal_add_trunc_zero f.causal (x a) (y a)
  | succ k =>
    change f (x a + truncFun (y a)) (k + 1) =
      f (x a) (k + 1) + (f (x a + truncFun (y a)) (k + 1) - f (x a) (k + 1)); abel

/-- The operator `streamDiff` satisfies `[C∂.2]` at every positive index `n + 1`. -/
theorem streamDiff_lift_add_succ {X G H : AbStream.{u}} (x y z : X ⟶ G) (f : G ⟶ H)
    (a : ℕ → X) (n : ℕ) :
    (lift x (y + z) ≫ streamDiff f) a (n + 1) =
      (lift x y ≫ streamDiff f + lift (x + eps y) z ≫ streamDiff f) a (n + 1) := by
  change f (x a + truncFun (y a + z a)) (n + 1) - f (x a) (n + 1) =
    (f (x a + truncFun (y a)) (n + 1) - f (x a) (n + 1)) +
      (f ((x a + truncFun (y a)) + truncFun (z a)) (n + 1) - f (x a + truncFun (y a)) (n + 1))
  rw [truncFun_add, add_assoc]; abel

/-- The operator `streamDiff` satisfies the identity-map axiom `[C∂.3]`. -/
theorem streamDiff_id (G : AbStream.{u}) : streamDiff (𝟙 G) = snd G G := by
  ext s n
  cases n with
  | zero => change ((s 0).1 + (s 0).2) - (s 0).1 = (s 0).2; abel
  | succ k => change ((s (k + 1)).1 + (s (k + 1)).2) - (s (k + 1)).1 = (s (k + 1)).2; abel

/-- The operator `streamDiff` satisfies the chain rule `[C∂.5]` for all causal maps. -/
theorem streamDiff_comp {G H K : AbStream.{u}} (f : G ⟶ H) (g : H ⟶ K) :
    streamDiff (f ≫ g) = lift (fst G G ≫ f) (streamDiff f) ≫ streamDiff g :=
  hom_ext fun s n ↦ streamDiffFun_comp_eq f.causal g.causal s n

/-- Exact characterization of when `streamDiff f` satisfies `[C∂.2]` on `AbStream`: if and only if
`f` is head-affine. -/
theorem streamDiff_lift_add_iff_isHeadAffine {G H : AbStream.{u}} (f : G ⟶ H) :
    (∀ {X : AbStream.{u}} (x y z : X ⟶ G),
      lift x (y + z) ≫ streamDiff f =
        lift x y ≫ streamDiff f + lift (x + eps y) z ≫ streamDiff f) ↔
      IsHeadAffine f := by
  constructor
  · intro h a b
    let cy : of PUnit.{u + 1} ⟶ G := ⟨fun _ ↦ a, IsCausal.const a⟩
    let cz : of PUnit.{u + 1} ⟶ G := ⟨fun _ ↦ b, IsCausal.const b⟩
    have h0 := congrFun (DFunLike.congr_fun (h 0 cy cz) (fun _ ↦ PUnit.unit)) 0
    change f (0 + (a + b)) 0 - f 0 0 =
      (f (0 + a) 0 - f 0 0) + (f ((0 + truncFun a) + b) 0 - f (0 + truncFun a) 0) at h0
    rw [zero_add, zero_add, zero_add] at h0
    have h1 : f (truncFun a + b) 0 = f b 0 := by
      rw [add_comm]
      exact causal_add_trunc_zero f.causal b a
    have h2 : f (truncFun a) 0 = f 0 0 := by
      have h' := causal_add_trunc_zero f.causal 0 a
      rw [zero_add] at h'
      exact h'
    rw [h1, h2] at h0
    have h3 := congrArg (· + (f 0 0 + f 0 0)) h0
    have h4 : f (a + b) 0 - f 0 0 + (f 0 0 + f 0 0) = f (a + b) 0 + f 0 0 := by abel
    have h5 : (f a 0 - f 0 0 + (f b 0 - f 0 0)) + (f 0 0 + f 0 0) = f a 0 + f b 0 := by abel
    rw [h4, h5] at h3; exact h3
  · intro hf X x y z
    ext a n
    cases n with
    | zero =>
      change f (x a + (y a + z a)) 0 - f (x a) 0 =
        (f (x a + y a) 0 - f (x a) 0) +
          (f ((x a + truncFun (y a)) + z a) 0 - f (x a + truncFun (y a)) 0)
      rw [hf.sub_eq_sub_zero (x a) (y a + z a), hf.sub_eq_sub_zero (x a) (y a),
        hf.sub_eq_sub_zero (x a + truncFun (y a)) (z a), eq_sub_of_add_eq (hf (y a) (z a))]
      abel
    | succ k => exact streamDiff_lift_add_succ x y z f a k

/-- Counterexample refuting `[C∂.2]` for `streamDiff` on arbitrary causal maps:
for `f(a)_n = (a_n)^2` on `ℤ`, `streamDiff f` fails `[C∂.2]` at index `0` (`4 ≠ 2`). -/
theorem streamDiff_fails_lift_add_diff :
    ∃ (f x y z : of ℤ ⟶ of ℤ),
      lift x (y + z) ≫ streamDiff f ≠
        lift x y ≫ streamDiff f + lift (x + eps y) z ≫ streamDiff f := by
  let f : of ℤ ⟶ of ℤ := ⟨fun a n ↦ a n * a n, fun n a b hab ↦ by dsimp only; rw [hab n le_rfl]⟩
  let y : of ℤ ⟶ of ℤ := ⟨fun _ _ ↦ 1, IsCausal.const _⟩
  refine ⟨f, 0, y, y, fun h ↦ ?_⟩
  have h0 := congrFun (DFunLike.congr_fun h 0) 0
  change (0 + (1 + 1) : ℤ) * (0 + (1 + 1)) - 0 * 0 =
    ((0 + 1) * (0 + 1) - 0 * 0) + (((0 + 0) + 1) * ((0 + 0) + 1) - (0 + 0) * (0 + 0)) at h0
  omega

/-- Counterexample refuting `[C∂.6]` for `streamDiff` on arbitrary causal maps:
for `f(a)_n = (a_n)^2` on `ℤ`, `streamDiff (streamDiff f)` fails `[C∂.6]` at index `0`
(`3 ≠ 1`). -/
theorem streamDiff_fails_diff_diff_zero :
    ∃ (f x y z : of ℤ ⟶ of ℤ),
      lift (lift x y) (lift 0 z) ≫ streamDiff (streamDiff f) ≠
        lift (x + eps y) z ≫ streamDiff f := by
  let f : of ℤ ⟶ of ℤ := ⟨fun a n ↦ a n * a n, fun n a b hab ↦ by dsimp only; rw [hab n le_rfl]⟩
  let y : of ℤ ⟶ of ℤ := ⟨fun _ _ ↦ 1, IsCausal.const _⟩
  refine ⟨f, 0, y, y, fun h ↦ ?_⟩
  have h0 := congrFun (DFunLike.congr_fun h 0) 0
  change ((0 + 0 + (1 + 1) : ℤ) * (0 + 0 + (1 + 1)) - (0 + 0) * (0 + 0)) -
      ((0 + 1) * (0 + 1) - 0 * 0) =
    ((0 + 0 + 1) * (0 + 0 + 1) - (0 + 0) * (0 + 0)) at h0
  omega

/-- Impossibility theorem on `AbStream`: no difference combinator whatsoever can make the
full category `AbStream` of all causal stream maps into a `CartesianDifferenceCategory` with the
truncation infinitesimal extension `ε(f) = f ≫ trunc`. -/
theorem no_cartesianDifferenceCategory : IsEmpty (CartesianDifferenceCategory AbStream.{u}) := by
  refine ⟨fun inst ↦ ?_⟩
  let _ := inst
  let G : AbStream.{u} := of (ULift.{u} ℤ)
  let d2 : G ⟶ G := 𝟙 G + 𝟙 G
  let h : G ⟶ G :=
    ⟨fun a n ↦ ULift.up (if (a n).down % 2 = 0 then (a n).down / 2 else 0),
      fun n a b hab ↦ by dsimp only; rw [hab n le_rfl]⟩
  have hcomp : d2 ≫ h = 𝟙 G := by
    refine hom_ext fun a n ↦ ULift.ext ?_
    change (if ((a n).down + (a n).down) % 2 = 0 then ((a n).down + (a n).down) / 2
      else 0) = (a n).down
    have heven : ((a n).down + (a n).down) % 2 = 0 := by omega
    have hdiv : ((a n).down + (a n).down) / 2 = (a n).down := by omega
    simp [heven, hdiv]
  let c1 : G ⟶ G := ⟨fun _ _ ↦ ULift.up 1, IsCausal.const _⟩
  have h0d2 : (0 : G ⟶ G) ≫ d2 = 0 :=
    hom_ext fun _ _ ↦ ULift.ext (by change (0 : ℤ) + 0 = 0; omega)
  have hdiff_d2 : lift (0 : G ⟶ G) c1 ≫ diff d2 = c1 + c1 := by
    change lift (0 : G ⟶ G) c1 ≫ diff (𝟙 G + 𝟙 G) = c1 + c1
    rw [diff_add, diff_id, comp_add, lift_snd]
  have hchain : lift (0 : G ⟶ G) c1 ≫ diff (𝟙 G) =
      lift (0 : G ⟶ G) c1 ≫ diff h + lift (0 + eps c1) c1 ≫ diff h := by
    calc
      lift (0 : G ⟶ G) c1 ≫ diff (𝟙 G)
        = lift (0 : G ⟶ G) c1 ≫ diff (d2 ≫ h) := by rw [hcomp]
      _ = lift ((0 : G ⟶ G) ≫ d2) (lift (0 : G ⟶ G) c1 ≫ diff d2) ≫ diff h :=
          diff_comp_lift 0 c1 d2 h
      _ = lift (0 : G ⟶ G) (c1 + c1) ≫ diff h := by rw [h0d2, hdiff_d2]
      _ = lift (0 : G ⟶ G) c1 ≫ diff h + lift (0 + eps c1) c1 ≫ diff h :=
          lift_add_diff 0 c1 c1 h
  have hcausal_eq :
      (lift (0 + eps c1) c1 ≫ diff h) 0 0 = (lift (0 : G ⟶ G) c1 ≫ diff h) 0 0 :=
    (diff h).causal 0 _ _ fun i hi ↦ by
      cases Nat.eq_zero_of_le_zero hi
      change ((0 : ULift.{u} ℤ) + 0, ULift.up 1) = (0, ULift.up 1); simp
  have heval := congrFun (DFunLike.congr_fun hchain 0) 0
  rw [diff_id, lift_snd] at heval
  change ULift.up (1 : ℤ) =
    (lift (0 : G ⟶ G) c1 ≫ diff h) 0 0 + (lift (0 + eps c1) c1 ≫ diff h) 0 0 at heval
  rw [hcausal_eq] at heval
  have hdown := congrArg ULift.down heval
  change (1 : ℤ) =
    ((lift (0 : G ⟶ G) c1 ≫ diff h) 0 0).down + ((lift (0 : G ⟶ G) c1 ≫ diff h) 0 0).down at hdown
  omega

/-- The naive truncated-shift difference operator on `AbStream`:
`naiveDiff f (a, b) = f (a + z b) - f a`. -/
def naiveDiff {G H : AbStream.{u}} (f : G ⟶ H) : G ⊗ G ⟶ H where
  toFun s := f ((fun i ↦ (s i).1) + truncFun (fun i ↦ (s i).2)) - f (fun i ↦ (s i).1)
  causal n s t hst := by
    have h1 : f ((fun i ↦ (s i).1) + truncFun (fun i ↦ (s i).2)) n =
        f ((fun i ↦ (t i).1) + truncFun (fun i ↦ (t i).2)) n :=
      f.causal n _ _ fun i hi ↦ by
        have hsi := hst i hi
        change (s i).1 + truncFun (fun j ↦ (s j).2) i = (t i).1 + truncFun (fun j ↦ (t j).2) i
        cases i <;> simp [truncFun, hsi]
    have h2 : f (fun i ↦ (s i).1) n = f (fun i ↦ (t i).1) n :=
      f.causal n _ _ fun i hi ↦ congrArg Prod.fst (hst i hi)
    change f _ n - f _ n = f _ n - f _ n; rw [h1, h2]

/-- The naive difference operator `naiveDiff` satisfies `[C∂.0]`. -/
theorem naiveDiff_comp_add_eps {X G H : AbStream.{u}} (x y : X ⟶ G) (f : G ⟶ H) :
    (x + eps y) ≫ f = x ≫ f + eps (lift x y ≫ naiveDiff f) := by
  ext a n
  cases n with
  | zero =>
    change f (x a + truncFun (y a)) 0 = f (x a) 0 + 0
    rw [add_zero]
    exact causal_add_trunc_zero f.causal (x a) (y a)
  | succ k =>
    change f (x a + truncFun (y a)) (k + 1) =
      f (x a) (k + 1) + (f (x a + truncFun (y a)) (k + 1) - f (x a) (k + 1)); abel

/-- The naive difference operator `naiveDiff` fails `[C∂.3]` on `AbStream.of ℤ` because
`naiveDiff (𝟙 ℤ) (0, const 1) 0 = 0 ≠ 1`. -/
theorem naiveDiff_fails_diff_id : naiveDiff (𝟙 (of ℤ)) ≠ snd (of ℤ) (of ℤ) := by
  intro h
  have h0 := congrFun (DFunLike.congr_fun h (fun _ ↦ (0, 1))) 0
  change (0 + 0 : ℤ) - 0 = 1 at h0; omega

end AbStream

/-! ### 4. Sharp repair for Section 5.4: Head-affine causal streams (`AbStreamHeadAffine`) -/

/-- The wide subcategory `AbStreamHeadAffine` of `AbStream` whose objects are abelian groups and
whose morphisms are causal stream functions that are affine in their `0`-th coordinate. This is the
maximal wide subcategory of `AbStream` on which `streamDiff` satisfies the Cartesian difference
axioms. -/
structure AbStreamHeadAffine : Type (u + 1) where
  /-- The underlying abelian group object. -/
  obj : AddCommGrpCat.{u}

namespace AbStreamHeadAffine

/-- Coercion of an object of `AbStreamHeadAffine` to its underlying carrier type. -/
@[instance_reducible]
instance : CoeSort AbStreamHeadAffine.{u} (Type u) := ⟨fun G ↦ G.obj⟩

/-- Every object of `AbStreamHeadAffine` carries an `AddCommGroup` structure on its carrier type.
-/
@[instance_reducible]
instance instAddCommGroup (G : AbStreamHeadAffine.{u}) : AddCommGroup G :=
  inferInstanceAs (AddCommGroup G.obj)

/-- Construct an object of `AbStreamHeadAffine` from a type equipped with an `AddCommGroup`. -/
abbrev of (G : Type u) [AddCommGroup G] : AbStreamHeadAffine.{u} := ⟨AddCommGrpCat.of G⟩

/-- Morphisms in `AbStreamHeadAffine`: causal, head-affine stream functions `(ℕ → G) → (ℕ → H)`.
-/
structure Hom (G H : AbStreamHeadAffine.{u}) : Type u where
  /-- The underlying stream function. -/
  toFun : (ℕ → G) → (ℕ → H)
  /-- Causality of the stream function. -/
  causal : IsCausal toFun
  /-- Head-affineness of the stream function. -/
  headAffine : IsHeadAffine toFun

/-- Category structure on `AbStreamHeadAffine`. -/
@[instance_reducible]
instance instCategory : Category.{u} AbStreamHeadAffine.{u} where
  Hom := Hom
  id _ := ⟨fun a ↦ a, IsCausal.id, (isHeadAffine_def _).mpr fun _ _ ↦ by simp⟩
  comp f g := ⟨fun a ↦ g.toFun (f.toFun a), g.causal.comp f.causal,
    g.headAffine.comp g.causal f.headAffine f.causal⟩

/-- Function coercion for morphisms in `AbStreamHeadAffine`. -/
instance instFunLike (G H : AbStreamHeadAffine.{u}) : FunLike (G ⟶ H) (ℕ → G) (ℕ → H) where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; cases h; rfl

/-- Extensionality for morphisms in `AbStreamHeadAffine`. -/
@[ext]
theorem hom_ext {G H : AbStreamHeadAffine.{u}} {f g : G ⟶ H}
    (h : ∀ (a : ℕ → G) (n : ℕ), f a n = g a n) : f = g :=
  DFunLike.ext _ _ fun a ↦ funext fun n ↦ h a n

/-- Evaluation of the identity morphism in `AbStreamHeadAffine`. -/
@[simp]
theorem id_apply (G : AbStreamHeadAffine.{u}) (a : ℕ → G) (n : ℕ) :
    (𝟙 G : G ⟶ G) a n = a n := by rfl

/-- Evaluation of morphism composition in `AbStreamHeadAffine`. -/
@[simp]
theorem comp_apply {G H K : AbStreamHeadAffine.{u}} (f : G ⟶ H) (g : H ⟶ K)
    (a : ℕ → G) (n : ℕ) : (f ≫ g) a n = g (f a) n := by rfl

/-- Chosen terminal limit cone in `AbStreamHeadAffine` with vertex `of PUnit`. -/
@[expose, instance_reducible]
def terminalLimitCone : Limits.LimitCone (Functor.empty.{0} AbStreamHeadAffine.{u}) where
  cone := Limits.asEmptyCone (of PUnit.{u + 1})
  isLimit := Limits.IsTerminal.ofUniqueHom
    (fun _ ↦ ⟨fun _ _ ↦ PUnit.unit, IsCausal.const _, (isHeadAffine_def _).mpr fun _ _ ↦ rfl⟩)
    (fun _ _ ↦ hom_ext fun _ _ ↦ rfl)

/-- Chosen binary product limit cone in `AbStreamHeadAffine` with vertex `of (G × H)`. -/
@[expose, instance_reducible]
def binaryProductLimitCone (G H : AbStreamHeadAffine.{u}) :
    Limits.LimitCone (Limits.pair G H) where
  cone := Limits.BinaryFan.mk (P := of (G × H))
    ⟨fun s n ↦ (s n).1, (isCausal_def _).mpr fun n _ _ hab ↦ congrArg Prod.fst (hab n le_rfl),
      (isHeadAffine_def _).mpr fun _ _ ↦ by simp⟩
    ⟨fun s n ↦ (s n).2, (isCausal_def _).mpr fun n _ _ hab ↦ congrArg Prod.snd (hab n le_rfl),
      (isHeadAffine_def _).mpr fun _ _ ↦ by simp⟩
  isLimit := Limits.BinaryFan.IsLimit.mk _
    (fun f g ↦ ⟨fun a n ↦ (f a n, g a n),
      (isCausal_def _).mpr fun n a b hab ↦
        Prod.ext ((isCausal_def _).mp f.causal n a b hab) ((isCausal_def _).mp g.causal n a b hab),
      (isHeadAffine_def _).mpr fun a b ↦
        Prod.ext ((isHeadAffine_def _).mp f.headAffine a b)
          ((isHeadAffine_def _).mp g.headAffine a b)⟩)
    (fun _ _ ↦ hom_ext fun _ _ ↦ rfl) (fun _ _ ↦ hom_ext fun _ _ ↦ rfl)
    (fun _ _ _ hf hg ↦ hom_ext fun a n ↦ Prod.ext
      (congrFun (DFunLike.congr_fun hf a) n)
      (congrFun (DFunLike.congr_fun hg a) n))

/-- Cartesian monoidal structure on `AbStreamHeadAffine`. -/
@[instance_reducible]
instance instCartesianMonoidalCategory : CartesianMonoidalCategory AbStreamHeadAffine.{u} :=
  CartesianMonoidalCategory.ofChosenFiniteProducts terminalLimitCone binaryProductLimitCone

/-- Evaluation of the first Cartesian projection in `AbStreamHeadAffine`. -/
@[simp]
theorem fst_apply (G H : AbStreamHeadAffine.{u}) (s : ℕ → G × H) (n : ℕ) :
    (fst G H : G ⊗ H ⟶ G) s n = (s n).1 := by rfl

/-- Evaluation of the second Cartesian projection in `AbStreamHeadAffine`. -/
@[simp]
theorem snd_apply (G H : AbStreamHeadAffine.{u}) (s : ℕ → G × H) (n : ℕ) :
    (snd G H : G ⊗ H ⟶ H) s n = (s n).2 := by rfl

/-- Evaluation of Cartesian pairing in `AbStreamHeadAffine`. -/
@[simp]
theorem lift_apply {X G H : AbStreamHeadAffine.{u}} (f : X ⟶ G) (g : X ⟶ H)
    (a : ℕ → X) (n : ℕ) : (lift f g : X ⟶ G ⊗ H) a n = (f a n, g a n) := by rfl

/-- Cartesian left-additive structure on `AbStreamHeadAffine`. -/
@[instance_reducible]
instance instCartesianLeftAdditiveCategory :
    CartesianLeftAdditiveCategory AbStreamHeadAffine.{u} where
  homMonoid _ _ :=
    { add := fun f g ↦ ⟨fun a ↦ f a + g a, f.causal.add g.causal,
        (isHeadAffine_def _).mpr fun a b ↦ by
        have hf : f (a + b) 0 + f 0 0 = f a 0 + f b 0 := (isHeadAffine_def _).mp f.headAffine a b
        have hg : g (a + b) 0 + g 0 0 = g a 0 + g b 0 := (isHeadAffine_def _).mp g.headAffine a b
        change (f (a + b) 0 + g (a + b) 0) + (f 0 0 + g 0 0) =
          (f a 0 + g a 0) + (f b 0 + g b 0)
        calc
          (f (a + b) 0 + g (a + b) 0) + (f 0 0 + g 0 0)
            = (f (a + b) 0 + f 0 0) + (g (a + b) 0 + g 0 0) := by abel
          _ = (f a 0 + f b 0) + (g a 0 + g b 0) := by rw [hf, hg]
          _ = (f a 0 + g a 0) + (f b 0 + g b 0) := by abel⟩
      add_assoc := fun _ _ _ ↦ hom_ext fun _ _ ↦ add_assoc _ _ _
      zero := ⟨fun _ ↦ 0, IsCausal.const 0, (isHeadAffine_def _).mpr fun _ _ ↦ by simp⟩
      zero_add := fun _ ↦ hom_ext fun _ _ ↦ zero_add _
      add_zero := fun _ ↦ hom_ext fun _ _ ↦ add_zero _
      nsmul := fun n f ↦ ⟨fun a ↦ n • f a, f.causal.smul n, (isHeadAffine_def _).mpr fun a b ↦ by
        have hf : f (a + b) 0 + f 0 0 = f a 0 + f b 0 := (isHeadAffine_def _).mp f.headAffine a b
        change n • f (a + b) 0 + n • f 0 0 = n • f a 0 + n • f b 0
        rw [← nsmul_add, hf, nsmul_add]⟩
      nsmul_zero := fun _ ↦ hom_ext fun _ _ ↦ zero_nsmul _
      nsmul_succ := fun n _ ↦ hom_ext fun _ _ ↦ succ_nsmul _ n
      add_comm := fun _ _ ↦ hom_ext fun _ _ ↦ add_comm _ _ }
  comp_add _ _ _ := hom_ext fun _ _ ↦ rfl
  comp_zero _ := hom_ext fun _ _ ↦ rfl
  add_fst _ _ := hom_ext fun _ _ ↦ rfl
  zero_fst := hom_ext fun _ _ ↦ rfl
  add_snd _ _ := hom_ext fun _ _ ↦ rfl
  zero_snd := hom_ext fun _ _ ↦ rfl

/-- Cartesian left-additive group structure on `AbStreamHeadAffine`. -/
@[instance_reducible]
instance instCartesianLeftAdditiveGroupCategory :
    CartesianLeftAdditiveGroupCategory AbStreamHeadAffine.{u} :=
  CartesianLeftAdditiveGroupCategory.ofNeg
    (fun f ↦ ⟨fun a ↦ -f a, f.causal.neg, (isHeadAffine_def _).mpr fun a b ↦ by
      have hf : f (a + b) 0 + f 0 0 = f a 0 + f b 0 := (isHeadAffine_def _).mp f.headAffine a b
      change -f (a + b) 0 + -f 0 0 = -f a 0 + -f b 0
      rw [← neg_add, hf, neg_add]⟩)
    (fun _ ↦ hom_ext fun _ _ ↦ neg_add_cancel _)

/-- Evaluation of morphism addition in `AbStreamHeadAffine`. -/
@[simp]
theorem add_apply {G H : AbStreamHeadAffine.{u}} (f g : G ⟶ H) (a : ℕ → G) (n : ℕ) :
    (f + g) a n = f a n + g a n := by rfl

/-- Evaluation of the zero morphism in `AbStreamHeadAffine`. -/
@[simp]
theorem zero_apply {G H : AbStreamHeadAffine.{u}} (a : ℕ → G) (n : ℕ) :
    (0 : G ⟶ H) a n = 0 := by rfl

/-- Evaluation of morphism negation in `AbStreamHeadAffine`. -/
@[simp]
theorem neg_apply {G H : AbStreamHeadAffine.{u}} (f : G ⟶ H) (a : ℕ → G) (n : ℕ) :
    (-f) a n = -f a n := by rfl

/-- Evaluation of morphism subtraction in `AbStreamHeadAffine`. -/
@[simp]
theorem sub_apply {G H : AbStreamHeadAffine.{u}} (f g : G ⟶ H) (a : ℕ → G) (n : ℕ) :
    (f - g) a n = f a n - g a n := (sub_eq_add_neg _ _).symm

/-- The truncation operator `z_G : G ⟶ G` on `AbStreamHeadAffine`. -/
def trunc (G : AbStreamHeadAffine.{u}) : G ⟶ G :=
  ⟨truncFun, truncFun_causal, (isHeadAffine_def _).mpr fun _ _ ↦ by simp [truncFun]⟩

/-- The truncation operator annihilates index `0`. -/
@[simp]
theorem trunc_apply_zero (G : AbStreamHeadAffine.{u}) (a : ℕ → G) : trunc G a 0 = 0 := by rfl

/-- The truncation operator preserves every positive index `n + 1`. -/
@[simp]
theorem trunc_apply_succ (G : AbStreamHeadAffine.{u}) (a : ℕ → G) (n : ℕ) :
    trunc G a (n + 1) = a (n + 1) := by rfl

/-- The truncation operator is idempotent. -/
@[simp]
theorem trunc_comp_trunc (G : AbStreamHeadAffine.{u}) : trunc G ≫ trunc G = trunc G :=
  hom_ext fun a n ↦ by cases n <;> rfl

/-- Infinitesimal extension on `AbStreamHeadAffine` defined by `ε(f) = f ≫ trunc H`. -/
instance instInfinitesimalExtension : InfinitesimalExtension AbStreamHeadAffine.{u} where
  eps {G H} f := f ≫ trunc H
  eps_add _ _ := hom_ext fun _ n ↦ by cases n with | zero => simp | succ _ => rfl
  eps_zero := hom_ext fun _ n ↦ by cases n <;> rfl
  eps_comp f g := Category.assoc f g (trunc _)
  eps_fst _ _ := hom_ext fun _ n ↦ by cases n <;> rfl
  eps_snd _ _ := hom_ext fun _ n ↦ by cases n <;> rfl

/-- Definitional formula for the infinitesimal extension on `AbStreamHeadAffine`. -/
theorem eps_eq_comp_trunc {G H : AbStreamHeadAffine.{u}} (f : G ⟶ H) :
    eps f = f ≫ trunc H := by rfl

/-- Evaluation of `eps f` at index `0`. -/
@[simp]
theorem eps_apply_zero {G H : AbStreamHeadAffine.{u}} (f : G ⟶ H) (a : ℕ → G) :
    eps f a 0 = 0 := by rfl

/-- Evaluation of `eps f` at index `n + 1`. -/
@[simp]
theorem eps_apply_succ {G H : AbStreamHeadAffine.{u}} (f : G ⟶ H) (a : ℕ → G) (n : ℕ) :
    eps f a (n + 1) = f a (n + 1) := by rfl

/-- The causal stream difference operator restricted to `AbStreamHeadAffine`. -/
def streamDiff {G H : AbStreamHeadAffine.{u}} (f : G ⟶ H) : G ⊗ G ⟶ H :=
  ⟨streamDiffFun f, streamDiffFun_causal f.causal, streamDiffFun_headAffine f.headAffine⟩

/-- `AbStreamHeadAffine` is a Cartesian difference category with infinitesimal extension
`ε(f) = f ≫ trunc` and difference combinator `streamDiff`. -/
instance instCartesianDifferenceCategory :
    CartesianDifferenceCategory AbStreamHeadAffine.{u} :=
  CartesianDifferenceCategory.ofAlt
    (diff := fun {G H} (f : G ⟶ H) ↦ streamDiff f)
    (comp_add_eps := fun x y f ↦ hom_ext fun a n ↦ by
      cases n with
      | zero =>
        change f (x a + truncFun (y a)) 0 = f (x a) 0 + 0
        rw [add_zero]
        exact causal_add_trunc_zero f.causal (x a) (y a)
      | succ k =>
        change f (x a + truncFun (y a)) (k + 1) =
          f (x a) (k + 1) + (f (x a + truncFun (y a)) (k + 1) - f (x a) (k + 1)); abel)
    (diff_add := fun f g ↦ hom_ext fun s n ↦ by
      cases n with
      | zero =>
        change (f _ 0 + g _ 0) - (f _ 0 + g _ 0) = (f _ 0 - f _ 0) + (g _ 0 - g _ 0); abel
      | succ k =>
        change (f _ (k + 1) + g _ (k + 1)) - (f _ (k + 1) + g _ (k + 1)) =
          (f _ (k + 1) - f _ (k + 1)) + (g _ (k + 1) - g _ (k + 1)); abel)
    (diff_zero := hom_ext fun _ n ↦ by
      cases n with
      | zero => exact sub_self (0 : _)
      | succ _ => exact sub_self (0 : _))
    (diff_eps := fun _ ↦ hom_ext fun _ n ↦ by
      cases n with | zero => exact sub_self (0 : _) | succ _ => rfl)
    (lift_add_diff := fun x y z f ↦ hom_ext fun a n ↦ by
      cases n with
      | zero =>
        have hfa : IsHeadAffine (⇑f) := f.headAffine
        change f (x a + (y a + z a)) 0 - f (x a) 0 =
          (f (x a + y a) 0 - f (x a) 0) +
            (f ((x a + truncFun (y a)) + z a) 0 - f (x a + truncFun (y a)) 0)
        rw [hfa.sub_eq_sub_zero (x a) (y a + z a),
          hfa.sub_eq_sub_zero (x a) (y a),
          hfa.sub_eq_sub_zero (x a + truncFun (y a)) (z a),
          eq_sub_of_add_eq (hfa (y a) (z a))]
        abel
      | succ k =>
        change f (x a + truncFun (y a + z a)) (k + 1) - f (x a) (k + 1) =
          (f (x a + truncFun (y a)) (k + 1) - f (x a) (k + 1)) +
            (f ((x a + truncFun (y a)) + truncFun (z a)) (k + 1) -
              f (x a + truncFun (y a)) (k + 1))
        rw [truncFun_add, add_assoc]; abel)
    (lift_zero_diff := fun x f ↦ hom_ext fun a n ↦ by
      cases n with
      | zero => change f (x a + 0) 0 - f (x a) 0 = 0; simp
      | succ k =>
        change f (x a + truncFun 0) (k + 1) - f (x a) (k + 1) = 0
        rw [truncFun_zero, add_zero, sub_self])
    (diff_id := fun _ ↦ hom_ext fun s n ↦ by
      cases n with
      | zero => change ((s 0).1 + (s 0).2) - (s 0).1 = (s 0).2; abel
      | succ k => change ((s (k + 1)).1 + (s (k + 1)).2) - (s (k + 1)).1 = (s (k + 1)).2; abel)
    (diff_fst := fun _ _ ↦ hom_ext fun s n ↦ by
      cases n with
      | zero => change ((s 0).1.1 + (s 0).2.1) - (s 0).1.1 = (s 0).2.1; abel
      | succ k =>
        change ((s (k + 1)).1.1 + (s (k + 1)).2.1) - (s (k + 1)).1.1 = (s (k + 1)).2.1; abel)
    (diff_snd := fun _ _ ↦ hom_ext fun s n ↦ by
      cases n with
      | zero => change ((s 0).1.2 + (s 0).2.2) - (s 0).1.2 = (s 0).2.2; abel
      | succ k =>
        change ((s (k + 1)).1.2 + (s (k + 1)).2.2) - (s (k + 1)).1.2 = (s (k + 1)).2.2; abel)
    (diff_lift := fun _ _ ↦ hom_ext fun _ n ↦ by cases n <;> rfl)
    (diff_comp := fun f g ↦ by
      exact hom_ext fun s n ↦ streamDiffFun_comp_eq f.causal g.causal s n)
    (diff_diff_zero_zero := fun x y f ↦ hom_ext fun a n ↦ by
      cases n with
      | zero =>
        change (f ((x a + 0) + (0 + y a)) 0 - f (x a + 0) 0) - (f (x a + 0) 0 - f (x a) 0) =
          f (x a + y a) 0 - f (x a) 0; simp
      | succ k =>
        have h1 : (fun i ↦ (((fun j ↦ (x a j, (0 : _))) +
            truncFun (fun j ↦ ((0 : _), y a j)) : ℕ → _ × _) i).1) = x a :=
          funext fun i ↦ by cases i <;> simp [truncFun]
        have h2 : (fun i ↦ (((fun j ↦ (x a j, (0 : _))) +
            truncFun (fun j ↦ ((0 : _), y a j)) : ℕ → _ × _) i).2) = truncFun (y a) :=
          funext fun i ↦ by cases i <;> simp [truncFun]
        change (streamDiffFun f ((fun i ↦ (x a i, 0)) + truncFun (fun j ↦ (0, y a j))) (k + 1) -
            streamDiffFun f (fun i ↦ (x a i, 0)) (k + 1)) =
          f (x a + truncFun (y a)) (k + 1) - f (x a) (k + 1)
        have h3 : (fun i ↦ x a i) + truncFun (fun _ ↦ 0) = x a :=
          funext fun i ↦ by cases i <;> simp [truncFun]
        dsimp only [streamDiffFun]
        rw [h1, h2, h3, truncFun_idem]; abel)
    (diff_diff_symm := fun x y z w f ↦ hom_ext fun a n ↦ by
      cases n with
      | zero =>
        change (f ((x a + z a) + (y a + w a)) 0 - f (x a + z a) 0) -
            (f (x a + y a) 0 - f (x a) 0) =
          (f ((x a + y a) + (z a + w a)) 0 - f (x a + y a) 0) -
            (f (x a + z a) 0 - f (x a) 0)
        have hsum : (x a + z a) + (y a + w a) = (x a + y a) + (z a + w a) := by abel
        rw [hsum]; abel
      | succ k =>
        have hl1 : (fun i ↦ (((fun j ↦ (x a j, y a j)) +
            truncFun (fun j ↦ (z a j, w a j))) i).1) = x a + truncFun (z a) :=
          funext fun i ↦ by cases i <;> simp [truncFun]
        have hl2 : (fun i ↦ (((fun j ↦ (x a j, y a j)) +
            truncFun (fun j ↦ (z a j, w a j))) i).2) = y a + truncFun (w a) :=
          funext fun i ↦ by cases i <;> simp [truncFun]
        have hr1 : (fun i ↦ (((fun j ↦ (x a j, z a j)) +
            truncFun (fun j ↦ (y a j, w a j))) i).1) = x a + truncFun (y a) :=
          funext fun i ↦ by cases i <;> simp [truncFun]
        have hr2 : (fun i ↦ (((fun j ↦ (x a j, z a j)) +
            truncFun (fun j ↦ (y a j, w a j))) i).2) = z a + truncFun (w a) :=
          funext fun i ↦ by cases i <;> simp [truncFun]
        change (streamDiffFun f ((fun i ↦ (x a i, y a i)) + truncFun (fun j ↦ (z a j, w a j)))
              (k + 1) - streamDiffFun f (fun i ↦ (x a i, y a i)) (k + 1)) =
          (streamDiffFun f ((fun i ↦ (x a i, z a i)) + truncFun (fun j ↦ (y a j, w a j)))
              (k + 1) - streamDiffFun f (fun i ↦ (x a i, z a i)) (k + 1))
        dsimp only [streamDiffFun]
        rw [hl1, hl2, hr1, hr2, truncFun_add, truncFun_add, truncFun_idem]
        have hsum : (x a + truncFun (z a)) + (truncFun (y a) + truncFun (w a)) =
            (x a + truncFun (y a)) + (truncFun (z a) + truncFun (w a)) := by abel
        rw [hsum]; abel)

/-- Definitional formula for `diff` in `AbStreamHeadAffine`. -/
theorem diff_eq_streamDiff {G H : AbStreamHeadAffine.{u}} (f : G ⟶ H) :
    diff f = streamDiff f :=
  CartesianDifferenceCategory.ofAlt_diff _ _ _ _ _ _ _ _ _ _ _ _ _ _ f

/-- Evaluation of `diff f` in `AbStreamHeadAffine` at index `0`. -/
theorem diff_apply_zero {G H : AbStreamHeadAffine.{u}} (f : G ⟶ H) (s : ℕ → G × G) :
    (diff f : G ⊗ G ⟶ H) s 0 = f (fun i ↦ (s i).1 + (s i).2) 0 - f (fun i ↦ (s i).1) 0 := by
  rw [diff_eq_streamDiff]; rfl

/-- Evaluation of `diff f` in `AbStreamHeadAffine` at index `n + 1`. -/
theorem diff_apply_succ {G H : AbStreamHeadAffine.{u}} (f : G ⟶ H) (s : ℕ → G × G) (n : ℕ) :
    (diff f : G ⊗ G ⟶ H) s (n + 1) =
      f ((fun i ↦ (s i).1) + trunc G (fun i ↦ (s i).2)) (n + 1) -
        f (fun i ↦ (s i).1) (n + 1) := by
  rw [diff_eq_streamDiff]; rfl

/-- Evaluation of the induced infinitesimal action `actObj G` on `AbStreamHeadAffine` at index `0`.
-/
theorem actObj_apply_zero (G : AbStreamHeadAffine.{u}) (s : ℕ → G × G) :
    (actObj G : G ⊗ G ⟶ G) s 0 = (s 0).1 := by
  rw [actObj_def]; simp

/-- Evaluation of the induced infinitesimal action `actObj G` on `AbStreamHeadAffine` at index
`n + 1`. -/
theorem actObj_apply_succ (G : AbStreamHeadAffine.{u}) (s : ℕ → G × G) (n : ℕ) :
    (actObj G : G ⊗ G ⟶ G) s (n + 1) = (s (n + 1)).1 + (s (n + 1)).2 := by
  rw [actObj_def]; rfl

/-- A morphism `f : G ⟶ H` in `AbStreamHeadAffine` is linear in the Cartesian difference sense if
and only if it is a pointwise group homomorphism on streams and is insensitive to the initial
element `a 0` at every positive index `n + 1`. -/
theorem isCdCLinear_iff {G H : AbStreamHeadAffine.{u}} (f : G ⟶ H) :
    IsCdCLinear f ↔
      (∀ a b : ℕ → G, f (a + b) = f a + f b) ∧
        (∀ a b : ℕ → G, (∀ i : ℕ, a (i + 1) = b (i + 1)) → ∀ n : ℕ, f a (n + 1) = f b (n + 1)) := by
  constructor
  · intro hf
    have hadd : ∀ a b : ℕ → G, f (a + b) = f a + f b := fun a b ↦ by
      let ca : of PUnit.{u + 1} ⟶ G := ⟨fun _ ↦ a, IsCausal.const a, fun _ _ ↦ by simp⟩
      let cb : of PUnit.{u + 1} ⟶ G := ⟨fun _ ↦ b, IsCausal.const b, fun _ _ ↦ by simp⟩
      exact DFunLike.congr_fun (hf.add_comp ca cb) (fun _ ↦ PUnit.unit)
    have hzero : f 0 = 0 :=
      DFunLike.congr_fun (hf.zero_comp (X := of PUnit.{u + 1})) (fun _ ↦ PUnit.unit)
    refine ⟨hadd, fun a b htail n ↦ ?_⟩
    have htrunc : ∀ x : ℕ → G, f (trunc G x) (n + 1) = f x (n + 1) := fun x ↦ by
      have h := congrFun (DFunLike.congr_fun hf.diff_eq (fun i ↦ (0, x i))) (n + 1)
      rw [diff_apply_succ] at h
      change f (0 + trunc G x) (n + 1) - f 0 (n + 1) = f x (n + 1) at h
      rw [zero_add, hzero] at h; simpa using h
    have heq : trunc G a = trunc G b :=
      funext fun i ↦ by cases i with | zero => rfl | succ j => exact htail j
    rw [← htrunc a, ← htrunc b, heq]
  · rintro ⟨hadd, htail⟩
    rw [isCdCLinear_def]
    ext s n
    cases n with
    | zero =>
      rw [diff_apply_zero]
      change f ((fun i ↦ (s i).1) + (fun i ↦ (s i).2)) 0 - f (fun i ↦ (s i).1) 0 =
        f (fun i ↦ (s i).2) 0
      rw [hadd]
      change (f (fun i ↦ (s i).1) 0 + f (fun i ↦ (s i).2) 0) - f (fun i ↦ (s i).1) 0 =
        f (fun i ↦ (s i).2) 0; abel
    | succ k =>
      rw [diff_apply_succ]
      change f ((fun i ↦ (s i).1) + trunc G (fun i ↦ (s i).2)) (k + 1) -
          f (fun i ↦ (s i).1) (k + 1) = f (fun i ↦ (s i).2) (k + 1)
      rw [hadd]
      change (f (fun i ↦ (s i).1) (k + 1) + f (trunc G (fun i ↦ (s i).2)) (k + 1)) -
          f (fun i ↦ (s i).1) (k + 1) = f (fun i ↦ (s i).2) (k + 1)
      rw [add_sub_cancel_left]
      exact htail (trunc G (fun i ↦ (s i).2)) (fun i ↦ (s i).2) (fun _ ↦ rfl) k

/-- A morphism `f` in `AbStreamHeadAffine` is `ε`-linear if and only if `ε(f) = f ≫ trunc H` is a
pointwise group homomorphism and `f` is insensitive to the initial element `a 0` at every positive
index `n + 1`. -/
theorem isEpsLinear_iff {G H : AbStreamHeadAffine.{u}} (f : G ⟶ H) :
    IsEpsLinear f ↔
      (∀ a b : ℕ → G, (f ≫ trunc H) (a + b) = (f ≫ trunc H) a + (f ≫ trunc H) b) ∧
        (∀ a b : ℕ → G, (∀ i : ℕ, a (i + 1) = b (i + 1)) → ∀ n : ℕ, f a (n + 1) = f b (n + 1)) := by
  rw [isEpsLinear_def, eps_eq_comp_trunc, isCdCLinear_iff]; rfl

/-- Counterexample on `ℤ` showing that a head-affine causal stream map need not be `ε`-linear even
when both `f ∘ z` and `z ∘ f` are group homomorphisms: `f(a)_0 = 0`, `f(a)_{n + 1} = a_0`. -/
def erratum1Counterexample : of ℤ ⟶ of ℤ where
  toFun a n := match n with | 0 => 0 | _ + 1 => a 0
  causal n a b hab := by
    cases n with | zero => rfl | succ k => exact hab 0 (Nat.zero_le (k + 1))
  headAffine _ _ := by simp

/-- For `erratum1Counterexample`, precomposition with `trunc` (`f ∘ z`) is the zero morphism
(hence a pointwise group homomorphism). -/
theorem erratum1Counterexample_trunc_comp :
    trunc (of ℤ) ≫ erratum1Counterexample = 0 := by
  ext a n; cases n <;> rfl

/-- For `erratum1Counterexample`, postcomposition with `trunc` (`ε(f) = z ∘ f`) equals itself and
is a pointwise group homomorphism. -/
theorem erratum1Counterexample_comp_trunc_add (a b : ℕ → ℤ) :
    (erratum1Counterexample ≫ trunc (of ℤ)) (a + b) =
      (erratum1Counterexample ≫ trunc (of ℤ)) a + (erratum1Counterexample ≫ trunc (of ℤ)) b := by
  funext n; cases n with | zero => simp [erratum1Counterexample] | succ _ => rfl

/-- Despite both `f ∘ z` and `z ∘ f` being pointwise group homomorphisms, `erratum1Counterexample`
is not `ε`-linear because its positive-index entries depend on `a 0`. -/
theorem erratum1Counterexample_not_isEpsLinear : ¬ IsEpsLinear erratum1Counterexample := by
  rw [isEpsLinear_iff]
  rintro ⟨_, htail⟩
  let a : ℕ → ℤ := fun n ↦ if n = 0 then 1 else 0
  have h := htail a 0 (fun i ↦ by simp [a]) 0
  change (1 : ℤ) = 0 at h
  omega

end AbStreamHeadAffine

end Papers.arxiv_2011_12600
