module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqi Liu, "Examples on the sharpness of an
   inequality about multiplicities over hyperfields", arXiv:2010.09492 (v1),
   https://arxiv.org/abs/2010.09492, DOI: https://doi.org/10.13140/RG.2.2.22666.70089. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Hyperstructure.KrasnerHyperring
public import PaperLib.Algebra.Hyperstructure.Multiring
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Order.WithBot

/-!
# Hyperfield Homomorphisms, Valuative, Phase, and Viro Hyperfields, and Stringency

This module defines the core hyperfield structures, unital hyperfield homomorphisms, and stringency
predicate used throughout the formalization of Ziqi Liu's preprint *Examples on the sharpness of an
inequality about multiplicities over hyperfields* (`arXiv:2010.09492v1`):

1. **Hyperfield homomorphisms (`HyperfieldHom`)**: unital Krasner inclusion homomorphisms
   (`f 0 = 0`, `f 1 = 1`, `f (x * y) = f x * f y`, `f '' (x + y) ⊆ f x + f y`), zero-detection
   `f x = 0 ↔ x = 0` on hyperfields, and finite-list hypersum inclusion `f '' haddList l ⊆
   haddList (l.map f)`.
2. **Valuative and tropical hyperfields (`ValuativeHyperfield`, `TropicalHyperfield`)**: the
   canonical `KrasnerHyperfield` structure on `WithBot Γ` for any totally ordered abelian group `Γ`,
   specializing to `TropicalHyperfield := ValuativeHyperfield ℝ`.
3. **Phase hyperfield (`PhaseHyperfield`)**: the `KrasnerHyperfield` structure on `WithZero Circle`
   with positive-ray cone hyperaddition and its 3-case trigonometric characterization.
4. **Viro hyperfield (`ViroHyperfield`)**: the `KrasnerHyperfield` structure on `ℝ≥0` with triangle
   inequality hyperaddition `|x - y| ≤ z ≤ x + y`.
5. **Stringent hyperfields (`IsStringent`)**: hyperstructures in which `a + b` is a singleton
   whenever `a ≠ -b`, together with instances for `SignHyperfield`, `ValuativeHyperfield Γ`,
   and `TropicalHyperfield`.
6. **Hyperfield polynomials (`HyperPoly`)**: formal polynomials `p(T) = c_n T^n + ⋯ + c_0` of
   degree `n` with `c_n ≠ 0` over any carrier with `0`, together with `HyperPoly.ofFn` and
   linear factors `HyperPoly.X_sub_C`.

## Main declarations

- `Papers.arxiv_2010_09492.HyperfieldHom`: unital hyperfield homomorphisms, `map_eq_zero_iff`,
  `image_haddList_subset`.
- `Papers.arxiv_2010_09492.ValuativeHyperfield`,
  `Papers.arxiv_2010_09492.TropicalHyperfield`: valuative and tropical hyperfield structures.
- `Papers.arxiv_2010_09492.PhaseHyperfield`: phase hyperfield on `S¹ ∪ {0}` with radial
  projection `PhaseHyperfield.ofComplex`.
- `Papers.arxiv_2010_09492.ViroHyperfield`: Viro (triangle) hyperfield on `ℝ≥0`.
- `Papers.arxiv_2010_09492.IsStringent`: stringency predicate and instances for `SignHyperfield`,
  `ValuativeHyperfield Γ`, and `TropicalHyperfield`.
- `Papers.arxiv_2010_09492.HyperPoly`: polynomials over a hyperfield with nonzero leading
  coefficient, `HyperPoly.ofFn`, and `HyperPoly.X_sub_C`.

## Source correspondence

- `main.tex` (`arXiv:2010.09492v1`):
  - Section 1.1: `TropicalHyperfield` (Example 1.1.9), `ValuativeHyperfield` (Remark 1.1.10),
    `PhaseHyperfield` (Example 1.1.11), `ViroHyperfield` (Example 1.1.12), `HyperfieldHom`
    (Definition 1.1.13), `HyperfieldHom.image_haddList_subset` (Proposition 1.1.16).
  - Section 1.2: `HyperPoly` (Definition 1.2.1).
  - Section 2.1: `HyperfieldHom.map_eq_zero_iff` (Remark 2.1.7).
  - Section 2.3: `PhaseHyperfield.hadd_self` (Proposition 2.3.1).
  - Section 3.3: `IsStringent` (Definition 3.3.1), `SignHyperfield.instIsStringent`,
    `ValuativeHyperfield.instIsStringent`, and `TropicalHyperfield.instIsStringent`
    (Example 3.3.2).
-/

@[expose] public section

namespace Papers.arxiv_2010_09492

/-! ### 1. Unital Hyperfield Homomorphisms -/

/-- A unital hyperfield homomorphism `f : F₁ → F₂`: preserves `0`, `1`, multiplication, and
satisfies `f '' (x + y) ⊆ f x + f y`. -/
@[ext] structure HyperfieldHom (F₁ F₂ : Type*) [HyperAdd F₁] [MulOneClass F₁] [Zero F₁]
    [HyperAdd F₂] [MulOneClass F₂] [Zero F₂] extends KrasnerInclHom F₁ F₂ where
  /-- Preservation of the multiplicative identity `1`. -/
  map_one' : toFun 1 = 1

namespace HyperfieldHom

/-- Identity hyperfield homomorphism on `F`. -/
protected def id (F : Type*) [HyperAdd F] [MulOneClass F] [Zero F] : HyperfieldHom F F where
  toKrasnerInclHom := KrasnerInclHom.id F
  map_one' := rfl

section Basic
variable {F₁ F₂ F₃ : Type*} [HyperAdd F₁] [MulOneClass F₁] [Zero F₁]
  [HyperAdd F₂] [MulOneClass F₂] [Zero F₂] [HyperAdd F₃] [MulOneClass F₃] [Zero F₃]

/-- `FunLike` coercion for `HyperfieldHom`. -/
instance instFunLike : FunLike (HyperfieldHom F₁ F₂) F₁ F₂ where
  coe f := f.toFun
  coe_injective f g h := by
    cases f with | mk f _ => cases g with | mk g _ => congr; exact DFunLike.coe_injective h

/-- Coercion of `toKrasnerInclHom` agrees with the underlying function. -/
@[simp] theorem coe_toKrasnerInclHom (f : HyperfieldHom F₁ F₂) : ⇑f.toKrasnerInclHom = f := rfl

/-- Evaluation of the identity hyperfield homomorphism. -/
@[simp, grind =] theorem id_apply (x : F₁) : HyperfieldHom.id F₁ x = x := rfl

/-- A hyperfield homomorphism preserves `0`. -/
@[simp, grind =] theorem map_zero (f : HyperfieldHom F₁ F₂) : f 0 = 0 := f.map_zero'

/-- A hyperfield homomorphism preserves `1`. -/
@[simp, grind =] theorem map_one (f : HyperfieldHom F₁ F₂) : f 1 = 1 := f.map_one'

/-- A hyperfield homomorphism preserves multiplication. -/
@[simp, grind =] theorem map_mul (f : HyperfieldHom F₁ F₂) (x y : F₁) : f (x * y) = f x * f y :=
  f.map_mul' x y

/-- Setwise inclusion law `f '' (x + y) ⊆ f x + f y`. -/
theorem image_hadd_subset (f : HyperfieldHom F₁ F₂) (x y : F₁) :
    f '' HyperAdd.hadd x y ⊆ HyperAdd.hadd (f x) (f y) :=
  f.toKrasnerInclHom.image_hadd_subset x y

/-- Elementwise inclusion law `z ∈ x + y → f z ∈ f x + f y`. -/
theorem mem_hadd_map (f : HyperfieldHom F₁ F₂) {x y z : F₁} (hz : z ∈ HyperAdd.hadd x y) :
    f z ∈ HyperAdd.hadd (f x) (f y) :=
  f.toKrasnerInclHom.mem_hadd_map hz

/-- Composition of hyperfield homomorphisms. -/
protected def comp (g : HyperfieldHom F₂ F₃) (f : HyperfieldHom F₁ F₂) : HyperfieldHom F₁ F₃ where
  toKrasnerInclHom := g.toKrasnerInclHom.comp f.toKrasnerInclHom
  map_one' := by change g (f 1) = 1; simp

/-- Evaluation of a composite hyperfield homomorphism. -/
@[simp, grind =] theorem comp_apply (g : HyperfieldHom F₂ F₃) (f : HyperfieldHom F₁ F₂) (x : F₁) :
    g.comp f x = g (f x) := rfl

end Basic

section Hyperfield
variable {F₁ F₂ : Type*} [KrasnerHyperfield F₁] [KrasnerHyperfield F₂]

/-- Every hyperfield homomorphism preserves additive inverses. -/
@[simp, grind =] theorem map_neg (f : HyperfieldHom F₁ F₂) (x : F₁) : f (-x) = -f x :=
  f.toKrasnerInclHom.map_neg x

/-- Every hyperfield homomorphism sends nonzero elements to nonzero elements (`f x = 0 ↔ x = 0`). -/
@[simp, grind =] theorem map_eq_zero_iff (f : HyperfieldHom F₁ F₂) {x : F₁} : f x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ f.map_zero⟩
  by_contra hne
  have h1 : f (x * x⁻¹) = 1 := by rw [mul_inv_cancel₀ hne, f.map_one]
  rw [f.map_mul, hx, zero_mul] at h1
  exact zero_ne_one h1

/-- Every hyperfield homomorphism preserves multiplicative inverses. -/
@[simp, grind =] theorem map_inv (f : HyperfieldHom F₁ F₂) (x : F₁) : f x⁻¹ = (f x)⁻¹ := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hfx : f x ≠ 0 := mt f.map_eq_zero_iff.mp hx
    have h1 : f x * f x⁻¹ = 1 := by rw [← f.map_mul, mul_inv_cancel₀ hx, f.map_one]
    calc f x⁻¹ = (f x)⁻¹ * (f x * f x⁻¹) := by rw [inv_mul_cancel_left₀ hfx]
      _ = (f x)⁻¹ := by rw [h1, mul_one]

/-- Every hyperfield homomorphism preserves powers `x ^ n`. -/
@[simp, grind =] theorem map_pow (f : HyperfieldHom F₁ F₂) (x : F₁) (n : ℕ) :
    f (x ^ n) = (f x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, f.map_mul, ih, pow_succ]

/-- Inclusion compatibility of a hyperfield homomorphism on finite-list hypersums `haddList`. -/
theorem image_haddList_subset (f : HyperfieldHom F₁ F₂) (l : List F₁) :
    f '' haddList l ⊆ haddList (l.map f) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      rw [haddList_cons_cons, List.map_cons, List.map_cons, haddList_cons_cons]
      rintro _ ⟨w, hw, rfl⟩
      rcases mem_haddLeft_iff.mp hw with ⟨u, hu, hwu⟩
      exact mem_haddLeft_iff.mpr ⟨f u, ih ⟨u, hu, rfl⟩, f.mem_hadd_map hwu⟩

end Hyperfield
end HyperfieldHom

/-! ### 2. Valuative and Tropical Hyperfields -/

/-- The valuative hyperfield `Γ ∪ {0}` associated with a totally ordered abelian group `Γ`
(written additively via `WithBot Γ`). -/
@[ext] structure ValuativeHyperfield (Γ : Type*) where
  /-- Underlying element of `WithBot Γ`, where `⊥` represents the hyperfield zero. -/
  val : WithBot Γ

/-- The tropical hyperfield `𝕋 = ℝ ∪ {-∞}` as the valuative hyperfield over `(ℝ, +, ≤)`. -/
abbrev TropicalHyperfield : Type := ValuativeHyperfield ℝ

namespace ValuativeHyperfield

/-- Injective coercion from `ValuativeHyperfield Γ` to `WithBot Γ`. -/
theorem val_injective {Γ : Type*} : Function.Injective (ValuativeHyperfield.val (Γ := Γ)) :=
  fun _ _ h ↦ ValuativeHyperfield.ext h

/-- Constructor from `Γ` into `ValuativeHyperfield Γ`. -/
def ofCoe {Γ : Type*} (g : Γ) : ValuativeHyperfield Γ := ⟨(g : WithBot Γ)⟩

/-- Definitional unfolding of `ValuativeHyperfield.ofCoe`. -/
lemma ofCoe_def {Γ : Type*} (g : Γ) : ofCoe g = ⟨(g : WithBot Γ)⟩ := rfl

/-- Underlying `WithBot Γ` value of `ofCoe g`. -/
@[simp, grind =] theorem val_ofCoe {Γ : Type*} (g : Γ) : (ofCoe g).val = (g : WithBot Γ) := rfl

/-- `ofCoe` is injective. -/
theorem ofCoe_injective {Γ : Type*} : Function.Injective (ofCoe (Γ := Γ)) :=
  fun _ _ h ↦ WithBot.coe_injective (congrArg ValuativeHyperfield.val h)

/-- `ofCoe` equality characterization. -/
@[simp, grind =] theorem ofCoe_inj {Γ : Type*} {a b : Γ} : ofCoe a = ofCoe b ↔ a = b :=
  ofCoe_injective.eq_iff

/-- Scalar zero `⊥` on `ValuativeHyperfield Γ`. -/
instance instZero {Γ : Type*} : Zero (ValuativeHyperfield Γ) := ⟨⟨⊥⟩⟩

/-- Self-inverse hypernegation `-x = x` on `ValuativeHyperfield Γ`. -/
instance instNeg {Γ : Type*} : Neg (ValuativeHyperfield Γ) := ⟨fun x ↦ x⟩

/-- Underlying `WithBot Γ` value of `0`. -/
@[simp, grind =] theorem val_zero {Γ : Type*} : (0 : ValuativeHyperfield Γ).val = ⊥ := rfl

/-- `ofCoe g` is never `0`. -/
@[simp] theorem ofCoe_ne_zero {Γ : Type*} (g : Γ) : ofCoe g ≠ 0 := by
  intro h; exact absurd (congrArg ValuativeHyperfield.val h) WithBot.coe_ne_bot

/-- Every element of `ValuativeHyperfield Γ` is either `0` or `ofCoe g`. -/
theorem eq_zero_or_eq_ofCoe {Γ : Type*} (x : ValuativeHyperfield Γ) :
    x = 0 ∨ ∃ g : Γ, x = ofCoe g := by
  rcases x with ⟨_ | g⟩
  · exact .inl rfl
  · exact .inr ⟨g, rfl⟩

/-- Negation in `ValuativeHyperfield Γ` is the identity. -/
@[simp, grind =] theorem neg_eq_self {Γ : Type*} (x : ValuativeHyperfield Γ) : -x = x := rfl

section Order
variable {Γ : Type*} [LinearOrder Γ]

/-- Linear order on `ValuativeHyperfield Γ` lifted from `WithBot Γ`. -/
instance instLinearOrder : LinearOrder (ValuativeHyperfield Γ) :=
  LinearOrder.lift' ValuativeHyperfield.val val_injective

/-- Valuative hyperaddition: `x + x = {z | z ≤ x}` and `x + y = {max x y}` for `x ≠ y`. -/
instance instHyperAdd : HyperAdd (ValuativeHyperfield Γ) where
  hadd x y := if x = y then {z | z ≤ x} else {max x y}

/-- Order comparison on `ValuativeHyperfield Γ` reduces to `WithBot Γ`. -/
theorem le_iff_val_le {x y : ValuativeHyperfield Γ} : x ≤ y ↔ x.val ≤ y.val :=
  Iff.rfl

/-- Strict order comparison on `ValuativeHyperfield Γ` reduces to `WithBot Γ`. -/
theorem lt_iff_val_lt {x y : ValuativeHyperfield Γ} : x < y ↔ x.val < y.val :=
  Iff.rfl

/-- Order comparison on `ofCoe`. -/
@[simp, grind =] theorem ofCoe_le_ofCoe {a b : Γ} : ofCoe a ≤ ofCoe b ↔ a ≤ b :=
  WithBot.coe_le_coe

/-- Strict order comparison on `ofCoe`. -/
@[simp, grind =] theorem ofCoe_lt_ofCoe {a b : Γ} : ofCoe a < ofCoe b ↔ a < b :=
  WithBot.coe_lt_coe

/-- `0` is the minimum element of `ValuativeHyperfield Γ`. -/
theorem zero_le (x : ValuativeHyperfield Γ) : (0 : ValuativeHyperfield Γ) ≤ x :=
  le_iff_val_le.mpr bot_le

/-- Hyperaddition of equal elements in `ValuativeHyperfield Γ`. -/
@[simp] theorem hadd_self (x : ValuativeHyperfield Γ) :
    HyperAdd.hadd x x = {z | z ≤ x} := ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)

/-- Hyperaddition of distinct elements in `ValuativeHyperfield Γ`. -/
@[simp] theorem hadd_of_ne {x y : ValuativeHyperfield Γ} (h : x ≠ y) :
    HyperAdd.hadd x y = {max x y} := ite_eq_right_iff.mpr (fun heq ↦ absurd heq h)

/-- Membership characterization for hyperaddition in `ValuativeHyperfield Γ`. -/
@[simp, grind =] theorem mem_hadd_iff {x y z : ValuativeHyperfield Γ} :
    z ∈ HyperAdd.hadd x y ↔ (x = y ∧ z ≤ x) ∨ (x ≠ y ∧ z = max x y) := by
  by_cases h : x = y
  · subst h; simp
  · simp [h]

/-- Hyperaddition in `ValuativeHyperfield Γ` is commutative. -/
theorem hadd_comm (x y : ValuativeHyperfield Γ) :
    HyperAdd.hadd x y = HyperAdd.hadd y x := by
  ext z; simp only [mem_hadd_iff]
  constructor <;> rintro (⟨rfl, h⟩ | ⟨hne, rfl⟩)
  · exact .inl ⟨rfl, h⟩
  · exact .inr ⟨hne.symm, max_comm _ _⟩
  · exact .inl ⟨rfl, h⟩
  · exact .inr ⟨hne.symm, max_comm _ _⟩

private def tripleHadd (a b c : ValuativeHyperfield Γ) : Set (ValuativeHyperfield Γ) :=
  if (a = b ∧ c ≤ a) ∨ (a = c ∧ b ≤ a) ∨ (b = c ∧ a ≤ b) then
    {z | z ≤ max a (max b c)}
  else
    {max a (max b c)}

private lemma tripleHadd_comm_left (a b c : ValuativeHyperfield Γ) :
    tripleHadd a b c = tripleHadd b a c := by
  have hmax : max a (max b c) = max b (max a c) := max_left_comm a b c
  have hcond : ((a = b ∧ c ≤ a) ∨ (a = c ∧ b ≤ a) ∨ (b = c ∧ a ≤ b)) ↔
      ((b = a ∧ c ≤ b) ∨ (b = c ∧ a ≤ b) ∨ (a = c ∧ b ≤ a)) := by
    constructor <;> rintro (⟨rfl, h⟩ | h | h)
    · exact .inl ⟨rfl, h⟩
    · exact .inr (.inr h)
    · exact .inr (.inl h)
    · exact .inl ⟨rfl, h⟩
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  dsimp [tripleHadd]
  by_cases hc : (a = b ∧ c ≤ a) ∨ (a = c ∧ b ≤ a) ∨ (b = c ∧ a ≤ b)
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hc hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd (hcond.mp hc) hn), hmax]
  · rw [ite_eq_right_iff.mpr (fun hy ↦ absurd hy hc),
      ite_eq_right_iff.mpr (fun hy ↦ absurd (hcond.mpr hy) hc), hmax]

private lemma tripleHadd_symm (a b c : ValuativeHyperfield Γ) :
    tripleHadd a b c = tripleHadd c b a := by
  have hmax : max a (max b c) = max c (max b a) := by
    calc max a (max b c) = max (max b c) a := max_comm _ _
      _ = max (max c b) a := by rw [max_comm b c]
      _ = max c (max b a) := max_assoc _ _ _
  have hcond : ((a = b ∧ c ≤ a) ∨ (a = c ∧ b ≤ a) ∨ (b = c ∧ a ≤ b)) ↔
      ((c = b ∧ a ≤ c) ∨ (c = a ∧ b ≤ c) ∨ (b = a ∧ c ≤ b)) := by
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact .inr (.inr ⟨h1.symm, h1 ▸ h2⟩)
    · exact .inr (.inl ⟨h1.symm, h1 ▸ h2⟩)
    · exact .inl ⟨h1.symm, h1 ▸ h2⟩
    · exact .inr (.inr ⟨h1.symm, h1 ▸ h2⟩)
    · exact .inr (.inl ⟨h1.symm, h1 ▸ h2⟩)
    · exact .inl ⟨h1.symm, h1 ▸ h2⟩
  dsimp [tripleHadd]
  by_cases hc : (a = b ∧ c ≤ a) ∨ (a = c ∧ b ≤ a) ∨ (b = c ∧ a ≤ b)
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hc hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd (hcond.mp hc) hn), hmax]
  · rw [ite_eq_right_iff.mpr (fun hy ↦ absurd hy hc),
      ite_eq_right_iff.mpr (fun hy ↦ absurd (hcond.mpr hy) hc), hmax]

private lemma haddRight_eq_tripleHadd_of_le {a b c : ValuativeHyperfield Γ} (hab : a ≤ b) :
    haddRight (HyperAdd.hadd a b) c = tripleHadd a b c := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hmax_aac : max a (max a c) = max a c := by rw [← max_assoc, max_self]
    rcases le_or_gt c a with hca | hac
    · have hcond : (a = a ∧ c ≤ a) ∨ (a = c ∧ a ≤ a) ∨ (a = c ∧ a ≤ a) := .inl ⟨rfl, hca⟩
      dsimp [tripleHadd]
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hcond hn), hmax_aac, max_eq_left hca]
      ext z; simp only [mem_haddRight_iff, mem_hadd_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨u, ⟨_, hua⟩ | ⟨hne, _⟩, hu⟩
        · rcases hu with ⟨rfl, hzc⟩ | ⟨_, rfl⟩
          · exact hzc.trans hca
          · exact max_le hua hca
        · exact absurd rfl hne
      · intro hza
        rcases le_or_gt z c with hzc | hcz
        · exact ⟨c, .inl ⟨trivial, hca⟩, .inl ⟨rfl, hzc⟩⟩
        · exact ⟨z, .inl ⟨trivial, hza⟩, .inr ⟨hcz.ne', (max_eq_left hcz.le).symm⟩⟩
    · have hcond : ¬ ((a = a ∧ c ≤ a) ∨ (a = c ∧ a ≤ a) ∨ (a = c ∧ a ≤ a)) := by
        rintro (⟨_, h⟩ | ⟨hac', _⟩ | ⟨hac', _⟩)
        · exact absurd hac (not_lt_of_ge h)
        · exact hac.ne hac'
        · exact hac.ne hac'
      dsimp [tripleHadd]
      rw [ite_eq_right_iff.mpr (fun hy ↦ absurd hy hcond), hmax_aac, max_eq_right hac.le]
      ext z; simp only [mem_haddRight_iff, mem_hadd_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, ⟨_, hua⟩ | ⟨hne, _⟩, hu⟩
        · rcases hu with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact absurd hua (not_le_of_gt hac)
          · exact max_eq_right (hua.trans_lt hac).le
        · exact absurd rfl hne
      · intro hz; rw [hz]
        exact ⟨a, .inl ⟨trivial, le_rfl⟩, .inr ⟨hac.ne, (max_eq_right hac.le).symm⟩⟩
  · have hmax_abc : max a (max b c) = max b c := by rw [← max_assoc, max_eq_right hlt.le]
    have hleft_eq : haddRight (HyperAdd.hadd a b) c = HyperAdd.hadd b c := by
      rw [hadd_of_ne hlt.ne, max_eq_right hlt.le, haddRight_singleton]
    rw [hleft_eq]
    rcases eq_or_ne b c with rfl | hbc
    · have hcond : (a = b ∧ b ≤ a) ∨ (a = b ∧ b ≤ a) ∨ (b = b ∧ a ≤ b) := .inr (.inr ⟨rfl, hlt.le⟩)
      dsimp [tripleHadd]
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hcond hn), hmax_abc, max_self, hadd_self]
    · have hcond : ¬ ((a = b ∧ c ≤ a) ∨ (a = c ∧ b ≤ a) ∨ (b = c ∧ a ≤ b)) := by
        rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
        · exact hlt.ne h
        · exact absurd h (not_le_of_gt hlt)
        · exact hbc h
      dsimp [tripleHadd]
      rw [ite_eq_right_iff.mpr (fun hy ↦ absurd hy hcond), hmax_abc, hadd_of_ne hbc]

private lemma haddRight_eq_tripleHadd (a b c : ValuativeHyperfield Γ) :
    haddRight (HyperAdd.hadd a b) c = tripleHadd a b c := by
  rcases le_total a b with hab | hba
  · exact haddRight_eq_tripleHadd_of_le hab
  · rw [hadd_comm a b, tripleHadd_comm_left a b c]
    exact haddRight_eq_tripleHadd_of_le hba

end Order

section Group
variable {Γ : Type*} [AddCommGroup Γ]

/-- Multiplicative identity `0 : Γ` on `ValuativeHyperfield Γ`. -/
instance instOne : One (ValuativeHyperfield Γ) := ⟨ofCoe 0⟩

/-- Multiplicative inversion on `ValuativeHyperfield Γ` (`⊥⁻¹ = ⊥`, `(↑g)⁻¹ = ↑(-g)`). -/
instance instInv : Inv (ValuativeHyperfield Γ) where
  inv x := match x.val with
    | ⊥ => 0
    | (g : Γ) => ofCoe (-g)

/-- Multiplication on `ValuativeHyperfield Γ` given by addition in `WithBot Γ`. -/
instance instMul : Mul (ValuativeHyperfield Γ) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Division on `ValuativeHyperfield Γ`. -/
instance instDiv : Div (ValuativeHyperfield Γ) := ⟨fun x y ↦ x * y⁻¹⟩

/-- Underlying `WithBot Γ` value of `1`. -/
@[simp, grind =] theorem val_one : (1 : ValuativeHyperfield Γ).val = (0 : Γ) := rfl

/-- `ofCoe 0` equals `1`. -/
@[simp, grind =] theorem ofCoe_zero : ofCoe (0 : Γ) = 1 := rfl

/-- `ofCoe` maps addition in `Γ` to multiplication in `ValuativeHyperfield Γ`. -/
@[simp, grind =] theorem ofCoe_add (a b : Γ) : ofCoe (a + b) = ofCoe a * ofCoe b :=
  ValuativeHyperfield.ext (WithBot.coe_add a b)

/-- Underlying value of a product in `ValuativeHyperfield Γ`. -/
@[simp, grind =] theorem val_mul (x y : ValuativeHyperfield Γ) : (x * y).val = x.val + y.val :=
  rfl

/-- Inverse of `ofCoe g` is `ofCoe (-g)`. -/
@[simp, grind =] theorem inv_ofCoe (g : Γ) : (ofCoe g)⁻¹ = ofCoe (-g) := rfl

end Group

section OrderedGroup
variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Left distributivity in `ValuativeHyperfield Γ`. -/
theorem mul_hadd (x y z : ValuativeHyperfield Γ) :
    (x * ·) '' HyperAdd.hadd y z = HyperAdd.hadd (x * y) (x * z) := by
  rcases eq_zero_or_eq_ofCoe x with rfl | ⟨gx, rfl⟩
  · ext w
    have h0 : ∀ u : ValuativeHyperfield Γ, (0 : ValuativeHyperfield Γ) * u = 0 :=
      fun u ↦ ValuativeHyperfield.ext (WithBot.bot_add u.val)
    simp only [Set.mem_image, h0, hadd_self, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, _, hw⟩ ↦ hw ▸ le_rfl, fun hw ↦ ?_⟩
    have hw0 : w = 0 := le_antisymm hw (zero_le w)
    rcases eq_or_ne y z with rfl | hyz
    · exact ⟨y, by simp, hw0.symm⟩
    · exact ⟨max y z, by simp [hyz], hw0.symm⟩
  · have hinj : Function.Injective (ofCoe gx * · : ValuativeHyperfield Γ → _) := by
      intro u v huv
      have hval := congrArg ValuativeHyperfield.val huv
      change (gx : WithBot Γ) + u.val = (gx : WithBot Γ) + v.val at hval
      rcases eq_zero_or_eq_ofCoe u with rfl | ⟨gu, rfl⟩ <;>
        rcases eq_zero_or_eq_ofCoe v with rfl | ⟨gv, rfl⟩
      · rfl
      · rw [val_zero, WithBot.add_bot, val_ofCoe, ← WithBot.coe_add] at hval
        exact absurd hval WithBot.bot_ne_coe
      · rw [val_zero, WithBot.add_bot, val_ofCoe, ← WithBot.coe_add] at hval
        exact absurd hval WithBot.coe_ne_bot
      · simp only [val_ofCoe, ← WithBot.coe_add, WithBot.coe_inj, add_left_cancel_iff] at hval
        rw [hval]
    have hmono : ∀ u v : ValuativeHyperfield Γ,
        ofCoe gx * u ≤ ofCoe gx * v ↔ u ≤ v := by
      intro u v
      rcases eq_zero_or_eq_ofCoe u with rfl | ⟨gu, rfl⟩ <;>
        rcases eq_zero_or_eq_ofCoe v with rfl | ⟨gv, rfl⟩
      · simp
      · refine ⟨fun _ ↦ zero_le _, fun _ ↦ ?_⟩
        rw [← ofCoe_add]; exact zero_le _
      · refine ⟨fun h ↦ ?_, fun h ↦ absurd h (not_le_of_gt (lt_of_le_of_ne (zero_le _)
          (ofCoe_ne_zero gu).symm))⟩
        rw [← ofCoe_add] at h
        exact absurd (le_antisymm h (zero_le _)) (ofCoe_ne_zero (gx + gu))
      · rw [← ofCoe_add, ← ofCoe_add, ofCoe_le_ofCoe, ofCoe_le_ofCoe]
        exact add_le_add_iff_left gx
    ext w
    simp only [Set.mem_image, mem_hadd_iff]
    by_cases hyz : y = z
    · subst hyz
      simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false]
      constructor
      · rintro ⟨u, huy, rfl⟩
        exact (hmono u y).mpr huy
      · intro hw
        rcases eq_zero_or_eq_ofCoe w with rfl | ⟨gw, rfl⟩
        · exact ⟨0, zero_le y, ValuativeHyperfield.ext (WithBot.add_bot _)⟩
        · refine ⟨ofCoe (-gx + gw), ?_, ?_⟩
          · rw [← hmono, ← ofCoe_add, add_neg_cancel_left]
            exact hw
          · rw [← ofCoe_add, add_neg_cancel_left]
    · have hne' : ofCoe gx * y ≠ ofCoe gx * z := fun h ↦ hyz (hinj h)
      have hmax' : max (ofCoe gx * y) (ofCoe gx * z) = ofCoe gx * max y z := by
        rcases le_total y z with hle | hle
        · rw [max_eq_right hle, max_eq_right ((hmono y z).mpr hle)]
        · rw [max_eq_left hle, max_eq_left ((hmono z y).mpr hle)]
      simp [hyz, hne', hmax', eq_comm]

/-- Full `KrasnerHyperfield` instance on `ValuativeHyperfield Γ`. -/
instance instKrasnerHyperfield : KrasnerHyperfield (ValuativeHyperfield Γ) where
  hadd_nonempty x y := by
    by_cases h : x = y
    · subst h; exact ⟨x, by simp⟩
    · exact ⟨max x y, by simp [h]⟩
  hadd_assoc a b c := by
    have hleft : haddLeft a (HyperAdd.hadd b c) = haddRight (HyperAdd.hadd c b) a := by
      ext z; simp only [mem_haddLeft_iff, mem_haddRight_iff]
      exact ⟨fun ⟨u, hu, hzu⟩ ↦ ⟨u, hadd_comm b c ▸ hu, hadd_comm a u ▸ hzu⟩,
        fun ⟨u, hu, hzu⟩ ↦ ⟨u, hadd_comm c b ▸ hu, hadd_comm u a ▸ hzu⟩⟩
    rw [haddRight_eq_tripleHadd, hleft, haddRight_eq_tripleHadd, tripleHadd_symm]
  zero_hadd x := by
    ext z
    by_cases hx : x = 0
    · subst hx
      rw [hadd_self, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun hz ↦ le_antisymm hz (zero_le z), fun hz ↦ hz ▸ le_rfl⟩
    · rw [hadd_of_ne (Ne.symm hx), max_eq_right (zero_le x)]
  hadd_zero x := by
    rw [hadd_comm]
    ext z
    by_cases hx : x = 0
    · subst hx
      rw [hadd_self, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun hz ↦ le_antisymm hz (zero_le z), fun hz ↦ hz ▸ le_rfl⟩
    · rw [hadd_of_ne (Ne.symm hx), max_eq_right (zero_le x)]
  mem_hadd_rev {x y z} hz := by
    simp only [mem_hadd_iff, neg_eq_self] at hz ⊢
    rcases hz with ⟨rfl, hzx⟩ | ⟨hne, rfl⟩
    · rcases eq_or_ne z x with rfl | hzx'
      · exact ⟨.inl ⟨rfl, le_rfl⟩, .inl ⟨rfl, le_rfl⟩⟩
      · have hlt : z < x := lt_of_le_of_ne hzx hzx'
        exact ⟨.inr ⟨hzx', (max_eq_right hlt.le).symm⟩,
          .inr ⟨hzx'.symm, (max_eq_left hlt.le).symm⟩⟩
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [max_eq_right hlt.le]
        exact ⟨.inl ⟨rfl, hlt.le⟩, .inr ⟨hne, (max_eq_right hlt.le).symm⟩⟩
      · rw [max_eq_left hgt.le]
        exact ⟨.inr ⟨hne, (max_eq_left hgt.le).symm⟩, .inl ⟨rfl, hgt.le⟩⟩
  hadd_comm := hadd_comm
  mul_assoc a b c := ValuativeHyperfield.ext (add_assoc a.val b.val c.val)
  one_mul a := ValuativeHyperfield.ext (zero_add a.val)
  mul_one a := ValuativeHyperfield.ext (add_zero a.val)
  zero_mul a := ValuativeHyperfield.ext (WithBot.bot_add a.val)
  mul_zero a := ValuativeHyperfield.ext (WithBot.add_bot a.val)
  mul_comm a b := ValuativeHyperfield.ext (add_comm a.val b.val)
  mul_hadd := mul_hadd
  hadd_mul x y z := by
    have hmul : ∀ a b : ValuativeHyperfield Γ, a * b = b * a :=
      fun a b ↦ ValuativeHyperfield.ext (add_comm a.val b.val)
    simpa only [hmul _ z] using mul_hadd z x y
  exists_pair_ne := ⟨0, 1, (ofCoe_ne_zero (0 : Γ)).symm⟩
  inv_zero := rfl
  mul_inv_cancel x hx := by
    rcases eq_zero_or_eq_ofCoe x with rfl | ⟨g, rfl⟩
    · exact absurd rfl hx
    · rw [inv_ofCoe, ← ofCoe_add, add_neg_cancel, ofCoe_zero]
  div_eq_mul_inv _ _ := rfl

end OrderedGroup
end ValuativeHyperfield

/-! ### 3. Phase Hyperfield -/

/-- The phase hyperfield `ℙ = S¹ ∪ {0}` on `WithZero Circle`. -/
@[ext] structure PhaseHyperfield where
  /-- Underlying element of `WithZero Circle`. -/
  val : WithZero Circle

namespace PhaseHyperfield

noncomputable section

/-- Constructor from `Circle` into `PhaseHyperfield`. -/
def ofCircle (u : Circle) : PhaseHyperfield := ⟨(u : WithZero Circle)⟩

/-- Definitional unfolding of `PhaseHyperfield.ofCircle`. -/
lemma ofCircle_def (u : Circle) : ofCircle u = ⟨(u : WithZero Circle)⟩ := rfl

/-- Underlying `WithZero Circle` value of `ofCircle u`. -/
@[simp, grind =] theorem val_ofCircle (u : Circle) : (ofCircle u).val = (u : WithZero Circle) :=
  rfl

/-- `ofCircle` is injective. -/
theorem ofCircle_injective : Function.Injective ofCircle :=
  fun _ _ h ↦ WithZero.coe_injective (congrArg PhaseHyperfield.val h)

/-- `ofCircle` equality characterization. -/
@[simp, grind =] theorem ofCircle_inj {u v : Circle} : ofCircle u = ofCircle v ↔ u = v :=
  ofCircle_injective.eq_iff

/-- Scalar zero on `PhaseHyperfield`. -/
instance instZero : Zero PhaseHyperfield := ⟨⟨0⟩⟩

/-- Multiplicative identity `1` on `PhaseHyperfield`. -/
instance instOne : One PhaseHyperfield := ⟨ofCircle 1⟩

/-- Negation on `PhaseHyperfield` (`-0 = 0`, `-(↑u) = ↑(-u)`). -/
instance instNeg : Neg PhaseHyperfield where
  neg x := match x.val with
    | 0 => 0
    | WithZero.coe u => ofCircle (-u)

/-- Multiplicative inversion on `PhaseHyperfield`. -/
instance instInv : Inv PhaseHyperfield := ⟨fun x ↦ ⟨x.val⁻¹⟩⟩

/-- Multiplication on `PhaseHyperfield`. -/
instance instMul : Mul PhaseHyperfield := ⟨fun x y ↦ ⟨x.val * y.val⟩⟩

/-- Division on `PhaseHyperfield`. -/
instance instDiv : Div PhaseHyperfield := ⟨fun x y ↦ x * y⁻¹⟩

/-- Canonical embedding `PhaseHyperfield → ℂ` sending `0 ↦ 0` and `u ∈ S¹ ↦ (u : ℂ)`. -/
def toComplex (x : PhaseHyperfield) : ℂ :=
  match x.val with
  | 0 => 0
  | WithZero.coe u => (u : ℂ)

/-- Radial unit-circle normalization `z / ‖z‖` for nonzero `z : ℂ`. -/
def unitCircleOfNeZero (z : ℂ) (hz : z ≠ 0) : Circle where
  val := z / ‖z‖
  property := mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]

/-- Underlying complex number of `unitCircleOfNeZero z hz`. -/
@[simp] theorem coe_unitCircleOfNeZero (z : ℂ) (hz : z ≠ 0) :
    (unitCircleOfNeZero z hz : ℂ) = z / ‖z‖ := rfl

/-- Radial phase projection `ℂ → PhaseHyperfield` sending `0 ↦ 0` and `z ≠ 0 ↦ z / ‖z‖`. -/
def ofComplex (z : ℂ) : PhaseHyperfield :=
  if hz : z = 0 then 0 else ofCircle (unitCircleOfNeZero z hz)

/-- Phase hyperaddition: `x + y` consists of all phases of positive linear combinations
`α * toComplex x + β * toComplex y` (`α, β > 0`). -/
instance instHyperAdd : HyperAdd PhaseHyperfield where
  hadd x y := {w : PhaseHyperfield |
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ w = ofComplex ((α : ℂ) * toComplex x + (β : ℂ) * toComplex y)}

/-- Every element of `PhaseHyperfield` is either `0` or `ofCircle u`. -/
theorem eq_zero_or_eq_ofCircle (x : PhaseHyperfield) : x = 0 ∨ ∃ u : Circle, x = ofCircle u := by
  rcases x with ⟨_ | u⟩
  · exact .inl rfl
  · exact .inr ⟨u, rfl⟩

/-- `ofCircle u` is never `0`. -/
@[simp] theorem ofCircle_ne_zero (u : Circle) : ofCircle u ≠ 0 := by
  intro h; exact absurd (congrArg PhaseHyperfield.val h) WithZero.coe_ne_zero

/-- `ofCircle 1` equals `1`. -/
@[simp, grind =] theorem ofCircle_one : ofCircle 1 = 1 := rfl

/-- Negation of `0`. -/
@[simp, grind =] theorem neg_zero : -(0 : PhaseHyperfield) = 0 := rfl

/-- Negation of `ofCircle u`. -/
@[simp, grind =] theorem neg_ofCircle (u : Circle) : -ofCircle u = ofCircle (-u) := rfl

/-- Multiplication by `0` on the left. -/
theorem zero_mul (x : PhaseHyperfield) : (0 : PhaseHyperfield) * x = 0 :=
  PhaseHyperfield.ext (MulZeroClass.zero_mul x.val)

/-- Multiplication by `0` on the right. -/
theorem mul_zero (x : PhaseHyperfield) : x * (0 : PhaseHyperfield) = 0 :=
  PhaseHyperfield.ext (MulZeroClass.mul_zero x.val)

/-- Multiplication of `ofCircle` elements. -/
@[simp, grind =] theorem ofCircle_mul (u v : Circle) :
    ofCircle (u * v) = ofCircle u * ofCircle v :=
  PhaseHyperfield.ext (WithZero.coe_mul u v)

/-- `toComplex` at `0`. -/
@[simp, grind =] theorem toComplex_zero : toComplex 0 = 0 := rfl

/-- `toComplex` at `1`. -/
@[simp, grind =] theorem toComplex_one : toComplex 1 = 1 := Circle.coe_one

/-- `toComplex` at `ofCircle u`. -/
@[simp, grind =] theorem toComplex_ofCircle (u : Circle) : toComplex (ofCircle u) = (u : ℂ) := rfl

/-- `toComplex` preserves negation. -/
@[simp, grind =] theorem toComplex_neg (x : PhaseHyperfield) : toComplex (-x) = -toComplex x := by
  rcases eq_zero_or_eq_ofCircle x with rfl | ⟨u, rfl⟩
  · simp
  · simp

/-- `toComplex` preserves multiplication. -/
@[simp, grind =] theorem toComplex_mul (x y : PhaseHyperfield) :
    toComplex (x * y) = toComplex x * toComplex y := by
  rcases eq_zero_or_eq_ofCircle x with rfl | ⟨u, rfl⟩ <;>
    rcases eq_zero_or_eq_ofCircle y with rfl | ⟨v, rfl⟩
  · rw [zero_mul, toComplex_zero, MulZeroClass.zero_mul]
  · rw [zero_mul, toComplex_zero, MulZeroClass.zero_mul]
  · rw [mul_zero, toComplex_zero, MulZeroClass.mul_zero]
  · rw [← ofCircle_mul, toComplex_ofCircle, toComplex_ofCircle, toComplex_ofCircle, Circle.coe_mul]

/-- Norm of `toComplex x` for nonzero `x`. -/
@[simp] theorem norm_toComplex_of_ne_zero {x : PhaseHyperfield} (hx : x ≠ 0) :
    ‖toComplex x‖ = 1 := by
  rcases eq_zero_or_eq_ofCircle x with rfl | ⟨u, rfl⟩
  · exact absurd rfl hx
  · simp

/-- `toComplex x = 0 ↔ x = 0`. -/
@[simp, grind =] theorem toComplex_eq_zero_iff {x : PhaseHyperfield} : toComplex x = 0 ↔ x = 0 := by
  rcases eq_zero_or_eq_ofCircle x with rfl | ⟨u, rfl⟩
  · simp
  · simp [Circle.coe_ne_zero u]

/-- `ofComplex` at `0`. -/
@[simp, grind =] theorem ofComplex_zero : ofComplex 0 = 0 := by
  unfold ofComplex; split_ifs with h
  · rfl
  · exact absurd rfl h

/-- `ofComplex` of a nonzero complex number. -/
theorem ofComplex_of_ne_zero {z : ℂ} (hz : z ≠ 0) :
    ofComplex z = ofCircle (unitCircleOfNeZero z hz) := by
  unfold ofComplex; split_ifs with h
  · exact absurd h hz
  · rfl

/-- `ofComplex` at `1`. -/
@[simp, grind =] theorem ofComplex_one : ofComplex 1 = 1 := by
  rw [ofComplex_of_ne_zero one_ne_zero]
  apply ofCircle_inj.mpr; apply Circle.ext; simp

/-- `ofComplex` is left-inverse to `toComplex`. -/
@[simp, grind =] theorem ofComplex_toComplex (x : PhaseHyperfield) :
    ofComplex (toComplex x) = x := by
  rcases eq_zero_or_eq_ofCircle x with rfl | ⟨u, rfl⟩
  · simp
  · rw [toComplex_ofCircle, ofComplex_of_ne_zero (Circle.coe_ne_zero u)]
    apply ofCircle_inj.mpr; apply Circle.ext; simp

/-- Polar decomposition `z = ‖z‖ * toComplex (ofComplex z)`. -/
theorem eq_norm_mul_toComplex_ofComplex (z : ℂ) :
    z = (‖z‖ : ℂ) * toComplex (ofComplex z) := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [ofComplex_of_ne_zero hz, toComplex_ofCircle, coe_unitCircleOfNeZero]
    have hnorm : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    exact (mul_div_cancel₀ z hnorm).symm

/-- Positive real scaling preserves `ofComplex`. -/
theorem ofComplex_real_mul {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ofComplex ((r : ℂ) * z) = ofComplex z := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hrz : (r : ℂ) * z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hz
    rw [ofComplex_of_ne_zero hrz, ofComplex_of_ne_zero hz]
    apply ofCircle_inj.mpr; apply Circle.ext
    simp only [coe_unitCircleOfNeZero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Complex.ofReal_mul]
    exact mul_div_mul_left z (‖z‖ : ℂ) (Complex.ofReal_ne_zero.mpr hr.ne')

/-- `ofComplex` preserves negation. -/
@[simp, grind =] theorem ofComplex_neg (z : ℂ) : ofComplex (-z) = -ofComplex z := by
  by_cases hz : z = 0
  · subst hz; simp
  · have hnz : -z ≠ 0 := neg_ne_zero.mpr hz
    rw [ofComplex_of_ne_zero hnz, ofComplex_of_ne_zero hz, neg_ofCircle]
    apply ofCircle_inj.mpr; apply Circle.ext
    simp [neg_div]

/-- `ofComplex` preserves multiplication. -/
@[simp, grind =] theorem ofComplex_mul (z w : ℂ) :
    ofComplex (z * w) = ofComplex z * ofComplex w := by
  by_cases hz : z = 0
  · subst hz; rw [MulZeroClass.zero_mul, ofComplex_zero, zero_mul]
  by_cases hw : w = 0
  · subst hw; rw [MulZeroClass.mul_zero, ofComplex_zero, mul_zero]
  have hzw : z * w ≠ 0 := mul_ne_zero hz hw
  rw [ofComplex_of_ne_zero hzw, ofComplex_of_ne_zero hz, ofComplex_of_ne_zero hw, ← ofCircle_mul]
  apply ofCircle_inj.mpr; apply Circle.ext
  simp [div_mul_div_comm]

/-- Membership characterization for hyperaddition in `PhaseHyperfield`. -/
@[simp, grind =] theorem mem_hadd_iff {x y w : PhaseHyperfield} :
    w ∈ HyperAdd.hadd x y ↔
      ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ w = ofComplex ((α : ℂ) * toComplex x + (β : ℂ) * toComplex y) :=
  Iff.rfl

private lemma mem_haddLeft_hadd_iff (x y z w : PhaseHyperfield) :
    w ∈ haddLeft x (HyperAdd.hadd y z) ↔
      ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧
        w = ofComplex ((a : ℂ) * toComplex x + (b : ℂ) * toComplex y + (c : ℂ) * toComplex z) := by
  simp only [mem_haddLeft_iff, mem_hadd_iff]
  constructor
  · rintro ⟨u, ⟨β, γ, hβ, hγ, rfl⟩, α, δ, hα, hδ, rfl⟩
    set v : ℂ := (β : ℂ) * toComplex y + (γ : ℂ) * toComplex z
    by_cases hv : v = 0
    · refine ⟨α, δ * β, δ * γ, hα, mul_pos hδ hβ, mul_pos hδ hγ, ?_⟩
      have hv0 : (δ : ℂ) * v = 0 := by rw [hv, MulZeroClass.mul_zero]
      have hlin : (α : ℂ) * toComplex x + (δ : ℂ) * toComplex (ofComplex v) =
          (α : ℂ) * toComplex x + ((δ * β : ℝ) : ℂ) * toComplex y +
            ((δ * γ : ℝ) : ℂ) * toComplex z := by
        rw [hv, ofComplex_zero, toComplex_zero, MulZeroClass.mul_zero, add_zero]
        dsimp [v] at hv0
        push_cast
        linear_combination -hv0
      rw [hlin]
    · have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hv_eq : toComplex (ofComplex v) = v / (‖v‖ : ℂ) := by
        rw [ofComplex_of_ne_zero hv, toComplex_ofCircle, coe_unitCircleOfNeZero]
      refine ⟨α, δ * β / ‖v‖, δ * γ / ‖v‖, hα, div_pos (mul_pos hδ hβ) hnorm,
        div_pos (mul_pos hδ hγ) hnorm, ?_⟩
      congr 1
      rw [hv_eq]
      dsimp [v]
      push_cast
      have hn : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm.ne'
      field_simp [hn]
      ring
  · rintro ⟨a, b, c, ha, hb, hc, rfl⟩
    set v : ℂ := (b : ℂ) * toComplex y + (c : ℂ) * toComplex z
    by_cases hv : v = 0
    · refine ⟨ofComplex v, ⟨b, c, hb, hc, rfl⟩, a, 1, ha, zero_lt_one, ?_⟩
      have hlin : (a : ℂ) * toComplex x + ((1 : ℝ) : ℂ) * toComplex (ofComplex v) =
          (a : ℂ) * toComplex x + (b : ℂ) * toComplex y + (c : ℂ) * toComplex z := by
        rw [hv, ofComplex_zero, toComplex_zero, MulZeroClass.mul_zero, add_zero]
        dsimp [v] at hv
        linear_combination -hv
      rw [hlin]
    · have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
      refine ⟨ofComplex v, ⟨b, c, hb, hc, rfl⟩, a, ‖v‖, ha, hnorm, ?_⟩
      rw [← eq_norm_mul_toComplex_ofComplex v, ← add_assoc]

/-- Hyperaddition with `0` on the right is `{x}`. -/
theorem hadd_zero_right (x : PhaseHyperfield) : HyperAdd.hadd x 0 = {x} := by
  ext w; simp only [mem_hadd_iff, toComplex_zero, MulZeroClass.mul_zero, add_zero,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨α, _, hα, _, hw⟩ ↦ ?_, fun hw ↦ ⟨1, 1, zero_lt_one, zero_lt_one, by simp [hw]⟩⟩
  rw [hw, ofComplex_real_mul hα, ofComplex_toComplex]

/-- Hyperaddition `x + x = {x}` in `PhaseHyperfield`. -/
@[simp] theorem hadd_self (x : PhaseHyperfield) : HyperAdd.hadd x x = {x} := by
  ext w; simp only [mem_hadd_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨α, β, hα, hβ, hw⟩ ↦ ?_, fun hw ↦ ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩⟩
  · have hlin :
        (α : ℂ) * toComplex x + (β : ℂ) * toComplex x = ((α + β : ℝ) : ℂ) * toComplex x := by
      push_cast; ring
    rw [hw, hlin, ofComplex_real_mul (add_pos hα hβ), ofComplex_toComplex]
  · have hlin : ((1 : ℝ) : ℂ) * toComplex x + ((1 : ℝ) : ℂ) * toComplex x =
        ((2 : ℝ) : ℂ) * toComplex x := by push_cast; ring
    rw [hlin, ofComplex_real_mul zero_lt_two, ofComplex_toComplex, hw]

/-- Hyperaddition of opposite phases `x + (-x) = {0, x, -x}`. -/
@[simp] theorem hadd_neg (x : PhaseHyperfield) :
    HyperAdd.hadd x (-x) = {0, x, -x} := by
  ext w
  simp only [mem_hadd_iff, toComplex_neg, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨α, β, hα, hβ, rfl⟩
    have hlin : (α : ℂ) * toComplex x + (β : ℂ) * (-toComplex x) =
        ((α - β : ℝ) : ℂ) * toComplex x := by push_cast; ring
    rw [hlin]
    rcases lt_trichotomy α β with hlt | rfl | hgt
    · right; right
      have hneg : 0 < β - α := sub_pos.mpr hlt
      have heq : ((α - β : ℝ) : ℂ) * toComplex x = -(((β - α : ℝ) : ℂ) * toComplex x) := by
        push_cast; ring
      rw [heq, ofComplex_neg, ofComplex_real_mul hneg, ofComplex_toComplex]
    · left; simp
    · right; left
      rw [ofComplex_real_mul (sub_pos.mpr hgt), ofComplex_toComplex]
  · rintro (hw | hw | hw)
    · refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
      have hlin : ((1 : ℝ) : ℂ) * toComplex x + ((1 : ℝ) : ℂ) * (-toComplex x) = 0 := by
        push_cast; ring
      rw [hlin, ofComplex_zero, hw]
    · refine ⟨2, 1, zero_lt_two, zero_lt_one, ?_⟩
      have hlin : ((2 : ℝ) : ℂ) * toComplex x + ((1 : ℝ) : ℂ) * (-toComplex x) = toComplex x := by
        push_cast; ring
      rw [hlin, ofComplex_toComplex, hw]
    · refine ⟨1, 2, zero_lt_one, zero_lt_two, ?_⟩
      have hlin : ((1 : ℝ) : ℂ) * toComplex x + ((2 : ℝ) : ℂ) * (-toComplex x) = -toComplex x := by
        push_cast; ring
      rw [hlin, ofComplex_neg, ofComplex_toComplex, hw]

/-- For nonzero non-opposite phases `x, y` (`y ≠ -x`), every positive combination `α x + β y`
is nonzero. -/
theorem norm_pos_of_ne_zero_of_ne_neg {x y : PhaseHyperfield} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : y ≠ -x) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (α : ℂ) * toComplex x + (β : ℂ) * toComplex y ≠ 0 := by
  intro hzero
  have heq : (α : ℂ) * toComplex x = -((β : ℂ) * toComplex y) :=
    eq_neg_of_add_eq_zero_left hzero
  have hnorm := congrArg norm heq
  rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hα.le, Real.norm_of_nonneg hβ.le,
    norm_toComplex_of_ne_zero hx, norm_toComplex_of_ne_zero hy, mul_one, mul_one] at hnorm
  subst hnorm
  have hsum : (α : ℂ) * (toComplex x + toComplex y) = 0 := by linear_combination hzero
  have hxy0 : toComplex x + toComplex y = 0 :=
    (mul_eq_zero.mp hsum).resolve_left (Complex.ofReal_ne_zero.mpr hα.ne')
  have hy_eq : toComplex y = toComplex (-x) := by
    rw [toComplex_neg]; exact eq_neg_of_add_eq_zero_right hxy0
  apply hxy
  rw [← ofComplex_toComplex y, hy_eq, ofComplex_toComplex]

/-- Hyperaddition in `PhaseHyperfield` is commutative. -/
theorem hadd_comm (x y : PhaseHyperfield) :
    HyperAdd.hadd x y = HyperAdd.hadd y x := by
  ext w; simp only [mem_hadd_iff]
  exact ⟨fun ⟨α, β, hα, hβ, hw⟩ ↦ ⟨β, α, hβ, hα, by rwa [add_comm]⟩,
    fun ⟨α, β, hα, hβ, hw⟩ ↦ ⟨β, α, hβ, hα, by rwa [add_comm]⟩⟩

/-- Left distributivity in `PhaseHyperfield`. -/
theorem mul_hadd (x y z : PhaseHyperfield) :
    (x * ·) '' HyperAdd.hadd y z = HyperAdd.hadd (x * y) (x * z) := by
  rcases eq_zero_or_eq_ofCircle x with rfl | ⟨ux, rfl⟩
  · ext w
    simp only [Set.mem_image, zero_mul, hadd_zero_right, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, _, hw⟩ ↦ hw.symm, fun hw ↦ ?_⟩
    exact ⟨ofComplex (toComplex y + toComplex z), ⟨1, 1, zero_lt_one, zero_lt_one, by simp⟩,
      hw.symm⟩
  · have hmul_inv : ∀ u : PhaseHyperfield, ofCircle ux * (ofCircle ux⁻¹ * u) = u := by
      intro u; apply PhaseHyperfield.ext
      change ((ux : Circle) : WithZero Circle) *
        (((ux⁻¹ : Circle) : WithZero Circle) * u.val) = u.val
      rw [← mul_assoc, ← WithZero.coe_mul, mul_inv_cancel, WithZero.coe_one, one_mul]
    ext w
    simp only [Set.mem_image, mem_hadd_iff]
    constructor
    · rintro ⟨u, ⟨α, β, hα, hβ, rfl⟩, rfl⟩
      refine ⟨α, β, hα, hβ, ?_⟩
      rw [← ofComplex_toComplex (ofCircle ux), ← ofComplex_mul, ofComplex_toComplex,
        toComplex_mul, toComplex_mul]
      congr 1; ring
    · rintro ⟨α, β, hα, hβ, rfl⟩
      refine ⟨ofCircle ux⁻¹ * ofComplex ((α : ℂ) * toComplex (ofCircle ux * y) +
        (β : ℂ) * toComplex (ofCircle ux * z)), ⟨α, β, hα, hβ, ?_⟩, hmul_inv _⟩
      rw [← ofComplex_toComplex (ofCircle ux⁻¹), ← ofComplex_mul]
      congr 1
      rw [toComplex_mul, toComplex_mul]
      have hux : toComplex (ofCircle ux⁻¹) * toComplex (ofCircle ux) = 1 := by
        rw [← toComplex_mul, ← ofCircle_mul, inv_mul_cancel, ofCircle_one, toComplex_one]
      calc toComplex (ofCircle ux⁻¹) * ((α : ℂ) * (toComplex (ofCircle ux) * toComplex y) +
            (β : ℂ) * (toComplex (ofCircle ux) * toComplex z))
          = (α : ℂ) * (toComplex (ofCircle ux⁻¹) * toComplex (ofCircle ux)) * toComplex y +
            (β : ℂ) * (toComplex (ofCircle ux⁻¹) * toComplex (ofCircle ux)) * toComplex z := by
            ring
        _ = (α : ℂ) * toComplex y + (β : ℂ) * toComplex z := by rw [hux]; ring

/-- Full `KrasnerHyperfield` instance on `PhaseHyperfield`. -/
instance instKrasnerHyperfield : KrasnerHyperfield PhaseHyperfield where
  hadd_nonempty x y := ⟨_, ⟨1, 1, zero_lt_one, zero_lt_one, rfl⟩⟩
  hadd_assoc a b c := by
    have hright : haddRight (HyperAdd.hadd a b) c = haddLeft c (HyperAdd.hadd b a) := by
      ext z; simp only [mem_haddRight_iff, mem_haddLeft_iff]
      exact ⟨fun ⟨u, hu, hzu⟩ ↦ ⟨u, hadd_comm a b ▸ hu, hadd_comm u c ▸ hzu⟩,
        fun ⟨u, hu, hzu⟩ ↦ ⟨u, hadd_comm b a ▸ hu, hadd_comm c u ▸ hzu⟩⟩
    rw [hright]
    ext w
    rw [mem_haddLeft_hadd_iff, mem_haddLeft_hadd_iff]
    constructor
    · rintro ⟨x, y, z, hx, hy, hz, rfl⟩
      exact ⟨z, y, x, hz, hy, hx, by congr 1; ring⟩
    · rintro ⟨x, y, z, hx, hy, hz, rfl⟩
      exact ⟨z, y, x, hz, hy, hx, by congr 1; ring⟩
  zero_hadd x := by rw [hadd_comm, hadd_zero_right]
  hadd_zero := hadd_zero_right
  mem_hadd_rev {x y z} hz := by
    rcases mem_hadd_iff.mp hz with ⟨α, β, hα, hβ, rfl⟩
    set v : ℂ := (α : ℂ) * toComplex x + (β : ℂ) * toComplex y
    by_cases hv : v = 0
    · have hyx : y = -x := by
        have hy_eq : toComplex y = toComplex (-x) := by
          rw [toComplex_neg]
          have h1 : (β : ℂ) * toComplex y = -((α : ℂ) * toComplex x) :=
            eq_neg_of_add_eq_zero_right hv
          rcases eq_zero_or_eq_ofCircle x with rfl | ⟨ux, rfl⟩
          · dsimp [v] at hv
            simp only [MulZeroClass.mul_zero, zero_add] at hv
            have hy0 : toComplex y = 0 :=
              (mul_eq_zero.mp hv).resolve_left (Complex.ofReal_ne_zero.mpr hβ.ne')
            rw [hy0, toComplex_zero, _root_.neg_zero]
          · by_cases hy0 : y = 0
            · subst hy0
              dsimp [v] at hv
              simp only [MulZeroClass.mul_zero, add_zero] at hv
              have hux0 : ((ux : Circle) : ℂ) = 0 :=
                (mul_eq_zero.mp hv).resolve_left (Complex.ofReal_ne_zero.mpr hα.ne')
              exact absurd hux0 (Circle.coe_ne_zero ux)
            · have hnorm := congrArg norm h1
              rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg hβ.le, Real.norm_of_nonneg hα.le,
                norm_toComplex_of_ne_zero (ofCircle_ne_zero ux),
                norm_toComplex_of_ne_zero hy0, mul_one, mul_one] at hnorm
              subst hnorm
              have hsum : (β : ℂ) * (toComplex (ofCircle ux) + toComplex y) = 0 := by
                linear_combination hv
              have h0 := (mul_eq_zero.mp hsum).resolve_left (Complex.ofReal_ne_zero.mpr hβ.ne')
              exact eq_neg_of_add_eq_zero_right h0
        rw [← ofComplex_toComplex y, hy_eq, ofComplex_toComplex]
      subst hyx
      have hneg_neg : -(-x) = x := by
        rcases eq_zero_or_eq_ofCircle x with rfl | ⟨ux, rfl⟩
        · rfl
        · rw [neg_ofCircle, neg_ofCircle, _root_.neg_neg]
      rw [hv, ofComplex_zero, hneg_neg]
      refine ⟨?_, ?_⟩
      · rw [hadd_comm, hadd_zero_right]; exact Set.mem_singleton x
      · rw [hadd_zero_right]; exact Set.mem_singleton (-x)
    · have hnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hv_eq : (‖v‖ : ℂ) * toComplex (ofComplex v) = v :=
        (eq_norm_mul_toComplex_ofComplex v).symm
      refine ⟨mem_hadd_iff.mpr ⟨‖v‖ / α, β / α, div_pos hnorm hα, div_pos hβ hα, ?_⟩,
        mem_hadd_iff.mpr ⟨α / β, ‖v‖ / β, div_pos hα hβ, div_pos hnorm hβ, ?_⟩⟩
      · have hlin : ((‖v‖ / α : ℝ) : ℂ) * toComplex (ofComplex v) +
            ((β / α : ℝ) : ℂ) * toComplex (-y) = toComplex x := by
          rw [toComplex_neg]
          have hmul : (α : ℂ) * (((‖v‖ / α : ℝ) : ℂ) * toComplex (ofComplex v) +
              ((β / α : ℝ) : ℂ) * (-toComplex y)) = (α : ℂ) * toComplex x := by
            have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
            calc (α : ℂ) * (((‖v‖ / α : ℝ) : ℂ) * toComplex (ofComplex v) +
                  ((β / α : ℝ) : ℂ) * (-toComplex y))
                = (‖v‖ : ℂ) * toComplex (ofComplex v) - (β : ℂ) * toComplex y := by
                  push_cast; field_simp [hαc]; ring
              _ = v - (β : ℂ) * toComplex y := by rw [hv_eq]
              _ = (α : ℂ) * toComplex x := by dsimp [v]; ring
          exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hα.ne') hmul
        rw [hlin, ofComplex_toComplex]
      · have hlin : ((α / β : ℝ) : ℂ) * toComplex (-x) +
            ((‖v‖ / β : ℝ) : ℂ) * toComplex (ofComplex v) = toComplex y := by
          rw [toComplex_neg]
          have hmul : (β : ℂ) * (((α / β : ℝ) : ℂ) * (-toComplex x) +
              ((‖v‖ / β : ℝ) : ℂ) * toComplex (ofComplex v)) = (β : ℂ) * toComplex y := by
            have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
            calc (β : ℂ) * (((α / β : ℝ) : ℂ) * (-toComplex x) +
                  ((‖v‖ / β : ℝ) : ℂ) * toComplex (ofComplex v))
                = (‖v‖ : ℂ) * toComplex (ofComplex v) - (α : ℂ) * toComplex x := by
                  push_cast; field_simp [hβc]; ring
              _ = v - (α : ℂ) * toComplex x := by rw [hv_eq]
              _ = (β : ℂ) * toComplex y := by dsimp [v]; ring
          exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hβ.ne') hmul
        rw [hlin, ofComplex_toComplex]
  hadd_comm := hadd_comm
  mul_assoc a b c := PhaseHyperfield.ext (mul_assoc a.val b.val c.val)
  one_mul a := PhaseHyperfield.ext (one_mul a.val)
  mul_one a := PhaseHyperfield.ext (mul_one a.val)
  zero_mul := zero_mul
  mul_zero := mul_zero
  mul_comm a b := PhaseHyperfield.ext (mul_comm a.val b.val)
  mul_hadd := mul_hadd
  hadd_mul x y z := by
    have hmul : ∀ a b : PhaseHyperfield, a * b = b * a :=
      fun a b ↦ PhaseHyperfield.ext (mul_comm a.val b.val)
    simpa only [hmul _ z] using mul_hadd z x y
  exists_pair_ne := ⟨0, 1, (ofCircle_ne_zero 1).symm⟩
  inv_zero := PhaseHyperfield.ext inv_zero
  mul_inv_cancel x hx := by
    rcases eq_zero_or_eq_ofCircle x with rfl | ⟨u, rfl⟩
    · exact absurd rfl hx
    · apply PhaseHyperfield.ext
      change ((u : WithZero Circle) * (u : WithZero Circle)⁻¹) = (1 : WithZero Circle)
      exact mul_inv_cancel₀ WithZero.coe_ne_zero
  div_eq_mul_inv _ _ := rfl

end

end PhaseHyperfield

/-! ### 4. Viro Hyperfield -/

/-- The Viro (triangle) hyperfield `𝕍 = ℝ≥0` with hyperaddition `x + y = [|x - y|, x + y]`. -/
@[ext] structure ViroHyperfield where
  /-- Nonnegative real magnitude. -/
  val : NNReal

namespace ViroHyperfield

noncomputable section

/-- Constructor from `NNReal` into `ViroHyperfield`. -/
def ofNNReal (r : NNReal) : ViroHyperfield := ⟨r⟩

/-- Definitional unfolding of `ViroHyperfield.ofNNReal`. -/
lemma ofNNReal_def (r : NNReal) : ofNNReal r = ⟨r⟩ := rfl

/-- Underlying `NNReal` value of `ofNNReal r`. -/
@[simp, grind =] theorem val_ofNNReal (r : NNReal) : (ofNNReal r).val = r := rfl

/-- `ofNNReal` is injective. -/
theorem ofNNReal_injective : Function.Injective ofNNReal :=
  fun _ _ h ↦ congrArg ViroHyperfield.val h

/-- `ofNNReal` equality characterization. -/
@[simp, grind =] theorem ofNNReal_inj {a b : NNReal} : ofNNReal a = ofNNReal b ↔ a = b :=
  ofNNReal_injective.eq_iff

/-- Linear order on `ViroHyperfield` lifted from `NNReal`. -/
instance instLinearOrder : LinearOrder ViroHyperfield :=
  LinearOrder.lift' ViroHyperfield.val (fun _ _ h ↦ ViroHyperfield.ext h)

/-- Scalar zero on `ViroHyperfield`. -/
instance instZero : Zero ViroHyperfield := ⟨⟨0⟩⟩

/-- Multiplicative identity `1` on `ViroHyperfield`. -/
instance instOne : One ViroHyperfield := ⟨⟨1⟩⟩

/-- Self-inverse hypernegation `-x = x` on `ViroHyperfield`. -/
instance instNeg : Neg ViroHyperfield := ⟨fun x ↦ x⟩

/-- Multiplicative inversion on `ViroHyperfield`. -/
instance instInv : Inv ViroHyperfield := ⟨fun x ↦ ⟨x.val⁻¹⟩⟩

/-- Multiplication on `ViroHyperfield`. -/
instance instMul : Mul ViroHyperfield := ⟨fun x y ↦ ⟨x.val * y.val⟩⟩

/-- Division on `ViroHyperfield`. -/
instance instDiv : Div ViroHyperfield := ⟨fun x y ↦ x * y⁻¹⟩

/-- Viro triangle hyperaddition `x + y = {z ∈ ℝ≥0 | |x - y| ≤ z ≤ x + y}`. -/
instance instHyperAdd : HyperAdd ViroHyperfield where
  hadd x y := {z : ViroHyperfield |
    |(x.val : ℝ) - (y.val : ℝ)| ≤ (z.val : ℝ) ∧ (z.val : ℝ) ≤ (x.val : ℝ) + (y.val : ℝ)}

/-- Underlying `NNReal` value of `0`. -/
@[simp, grind =] theorem val_zero : (0 : ViroHyperfield).val = 0 := rfl

/-- Underlying `NNReal` value of `1`. -/
@[simp, grind =] theorem val_one : (1 : ViroHyperfield).val = 1 := rfl

/-- Negation in `ViroHyperfield` is the identity. -/
@[simp, grind =] theorem neg_eq_self (x : ViroHyperfield) : -x = x := rfl

/-- Order comparison on `ViroHyperfield`. -/
theorem le_iff_val_le {x y : ViroHyperfield} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

/-- Strict order comparison on `ViroHyperfield`. -/
theorem lt_iff_val_lt {x y : ViroHyperfield} : x < y ↔ x.val < y.val := Iff.rfl

/-- Underlying value of a product in `ViroHyperfield`. -/
@[simp, grind =] theorem val_mul (x y : ViroHyperfield) : (x * y).val = x.val * y.val := rfl

/-- Underlying value of an inverse in `ViroHyperfield`. -/
@[simp, grind =] theorem val_inv (x : ViroHyperfield) : x⁻¹.val = x.val⁻¹ := rfl

/-- Membership characterization for hyperaddition in `ViroHyperfield`. -/
@[simp, grind =] theorem mem_hadd_iff {x y z : ViroHyperfield} :
    z ∈ HyperAdd.hadd x y ↔
      |(x.val : ℝ) - (y.val : ℝ)| ≤ (z.val : ℝ) ∧ (z.val : ℝ) ≤ (x.val : ℝ) + (y.val : ℝ) :=
  Iff.rfl

private def quadHadd (a b c : ViroHyperfield) : Set ViroHyperfield :=
  {z : ViroHyperfield |
    (z.val : ℝ) ≤ (a.val : ℝ) + (b.val : ℝ) + (c.val : ℝ) ∧
    (a.val : ℝ) ≤ (b.val : ℝ) + (c.val : ℝ) + (z.val : ℝ) ∧
    (b.val : ℝ) ≤ (a.val : ℝ) + (c.val : ℝ) + (z.val : ℝ) ∧
    (c.val : ℝ) ≤ (a.val : ℝ) + (b.val : ℝ) + (z.val : ℝ)}

private lemma haddRight_eq_quadHadd (a b c : ViroHyperfield) :
    haddRight (HyperAdd.hadd a b) c = quadHadd a b c := by
  ext z
  simp only [mem_haddRight_iff, mem_hadd_iff, quadHadd, Set.mem_ofPred_eq]
  have ha : (0 : ℝ) ≤ a.val := a.val.2
  have hb : (0 : ℝ) ≤ b.val := b.val.2
  have hc : (0 : ℝ) ≤ c.val := c.val.2
  have hz : (0 : ℝ) ≤ z.val := z.val.2
  constructor
  · rintro ⟨u, ⟨hab1, hab2⟩, huc1, huc2⟩
    have hu : (0 : ℝ) ≤ u.val := u.val.2
    rw [abs_le] at hab1 huc1
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    let uval : NNReal := ⟨min ((a.val : ℝ) + (b.val : ℝ)) ((z.val : ℝ) + (c.val : ℝ)),
      le_min (add_nonneg ha hb) (add_nonneg hz hc)⟩
    have hu_coe : ((⟨uval⟩ : ViroHyperfield).val : ℝ) =
        min ((a.val : ℝ) + (b.val : ℝ)) ((z.val : ℝ) + (c.val : ℝ)) := rfl
    refine ⟨⟨uval⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [hu_coe, abs_le]
      have hlow : (b.val : ℝ) - (a.val : ℝ) ≤
          min ((a.val : ℝ) + (b.val : ℝ)) ((z.val : ℝ) + (c.val : ℝ)) :=
        le_min (by linarith) (by linarith)
      exact ⟨by linarith, le_min (by linarith) (by linarith)⟩
    · rw [hu_coe]; exact min_le_left _ _
    · rw [hu_coe, abs_le]
      have hlow : (c.val : ℝ) - (z.val : ℝ) ≤
          min ((a.val : ℝ) + (b.val : ℝ)) ((z.val : ℝ) + (c.val : ℝ)) :=
        le_min (by linarith) (by linarith)
      have hhigh := min_le_right ((a.val : ℝ) + (b.val : ℝ)) ((z.val : ℝ) + (c.val : ℝ))
      exact ⟨by linarith, by linarith⟩
    · rw [hu_coe]
      have hlow : (z.val : ℝ) - (c.val : ℝ) ≤
          min ((a.val : ℝ) + (b.val : ℝ)) ((z.val : ℝ) + (c.val : ℝ)) :=
        le_min (by linarith) (by linarith)
      linarith

/-- Hyperaddition in `ViroHyperfield` is commutative. -/
theorem hadd_comm (x y : ViroHyperfield) :
    HyperAdd.hadd x y = HyperAdd.hadd y x := by
  ext z; simp only [mem_hadd_iff, abs_sub_comm, add_comm]

/-- Left distributivity in `ViroHyperfield`. -/
theorem mul_hadd (x y z : ViroHyperfield) :
    (x * ·) '' HyperAdd.hadd y z = HyperAdd.hadd (x * y) (x * z) := by
  by_cases hx : x = 0
  · subst hx
    ext w
    have h0 : ∀ u : ViroHyperfield, (0 : ViroHyperfield) * u = 0 :=
      fun u ↦ ViroHyperfield.ext (MulZeroClass.zero_mul u.val)
    simp only [Set.mem_image, h0, mem_hadd_iff, val_zero, NNReal.coe_zero, sub_self, abs_zero,
      add_zero]
    constructor
    · rintro ⟨_, _, rfl⟩; exact ⟨le_rfl, le_rfl⟩
    · rintro ⟨_, hw⟩
      have hw0 : w = 0 := ViroHyperfield.ext (NNReal.coe_injective (le_antisymm hw w.val.2))
      subst hw0
      refine ⟨⟨y.val + z.val⟩, ⟨?_, by simp⟩, rfl⟩
      have hy : (0 : ℝ) ≤ y.val := y.val.2
      have hz : (0 : ℝ) ≤ z.val := z.val.2
      rw [abs_le]; constructor <;> simp <;> linarith
  · have hx_pos : (0 : ℝ) < x.val :=
      NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (fun h ↦ hx (ViroHyperfield.ext h)))
    ext w
    simp only [Set.mem_image, mem_hadd_iff, val_mul, NNReal.coe_mul]
    constructor
    · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · calc |(x.val : ℝ) * (y.val : ℝ) - (x.val : ℝ) * (z.val : ℝ)|
            = |(x.val : ℝ)| * |(y.val : ℝ) - (z.val : ℝ)| := by rw [← mul_sub, abs_mul]
          _ = (x.val : ℝ) * |(y.val : ℝ) - (z.val : ℝ)| := by rw [abs_of_pos hx_pos]
          _ ≤ (x.val : ℝ) * (u.val : ℝ) := mul_le_mul_of_nonneg_left hu1 hx_pos.le
      · calc (x.val : ℝ) * (u.val : ℝ) ≤ (x.val : ℝ) * ((y.val : ℝ) + (z.val : ℝ)) :=
              mul_le_mul_of_nonneg_left hu2 hx_pos.le
          _ = (x.val : ℝ) * (y.val : ℝ) + (x.val : ℝ) * (z.val : ℝ) := by ring
    · rintro ⟨hw1, hw2⟩
      refine ⟨x⁻¹ * w, ⟨?_, ?_⟩, ?_⟩
      · simp only [val_mul, val_inv, NNReal.coe_mul, NNReal.coe_inv]
        have hmul : (x.val : ℝ) * |(y.val : ℝ) - (z.val : ℝ)| ≤
            (x.val : ℝ) * ((x.val : ℝ)⁻¹ * (w.val : ℝ)) := by
          calc (x.val : ℝ) * |(y.val : ℝ) - (z.val : ℝ)|
              = |(x.val : ℝ)| * |(y.val : ℝ) - (z.val : ℝ)| := by rw [abs_of_pos hx_pos]
            _ = |(x.val : ℝ) * (y.val : ℝ) - (x.val : ℝ) * (z.val : ℝ)| := by
                rw [← abs_mul, mul_sub]
            _ ≤ (w.val : ℝ) := hw1
            _ = (x.val : ℝ) * ((x.val : ℝ)⁻¹ * (w.val : ℝ)) := by
                rw [mul_inv_cancel_left₀ hx_pos.ne']
        exact le_of_mul_le_mul_left hmul hx_pos
      · simp only [val_mul, val_inv, NNReal.coe_mul, NNReal.coe_inv]
        have hmul : (x.val : ℝ) * ((x.val : ℝ)⁻¹ * (w.val : ℝ)) ≤
            (x.val : ℝ) * ((y.val : ℝ) + (z.val : ℝ)) := by
          rw [mul_inv_cancel_left₀ hx_pos.ne']; linarith
        exact le_of_mul_le_mul_left hmul hx_pos
      · apply ViroHyperfield.ext
        change x.val * (x.val⁻¹ * w.val) = w.val
        rw [mul_inv_cancel_left₀ (fun h ↦ hx (ViroHyperfield.ext h))]

/-- Full `KrasnerHyperfield` instance on `ViroHyperfield`. -/
instance instKrasnerHyperfield : KrasnerHyperfield ViroHyperfield where
  hadd_nonempty x y := ⟨⟨x.val + y.val⟩, ⟨by
    have hx : (0 : ℝ) ≤ x.val := x.val.2
    have hy : (0 : ℝ) ≤ y.val := y.val.2
    rw [abs_le]; constructor <;> simp <;> linarith, by simp⟩⟩
  hadd_assoc a b c := by
    have hleft : haddLeft a (HyperAdd.hadd b c) = haddRight (HyperAdd.hadd c b) a := by
      ext z; simp only [mem_haddLeft_iff, mem_haddRight_iff]
      exact ⟨fun ⟨u, hu, hzu⟩ ↦ ⟨u, hadd_comm b c ▸ hu, hadd_comm a u ▸ hzu⟩,
        fun ⟨u, hu, hzu⟩ ↦ ⟨u, hadd_comm c b ▸ hu, hadd_comm u a ▸ hzu⟩⟩
    rw [haddRight_eq_quadHadd, hleft, haddRight_eq_quadHadd]
    ext z; simp only [quadHadd, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  zero_hadd x := by
    ext z; simp only [mem_hadd_iff, val_zero, NNReal.coe_zero, zero_sub, abs_neg,
      zero_add, Set.mem_singleton_iff]
    rw [abs_of_nonneg (NNReal.coe_nonneg x.val)]
    exact ⟨fun ⟨h1, h2⟩ ↦ ViroHyperfield.ext (NNReal.coe_injective (le_antisymm h2 h1)),
      fun hz ↦ by subst hz; exact ⟨le_rfl, le_rfl⟩⟩
  hadd_zero x := by
    rw [hadd_comm]
    ext z; simp only [mem_hadd_iff, val_zero, NNReal.coe_zero, zero_sub, abs_neg,
      zero_add, Set.mem_singleton_iff]
    rw [abs_of_nonneg (NNReal.coe_nonneg x.val)]
    exact ⟨fun ⟨h1, h2⟩ ↦ ViroHyperfield.ext (NNReal.coe_injective (le_antisymm h2 h1)),
      fun hz ↦ by subst hz; exact ⟨le_rfl, le_rfl⟩⟩
  mem_hadd_rev {x y z} hz := by
    simp only [mem_hadd_iff, neg_eq_self] at hz ⊢
    rcases hz with ⟨h1, h2⟩
    have hx : (0 : ℝ) ≤ x.val := x.val.2
    have hy : (0 : ℝ) ≤ y.val := y.val.2
    have hz0 : (0 : ℝ) ≤ z.val := z.val.2
    rw [abs_le] at h1
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> first | (rw [abs_le]; constructor <;> linarith) | linarith
  hadd_comm := hadd_comm
  mul_assoc a b c := ViroHyperfield.ext (mul_assoc a.val b.val c.val)
  one_mul a := ViroHyperfield.ext (one_mul a.val)
  mul_one a := ViroHyperfield.ext (mul_one a.val)
  zero_mul a := ViroHyperfield.ext (MulZeroClass.zero_mul a.val)
  mul_zero a := ViroHyperfield.ext (MulZeroClass.mul_zero a.val)
  mul_comm a b := ViroHyperfield.ext (mul_comm a.val b.val)
  mul_hadd := mul_hadd
  hadd_mul x y z := by
    have hmul : ∀ a b : ViroHyperfield, a * b = b * a :=
      fun a b ↦ ViroHyperfield.ext (mul_comm a.val b.val)
    simpa only [hmul _ z] using mul_hadd z x y
  exists_pair_ne := ⟨0, 1, fun h ↦ zero_ne_one (congrArg ViroHyperfield.val h)⟩
  inv_zero := ViroHyperfield.ext inv_zero
  mul_inv_cancel x hx := by
    apply ViroHyperfield.ext
    exact mul_inv_cancel₀ (fun h ↦ hx (ViroHyperfield.ext h))
  div_eq_mul_inv _ _ := rfl

end

end ViroHyperfield

/-! ### 5. Stringent Hyperfields -/

/-- A hyperstructure is **stringent** if `a + b` is a singleton whenever `a ≠ -b`. -/
class IsStringent (F : Type*) [HyperAdd F] [Neg F] : Prop where
  /-- Whenever `a ≠ -b`, `a + b` is a singleton `{c}`. -/
  hadd_singleton_of_ne_neg : ∀ a b : F, a ≠ -b → ∃ c : F, HyperAdd.hadd a b = {c}

/-- Characterization of `IsStringent`. -/
@[grind =] theorem isStringent_iff (F : Type*) [HyperAdd F] [Neg F] :
    IsStringent F ↔ ∀ a b : F, a ≠ -b → ∃ c : F, HyperAdd.hadd a b = {c} :=
  ⟨fun h ↦ h.hadd_singleton_of_ne_neg, fun h ↦ ⟨h⟩⟩

/-- The sign hyperfield `𝕊` is stringent. -/
instance SignHyperfield.instIsStringent : IsStringent SignHyperfield where
  hadd_singleton_of_ne_neg a b hab := by
    cases a <;> cases b
    · exact ⟨.negOne, rfl⟩
    · exact ⟨.negOne, rfl⟩
    · exact absurd rfl hab
    · exact ⟨.negOne, rfl⟩
    · exact ⟨.zero, rfl⟩
    · exact ⟨.one, rfl⟩
    · exact absurd rfl hab
    · exact ⟨.one, rfl⟩
    · exact ⟨.one, rfl⟩

/-- Every valuative hyperfield `Γ ∪ {0}` is stringent. -/
instance ValuativeHyperfield.instIsStringent {Γ : Type*} [LinearOrder Γ] :
    IsStringent (ValuativeHyperfield Γ) where
  hadd_singleton_of_ne_neg a b hab := by
    rw [ValuativeHyperfield.neg_eq_self] at hab
    exact ⟨max a b, ValuativeHyperfield.hadd_of_ne hab⟩

/-- The tropical hyperfield `𝕋` is stringent. -/
instance TropicalHyperfield.instIsStringent : IsStringent TropicalHyperfield :=
  ValuativeHyperfield.instIsStringent

/-! ### 6. Hyperfield Polynomials -/

/-- A formal polynomial `p(T) = c_n T^n + ⋯ + c_1 T + c_0` of degree `n` over `F` with
`c_n ≠ 0`. -/
@[ext] structure HyperPoly (F : Type*) [Zero F] where
  /-- Degree `n` of the polynomial. -/
  deg : ℕ
  /-- Coefficient function `i ↦ c_i`. -/
  coeff : ℕ → F
  /-- Vanishing of coefficients above `deg`. -/
  coeff_eq_zero_of_gt : ∀ {i : ℕ}, deg < i → coeff i = 0
  /-- Non-vanishing of the leading coefficient `c_deg ≠ 0`. -/
  leading_ne_zero : coeff deg ≠ 0

namespace HyperPoly

/-- Construct a `HyperPoly F` of degree `n` from `c : Fin (n + 1) → F` with `c (Fin.last n) ≠ 0`. -/
def ofFn {F : Type*} [Zero F] (n : ℕ) (c : Fin (n + 1) → F) (hc : c (Fin.last n) ≠ 0) :
    HyperPoly F where
  deg := n
  coeff i := if hi : i ≤ n then c ⟨i, Nat.lt_succ_of_le hi⟩ else 0
  coeff_eq_zero_of_gt {i} hi := dite_eq_right_iff.mpr (fun h ↦ absurd h (not_le_of_gt hi))
  leading_ne_zero := by
    simp only [le_refl, ↓reduceDIte]
    exact hc

/-- Degree of `HyperPoly.ofFn`. -/
@[simp, grind =] theorem deg_ofFn {F : Type*} [Zero F] (n : ℕ) (c : Fin (n + 1) → F)
    (hc : c (Fin.last n) ≠ 0) : (ofFn n c hc).deg = n := rfl

/-- Coefficient of `HyperPoly.ofFn` at index `i ≤ n`. -/
theorem coeff_ofFn_of_le {F : Type*} [Zero F] (n : ℕ) (c : Fin (n + 1) → F)
    (hc : c (Fin.last n) ≠ 0) {i : ℕ} (hi : i ≤ n) :
    (ofFn n c hc).coeff i = c ⟨i, Nat.lt_succ_of_le hi⟩ := by
  dsimp [ofFn]
  simp only [hi, ↓reduceDIte]

/-- Coefficient of `HyperPoly.ofFn` at index `i > n`. -/
theorem coeff_ofFn_of_gt {F : Type*} [Zero F] (n : ℕ) (c : Fin (n + 1) → F)
    (hc : c (Fin.last n) ≠ 0) {i : ℕ} (hi : n < i) :
    (ofFn n c hc).coeff i = 0 := by
  dsimp [ofFn]
  simp only [not_le_of_gt hi, ↓reduceDIte]

/-- The monic linear polynomial `T - a` over a Krasner hyperfield `F`. -/
def X_sub_C {F : Type*} [KrasnerHyperfield F] (a : F) : HyperPoly F where
  deg := 1
  coeff
    | 0 => -a
    | 1 => 1
    | _ + 2 => 0
  coeff_eq_zero_of_gt {i} hi := by
    rcases i with _ | _ | i
    · omega
    · omega
    · rfl
  leading_ne_zero := one_ne_zero

/-- Degree of `X_sub_C a`. -/
@[simp, grind =] theorem deg_X_sub_C {F : Type*} [KrasnerHyperfield F] (a : F) :
    (X_sub_C a).deg = 1 := rfl

/-- Constant coefficient of `X_sub_C a`. -/
@[simp, grind =] theorem coeff_X_sub_C_zero {F : Type*} [KrasnerHyperfield F] (a : F) :
    (X_sub_C a).coeff 0 = -a := rfl

/-- Linear coefficient of `X_sub_C a`. -/
@[simp, grind =] theorem coeff_X_sub_C_one {F : Type*} [KrasnerHyperfield F] (a : F) :
    (X_sub_C a).coeff 1 = 1 := rfl

/-- Higher coefficients of `X_sub_C a`. -/
@[simp] theorem coeff_X_sub_C_of_gt {F : Type*} [KrasnerHyperfield F] (a : F) {i : ℕ}
    (hi : 1 < i) : (X_sub_C a).coeff i = 0 :=
  (X_sub_C a).coeff_eq_zero_of_gt hi

end HyperPoly

end Papers.arxiv_2010_09492
