module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, Martín Hötzel Escardó, "Domain
   Theory in Constructive and Predicative Univalent Foundations", arXiv:2008.01422 (v4),
   https://arxiv.org/abs/2008.01422. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2008_01422.Foundations
public import Papers.arxiv_2008_01422.Basic
public import Papers.arxiv_2008_01422.WayBelow
public import Papers.arxiv_2008_01422.Algebraic
public import Papers.arxiv_2008_01422.IdealCompletion

import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Dyadic Rationals and a Continuous Non-Algebraic Dcpo

This module formalizes the closing example of Section 6 of Tom de Jong and Martín Hötzel Escardó,
*Domain Theory in Constructive and Predicative Univalent Foundations* (`arXiv:2008.01422v4`):

- The inductive type `Dyadic` ($\mathbb{D} : \mathcal{U}_0$) representing dyadic rationals in
  $(-1, 1)$ via constructors `center` ($0$), `left` ($x \mapsto (x - 1) / 2$), and `right`
  ($x \mapsto (x + 1) / 2$), together with its inductive strict order `Dyadic.lt` ($\prec$).
- Constructive proofs that `Dyadic.lt` is proposition-valued (`instSubsingletonDyadicLt`),
  transitive (`Dyadic.lt_trans`), irreflexive (`Dyadic.lt_irrefl`), asymmetric (`Dyadic.lt_asymm`),
  strictly trichotomous (`Dyadic.trichotomy`, `instSubsingletonDyadicTrichotomy`), dense
  (`Dyadic.dense`), and has no endpoints (`Dyadic.no_endpoints`).
- Constructive counterexample (`errata_dyadic_unconditional_density_false`) recording that the
  literal density sentence in `arxiv.tex:2165-2167` omits the hypothesis $x \prec y$.
- The $\mathcal{U}_0$-abstract basis `dyadicAbstractBasis` and its rounded ideal completion
  `dyadicIdlDCPO` ($\mathrm{Idl}(\mathbb{D}, \prec) : \mathcal{U}_0\text{-DCPO}_{\mathcal{U}_1,
  \mathcal{U}_0}$), which is continuous (`dyadicIdlDCPO_isContinuous`), locally small
  (`dyadicIdlDCPO_isLocallySmall`), nontrivial (`dyadicIdlDCPO_nontrivial`), has no compact
  elements (`dyadicIdlDCPO_no_compact`), and is therefore not algebraic
  (`dyadicIdlDCPO_not_algebraic`).

All declarations in this module are proved constructively without `Classical.choice`
(`@[constructive_zf]`, using only `propext` and `Quot.sound`).

## Main declarations

* `Dyadic`, `Dyadic.lt`, `instSubsingletonDyadicLt`, `Dyadic.lt_trans`, `Dyadic.lt_irrefl`,
  `Dyadic.lt_asymm`, `Dyadic.lt_ne`.
* `Dyadic.Trichotomy`, `instSubsingletonDyadicTrichotomy`, `Dyadic.trichotomy`, `Dyadic.decEq`.
* `Dyadic.left_lt`, `Dyadic.lt_right`, `Dyadic.no_endpoints`, `Dyadic.dense`,
  `Dyadic.dense_trunc`, `errata_dyadic_unconditional_density_false`,
  `errata_dyadic_unconditional_density_not`, `Dyadic.binary_interp`.
* `dyadicAbstractBasis`, `dyadicIdlDCPO`, `dyadicIdlDCPO_basis`, `dyadicIdlDCPO_isContinuous`,
  `dyadicIdlDCPO_isLocallySmall`, `dyadicIdlDCPO_nontrivial`, `dyadicIdlDCPO_no_compact`,
  `dyadicIdlDCPO_not_isCompact`, `dyadicIdlDCPO_not_algebraic`, `dyadicIdlDCPO_not_isAlgebraic`,
  `exists_continuous_not_algebraic_dcpo`.

## Source correspondence

`arxiv.tex` (`arXiv:2008.01422v4`):
- Section 6 (lines 2120–2146): `Dyadic` (Example 82).
- Section 6 (lines 2147–2170): `Dyadic.lt`, `instSubsingletonDyadicLt`, `Dyadic.lt_trans`,
  `Dyadic.lt_irrefl`, `Dyadic.trichotomy`, `Dyadic.dense`, `Dyadic.no_endpoints`.
- Section 6 (lines 2178–2191): `dyadicAbstractBasis`, `dyadicIdlDCPO`,
  `dyadicIdlDCPO_isContinuous`, `dyadicIdlDCPO_no_compact`, `dyadicIdlDCPO_not_algebraic`.

## Formalization notes

In `arXiv:2008.01422v4`, `arxiv.tex:2165-2167` (Example 82), the prose definition of density states
"for every $x, y : \mathbb{D}$, there exists some $z : \mathbb{D}$ such that $x \prec z \prec y$",
omitting the hypothesis $x \prec y$. `errata_dyadic_unconditional_density_false` and
`errata_dyadic_unconditional_density_not` prove that this literal unconditional statement fails at
$x = y = \mathrm{center}$, while `Dyadic.dense` establishes the intended conditional density
statement.
-/

public section

namespace Papers.arxiv_2008_01422

/-! ### Inductive dyadic rationals in `(-1, 1)` and their strict order -/

/-- Inductive type of dyadic rationals `𝔻 : Type 0` representing `m / 2^n ∈ (-1, 1)`, generated
from `center` (`0`) by `left` (`x ↦ (x - 1) / 2`) and `right` (`x ↦ (x + 1) / 2`). -/
inductive Dyadic : Type 0 where
  /-- The midpoint `0 ∈ (-1, 1)`. -/
  | center : Dyadic
  /-- The left affine contraction `x ↦ (x - 1) / 2`. -/
  | left : Dyadic → Dyadic
  /-- The right affine contraction `x ↦ (x + 1) / 2`. -/
  | right : Dyadic → Dyadic

/-- The inductive strict order `≺ : Dyadic → Dyadic → Type 0` on `Dyadic`. -/
@[expose, constructive_zf]
def Dyadic.lt : Dyadic → Dyadic → Type 0
  | .center, .center => PEmpty
  | .left _, .center => PUnit
  | .right _, .center => PEmpty
  | .center, .left _ => PEmpty
  | .left x, .left y => Dyadic.lt x y
  | .right _, .left _ => PEmpty
  | .center, .right _ => PUnit
  | .left _, .right _ => PUnit
  | .right x, .right y => Dyadic.lt x y

/-- The strict order `Dyadic.lt` is proposition-valued (a `Subsingleton`). -/
instance instSubsingletonDyadicLt : ∀ x y : Dyadic, Subsingleton (Dyadic.lt x y)
  | .center, .center => inferInstanceAs (Subsingleton PEmpty)
  | .left _, .center => inferInstanceAs (Subsingleton PUnit)
  | .right _, .center => inferInstanceAs (Subsingleton PEmpty)
  | .center, .left _ => inferInstanceAs (Subsingleton PEmpty)
  | .left x, .left y => instSubsingletonDyadicLt x y
  | .right _, .left _ => inferInstanceAs (Subsingleton PEmpty)
  | .center, .right _ => inferInstanceAs (Subsingleton PUnit)
  | .left _, .right _ => inferInstanceAs (Subsingleton PUnit)
  | .right x, .right y => instSubsingletonDyadicLt x y

/-- Structural recursion helper for `Dyadic.lt_trans`. -/
@[constructive_zf]
private def Dyadic.lt_trans_aux : (x y z : Dyadic) → Dyadic.lt x y → Dyadic.lt y z → Dyadic.lt x z
  | .left _, .center, .right _, _, _ => PUnit.unit
  | .left _, .left _, .center, _, _ => PUnit.unit
  | .left x, .left y, .left z, hxy, hyz => Dyadic.lt_trans_aux x y z hxy hyz
  | .left _, .left _, .right _, _, _ => PUnit.unit
  | .center, .right _, .right _, _, _ => PUnit.unit
  | .left _, .right _, .right _, _, _ => PUnit.unit
  | .right x, .right y, .right z, hxy, hyz => Dyadic.lt_trans_aux x y z hxy hyz
  | .center, .center, _, hxy, _ => hxy.elim
  | .right _, .center, _, hxy, _ => hxy.elim
  | .center, .left _, _, hxy, _ => hxy.elim
  | .right _, .left _, _, hxy, _ => hxy.elim
  | .left _, .center, .center, _, hyz => hyz.elim
  | .left _, .center, .left _, _, hyz => hyz.elim
  | .center, .right _, .center, _, hyz => hyz.elim
  | .center, .right _, .left _, _, hyz => hyz.elim
  | .left _, .right _, .center, _, hyz => hyz.elim
  | .left _, .right _, .left _, _, hyz => hyz.elim
  | .right _, .right _, .center, _, hyz => hyz.elim
  | .right _, .right _, .left _, _, hyz => hyz.elim

/-- Transitivity of `Dyadic.lt`. -/
@[constructive_zf]
def Dyadic.lt_trans {x y z : Dyadic} (hxy : Dyadic.lt x y) (hyz : Dyadic.lt y z) :
    Dyadic.lt x z :=
  Dyadic.lt_trans_aux x y z hxy hyz

/-- Irreflexivity of `Dyadic.lt`. -/
@[constructive_zf]
def Dyadic.lt_irrefl : (x : Dyadic) → Dyadic.lt x x → PEmpty
  | .center, h => h
  | .left x, h => Dyadic.lt_irrefl x h
  | .right x, h => Dyadic.lt_irrefl x h

/-- Asymmetry of `Dyadic.lt`. -/
@[constructive_zf]
def Dyadic.lt_asymm {x y : Dyadic} (hxy : Dyadic.lt x y) (hyx : Dyadic.lt y x) : PEmpty :=
  Dyadic.lt_irrefl x (Dyadic.lt_trans hxy hyx)

/-- Strictly ordered dyadics cannot be equal. -/
@[constructive_zf]
def Dyadic.lt_ne {x y : Dyadic} (hxy : Dyadic.lt x y) (heq : x = y) : PEmpty :=
  Dyadic.lt_irrefl x (heq ▸ hxy)

/-! ### Trichotomy, density, and absence of endpoints -/

/-- The trichotomy sum `(x ≺ y) ⊕ (x = y) ⊕ (y ≺ x)` in `Type 0`. -/
@[expose, constructive_zf]
def Dyadic.Trichotomy (x y : Dyadic) : Type 0 :=
  Sum (Dyadic.lt x y) (Sum (UEq.{0} x y) (Dyadic.lt y x))

/-- The three alternatives of `Dyadic.Trichotomy x y` are mutually exclusive and each is a
proposition, so `Dyadic.Trichotomy x y` is a `Subsingleton` ("exactly one holds"). -/
instance instSubsingletonDyadicTrichotomy (x y : Dyadic) :
    Subsingleton (Dyadic.Trichotomy x y) where
  allEq a b := by
    cases a with
    | inl h₁ =>
      cases b with
      | inl h₂ => exact congrArg Sum.inl (Subsingleton.elim h₁ h₂)
      | inr hb =>
        cases hb with
        | inl heq => exact (Dyadic.lt_ne h₁ heq.eq).elim
        | inr hyx => exact (Dyadic.lt_asymm h₁ hyx).elim
    | inr ha =>
      cases ha with
      | inl heq₁ =>
        cases b with
        | inl hxy => exact (Dyadic.lt_ne hxy heq₁.eq).elim
        | inr hb =>
          cases hb with
          | inl heq₂ => exact congrArg (Sum.inr ∘ Sum.inl) (Subsingleton.elim heq₁ heq₂)
          | inr hyx => exact (Dyadic.lt_ne hyx heq₁.eq.symm).elim
      | inr hyx₁ =>
        cases b with
        | inl hxy => exact (Dyadic.lt_asymm hxy hyx₁).elim
        | inr hb =>
          cases hb with
          | inl heq => exact (Dyadic.lt_ne hyx₁ heq.eq.symm).elim
          | inr hyx₂ => exact congrArg (Sum.inr ∘ Sum.inr) (Subsingleton.elim hyx₁ hyx₂)

/-- Constructive trichotomy for `Dyadic.lt`: together with `instSubsingletonDyadicTrichotomy`,
exactly one of `x ≺ y`, `x = y`, or `y ≺ x` holds. -/
@[constructive_zf]
def Dyadic.trichotomy : (x y : Dyadic) → Dyadic.Trichotomy x y
  | .center, .center => Sum.inr (Sum.inl (UEq.mk rfl))
  | .left _, .center => Sum.inl PUnit.unit
  | .right _, .center => Sum.inr (Sum.inr PUnit.unit)
  | .center, .left _ => Sum.inr (Sum.inr PUnit.unit)
  | .left x, .left y =>
    match Dyadic.trichotomy x y with
    | Sum.inl h => Sum.inl h
    | Sum.inr (Sum.inl heq) => Sum.inr (Sum.inl (UEq.mk (congrArg Dyadic.left heq.eq)))
    | Sum.inr (Sum.inr h) => Sum.inr (Sum.inr h)
  | .right _, .left _ => Sum.inr (Sum.inr PUnit.unit)
  | .center, .right _ => Sum.inl PUnit.unit
  | .left _, .right _ => Sum.inl PUnit.unit
  | .right x, .right y =>
    match Dyadic.trichotomy x y with
    | Sum.inl h => Sum.inl h
    | Sum.inr (Sum.inl heq) => Sum.inr (Sum.inl (UEq.mk (congrArg Dyadic.right heq.eq)))
    | Sum.inr (Sum.inr h) => Sum.inr (Sum.inr h)

/-- Equality on `Dyadic` is constructively decidable. -/
@[constructive_zf]
def Dyadic.decEq (x y : Dyadic) : DecidableType (UEq.{0} x y) :=
  match Dyadic.trichotomy x y with
  | Sum.inl hxy => DecidableType.isFalse fun heq ↦ PEmpty.elim (Dyadic.lt_ne hxy heq.eq)
  | Sum.inr (Sum.inl heq) => DecidableType.isTrue heq
  | Sum.inr (Sum.inr hyx) =>
    DecidableType.isFalse fun heq ↦ PEmpty.elim (Dyadic.lt_ne hyx heq.eq.symm)

/-- Every dyadic rational satisfies `left x ≺ x`. -/
@[constructive_zf]
def Dyadic.left_lt : (x : Dyadic) → Dyadic.lt (.left x) x
  | .center => PUnit.unit
  | .left x => Dyadic.left_lt x
  | .right _ => PUnit.unit

/-- Every dyadic rational satisfies `x ≺ right x`. -/
@[constructive_zf]
def Dyadic.lt_right : (x : Dyadic) → Dyadic.lt x (.right x)
  | .center => PUnit.unit
  | .left _ => PUnit.unit
  | .right x => Dyadic.lt_right x

/-- The dyadic order has no endpoints: every `x` satisfies `left x ≺ x ≺ right x`. -/
@[constructive_zf]
def Dyadic.no_endpoints (x : Dyadic) :
    Σ y : Dyadic, Σ z : Dyadic, Dyadic.lt y x × Dyadic.lt x z :=
  ⟨.left x, .right x, Dyadic.left_lt x, Dyadic.lt_right x⟩

/-- Structural recursion helper for `Dyadic.dense`. -/
@[constructive_zf]
private def Dyadic.dense_aux :
    (x y : Dyadic) → Dyadic.lt x y → Σ z : Dyadic, Dyadic.lt x z × Dyadic.lt z y
  | .left x, .center, _ => ⟨.left (.right x), Dyadic.lt_right x, PUnit.unit⟩
  | .center, .right y, _ => ⟨.right (.left y), PUnit.unit, Dyadic.left_lt y⟩
  | .left _, .right _, _ => ⟨.center, PUnit.unit, PUnit.unit⟩
  | .left x, .left y, hxy =>
    let ⟨z, hxz, hzy⟩ := Dyadic.dense_aux x y hxy
    ⟨.left z, (hxz : Dyadic.lt (.left x) (.left z)), (hzy : Dyadic.lt (.left z) (.left y))⟩
  | .right x, .right y, hxy =>
    let ⟨z, hxz, hzy⟩ := Dyadic.dense_aux x y hxy
    ⟨.right z, (hxz : Dyadic.lt (.right x) (.right z)), (hzy : Dyadic.lt (.right z) (.right y))⟩
  | .center, .center, h => h.elim
  | .right _, .center, h => h.elim
  | .center, .left _, h => h.elim
  | .right _, .left _, h => h.elim

/-- Density of `Dyadic.lt`: whenever `x ≺ y`, there exists an explicit `z` with `x ≺ z ≺ y`. -/
@[constructive_zf]
def Dyadic.dense {x y : Dyadic} (hxy : Dyadic.lt x y) :
    Σ z : Dyadic, Dyadic.lt x z × Dyadic.lt z y :=
  Dyadic.dense_aux x y hxy

/-- Propositionally truncated density of `Dyadic.lt`. -/
@[constructive_zf]
def Dyadic.dense_trunc {x y : Dyadic} (hxy : Dyadic.lt x y) :
    Trunc (Σ z : Dyadic, Dyadic.lt x z × Dyadic.lt z y) :=
  Trunc.mk (Dyadic.dense hxy)

/-- Type-level counterexample to the literal prose of `arxiv.tex:2165-2167`, which omits the
hypothesis `x ≺ y` in the definition of density: for `x = y = Dyadic.center`, no `z : Dyadic`
satisfies `center ≺ z` and `z ≺ center`. -/
@[constructive_zf]
def errata_dyadic_unconditional_density_false
    (h : ∀ x y : Dyadic, Trunc (Σ z : Dyadic, Dyadic.lt x z × Dyadic.lt z y)) : PEmpty :=
  truncRecSubsingleton (h Dyadic.center Dyadic.center) fun ⟨_, hcz, hzc⟩ ↦
    Dyadic.lt_irrefl Dyadic.center (Dyadic.lt_trans hcz hzc)

/-- `Prop`-level counterexample to the literal unconditional density sentence in
`arxiv.tex:2165-2167`: not every pair `x, y : Dyadic` admits `z` with `x ≺ z ≺ y`. -/
@[constructive_zf]
theorem errata_dyadic_unconditional_density_not :
    ¬ Nonempty (∀ x y : Dyadic, Trunc (Σ z : Dyadic, Dyadic.lt x z × Dyadic.lt z y)) :=
  fun ⟨h⟩ ↦ (errata_dyadic_unconditional_density_false h).elim

/-- Binary interpolation for `Dyadic.lt`: given `x ≺ z` and `y ≺ z`, there exists an explicit `w`
strictly above both `x` and `y` and strictly below `z`. -/
@[constructive_zf]
def Dyadic.binary_interp {x y z : Dyadic} (hxz : Dyadic.lt x z) (hyz : Dyadic.lt y z) :
    Σ w : Dyadic, Dyadic.lt x w × Dyadic.lt y w × Dyadic.lt w z :=
  match Dyadic.trichotomy x y with
  | Sum.inl hxy =>
    let ⟨w, hyw, hwz⟩ := Dyadic.dense hyz
    ⟨w, Dyadic.lt_trans hxy hyw, hyw, hwz⟩
  | Sum.inr (Sum.inl heq) =>
    let ⟨w, hyw, hwz⟩ := Dyadic.dense hyz
    ⟨w, heq.eq.symm ▸ hyw, hyw, hwz⟩
  | Sum.inr (Sum.inr hyx) =>
    let ⟨w, hxw, hwz⟩ := Dyadic.dense hxz
    ⟨w, hxw, Dyadic.lt_trans hyx hxw, hwz⟩

/-! ### Abstract basis and continuous non-algebraic ideal completion -/

/-- `(Dyadic, Dyadic.lt)` forms a `U₀`-abstract basis. -/
@[expose, constructive_zf]
def dyadicAbstractBasis : AbstractBasis.{0} where
  carrier := Dyadic
  rel := Dyadic.lt
  rel_isProp := inferInstance
  rel_trans := Dyadic.lt_trans
  nullary_interp x := Trunc.mk ⟨.left x, Dyadic.left_lt x⟩
  binary_interp hxz hyz := Trunc.mk (Dyadic.binary_interp hxz hyz)

/-- The rounded ideal completion `Idl(𝔻, ≺)` in `DCPO.{0, 1, 0}`. -/
@[expose, constructive_zf]
def dyadicIdlDCPO (hpe : TypePropExt.{0}) : DCPO.{0, 1, 0} :=
  idlDCPO hpe dyadicAbstractBasis

/-- The canonical basis `principalIdeal : Dyadic → Idl(𝔻, ≺)` of `dyadicIdlDCPO hpe`. -/
@[expose, constructive_zf]
def dyadicIdlDCPO_basis (hpe : TypePropExt.{0}) : Basis (dyadicIdlDCPO hpe) :=
  idlBasis hpe dyadicAbstractBasis

/-- `Idl(𝔻, ≺)` is a continuous `U₀`-dcpo. -/
@[constructive_zf]
def dyadicIdlDCPO_isContinuous (hpe : TypePropExt.{0}) :
    IsContinuousDcpo (dyadicIdlDCPO hpe) :=
  idl_is_continuous hpe dyadicAbstractBasis

/-- `Idl(𝔻, ≺)` is locally small. -/
@[constructive_zf]
def dyadicIdlDCPO_isLocallySmall (hpe : TypePropExt.{0}) :
    IsLocallySmall (dyadicIdlDCPO hpe) :=
  idlDCPO_isLocallySmall hpe dyadicAbstractBasis

/-- `Idl(𝔻, ≺)` is nontrivial: `↓center ≠ ↓(right center)`. -/
@[constructive_zf]
theorem dyadicIdlDCPO_nontrivial :
    principalIdeal dyadicAbstractBasis Dyadic.center ≠
      principalIdeal dyadicAbstractBasis (Dyadic.right Dyadic.center) := by
  intro heq
  have hmem : Ideal.mem Dyadic.center
      (principalIdeal dyadicAbstractBasis (Dyadic.right Dyadic.center)) :=
    PUnit.unit
  have hcontra : Ideal.mem Dyadic.center
      (principalIdeal dyadicAbstractBasis Dyadic.center) :=
    heq ▸ hmem
  exact hcontra.elim

/-- `Idl(𝔻, ≺)` has no compact elements at all: if `I ≪ I`, then by `ideals_wayBelow_iff` there
exists `x ∈ I` with `I ⊆ ↓x`, yielding `x ≺ x` and contradicting irreflexivity of `Dyadic.lt`. -/
@[constructive_zf]
def dyadicIdlDCPO_no_compact (hpe : TypePropExt.{0}) (I : (dyadicIdlDCPO hpe).carrier)
    (hI : IsCompact (D := dyadicIdlDCPO hpe) I) : PEmpty :=
  truncRecSubsingleton ((ideals_wayBelow_iff hpe I I).toFun hI) fun ⟨x, hxI, hIx⟩ ↦
    Dyadic.lt_irrefl x (hIx.imp x hxI)

/-- `Prop`-valued form of `dyadicIdlDCPO_no_compact`: no element of `Idl(𝔻, ≺)` is compact. -/
@[constructive_zf]
theorem dyadicIdlDCPO_not_isCompact (hpe : TypePropExt.{0}) (I : (dyadicIdlDCPO hpe).carrier) :
    ¬ Nonempty (IsCompact (D := dyadicIdlDCPO hpe) I) := fun ⟨hI⟩ ↦
  (dyadicIdlDCPO_no_compact hpe I hI).elim

/-- `Idl(𝔻, ≺)` cannot be algebraic: any compact basis would approximate `↓center` by an
inhabited directed family of compact elements, contradicting `dyadicIdlDCPO_no_compact`. -/
@[constructive_zf]
def dyadicIdlDCPO_not_algebraic (hpe : TypePropExt.{0})
    (halg : IsAlgebraicDcpo (dyadicIdlDCPO hpe)) : PEmpty :=
  truncRecSubsingleton halg.hasCompactBasis fun cb ↦
    truncRecSubsingleton
      (cb.toBasis.approx (principalIdeal dyadicAbstractBasis Dyadic.center))
      fun af ↦
        truncRecSubsingleton af.directed.inhabited fun i ↦
          dyadicIdlDCPO_no_compact hpe (cb.toBasis.fn (af.fam i)) (cb.compact (af.fam i))

/-- `Prop`-valued form of `dyadicIdlDCPO_not_algebraic`: `Idl(𝔻, ≺)` is not algebraic. -/
@[constructive_zf]
theorem dyadicIdlDCPO_not_isAlgebraic (hpe : TypePropExt.{0}) :
    ¬ Nonempty (IsAlgebraicDcpo (dyadicIdlDCPO hpe)) := fun ⟨halg⟩ ↦
  (dyadicIdlDCPO_not_algebraic hpe halg).elim

/-- Bundled witness of Example (`ideal-completion-of-dyadics`): under `TypePropExt.{0}`, there
exists a continuous `U₀`-dcpo in `DCPO.{0, 1, 0}` that is not algebraic. -/
@[constructive_zf]
def exists_continuous_not_algebraic_dcpo (hpe : TypePropExt.{0}) :
    Σ D : DCPO.{0, 1, 0}, IsContinuousDcpo D × (IsAlgebraicDcpo D → PEmpty.{1}) :=
  ⟨dyadicIdlDCPO hpe, dyadicIdlDCPO_isContinuous hpe, dyadicIdlDCPO_not_algebraic hpe⟩

end Papers.arxiv_2008_01422

end
