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

import PaperLib.Meta.Linter.ForbidAxioms

/-!
# The Way-Below Relation, Continuous Dcpos, Interpolation, Local Smallness, and Retracts

This module formalizes Sections 6.1, 6.2, and the continuous-dcpo local-smallness, canonical
approximating family, exponential, and retract results of Section 6.4 of Tom de Jong and Martín
Hötzel Escardó, *Domain Theory in Constructive and Predicative Univalent Foundations*
(`arXiv:2008.01422v4`):

- The way-below relation `WayBelow` (`x ≪ y`), its basic properties (Lemma 42 and
  Lemma 43), compact elements `IsCompact`, and compactness of `⊥`.
- Characterization of compact elements in the powerset dcpo $\mathcal{P}_{\mathcal{U}}(X)$ via
  Kuratowski finiteness (`compact_elements_in_powerset`) together with the directed-list supremum
  decomposition (`powerset_eq_sup_list`).
- Predicative approximating families `ApproximatingFamily`, bases `Basis`, continuous dcpos
  `IsContinuousDcpo`, order recovery (`order_iff_wayBelow_basis`), smallness of the order on a
  basis (`order_small_on_basis`), and nullary, unary, and binary interpolation.
- Equivalence between local smallness and smallness of `β b ≪ x` (`locallySmall_of_wayBelow_small`
  and `wayBelow_small_of_locallySmall`), canonical approximating families
  (`canonical_approximating_family`), and local smallness of exponentials $E^D$
  (`exponential_locallySmall_of_basis` and `exponential_locallySmall`).
- Continuous retracts `ContinuousRetract`, local smallness of dcpos with a basis under
  `TypePropExt` (`basis_implies_locallySmall`), local smallness of continuous retracts, and
  inheritance of bases along continuous retracts (`continuousRetract_basis_of_locallySmall` and
  `continuousRetract_basis`).

All theorems in this module are proved constructively without `Classical.choice`
(`@[constructive_zf]`).

## Main declarations

* `WayBelow`, `WayBelow.le`, `WayBelow.le_wayBelow_le`, `WayBelow.antisymm`, `WayBelow.trans`,
  `order_implies_wayBelow_mono`, `IsCompact`, `bot_isCompact`.
* `listToSubset`, `listToSubset_isCompact`, `powerset_eq_sup_list`,
  `compact_elements_in_powerset`.
* `ApproximatingFamily`, `Basis`, `IsContinuousDcpo`, `order_iff_wayBelow_basis`,
  `Basis.leSmall`, `Basis.leSmall_equiv`, `order_small_on_basis`.
* `nullary_interpolation`, `unary_interpolation`, `binary_interpolation`.
* `locallySmall_of_wayBelow_small`, `wayBelow_small_of_locallySmall`, `canonicalApproxIdx`,
  `canonical_approximating_family`, `exponential_locallySmall_of_basis`,
  `exponential_locallySmall`.
* `ContinuousRetract`, `basis_implies_locallySmall`, `continuousRetract_locallySmall`,
  `continuousRetract_basis_of_locallySmall`, `continuousRetract_basis`.

## Source correspondence

`arxiv.tex` (`arXiv:2008.01422v4`):
- Section 6.1 (lines 1200–1240, 1285–1320): `WayBelow`, Lemma 42,
  Lemma 43, `IsCompact`, `bot_isCompact`, Example 48 (`compact_elements_in_powerset`).
- Section 6.2 (lines 1322–1515): `ApproximatingFamily`, `Basis`, `IsContinuousDcpo`,
  Lemma 51 (`order_iff_wayBelow_basis`), Lemma 52 (`order_small_on_basis`),
  Lemma 53 (`nullary_interpolation`), Lemma 54 (`unary_interpolation`),
  Lemma 55 (`binary_interpolation`).
- Section 6.4 (lines 1771–1860, 1920–1951): `ContinuousRetract`, `continuousRetract_basis`,
  Lemma 76 (`locallySmall_of_wayBelow_small`, `wayBelow_small_of_locallySmall`),
  Lemma 77 (`canonical_approximating_family`),
  Lemma 79 (`exponential_locallySmall`).
-/

public section

namespace Papers.arxiv_2008_01422

universe u u' v t t'

/-- Transport an `IsSup` witness along an equality of the supremum element. -/
@[constructive_zf]
def IsSup.of_eq {P : Poset.{u, t}} {I : Type v} {α : I → P.carrier} {u₁ u₂ : P.carrier}
    (h : IsSup α u₁) (heq : u₁ = u₂) : IsSup α u₂ :=
  heq ▸ h

/-! ### The way-below relation and compact elements (`arxiv.tex:1200-1240`) -/

/-- The way-below relation `x ≪ y` in a `V`-dcpo `D`: whenever `y` lies below the supremum of a
`V`-indexed directed family `α`, there exists an index `i` with `x ≤ α i` (`arxiv.tex:1201-1212`).
-/
structure WayBelow {D : DCPO.{v, u, t}} (x y : D.carrier) : Type (max (v + 1) u t) where
  /-- Way-below factorization through any `V`-indexed directed supremum above `y`. -/
  below_dir : ∀ {I : Type v} (α : I → D.carrier) (h : IsDirected α),
    D.le y (D.sup α h) → Trunc (Σ i : I, D.le x (α i))

/-- The way-below relation is proposition-valued (`arxiv.tex:1216`, Lemma 42(i)). -/
instance instSubsingletonWayBelow {D : DCPO.{v, u, t}} (x y : D.carrier) :
    Subsingleton (WayBelow x y) :=
  ⟨fun ⟨f⟩ ⟨g⟩ ↦ congrArg WayBelow.mk (by
    funext I α h hy
    exact Subsingleton.elim (f α h hy) (g α h hy))⟩

/-- If `x ≪ y`, then `x ≤ y` (`arxiv.tex:1217`, Lemma 42(ii)). -/
@[constructive_zf]
def WayBelow.le {D : DCPO.{v, u, t}} {x y : D.carrier} (h : WayBelow x y) : D.le x y :=
  let α : PUnit.{v + 1} → D.carrier := fun _ ↦ y
  let hdir : IsDirected α := isDirected_const PUnit.unit y
  have hsup : D.sup α hdir = y := D.sup_const PUnit.unit y hdir
  truncRecSubsingleton (h.below_dir α hdir (hsup.symm ▸ D.le_refl y)) fun ⟨_, hx⟩ ↦ hx

/-- If `x ≤ y ≪ z ≤ w`, then `x ≪ w` (`arxiv.tex:1218`, Lemma 42(iii)). -/
@[constructive_zf]
def WayBelow.le_wayBelow_le {D : DCPO.{v, u, t}} {x y z w : D.carrier}
    (hxy : D.le x y) (hyz : WayBelow y z) (hzw : D.le z w) : WayBelow x w where
  below_dir α h hw :=
    truncMap (fun ⟨i, hyi⟩ ↦ ⟨i, D.le_trans hxy hyi⟩)
      (hyz.below_dir α h (D.le_trans hzw hw))

/-- The way-below relation is antisymmetric (`arxiv.tex:1219`, Lemma 42(iv)). -/
@[constructive_zf]
theorem WayBelow.antisymm {D : DCPO.{v, u, t}} {x y : D.carrier}
    (hxy : WayBelow x y) (hyx : WayBelow y x) : x = y :=
  D.le_antisymm hxy.le hyx.le

/-- The way-below relation is transitive (`arxiv.tex:1220`, Lemma 42(v)). -/
@[constructive_zf]
def WayBelow.trans {D : DCPO.{v, u, t}} {x y z : D.carrier}
    (hxy : WayBelow x y) (hyz : WayBelow y z) : WayBelow x z :=
  WayBelow.le_wayBelow_le hxy.le hyz (D.le_refl z)

/-- If `x ≤ y`, then every element way below `x` is also way below `y` (`arxiv.tex:1225-1232`,
Lemma 43). -/
@[constructive_zf]
def order_implies_wayBelow_mono {D : DCPO.{v, u, t}} {x y : D.carrier}
    (hxy : D.le x y) (z : D.carrier) (hzx : WayBelow z x) : WayBelow z y :=
  WayBelow.le_wayBelow_le (D.le_refl z) hzx hxy

/-- An element `x : D.carrier` is *compact* if `x ≪ x` (`arxiv.tex:1234-1237`). -/
@[expose] def IsCompact {D : DCPO.{v, u, t}} (x : D.carrier) : Type (max (v + 1) u t) :=
  WayBelow x x

/-- Compactness is proposition-valued. -/
instance instSubsingletonIsCompact {D : DCPO.{v, u, t}} (x : D.carrier) :
    Subsingleton (IsCompact x) :=
  instSubsingletonWayBelow x x

/-- The least element of a pointed dcpo is compact (`arxiv.tex:1238-1240`). -/
@[constructive_zf]
def bot_isCompact {D : DCPO.{v, u, t}} (hD : IsPointed D) : IsCompact hD.bot where
  below_dir α h _ := truncMap (fun i ↦ ⟨i, hD.bot_le (α i)⟩) h.inhabited

/-! ### Compact elements in powerset dcpos (`arxiv.tex:1285-1320`) -/

/-- Any finite tuple of indices in a directed family admits a truncated common upper bound. -/
@[constructive_zf]
def directed_fin_ub {P : Poset.{u, t}} {I : Type v} {α : I → P.carrier} (h : IsDirected α) :
    ∀ (n : ℕ) (f : Fin n → I), Trunc (Σ k : I, ∀ m : Fin n, P.le (α (f m)) (α k))
  | 0, _ => truncMap (fun k ↦ ⟨k, fun m ↦ Fin.elim0 m⟩) h.inhabited
  | n + 1, f =>
    truncRecSubsingleton (directed_fin_ub h n (fun m ↦ f m.castSucc)) fun ⟨k₁, hk₁⟩ ↦
      truncMap (fun ⟨k, hk₁k, hlast⟩ ↦
        ⟨k, Fin.lastCases hlast fun m ↦ P.le_trans (hk₁ m) hk₁k⟩)
        (h.dir k₁ (f (Fin.last n)))

/-- Extensionality for elements of `Powerset.TotalType A`: two elements with equal underlying
values are equal because membership is proposition-valued. -/
@[constructive_zf]
theorem Powerset.TotalType.ext {X : Type u} {A : Powerset.{v} X}
    {a b : Powerset.TotalType A} (h : a.val = b.val) : a = b := by
  cases a with | mk xa ha =>
  cases b with | mk xb hb =>
  simp only at h
  cases h
  exact congrArg (Powerset.TotalType.mk xa) (Subsingleton.elim ha hb)

/-- The map $\iota : \mathrm{List}(X) \to \mathcal{P}_{\mathcal{U}}(X)$ sending a list to the
subset of its entries (`arxiv.tex:1291-1293`). -/
def listToSubset {X : Type u} (l : List X) : Powerset.{u} X where
  pred x := UProp.exists (fun k : Fin l.length ↦ UEq.{u} l[k] x)

/-- Unfolding membership in `listToSubset l`. -/
@[simp, constructive_zf]
theorem listToSubset_mem {X : Type u} (l : List X) (x : X) :
    Powerset.mem x (listToSubset l) = Trunc (Σ k : Fin l.length, UEq.{u} l[k] x) := by
  rfl

/-- Every entry of a list belongs to `listToSubset l`. -/
@[constructive_zf]
def listToSubset_mem_of_fin {X : Type u} (l : List X) (k : Fin l.length) :
    Powerset.mem l[k] (listToSubset l) :=
  (listToSubset_mem l l[k]).symm ▸ Trunc.mk ⟨k, UEq.mk rfl⟩

/-- Left monotonicity of `listToSubset` with respect to list concatenation. -/
@[constructive_zf]
def listToSubset_append_left {X : Type u} (l₁ l₂ : List X) :
    Powerset.subset (listToSubset l₁) (listToSubset (l₁ ++ l₂)) where
  imp x hx :=
    (listToSubset_mem (l₁ ++ l₂) x).symm ▸
      truncMap (fun ⟨k, hk⟩ ↦
        let k' : Fin (l₁ ++ l₂).length :=
          ⟨k.val, by
            rw [List.length_append]
            exact Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right _ _)⟩
        ⟨k', UEq.mk (by
          change (l₁ ++ l₂)[k.val] = x
          rw [List.getElem_append_left k.isLt]
          exact hk.eq)⟩)
        ((listToSubset_mem l₁ x) ▸ hx)

/-- Right monotonicity of `listToSubset` with respect to list concatenation. -/
@[constructive_zf]
def listToSubset_append_right {X : Type u} (l₁ l₂ : List X) :
    Powerset.subset (listToSubset l₂) (listToSubset (l₁ ++ l₂)) where
  imp x hx :=
    (listToSubset_mem (l₁ ++ l₂) x).symm ▸
      truncMap (fun ⟨k, hk⟩ ↦
        let k' : Fin (l₁ ++ l₂).length :=
          ⟨l₁.length + k.val, by rw [List.length_append]; exact Nat.add_lt_add_left k.isLt _⟩
        ⟨k', UEq.mk (by
          change (l₁ ++ l₂)[l₁.length + k.val] = x
          rw [List.getElem_append_right (Nat.le_add_right l₁.length k.val)]
          simpa [Nat.add_sub_cancel_left] using hk.eq)⟩)
        ((listToSubset_mem l₂ x) ▸ hx)

/-- Every finite list subset `listToSubset l` is compact in `powersetDCPO hpe X`. -/
@[constructive_zf]
def listToSubset_isCompact (hpe : TypePropExt.{u}) {X : Type u} (l : List X) :
    IsCompact (D := powersetDCPO hpe X) (listToSubset l) where
  below_dir α h hle := by
    have hmem : ∀ k : Fin l.length, Trunc (Σ i : _, Powerset.mem l[k] (α i)) := fun k ↦
      hle.imp l[k] (listToSubset_mem_of_fin l k)
    refine truncRecSubsingleton (truncFinChoice l.length _ hmem) fun f ↦ ?_
    refine truncMap (fun ⟨i₀, hi₀⟩ ↦ ⟨i₀, ⟨fun x hx ↦ ?_⟩⟩)
      (directed_fin_ub h l.length (fun k ↦ (f k).1))
    have : Subsingleton (Powerset.mem x (α i₀)) := instSubsingletonPowersetMem x (α i₀)
    refine truncRecSubsingleton ((listToSubset_mem l x) ▸ hx) fun ⟨k, hk⟩ ↦ ?_
    have hlk : Powerset.mem l[k] (α i₀) := (hi₀ k).imp l[k] (f k).2
    exact hk.eq ▸ hlk

/-- The family `List (Powerset.TotalType A) → Powerset.{u} X` sending a list of elements of `A` to
its underlying subset (`arxiv.tex:1296-1299`). -/
def powersetListFamily {X : Type u} (A : Powerset.{u} X) :
    List (Powerset.TotalType A) → Powerset.{u} X :=
  fun l ↦ listToSubset (l.map Powerset.TotalType.val)

/-- Unfolding `powersetListFamily`. -/
@[simp, constructive_zf]
theorem powersetListFamily_apply {X : Type u} (A : Powerset.{u} X)
    (l : List (Powerset.TotalType A)) :
    powersetListFamily A l = listToSubset (l.map Powerset.TotalType.val) := by
  rfl

/-- The list family `powersetListFamily A` is directed in `powersetDCPO hpe X` via `[]` and `++`
(`arxiv.tex:1299-1301`). -/
@[constructive_zf]
def isDirected_powersetListFamily (hpe : TypePropExt.{u}) {X : Type u} (A : Powerset.{u} X) :
    IsDirected (P := (powersetDCPO hpe X).toPoset) (powersetListFamily A) where
  inhabited := Trunc.mk []
  dir l₁ l₂ := Trunc.mk ⟨l₁ ++ l₂,
    by
      change Powerset.subset (listToSubset (l₁.map Powerset.TotalType.val))
        (listToSubset ((l₁ ++ l₂).map Powerset.TotalType.val))
      rw [List.map_append]
      exact listToSubset_append_left _ _,
    by
      change Powerset.subset (listToSubset (l₂.map Powerset.TotalType.val))
        (listToSubset ((l₁ ++ l₂).map Powerset.TotalType.val))
      rw [List.map_append]
      exact listToSubset_append_right _ _⟩

/-- `A` is the supremum of `powersetListFamily A` in `powersetDCPO hpe X`
(`arxiv.tex:1301-1302`). -/
@[constructive_zf]
def isSup_powersetListFamily (hpe : TypePropExt.{u}) {X : Type u} (A : Powerset.{u} X) :
    IsSup (P := (powersetDCPO hpe X).toPoset) (powersetListFamily A) A where
  isUB := ⟨fun l ↦ ⟨fun x hx ↦
    truncRecSubsingleton ((listToSubset_mem (l.map Powerset.TotalType.val) x) ▸ hx)
      fun ⟨k, hk⟩ ↦ by
      let k' : Fin l.length :=
        ⟨k.val, by rw [← List.length_map (f := Powerset.TotalType.val)]; exact k.isLt⟩
      have hval : (l[k']).val = x := by
        have hmap : (l.map Powerset.TotalType.val)[k] = (l[k']).val := List.getElem_map _
        exact hmap.symm.trans hk.eq
      exact hval ▸ (l[k']).mem⟩⟩
  least B hB := ⟨fun x hx ↦ by
    have hmem : Powerset.mem x (powersetListFamily A [⟨x, hx⟩]) := by
      rw [powersetListFamily_apply, listToSubset_mem]
      exact Trunc.mk ⟨⟨0, Nat.zero_lt_one⟩, UEq.mk rfl⟩
    exact (hB.ub [⟨x, hx⟩]).imp x hmem⟩

/-- Every `U`-subset `A : Powerset.{u} X` equals the directed supremum of its finite list subsets
(`arxiv.tex:1301-1302`). -/
@[constructive_zf]
theorem powerset_eq_sup_list (hpe : TypePropExt.{u}) {X : Type u} (A : Powerset.{u} X) :
    A = (powersetDCPO hpe X).sup (powersetListFamily A)
      (isDirected_powersetListFamily hpe A) :=
  ((powersetDCPO hpe X).sup_eq_of_isSup (isDirected_powersetListFamily hpe A)
    (isSup_powersetListFamily hpe A)).symm

/-- An element `A : Powerset.{u} X` is compact in `powersetDCPO hpe X` if and only if its total
type `Powerset.TotalType A` is Kuratowski finite (`arxiv.tex:1285-1320`, Example 48). -/
@[constructive_zf]
def compact_elements_in_powerset (hpe : TypePropExt.{u}) {X : Type u} (A : Powerset.{u} X) :
    IsCompact (D := powersetDCPO hpe X) A ≃ IsKuratowskiFinite (Powerset.TotalType A) :=
  have : Subsingleton (IsCompact (D := powersetDCPO hpe X) A) :=
    instSubsingletonIsCompact (D := powersetDCPO hpe X) A
  equivOfSubsingleton
    (fun hA ↦
      have hle : Powerset.subset A ((powersetDCPO hpe X).sup (powersetListFamily A)
          (isDirected_powersetListFamily hpe A)) :=
        (powerset_eq_sup_list hpe A) ▸ (powersetDCPO hpe X).le_refl A
      ⟨truncMap (fun ⟨l, hl⟩ ↦
        ⟨l.length, fun k ↦ l[k],
          ⟨fun a ↦
            truncMap (fun ⟨k, hk⟩ ↦
              let k' : Fin l.length :=
                ⟨k.val, by rw [← List.length_map (f := Powerset.TotalType.val)]; exact k.isLt⟩
              ⟨k', UEq.mk (Powerset.TotalType.ext (by
                have hmap : (l.map Powerset.TotalType.val)[k] = (l[k']).val := List.getElem_map _
                exact hmap.symm.trans hk.eq))⟩)
              ((listToSubset_mem (l.map Powerset.TotalType.val) a.val) ▸
                (hl.imp a.val a.mem))⟩⟩)
        (hA.below_dir (powersetListFamily A) (isDirected_powersetListFamily hpe A) hle)⟩)
    (fun hfin ↦
      { below_dir := fun B hB hle ↦
          truncRecSubsingleton hfin.witness fun ⟨n, e, he⟩ ↦
            have hmem : ∀ m : Fin n, Trunc (Σ i : _, Powerset.mem (e m).val (B i)) :=
              fun m ↦ hle.imp (e m).val (e m).mem
            truncRecSubsingleton (truncFinChoice n _ hmem) fun f ↦
              truncMap (fun ⟨k, hk⟩ ↦
                ⟨k, ⟨fun x hx ↦
                  have : Subsingleton (Powerset.mem x (B k)) :=
                    instSubsingletonPowersetMem x (B k)
                  truncRecSubsingleton (he.surj ⟨x, hx⟩) fun ⟨m, hm⟩ ↦ by
                    have hval : (e m).val = x := congrArg Powerset.TotalType.val hm.eq
                    exact hval ▸ (hk m).imp (e m).val (f m).2⟩⟩)
                (directed_fin_ub hB n (fun m ↦ (f m).1)) })

/-! ### Bases, approximating families, and continuous dcpos (`arxiv.tex:1322-1515`) -/

/-- A `V`-indexed approximating family for `x : D.carrier` with respect to `β : B → D.carrier`
(`arxiv.tex:1335-1346`). -/
structure ApproximatingFamily {D : DCPO.{v, u, t}} {B : Type v} (β : B → D.carrier)
    (x : D.carrier) : Type (max (v + 1) u t) where
  /-- The small index type of the approximating family. -/
  idx : Type v
  /-- Selection of basis elements indexed by `idx`. -/
  fam : idx → B
  /-- Directedness of the image family `β ∘ fam`. -/
  directed : IsDirected (β ∘ fam)
  /-- `x` is the supremum of `β ∘ fam`. -/
  isSup : IsSup (β ∘ fam) x
  /-- Every term `β (fam i)` is way below `x`. -/
  wayBelow : ∀ i : idx, WayBelow (β (fam i)) x

/-- A predicative basis for a `V`-dcpo `D`, consisting of a small map `fn : carrier → D.carrier`
such that every element admits an approximating family and `≪` is small on the basis
(`arxiv.tex:1335-1351`). -/
structure Basis (D : DCPO.{v, u, t}) : Type (max (v + 1) u t) where
  /-- The small carrier type of basis indices. -/
  carrier : Type v
  /-- The map embedding basis indices into `D`. -/
  fn : carrier → D.carrier
  /-- Existence of an approximating family for every element of `D`. -/
  approx : ∀ x : D.carrier, Trunc (ApproximatingFamily fn x)
  /-- Small representative of the way-below relation restricted to the basis. -/
  wayBelowSmall : carrier → carrier → Type v
  /-- Equivalence between `wayBelowSmall` and `WayBelow` on the basis. -/
  wayBelowSmall_equiv : ∀ b₁ b₂ : carrier, wayBelowSmall b₁ b₂ ≃ WayBelow (fn b₁) (fn b₂)

/-- The small way-below relation on a basis is proposition-valued. -/
instance instSubsingletonBasisWayBelowSmall {D : DCPO.{v, u, t}} (β : Basis D)
    (b₁ b₂ : β.carrier) : Subsingleton (β.wayBelowSmall b₁ b₂) :=
  subsingleton_of_equiv (β.wayBelowSmall_equiv b₁ b₂)

/-- A `V`-dcpo is *continuous* if there exists a basis for it (`arxiv.tex:1353-1355`). -/
structure IsContinuousDcpo (D : DCPO.{v, u, t}) : Type (max (v + 1) u t) where
  /-- Propositionally truncated witness of a basis for `D`. -/
  hasBasis : Trunc (Basis D)

/-- Being a continuous dcpo is a subsingleton. -/
instance instSubsingletonIsContinuousDcpo (D : DCPO.{v, u, t}) :
    Subsingleton (IsContinuousDcpo D) :=
  ⟨fun ⟨h₁⟩ ⟨h₂⟩ ↦ congrArg IsContinuousDcpo.mk (Subsingleton.elim h₁ h₂)⟩

/-- In a dcpo with a basis `β`, the partial order is recovered from the way-below relation on
basis elements (`arxiv.tex:1364-1382`, Lemma 51). -/
@[constructive_zf]
def order_iff_wayBelow_basis {D : DCPO.{v, u, t}} (β : Basis D) (x y : D.carrier) :
    D.le x y ≃ (∀ b : β.carrier, WayBelow (β.fn b) x → WayBelow (β.fn b) y) :=
  equivOfSubsingleton
    (fun hxy b hbx ↦ order_implies_wayBelow_mono hxy (β.fn b) hbx)
    (fun h ↦ truncRecSubsingleton (β.approx x) fun af ↦
      af.isSup.least y ⟨fun i ↦ (h (af.fam i) (af.wayBelow i)).le⟩)

/-- Small representative of the partial order restricted to a basis (`arxiv.tex:1385-1405`,
Lemma 52). -/
@[expose] def Basis.leSmall {D : DCPO.{v, u, t}} (β : Basis D) (b₁ b₂ : β.carrier) : Type v :=
  ∀ b : β.carrier, β.wayBelowSmall b b₁ → β.wayBelowSmall b b₂

/-- The small partial order on a basis is proposition-valued. -/
instance instSubsingletonBasisLeSmall {D : DCPO.{v, u, t}} (β : Basis D)
    (b₁ b₂ : β.carrier) : Subsingleton (β.leSmall b₁ b₂) :=
  inferInstanceAs (Subsingleton (∀ b : β.carrier, β.wayBelowSmall b b₁ → β.wayBelowSmall b b₂))

/-- Equivalence between `β.leSmall b₁ b₂` and `D.le (β.fn b₁) (β.fn b₂)`
(`arxiv.tex:1385-1405`, Lemma 52). -/
@[constructive_zf]
def Basis.leSmall_equiv {D : DCPO.{v, u, t}} (β : Basis D) (b₁ b₂ : β.carrier) :
    β.leSmall b₁ b₂ ≃ D.le (β.fn b₁) (β.fn b₂) :=
  equivOfSubsingleton
    (fun h ↦ (order_iff_wayBelow_basis β (β.fn b₁) (β.fn b₂)).symm fun b hb₁ ↦
      β.wayBelowSmall_equiv b b₂ (h b ((β.wayBelowSmall_equiv b b₁).symm hb₁)))
    (fun h b hb₁ ↦
      (β.wayBelowSmall_equiv b b₂).symm
        ((order_iff_wayBelow_basis β (β.fn b₁) (β.fn b₂)) h b (β.wayBelowSmall_equiv b b₁ hb₁)))

/-- The partial order restricted to a basis has size `v` (`arxiv.tex:1385-1405`, Lemma 52). -/
@[constructive_zf]
def order_small_on_basis {D : DCPO.{v, u, t}} (β : Basis D) (b₁ b₂ : β.carrier) :
    HasSize.{v} (D.le (β.fn b₁) (β.fn b₂)) :=
  ⟨β.leSmall b₁ b₂, β.leSmall_equiv b₁ b₂⟩

/-- Nullary interpolation: every element `x` of a dcpo with basis `β` has some basis element way
below it (`arxiv.tex:1414-1423`, Lemma 53). -/
@[constructive_zf]
def nullary_interpolation {D : DCPO.{v, u, t}} (β : Basis D) (x : D.carrier) :
    Trunc (Σ b : β.carrier, WayBelow (β.fn b) x) :=
  truncRecSubsingleton (β.approx x) fun af ↦
    truncMap (fun i ↦ ⟨af.fam i, af.wayBelow i⟩) af.directed.inhabited

/-- Unary interpolation: if `x ≪ y` in a dcpo with basis `β`, then there exists `b` in the basis
with `x ≪ β b ≪ y` (`arxiv.tex:1425-1483`, Lemma 54). -/
@[constructive_zf]
def unary_interpolation {D : DCPO.{v, u, t}} (β : Basis D) {x y : D.carrier}
    (hxy : WayBelow x y) :
    Trunc (Σ b : β.carrier, WayBelow x (β.fn b) × WayBelow (β.fn b) y) := by
  refine truncRecSubsingleton (β.approx y) fun af ↦ ?_
  let K : Type v := Σ (b : β.carrier) (i : af.idx), β.wayBelowSmall b (af.fam i)
  let φ : K → D.carrier := fun p ↦ β.fn p.1
  have hdir : IsDirected φ :=
    { inhabited :=
        truncRecSubsingleton af.directed.inhabited fun i ↦
          truncMap (fun ⟨b, hb⟩ ↦ ⟨b, i, (β.wayBelowSmall_equiv b (af.fam i)).symm hb⟩)
            (nullary_interpolation β (β.fn (af.fam i)))
      dir := fun ⟨b₁, i₁, h₁⟩ ⟨b₂, i₂, h₂⟩ ↦
        truncRecSubsingleton (af.directed.dir i₁ i₂) fun ⟨k, hk₁, hk₂⟩ ↦
          truncRecSubsingleton (β.approx (β.fn (af.fam k))) fun af' ↦
            have hsup' : D.le (β.fn (af.fam k)) (D.sup (β.fn ∘ af'.fam) af'.directed) :=
              (D.sup_eq_of_isSup af'.directed af'.isSup).symm ▸ D.le_refl _
            have hb₁k : WayBelow (β.fn b₁) (β.fn (af.fam k)) :=
              WayBelow.le_wayBelow_le (D.le_refl _) (β.wayBelowSmall_equiv b₁ (af.fam i₁) h₁) hk₁
            have hb₂k : WayBelow (β.fn b₂) (β.fn (af.fam k)) :=
              WayBelow.le_wayBelow_le (D.le_refl _) (β.wayBelowSmall_equiv b₂ (af.fam i₂) h₂) hk₂
            truncRecSubsingleton (hb₁k.below_dir (β.fn ∘ af'.fam) af'.directed hsup')
              fun ⟨j₁, hj₁⟩ ↦
              truncRecSubsingleton (hb₂k.below_dir (β.fn ∘ af'.fam) af'.directed hsup')
                fun ⟨j₂, hj₂⟩ ↦
                truncMap (fun ⟨m, hm₁, hm₂⟩ ↦
                  ⟨⟨af'.fam m, k, (β.wayBelowSmall_equiv (af'.fam m) (af.fam k)).symm
                    (af'.wayBelow m)⟩,
                    D.le_trans hj₁ hm₁, D.le_trans hj₂ hm₂⟩)
                  (af'.directed.dir j₁ j₂) }
  let s : D.carrier := D.sup φ hdir
  have hys : D.le y s :=
    af.isSup.least s ⟨fun i ↦
      truncRecSubsingleton (β.approx (β.fn (af.fam i))) fun af' ↦
        af'.isSup.least s ⟨fun j ↦
          D.le_sup φ hdir
            ⟨af'.fam j, i, (β.wayBelowSmall_equiv (af'.fam j) (af.fam i)).symm
              (af'.wayBelow j)⟩⟩⟩
  exact truncMap (fun ⟨⟨b, i, hbi⟩, hxb⟩ ↦
    ⟨af.fam i,
      WayBelow.le_wayBelow_le hxb (β.wayBelowSmall_equiv b (af.fam i) hbi) (D.le_refl _),
      af.wayBelow i⟩)
    (hxy.below_dir φ hdir hys)

/-- Binary interpolation: if `x ≪ z` and `y ≪ z` in a dcpo with basis `β`, then there exists `b`
in the basis with `x ≪ β b`, `y ≪ β b`, and `β b ≪ z` (`arxiv.tex:1485-1512`, Lemma 55). -/
@[constructive_zf]
def binary_interpolation {D : DCPO.{v, u, t}} (β : Basis D) {x y z : D.carrier}
    (hxz : WayBelow x z) (hyz : WayBelow y z) :
    Trunc (Σ b : β.carrier,
      WayBelow x (β.fn b) × WayBelow y (β.fn b) × WayBelow (β.fn b) z) :=
  truncRecSubsingleton (unary_interpolation β hxz) fun ⟨_, hxbx, hbxz⟩ ↦
    truncRecSubsingleton (unary_interpolation β hyz) fun ⟨_, hyby, hbyz⟩ ↦
      truncRecSubsingleton (β.approx z) fun af ↦
        have hzsup : D.le z (D.sup (β.fn ∘ af.fam) af.directed) :=
          (D.sup_eq_of_isSup af.directed af.isSup).symm ▸ D.le_refl z
        truncRecSubsingleton (hbxz.below_dir (β.fn ∘ af.fam) af.directed hzsup) fun ⟨ix, hix⟩ ↦
          truncRecSubsingleton (hbyz.below_dir (β.fn ∘ af.fam) af.directed hzsup) fun ⟨iy, hiy⟩ ↦
            truncMap (fun ⟨k, hkx, hky⟩ ↦
              ⟨af.fam k,
                WayBelow.le_wayBelow_le (D.le_refl x) hxbx (D.le_trans hix hkx),
                WayBelow.le_wayBelow_le (D.le_refl y) hyby (D.le_trans hiy hky),
                af.wayBelow k⟩)
              (af.directed.dir ix iy)

/-! ### Locally small criteria and canonical approximating families (`arxiv.tex:1814-1860`) -/

/-- If `β b ≪ x` has size `v` for all `x` and `b`, then `D` is locally small
(`arxiv.tex:1814-1827`, Lemma 76). -/
@[constructive_zf]
def locallySmall_of_wayBelow_small {D : DCPO.{v, u, t}} (β : Basis D)
    (h : ∀ (x : D.carrier) (b : β.carrier), HasSize.{v} (WayBelow (β.fn b) x)) :
    IsLocallySmall D where
  leSmall x y := ∀ b : β.carrier, (h x b).small → (h y b).small
  leSmall_equiv x y :=
    equivOfSubsingleton
      (fun f ↦ (order_iff_wayBelow_basis β x y).symm fun b hbx ↦
        (h y b).equiv (f b ((h x b).equiv.symm hbx)))
      (fun hxy b hbx ↦
        (h y b).equiv.symm
          ((order_iff_wayBelow_basis β x y) hxy b ((h x b).equiv hbx)))

/-- If `D` is locally small and has a basis `β`, then `β b ≪ x` has size `v` for all `x` and `b`
(`arxiv.tex:1814-1833`, Lemma 76). -/
@[constructive_zf]
def wayBelow_small_of_locallySmall {D : DCPO.{v, u, t}} (β : Basis D) (hls : IsLocallySmall D)
    (x : D.carrier) (b : β.carrier) : HasSize.{v} (WayBelow (β.fn b) x) where
  small := Trunc (Σ b' : β.carrier, β.wayBelowSmall b b' × hls.leSmall (β.fn b') x)
  equiv :=
    equivOfSubsingleton
      (fun q ↦ truncRecSubsingleton q fun ⟨b', hbb', hb'x⟩ ↦
        WayBelow.le_wayBelow_le (D.le_refl _) (β.wayBelowSmall_equiv b b' hbb')
          (hls.leSmall_equiv (β.fn b') x hb'x))
      (fun hbx ↦ truncMap
        (fun ⟨b', hbb', hb'x⟩ ↦
          ⟨b', (β.wayBelowSmall_equiv b b').symm hbb',
            (hls.leSmall_equiv (β.fn b') x).symm hb'x.le⟩)
        (unary_interpolation β hbx))

/-- The large family `Σ b : β.carrier, WayBelow (β.fn b) x → D` is directed
(`arxiv.tex:1838-1850`, Lemma 77). -/
@[constructive_zf]
def isDirected_canonicalLargeFamily {D : DCPO.{v, u, t}} (β : Basis D) (x : D.carrier) :
    IsDirected (P := D.toPoset) (fun p : Σ b : β.carrier, WayBelow (β.fn b) x ↦ β.fn p.1) where
  inhabited := nullary_interpolation β x
  dir p₁ p₂ :=
    truncMap (fun ⟨b, hb₁, hb₂, hbx⟩ ↦ ⟨⟨b, hbx⟩, hb₁.le, hb₂.le⟩)
      (binary_interpolation β p₁.2 p₂.2)

/-- `x` is the supremum of the large directed family `Σ b : β.carrier, WayBelow (β.fn b) x → D`
(`arxiv.tex:1838-1859`, Lemma 77). -/
@[constructive_zf]
def isSup_canonicalLargeFamily {D : DCPO.{v, u, t}} (β : Basis D) (x : D.carrier) :
    IsSup (P := D.toPoset) (fun p : Σ b : β.carrier, WayBelow (β.fn b) x ↦ β.fn p.1) x where
  isUB := ⟨fun p ↦ p.2.le⟩
  least u hu :=
    truncRecSubsingleton (β.approx x) fun af ↦
      af.isSup.least u ⟨fun i ↦ hu.ub ⟨af.fam i, af.wayBelow i⟩⟩

/-- Small index type for the canonical approximating family of `x` in a locally small dcpo with a
basis (`arxiv.tex:1838-1859`, Lemma 77). -/
@[expose] def canonicalApproxIdx {D : DCPO.{v, u, t}} (β : Basis D) (hls : IsLocallySmall D)
    (x : D.carrier) : Type v :=
  Σ b : β.carrier, (wayBelow_small_of_locallySmall β hls x b).small

/-- Equivalence between the small index type `canonicalApproxIdx β hls x` and the large index type
`Σ b : β.carrier, WayBelow (β.fn b) x`. -/
@[expose, constructive_zf]
def canonicalApproxIdx_equiv {D : DCPO.{v, u, t}} (β : Basis D) (hls : IsLocallySmall D)
    (x : D.carrier) :
    canonicalApproxIdx β hls x ≃ (Σ b : β.carrier, WayBelow (β.fn b) x) where
  toFun p := ⟨p.1, (wayBelow_small_of_locallySmall β hls x p.1).equiv p.2⟩
  invFun p := ⟨p.1, (wayBelow_small_of_locallySmall β hls x p.1).equiv.symm p.2⟩
  left_inv p := by
    cases p with | mk b h =>
    exact congrArg (Sigma.mk b)
      ((wayBelow_small_of_locallySmall β hls x b).equiv.symm_apply_apply h)
  right_inv p := by
    cases p with | mk b h =>
    exact congrArg (Sigma.mk b)
      ((wayBelow_small_of_locallySmall β hls x b).equiv.apply_symm_apply h)

/-- When `D` is locally small, the large index type `Σ b : β.carrier, WayBelow (β.fn b) x` has
size `v` (`arxiv.tex:1843-1844`, Lemma 77). -/
@[constructive_zf]
def canonicalLargeFamily_hasSize {D : DCPO.{v, u, t}} (β : Basis D) (hls : IsLocallySmall D)
    (x : D.carrier) : HasSize.{v} (Σ b : β.carrier, WayBelow (β.fn b) x) :=
  ⟨canonicalApproxIdx β hls x, canonicalApproxIdx_equiv β hls x⟩

/-- Canonical `V`-indexed approximating family for `x` in a locally small dcpo with a basis
(`arxiv.tex:1838-1859`, Lemma 77). -/
@[expose, constructive_zf]
def canonical_approximating_family {D : DCPO.{v, u, t}} (β : Basis D)
    (hls : IsLocallySmall D) (x : D.carrier) : ApproximatingFamily β.fn x where
  idx := canonicalApproxIdx β hls x
  fam p := p.1
  directed := (isDirected_canonicalLargeFamily β x).reind (canonicalApproxIdx_equiv β hls x)
  isSup := (isSup_canonicalLargeFamily β x).reind (canonicalApproxIdx_equiv β hls x)
  wayBelow p := (wayBelow_small_of_locallySmall β hls x p.1).equiv p.2

/-- Local smallness of the exponential dcpo `expDCPO D E` when `D` has an explicit basis and `E`
is locally small (`arxiv.tex:1920-1951`, Lemma 79). -/
@[constructive_zf]
def exponential_locallySmall_of_basis {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (β : Basis D) (hE : IsLocallySmall E) : IsLocallySmall (expDCPO D E) where
  leSmall f g := ∀ b : β.carrier, hE.leSmall (f.toFun (β.fn b)) (g.toFun (β.fn b))
  leSmall_equiv f g :=
    equivOfSubsingleton
      (fun h ↦ ⟨fun x ↦
        truncRecSubsingleton (β.approx x) fun af ↦
          have hx : D.sup (β.fn ∘ af.fam) af.directed = x :=
            D.sup_eq_of_isSup af.directed af.isSup
          have hfSup : IsSup (f.toFun ∘ β.fn ∘ af.fam) (f.toFun x) :=
            (f.continuous.preservesSup (β.fn ∘ af.fam) af.directed).of_eq (congrArg f.toFun hx)
          have hgSup : IsSup (g.toFun ∘ β.fn ∘ af.fam) (g.toFun x) :=
            (g.continuous.preservesSup (β.fn ∘ af.fam) af.directed).of_eq (congrArg g.toFun hx)
          hfSup.least (g.toFun x) ⟨fun i ↦
            E.le_trans (hE.leSmall_equiv _ _ (h (af.fam i))) (hgSup.isUB.ub i)⟩⟩)
      (fun h b ↦ (hE.leSmall_equiv _ _).symm (h.le_at (β.fn b)))

/-- If `D` is continuous and `E` is locally small, then `expDCPO D E` is locally small under
`TypePropExt.{v}` (`arxiv.tex:1920-1951`, Lemma 79). -/
@[constructive_zf]
def exponential_locallySmall (hpe : TypePropExt.{v}) {D : DCPO.{v, u, t}}
    {E : DCPO.{v, u', t'}} (hD : IsContinuousDcpo D) (hE : IsLocallySmall E) :
    IsLocallySmall (expDCPO D E) :=
  have : Subsingleton (IsLocallySmall (expDCPO D E)) :=
    IsLocallySmall.subsingleton hpe (expDCPO D E)
  truncRecSubsingleton hD.hasBasis fun β ↦ exponential_locallySmall_of_basis β hE

/-! ### Continuous retracts and inheritance of bases (`arxiv.tex:1771-1806`) -/

/-- A `V`-dcpo `D` is a *continuous retract* of `E` via continuous section `sect : D → E` and
retraction `retract : E → D` with `retract ∘ sect = id` (`arxiv.tex:1771-1777`). -/
structure ContinuousRetract (D : DCPO.{v, u, t}) (E : DCPO.{v, u', t'}) :
    Type (max (v + 1) u t u' t') where
  /-- The continuous section map `D → E`. -/
  sect : ContinuousHom D E
  /-- The continuous retraction map `E → D`. -/
  retract : ContinuousHom E D
  /-- Retraction-section identity `retract (sect x) = x`. -/
  retract_sect : ∀ x : D.carrier, retract.toFun (sect.toFun x) = x

/-- Under `TypePropExt.{v}`, every `V`-dcpo admitting a basis is locally small. -/
@[constructive_zf]
def basis_implies_locallySmall (hpe : TypePropExt.{v}) {D : DCPO.{v, u, t}} (β : Basis D) :
    IsLocallySmall D :=
  IsLocallySmall.ofHasSize fun x y ↦
    have : Subsingleton (HasSize.{v} (D.le x y)) := HasSize.subsingleton hpe
    truncRecSubsingleton (β.approx x) fun afx ↦
      truncRecSubsingleton (β.approx y) fun afy ↦
        ⟨∀ i : afx.idx, Trunc (Σ j : afy.idx, β.leSmall (afx.fam i) (afy.fam j)),
          equivOfSubsingleton
            (fun h ↦ afx.isSup.least y ⟨fun i ↦
              truncRecSubsingleton (h i) fun ⟨j, hij⟩ ↦
                D.le_trans (β.leSmall_equiv (afx.fam i) (afy.fam j) hij)
                  (afy.isSup.isUB.ub j)⟩)
            (fun hxy i ↦
              have hySup : D.le y (D.sup (β.fn ∘ afy.fam) afy.directed) :=
                (D.sup_eq_of_isSup afy.directed afy.isSup).symm ▸ D.le_refl y
              have hway : WayBelow (β.fn (afx.fam i)) y :=
                order_implies_wayBelow_mono hxy (β.fn (afx.fam i)) (afx.wayBelow i)
              truncMap (fun ⟨j, hj⟩ ↦ ⟨j, (β.leSmall_equiv (afx.fam i) (afy.fam j)).symm hj⟩)
                (hway.below_dir (β.fn ∘ afy.fam) afy.directed hySup))⟩

/-- A continuous retract of a locally small `V`-dcpo is locally small. -/
@[constructive_zf]
def continuousRetract_locallySmall {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (ret : ContinuousRetract D E) (hE : IsLocallySmall E) : IsLocallySmall D where
  leSmall x y := hE.leSmall (ret.sect.toFun x) (ret.sect.toFun y)
  leSmall_equiv x y :=
    (hE.leSmall_equiv (ret.sect.toFun x) (ret.sect.toFun y)).trans
      (equivOfSubsingleton
        (fun h ↦
          have hr : D.le (ret.retract.toFun (ret.sect.toFun x))
              (ret.retract.toFun (ret.sect.toFun y)) := ret.retract.mono.mono h
          (ret.retract_sect x) ▸ (ret.retract_sect y) ▸ hr)
        (fun h ↦ ret.sect.mono.mono h))

/-- In a continuous retract `D` of `E`, if `e ≪ s d` in `E`, then `r e ≪ d` in `D`
(`arxiv.tex:1796-1805`). -/
@[constructive_zf]
def ContinuousRetract.retract_wayBelow {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (ret : ContinuousRetract D E) {e : E.carrier} {d : D.carrier}
    (h : WayBelow e (ret.sect.toFun d)) : WayBelow (ret.retract.toFun e) d where
  below_dir γ hγ hd :=
    have hsd : E.le (ret.sect.toFun d)
        (E.sup (ret.sect.toFun ∘ γ) (continuous_preserves_directed ret.sect.continuous hγ)) :=
      (ret.sect.continuous.map_sup γ hγ) ▸ ret.sect.mono.mono hd
    truncMap (fun ⟨j, hj⟩ ↦
      ⟨j, (ret.retract_sect (γ j)) ▸ ret.retract.mono.mono hj⟩)
      (h.below_dir (ret.sect.toFun ∘ γ)
        (continuous_preserves_directed ret.sect.continuous hγ) hsd)

/-- If `E` is locally small with basis `β` and `D` is a continuous retract of `E` with retraction
`ret.retract`, then `ret.retract.toFun ∘ β.fn` is a basis for `D` (`arxiv.tex:1778-1806`). -/
@[expose, constructive_zf]
def continuousRetract_basis_of_locallySmall {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    (ret : ContinuousRetract D E) (β : Basis E) (hE : IsLocallySmall E) : Basis D where
  carrier := β.carrier
  fn := ret.retract.toFun ∘ β.fn
  approx x :=
    truncMap (fun af : ApproximatingFamily β.fn (ret.sect.toFun x) ↦
      { idx := af.idx
        fam := af.fam
        directed := continuous_preserves_directed ret.retract.continuous af.directed
        isSup :=
          have hsup : E.sup (β.fn ∘ af.fam) af.directed = ret.sect.toFun x :=
            E.sup_eq_of_isSup af.directed af.isSup
          (ret.retract.continuous.preservesSup (β.fn ∘ af.fam) af.directed).of_eq
            ((congrArg ret.retract.toFun hsup).trans (ret.retract_sect x))
        wayBelow := fun i ↦ ret.retract_wayBelow (af.wayBelow i) })
      (β.approx (ret.sect.toFun x))
  wayBelowSmall b₁ b₂ :=
    let hD := continuousRetract_locallySmall ret hE
    let d₂ := ret.retract.toFun (β.fn b₂)
    Trunc (Σ b' : β.carrier,
      (wayBelow_small_of_locallySmall β hE (ret.sect.toFun d₂) b').small ×
      hD.leSmall (ret.retract.toFun (β.fn b₁)) (ret.retract.toFun (β.fn b')))
  wayBelowSmall_equiv b₁ b₂ :=
    let hD := continuousRetract_locallySmall ret hE
    let d₁ := ret.retract.toFun (β.fn b₁)
    let d₂ := ret.retract.toFun (β.fn b₂)
    equivOfSubsingleton
      (fun q ↦ truncRecSubsingleton q fun ⟨b', hwb, hle⟩ ↦
        WayBelow.le_wayBelow_le (hD.leSmall_equiv d₁ (ret.retract.toFun (β.fn b')) hle)
          (ret.retract_wayBelow
            ((wayBelow_small_of_locallySmall β hE (ret.sect.toFun d₂) b').equiv hwb))
          (D.le_refl d₂))
      (fun hd ↦
        let af := canonical_approximating_family β hE (ret.sect.toFun d₂)
        let hψdir := continuous_preserves_directed ret.retract.continuous af.directed
        have hsupE : E.sup (β.fn ∘ af.fam) af.directed = ret.sect.toFun d₂ :=
          E.sup_eq_of_isSup af.directed af.isSup
        have hsupD : D.sup (ret.retract.toFun ∘ β.fn ∘ af.fam) hψdir = d₂ := by
          rw [← ret.retract.continuous.map_sup (β.fn ∘ af.fam) af.directed, hsupE,
            ret.retract_sect d₂]
        truncMap (fun ⟨⟨b', hwb⟩, hle⟩ ↦
          ⟨b', hwb, (hD.leSmall_equiv d₁ (ret.retract.toFun (β.fn b'))).symm hle⟩)
          (hd.below_dir (ret.retract.toFun ∘ β.fn ∘ af.fam) hψdir (hsupD.symm ▸ D.le_refl d₂)))

/-- If `E` has a basis `β` and `D` is a continuous retract of `E` with retraction `ret.retract`,
then `ret.retract.toFun ∘ β.fn` is a basis for `D` under `TypePropExt.{v}`
(`arxiv.tex:1778-1806`). -/
@[expose, constructive_zf]
def continuousRetract_basis (hpe : TypePropExt.{v}) {D : DCPO.{v, u, t}}
    {E : DCPO.{v, u', t'}} (ret : ContinuousRetract D E) (β : Basis E) : Basis D :=
  continuousRetract_basis_of_locallySmall ret β (basis_implies_locallySmall hpe β)

/-- A continuous retract of a continuous `V`-dcpo is continuous under `TypePropExt.{v}`
(`arxiv.tex:1778-1782`). -/
@[constructive_zf]
def continuousRetract_isContinuous (hpe : TypePropExt.{v}) {D : DCPO.{v, u, t}}
    {E : DCPO.{v, u', t'}} (ret : ContinuousRetract D E) (hE : IsContinuousDcpo E) :
    IsContinuousDcpo D :=
  ⟨truncMap (continuousRetract_basis hpe ret) hE.hasBasis⟩

end Papers.arxiv_2008_01422

end
