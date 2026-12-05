module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. G. Romeo, Sneha K K, "Generalized groups
   and module groupoids", arXiv:2010.05756 (v1), https://arxiv.org/abs/2010.05756. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2010_05756.Defs

/-!
# Generalized Groups from Connected Groupoids and Generalized Rings

This module formalizes Section 2.2 of Romeo and Sneha (arXiv:2010.05756v1):
1. For a nonempty thin connected groupoid $\mathcal{G}$ in which each hom-set $\mathcal{G}(a, b)$
   contains a unique morphism $k_{ab}$, the total arrow set $\mathrm{Mor}(\mathcal{G})$ equipped
   with $f + g = f \circ k_{bc} \circ g$ forms a normal generalized group $\mathcal{G}^*$ with
   $e(f) = -f = f$.
2. For an arbitrary nonempty connected groupoid $\mathcal{G}$ equipped with a symmetric coherent
   family of transition arrows $h_{ab} \in \mathcal{G}(a, b)$ satisfying $h_{aa} = 1_a$ and
   $h_{ba} = h_{ab}^{-1}$, the total arrow set $\mathrm{Mor}(\mathcal{G})$ equipped with
   $f + g = f \circ h_{bc} \circ g$ forms a generalized group with $e(f) = h_{ab}$ and
   $-f = h_{ab} \circ f^{-1} \circ h_{ab}$ (and we prove that every nonempty connected groupoid
   admits such a coherent family).
3. Example 7: $S \times S$ (and $\mathbb{R}^2$) with $(a, b) + (c, d) = (a, d)$ and
   $(a, b)(c, d) = (ac, bd)$ is a generalized ring.

## Main declarations

- `Papers.arxiv_2010_05756.ThinConnectedGrpd`: wrapper carrying the normal additive generalized
  group structure $\mathcal{G}^*$ on a thin connected groupoid.
- `Papers.arxiv_2010_05756.CoherentArrows`,
  `Papers.arxiv_2010_05756.nonempty_coherentArrows`: symmetric coherent transition arrows in a
  connected groupoid and their unconditional existence.
- `Papers.arxiv_2010_05756.CoherentConnectedGrpd`,
  `Papers.arxiv_2010_05756.CoherentConnectedGrpd.localId_mk`,
  `Papers.arxiv_2010_05756.CoherentConnectedGrpd.neg_mk`: additive generalized group structure on
  `GrpdArrow V` induced by `h : CoherentArrows V`.
- `Papers.arxiv_2010_05756.RectBandRing`: generalized ring $S \times S$ (Example 7).

## Source correspondence

- `main.tex` (arXiv:2010.05756v1):
  - Section 2.2: thin connected groupoid $\mathcal{G}^*$ (lines 316–349), general connected
    groupoid with coherent transitions $h_{ab}$ (lines 351–393), and Example 7 (lines 408–412).
-/

@[expose] public section

namespace Papers.arxiv_2010_05756

open CategoryTheory PaperLib

/-! ### Section 2.2 (Part 1): Thin Connected Groupoids $\mathcal{G}^*$ -/

/-- Total arrows of a thin connected groupoid `V` (where every hom-set has a unique morphism),
equipped with $f + g = f \gg k_{bc} \gg g$. -/
structure ThinConnectedGrpd (V : Type*) [Groupoid V] where
  /-- Underlying total arrow in `GrpdArrow V`. -/
  toArrow : GrpdArrow V

namespace ThinConnectedGrpd

section Thin

variable {V : Type*} [Groupoid V] [∀ a b : V, Unique (a ⟶ b)]

instance instAddSemigroup : AddSemigroup (ThinConnectedGrpd V) where
  add f g :=
    ⟨GrpdArrow.mk
      (f.toArrow.2 ≫ (default : f.toArrow.1.2 ⟶ g.toArrow.1.1) ≫ g.toArrow.2)⟩
  add_assoc f g h := by
    rcases f with ⟨⟨⟨a₁, b₁⟩, f₁⟩⟩
    rcases g with ⟨⟨⟨a₂, b₂⟩, g₁⟩⟩
    rcases h with ⟨⟨⟨a₃, b₃⟩, h₁⟩⟩
    change (⟨GrpdArrow.mk ((f₁ ≫ default ≫ g₁) ≫ default ≫ h₁)⟩ : ThinConnectedGrpd V) =
      ⟨GrpdArrow.mk (f₁ ≫ default ≫ (g₁ ≫ default ≫ h₁))⟩
    simp only [Category.assoc]

@[simp, grind =]
theorem add_toArrow (f g : ThinConnectedGrpd V) :
    (f + g).toArrow =
      GrpdArrow.mk (f.toArrow.2 ≫ (default : f.toArrow.1.2 ⟶ g.toArrow.1.1) ≫ g.toArrow.2) :=
  rfl

/-- Every element of $\mathcal{G}^*$ is additively idempotent: $f + f = f$. -/
@[simp, grind =]
theorem add_self (f : ThinConnectedGrpd V) : f + f = f := by
  rcases f with ⟨⟨⟨a, b⟩, f₁⟩⟩
  change (⟨GrpdArrow.mk (f₁ ≫ (default : b ⟶ a) ≫ f₁)⟩ : ThinConnectedGrpd V) = _
  have hk : (default : b ⟶ a) = Groupoid.inv f₁ := Subsingleton.elim _ _
  rw [hk, Groupoid.inv_comp, Category.comp_id]
  rfl

/-- Section 2.2 (Part 1): When `[Nonempty V]` and every hom-set has a unique morphism,
$\mathcal{G}^*$ is an additive generalized group. -/
instance instIsAddGeneralizedGroup [Nonempty V] :
    IsAddGeneralizedGroup (ThinConnectedGrpd V) where
  toIsGeneralizedGroup :=
    { nonempty' :=
        let ⟨v⟩ := ‹Nonempty V›
        ⟨Multiplicative.ofAdd ⟨GrpdArrow.mk (𝟙 v)⟩⟩
      existsUnique_id := fun f ↦ by
        refine ⟨Multiplicative.ofAdd f, ⟨add_self f, add_self f⟩, ?_⟩
        intro x ⟨hfx, hxf⟩
        rcases f with ⟨⟨⟨a, b⟩, f₁⟩⟩
        rcases x with ⟨⟨⟨c, d⟩, x₁⟩⟩
        have hd : d = b :=
          congrArg (fun u : ThinConnectedGrpd V ↦ u.toArrow.1.2)
            (hfx : (⟨GrpdArrow.mk f₁⟩ : ThinConnectedGrpd V) + ⟨GrpdArrow.mk x₁⟩ =
              ⟨GrpdArrow.mk f₁⟩)
        have hc : c = a :=
          congrArg (fun u : ThinConnectedGrpd V ↦ u.toArrow.1.1)
            (hxf : (⟨GrpdArrow.mk x₁⟩ : ThinConnectedGrpd V) + ⟨GrpdArrow.mk f₁⟩ =
              ⟨GrpdArrow.mk f₁⟩)
        subst hc hd
        have hx₁ : x₁ = f₁ := Subsingleton.elim x₁ f₁
        subst hx₁
        rfl
      exists_inv := fun f ↦
        ⟨Multiplicative.ofAdd f, Multiplicative.ofAdd f, ⟨add_self f, add_self f⟩,
          add_self f, add_self f⟩ }

/-- In $\mathcal{G}^*$, every morphism is its own local identity: $e(f) = f$. -/
@[simp, grind =]
theorem localId_eq [Nonempty V] (f : ThinConnectedGrpd V) :
    AddGeneralizedGroup.localId f = f :=
  (AddGeneralizedGroup.localId_unique (add_self f) (add_self f)).symm

/-- In $\mathcal{G}^*$, every morphism is its own additive inverse: $-f = f$. -/
@[simp, grind =]
theorem neg_eq [Nonempty V] (f : ThinConnectedGrpd V) :
    AddGeneralizedGroup.neg f = f :=
  (AddGeneralizedGroup.neg_unique (by simp) (by simp)).symm

/-- Section 2.2 (Part 1): The generalized group $\mathcal{G}^*$ is normal. -/
theorem isNormal [Nonempty V] : AddGeneralizedGroup.IsNormal (ThinConnectedGrpd V) := by
  rw [AddGeneralizedGroup.isNormal_iff]
  intro f g
  simp

end Thin

end ThinConnectedGrpd

/-! ### Section 2.2 (Part 2): Arbitrary Connected Groupoids with Coherent Arrows -/

/-- A symmetric coherent choice of morphisms $h_{ab} \in \mathcal{G}(a, b)$ in a groupoid `V`,
satisfying $h_{aa} = \mathbb{1}_a$ and $h_{ba} = h_{ab}^{-1}$. -/
structure CoherentArrows (V : Type*) [Groupoid V] where
  /-- Chosen morphism $h_{ab} : a \longrightarrow b$. -/
  arrow : ∀ a b : V, (a ⟶ b)
  /-- Diagonal normalization $h_{aa} = \mathbb{1}_a$. -/
  arrow_self : ∀ a : V, arrow a a = 𝟙 a
  /-- Symmetry $h_{ba} = h_{ab}^{-1}$. -/
  arrow_symm : ∀ a b : V, arrow b a = Groupoid.inv (arrow a b)

/-- Every nonempty connected groupoid (`[Nonempty V]` and `∀ a b, Nonempty (a ⟶ b)`) admits a
symmetric coherent family `CoherentArrows V` (constructed from a chosen basepoint $v_0$ via
$h_{ab} = p_a^{-1} \gg p_b$). -/
theorem nonempty_coherentArrows (V : Type*) [Groupoid V] [Nonempty V]
    (hconn : ∀ a b : V, Nonempty (a ⟶ b)) : Nonempty (CoherentArrows V) := by
  classical
  let v₀ : V := Classical.choice ‹Nonempty V›
  let p : ∀ a : V, (v₀ ⟶ a) := fun a ↦
    if h : a = v₀ then eqToHom h.symm else Classical.choice (hconn v₀ a)
  refine ⟨⟨fun a b ↦ Groupoid.inv (p a) ≫ p b, ?_, ?_⟩⟩
  · intro a
    simp
  · intro a b
    simp

/-- Total arrows of a connected groupoid `V` equipped with `h : CoherentArrows V`, with addition
$f + g = f \gg h_{bc} \gg g$. -/
structure CoherentConnectedGrpd {V : Type*} [Groupoid V] (h : CoherentArrows V) where
  /-- Underlying total arrow in `GrpdArrow V`. -/
  toArrow : GrpdArrow V

namespace CoherentConnectedGrpd

section Connected

variable {V : Type*} [Groupoid V] {h : CoherentArrows V}

instance instAddSemigroup : AddSemigroup (CoherentConnectedGrpd h) where
  add f g :=
    ⟨GrpdArrow.mk (f.toArrow.2 ≫ h.arrow f.toArrow.1.2 g.toArrow.1.1 ≫ g.toArrow.2)⟩
  add_assoc f g k := by
    rcases f with ⟨⟨⟨a₁, b₁⟩, f₁⟩⟩
    rcases g with ⟨⟨⟨a₂, b₂⟩, g₁⟩⟩
    rcases k with ⟨⟨⟨a₃, b₃⟩, k₁⟩⟩
    change (⟨GrpdArrow.mk ((f₁ ≫ h.arrow b₁ a₂ ≫ g₁) ≫ h.arrow b₂ a₃ ≫ k₁)⟩ :
      CoherentConnectedGrpd h) =
      ⟨GrpdArrow.mk (f₁ ≫ h.arrow b₁ a₂ ≫ (g₁ ≫ h.arrow b₂ a₃ ≫ k₁))⟩
    simp only [Category.assoc]

@[simp, grind =]
theorem add_toArrow (f g : CoherentConnectedGrpd h) :
    (f + g).toArrow =
      GrpdArrow.mk (f.toArrow.2 ≫ h.arrow f.toArrow.1.2 g.toArrow.1.1 ≫ g.toArrow.2) :=
  rfl

private lemma add_arrow_right {a b : V} (f : a ⟶ b) :
    (⟨GrpdArrow.mk f⟩ : CoherentConnectedGrpd h) + ⟨GrpdArrow.mk (h.arrow a b)⟩ =
      ⟨GrpdArrow.mk f⟩ := by
  change (⟨GrpdArrow.mk (f ≫ h.arrow b a ≫ h.arrow a b)⟩ : CoherentConnectedGrpd h) = _
  rw [h.arrow_symm a b, Groupoid.inv_comp, Category.comp_id]

private lemma arrow_add_left {a b : V} (f : a ⟶ b) :
    (⟨GrpdArrow.mk (h.arrow a b)⟩ : CoherentConnectedGrpd h) + ⟨GrpdArrow.mk f⟩ =
      ⟨GrpdArrow.mk f⟩ := by
  change (⟨GrpdArrow.mk (h.arrow a b ≫ h.arrow b a ≫ f)⟩ : CoherentConnectedGrpd h) = _
  rw [h.arrow_symm a b, ← Category.assoc, Groupoid.comp_inv, Category.id_comp]

private lemma add_inv_right {a b : V} (f : a ⟶ b) :
    (⟨GrpdArrow.mk f⟩ : CoherentConnectedGrpd h) +
        ⟨GrpdArrow.mk (h.arrow a b ≫ Groupoid.inv f ≫ h.arrow a b)⟩ =
      ⟨GrpdArrow.mk (h.arrow a b)⟩ := by
  change (⟨GrpdArrow.mk (f ≫ h.arrow b a ≫ (h.arrow a b ≫ Groupoid.inv f ≫ h.arrow a b))⟩ :
    CoherentConnectedGrpd h) = _
  rw [h.arrow_symm a b, ← Category.assoc (Groupoid.inv (h.arrow a b)), Groupoid.inv_comp,
    Category.id_comp, ← Category.assoc f, Groupoid.comp_inv, Category.id_comp]

private lemma inv_add_left {a b : V} (f : a ⟶ b) :
    (⟨GrpdArrow.mk (h.arrow a b ≫ Groupoid.inv f ≫ h.arrow a b)⟩ : CoherentConnectedGrpd h) +
        ⟨GrpdArrow.mk f⟩ =
      ⟨GrpdArrow.mk (h.arrow a b)⟩ := by
  change (⟨GrpdArrow.mk ((h.arrow a b ≫ Groupoid.inv f ≫ h.arrow a b) ≫ h.arrow b a ≫ f)⟩ :
    CoherentConnectedGrpd h) = _
  rw [h.arrow_symm a b, Category.assoc (h.arrow a b), Category.assoc (Groupoid.inv f),
    ← Category.assoc (h.arrow a b) (Groupoid.inv (h.arrow a b)), Groupoid.comp_inv,
    Category.id_comp, Groupoid.inv_comp, Category.comp_id]

/-- Section 2.2 (Part 2): For any nonempty connected groupoid `V` with `h : CoherentArrows V`,
`CoherentConnectedGrpd h` is an additive generalized group. -/
instance instIsAddGeneralizedGroup [Nonempty V] :
    IsAddGeneralizedGroup (CoherentConnectedGrpd h) where
  toIsGeneralizedGroup :=
    { nonempty' :=
        let ⟨v⟩ := ‹Nonempty V›
        ⟨Multiplicative.ofAdd ⟨GrpdArrow.mk (𝟙 v)⟩⟩
      existsUnique_id := fun f ↦ by
        rcases f with ⟨⟨⟨a, b⟩, f₁⟩⟩
        refine ⟨Multiplicative.ofAdd ⟨GrpdArrow.mk (h.arrow a b)⟩,
          ⟨add_arrow_right f₁, arrow_add_left f₁⟩, ?_⟩
        intro x ⟨hfx, hxf⟩
        rcases x with ⟨⟨⟨c, d⟩, x₁⟩⟩
        have hd : d = b :=
          congrArg (fun u : CoherentConnectedGrpd h ↦ u.toArrow.1.2)
            (hfx : (⟨GrpdArrow.mk f₁⟩ : CoherentConnectedGrpd h) + ⟨GrpdArrow.mk x₁⟩ =
              ⟨GrpdArrow.mk f₁⟩)
        have hc : c = a :=
          congrArg (fun u : CoherentConnectedGrpd h ↦ u.toArrow.1.1)
            (hxf : (⟨GrpdArrow.mk x₁⟩ : CoherentConnectedGrpd h) + ⟨GrpdArrow.mk f₁⟩ =
              ⟨GrpdArrow.mk f₁⟩)
        subst c d
        have hfx' : (⟨GrpdArrow.mk (f₁ ≫ h.arrow b a ≫ x₁)⟩ : CoherentConnectedGrpd h) =
            ⟨GrpdArrow.mk f₁⟩ := hfx
        have hm : f₁ ≫ h.arrow b a ≫ x₁ = f₁ :=
          eq_of_heq (Sigma.ext_iff.mp (congrArg CoherentConnectedGrpd.toArrow hfx')).2
        have hx₁ : x₁ = h.arrow a b := by
          calc
            x₁ = 𝟙 a ≫ x₁ := (Category.id_comp x₁).symm
            _ = (h.arrow a b ≫ h.arrow b a) ≫ x₁ := by
              rw [h.arrow_symm a b, Groupoid.comp_inv]
            _ = h.arrow a b ≫ (Groupoid.inv f₁ ≫ f₁) ≫ h.arrow b a ≫ x₁ := by
              rw [Groupoid.inv_comp, Category.id_comp, Category.assoc]
            _ = h.arrow a b ≫ Groupoid.inv f₁ ≫ (f₁ ≫ h.arrow b a ≫ x₁) := by
              simp only [Category.assoc]
            _ = h.arrow a b ≫ Groupoid.inv f₁ ≫ f₁ := by rw [hm]
            _ = h.arrow a b := by rw [Groupoid.inv_comp, Category.comp_id]
        subst hx₁
        rfl
      exists_inv := fun f ↦ by
        rcases f with ⟨⟨⟨a, b⟩, f₁⟩⟩
        refine ⟨Multiplicative.ofAdd ⟨GrpdArrow.mk (h.arrow a b ≫ Groupoid.inv f₁ ≫ h.arrow a b)⟩,
          Multiplicative.ofAdd ⟨GrpdArrow.mk (h.arrow a b)⟩,
          ⟨add_arrow_right f₁, arrow_add_left f₁⟩,
          add_inv_right f₁, inv_add_left f₁⟩ }

/-- Local identity formula $e(f) = h_{ab}$ for $f : a \longrightarrow b$. -/
@[simp, grind =]
theorem localId_mk [Nonempty V] {a b : V} (f : a ⟶ b) :
    AddGeneralizedGroup.localId (⟨GrpdArrow.mk f⟩ : CoherentConnectedGrpd h) =
      ⟨GrpdArrow.mk (h.arrow a b)⟩ :=
  (AddGeneralizedGroup.localId_unique (add_arrow_right f) (arrow_add_left f)).symm

/-- Local inverse formula $-f = h_{ab} \gg f^{-1} \gg h_{ab}$ for $f : a \longrightarrow b$. -/
@[simp, grind =]
theorem neg_mk [Nonempty V] {a b : V} (f : a ⟶ b) :
    AddGeneralizedGroup.neg (⟨GrpdArrow.mk f⟩ : CoherentConnectedGrpd h) =
      ⟨GrpdArrow.mk (h.arrow a b ≫ Groupoid.inv f ≫ h.arrow a b)⟩ :=
  (AddGeneralizedGroup.neg_unique
    (by rw [localId_mk]; exact add_inv_right f)
    (by rw [localId_mk]; exact inv_add_left f)).symm

end Connected

end CoherentConnectedGrpd

/-! ### Section 2.2: Example 7 — Generalized Ring on $S \times S$ and $\mathbb{R}^2$ -/

/-- Example 7: For any semigroup `S`, `RectBandRing S := S × S` carries addition
$(a, b) + (c, d) = (a, d)$ and componentwise multiplication $(a, b)(c, d) = (ac, bd)$. -/
@[ext]
structure RectBandRing (S : Type*) where
  /-- First coordinate. -/
  fst : S
  /-- Second coordinate. -/
  snd : S

namespace RectBandRing

section Ops

variable {S : Type*} [Semigroup S]

instance instAddSemigroup : AddSemigroup (RectBandRing S) where
  add x y := ⟨x.fst, y.snd⟩
  add_assoc _ _ _ := rfl

instance instSemigroup : Semigroup (RectBandRing S) where
  mul x y := ⟨x.fst * y.fst, x.snd * y.snd⟩
  mul_assoc x y z := by
    ext
    · exact mul_assoc x.fst y.fst z.fst
    · exact mul_assoc x.snd y.snd z.snd

instance instDistrib : Distrib (RectBandRing S) where
  left_distrib _ _ _ := rfl
  right_distrib _ _ _ := rfl

end Ops

/-- Example 7: For any nonempty semigroup `S` (in particular $S = \mathbb{R}$), `RectBandRing S`
is a generalized ring. -/
instance instGeneralizedRing {S : Type*} [Semigroup S] [Nonempty S] :
    GeneralizedRing (RectBandRing S) where
  isAddGeneralizedGroup :=
    IsAddGeneralizedGroup.ofMultiplicative
      { nonempty' :=
          let ⟨s⟩ := ‹Nonempty S›
          ⟨Multiplicative.ofAdd ⟨s, s⟩⟩
        existsUnique_id := fun x ↦
          ⟨Multiplicative.ofAdd x, ⟨rfl, rfl⟩, fun e ⟨hxe, hex⟩ ↦ by
            have hxe' : (⟨(Multiplicative.toAdd x).fst, (Multiplicative.toAdd e).snd⟩ :
                RectBandRing S) = Multiplicative.toAdd x := hxe
            have hex' : (⟨(Multiplicative.toAdd e).fst, (Multiplicative.toAdd x).snd⟩ :
                RectBandRing S) = Multiplicative.toAdd x := hex
            have hc := congrArg RectBandRing.fst hex'
            have hd := congrArg RectBandRing.snd hxe'
            ext
            · exact hc
            · exact hd⟩
        exists_inv := fun x ↦
          ⟨Multiplicative.ofAdd x, Multiplicative.ofAdd x, ⟨rfl, rfl⟩, rfl, rfl⟩ }

/-- Example 7 instantiated at $\mathbb{R}^2$: `RectBandRing ℝ` is a generalized ring. -/
example : GeneralizedRing (RectBandRing ℝ) :=
  inferInstance

end RectBandRing

end Papers.arxiv_2010_05756
