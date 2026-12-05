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
# Directed Limits and Colimits (Bilimits) of `V`-DCPOs

This module formalizes Section 5.1 (and the local-smallness criterion for `D_∞` from Section 6.4)
of Tom de Jong and Martín Hötzel Escardó, *Domain Theory in Constructive and Predicative Univalent
Foundations* (`arXiv:2008.01422v4`):

- Deflations (`IsDeflation`) and embedding-projection pairs (`EPPair`), together with identity,
  composition, extensionality, and uniqueness of each component from the other.
- Directed preorders (`DirectedPreorder`) and directed embedding-projection systems
  (`DirectedEPSystem`).
- The predicative bilimit dcpo `D_∞` (`DInftyElem`, `DInftyLe`, `dInftyDCPO`) with pointwise
  order and pointwise directed suprema.
- The canonical projections `π_{i, ∞}` (`piInfty`) and embeddings `ε_{i, ∞}` (`epsInfty`), built
  constructively via weakly constant maps factoring through `Trunc` (`rhoMap`).
- Verification that `(ε_{i, ∞}, π_{i, ∞})` is an embedding-projection pair (`epInfty`), the
  cone/cocone commutation laws (`pi_comm_infty`, `eps_comm_infty`), and the approximation formula
  `σ = ⊔_i ε_{i, ∞}(σ_i)` (`dInfty_eq_sup_epsInfty`).
- The universe-polymorphic universal properties of `D_∞` as both the limit (`dInfty_isLimit`)
  and the colimit (`dInfty_isColimit`) of the system in the category of `V`-dcpos and Scott
  continuous maps.
- Local smallness (`dInfty_isLocallySmall`) and pointedness (`dInftyDCPO_isPointed`) criteria for
  `D_∞`.

All theorems and lemmas in this module are proved constructively under standard Lean axioms
without `Classical.choice` (`@[constructive_zf]`) and without `TypePropExt`.

## Main declarations

* `IsDeflation`, `EPPair`, `EPPair.id`, `EPPair.comp`, `EPPair.ext`, `EPPair.ext_emb`,
  `EPPair.ext_proj`: deflations and embedding-projection pairs.
* `DirectedPreorder`, `DirectedEPSystem`: directed index preorders and e-p diagrams.
* `DInftyElem`, `DInftyLe`, `dInftyPoset`, `dInftyDCPO`, `dInftyDCPO_sup_coord`: the bilimit
  `V`-dcpo `D_∞`.
* `piInfty`, `rhoMap`, `rhoMap_eq`, `epsInfty`, `epInfty`: canonical projections, transition
  maps, embeddings, and limiting e-p pairs.
* `pi_comm_infty`, `eps_comm_infty`, `dInfty_eq_sup_epsInfty`: diagram commutation and
  directed approximation of elements of `D_∞`.
* `limitMediator`, `dInfty_isLimit`, `colimitMediator`, `dInfty_isColimit`: universal limit
  and colimit properties across arbitrary target universes `u'`, `t'`.
* `dInfty_isLocallySmall`, `dInftyDCPO_isPointed`: preservation of local smallness and
  pointedness.

## Source correspondence

`arxiv.tex` (`arXiv:2008.01422v4`):
- Section 5.1 (lines 861–1046): `IsDeflation`, `EPPair`,
  `DirectedPreorder`, `DirectedEPSystem`, `dInftyDCPO` (Construction 30), `piInfty`
  (Construction 32), `rhoMap`, `epsInfty` (Construction 33), `epInfty`,
  `pi_comm_infty`, `eps_comm_infty`, `dInfty_isLimit` (Theorem 36), `dInfty_isColimit`
  (Theorem 37), `dInfty_eq_sup_epsInfty`.
- Section 6.4 (lines 1954–1958, Lemma 80): `dInfty_isLocallySmall`.

## Formalization notes

In `arxiv.tex` line 955 (Construction 33), a minor typographical slip writes
`π_{i,j}(ε_{i,k}(x))` for `κ_x(k, l_i, l_j)` where the domain/codomain types uniquely dictate
`π_{j,k}(ε_{i,k}(x))`; `rhoMap` formalizes the well-typed formula.
-/

public section

namespace Papers.arxiv_2008_01422

universe u u' u'' v w w' t t' t''

/-! ### Deflations and embedding-projection pairs -/

/-- An endofunction `f : D → D` on a dcpo is a *deflation* if `f x ≤ x` for all `x : D`. -/
structure IsDeflation {D : DCPO.{v, u, t}} (f : D.carrier → D.carrier) : Type (max u t) where
  /-- Every point lies above its image under `f`. -/
  defl : ∀ x : D.carrier, D.le (f x) x

/-- Being a deflation is a subsingleton. -/
instance instSubsingletonIsDeflation {D : DCPO.{v, u, t}} (f : D.carrier → D.carrier) :
    Subsingleton (IsDeflation f) :=
  ⟨fun ⟨h₁⟩ ⟨h₂⟩ ↦ congrArg IsDeflation.mk (funext fun x ↦ Subsingleton.elim (h₁ x) (h₂ x))⟩

/-- An *embedding-projection pair* from `D` to `E` consists of continuous maps `emb : D → E` and
`proj : E → D` such that `emb` is a section of `proj` and `emb ∘ proj` is a deflation. -/
structure EPPair (D : DCPO.{v, u, t}) (E : DCPO.{v, u', t'}) :
    Type (max (v + 1) u t u' t') where
  /-- The embedding map `ε : D → E`. -/
  emb : ContinuousHom D E
  /-- The projection map `π : E → D`. -/
  proj : ContinuousHom E D
  /-- `emb` is a section of `proj`: `π (ε x) = x`. -/
  section_eq : ∀ x : D.carrier, proj.toFun (emb.toFun x) = x
  /-- `ε ∘ π` is a deflation: `ε (π y) ≤ y`. -/
  defl : IsDeflation (fun y : E.carrier ↦ emb.toFun (proj.toFun y))

/-- Extensionality for embedding-projection pairs. -/
@[ext, constructive_zf]
theorem EPPair.ext {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}} {p q : EPPair D E}
    (he : ∀ x : D.carrier, p.emb.toFun x = q.emb.toFun x)
    (hp : ∀ y : E.carrier, p.proj.toFun y = q.proj.toFun y) : p = q := by
  cases p with | mk e₁ p₁ s₁ d₁ =>
  cases q with | mk e₂ p₂ s₂ d₂ =>
  have h₁ : e₁ = e₂ := ContinuousHom.ext he
  have h₂ : p₁ = p₂ := ContinuousHom.ext hp
  cases h₁
  cases h₂
  have hd : d₁ = d₂ := Subsingleton.elim d₁ d₂
  cases hd
  rfl

/-- The embedding component of an embedding-projection pair uniquely determines the projection. -/
@[constructive_zf]
theorem EPPair.ext_emb {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}} {p q : EPPair D E}
    (he : ∀ x : D.carrier, p.emb.toFun x = q.emb.toFun x) : p = q := by
  refine EPPair.ext he fun y ↦ D.le_antisymm ?_ ?_
  · have h₁ : D.le (q.proj.toFun (p.emb.toFun (p.proj.toFun y))) (q.proj.toFun y) :=
      q.proj.mono.mono (p.defl.defl y)
    rw [he (p.proj.toFun y), q.section_eq] at h₁
    exact h₁
  · have h₂ : D.le (p.proj.toFun (q.emb.toFun (q.proj.toFun y))) (p.proj.toFun y) :=
      p.proj.mono.mono (q.defl.defl y)
    rw [← he (q.proj.toFun y), p.section_eq] at h₂
    exact h₂

/-- The projection component of an embedding-projection pair uniquely determines the embedding. -/
@[constructive_zf]
theorem EPPair.ext_proj {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}} {p q : EPPair D E}
    (hp : ∀ y : E.carrier, p.proj.toFun y = q.proj.toFun y) : p = q := by
  refine EPPair.ext (fun x ↦ E.le_antisymm ?_ ?_) hp
  · have h₁ : E.le (p.emb.toFun (p.proj.toFun (q.emb.toFun x))) (q.emb.toFun x) :=
      p.defl.defl (q.emb.toFun x)
    rw [hp (q.emb.toFun x), q.section_eq] at h₁
    exact h₁
  · have h₂ : E.le (q.emb.toFun (q.proj.toFun (p.emb.toFun x))) (p.emb.toFun x) :=
      q.defl.defl (p.emb.toFun x)
    rw [← hp (p.emb.toFun x), p.section_eq] at h₂
    exact h₂

/-- The embedding of an e-p pair reflects the order. -/
def EPPair.le_of_emb_le {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}} (p : EPPair D E)
    {x y : D.carrier} (h : E.le (p.emb.toFun x) (p.emb.toFun y)) : D.le x y := by
  have h' : D.le (p.proj.toFun (p.emb.toFun x)) (p.proj.toFun (p.emb.toFun y)) :=
    p.proj.mono.mono h
  rw [p.section_eq x, p.section_eq y] at h'
  exact h'

/-- The embedding of an e-p pair is injective. -/
@[constructive_zf]
theorem EPPair.emb_injective {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}} (p : EPPair D E)
    {x y : D.carrier} (h : p.emb.toFun x = p.emb.toFun y) : x = y := by
  have h' := congrArg p.proj.toFun h
  rw [p.section_eq x, p.section_eq y] at h'
  exact h'

/-- The identity embedding-projection pair on a dcpo `D`. -/
def EPPair.id (D : DCPO.{v, u, t}) : EPPair D D where
  emb := ContinuousHom.id D
  proj := ContinuousHom.id D
  section_eq x := by simp only [ContinuousHom.id_apply]
  defl := ⟨fun x ↦ by simp only [ContinuousHom.id_apply]; exact D.le_refl x⟩

/-- Embedding component of `EPPair.id`. -/
@[constructive_zf]
theorem EPPair.id_emb (D : DCPO.{v, u, t}) : (EPPair.id D).emb = ContinuousHom.id D := by
  rfl

/-- Projection component of `EPPair.id`. -/
@[constructive_zf]
theorem EPPair.id_proj (D : DCPO.{v, u, t}) : (EPPair.id D).proj = ContinuousHom.id D := by
  rfl

/-- Action of the identity embedding on elements. -/
@[simp, constructive_zf]
theorem EPPair.id_emb_apply (D : DCPO.{v, u, t}) (x : D.carrier) :
    (EPPair.id D).emb.toFun x = x := by
  rw [EPPair.id_emb, ContinuousHom.id_apply]

/-- Action of the identity projection on elements. -/
@[simp, constructive_zf]
theorem EPPair.id_proj_apply (D : DCPO.{v, u, t}) (x : D.carrier) :
    (EPPair.id D).proj.toFun x = x := by
  rw [EPPair.id_proj, ContinuousHom.id_apply]

/-- Composition of embedding-projection pairs across arbitrary universes. -/
def EPPair.comp {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}} {F : DCPO.{v, u'', t''}}
    (p₂ : EPPair E F) (p₁ : EPPair D E) : EPPair D F where
  emb := p₂.emb.comp p₁.emb
  proj := p₁.proj.comp p₂.proj
  section_eq x := by
    simp only [ContinuousHom.comp_apply]
    rw [p₂.section_eq, p₁.section_eq]
  defl :=
    ⟨fun z ↦ by
      simp only [ContinuousHom.comp_apply]
      exact F.le_trans
        (p₂.emb.mono.mono (p₁.defl.defl (p₂.proj.toFun z)))
        (p₂.defl.defl z)⟩

/-- Embedding component of a composite e-p pair. -/
@[constructive_zf]
theorem EPPair.comp_emb {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}} {F : DCPO.{v, u'', t''}}
    (p₂ : EPPair E F) (p₁ : EPPair D E) : (p₂.comp p₁).emb = p₂.emb.comp p₁.emb := by
  rfl

/-- Projection component of a composite e-p pair. -/
@[constructive_zf]
theorem EPPair.comp_proj {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}} {F : DCPO.{v, u'', t''}}
    (p₂ : EPPair E F) (p₁ : EPPair D E) : (p₂.comp p₁).proj = p₁.proj.comp p₂.proj := by
  rfl

/-- Action of the composite embedding on elements. -/
@[simp, constructive_zf]
theorem EPPair.comp_emb_apply {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}} {F : DCPO.{v, u'', t''}}
    (p₂ : EPPair E F) (p₁ : EPPair D E) (x : D.carrier) :
    (p₂.comp p₁).emb.toFun x = p₂.emb.toFun (p₁.emb.toFun x) := by
  rw [EPPair.comp_emb, ContinuousHom.comp_apply]

/-- Action of the composite projection on elements. -/
@[simp, constructive_zf]
theorem EPPair.comp_proj_apply {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}}
    {F : DCPO.{v, u'', t''}} (p₂ : EPPair E F) (p₁ : EPPair D E) (z : F.carrier) :
    (p₂.comp p₁).proj.toFun z = p₁.proj.toFun (p₂.proj.toFun z) := by
  rw [EPPair.comp_proj, ContinuousHom.comp_apply]

/-! ### Directed preorders and directed embedding-projection systems -/

/-- A directed preorder `(I, ≤)` with carrier in `Type a` and proposition-valued relation in
`Type b`. -/
structure DirectedPreorder.{a, b} : Type (max (a + 1) (b + 1)) where
  /-- The underlying index type. -/
  carrier : Type a
  /-- The proposition-valued preorder relation. -/
  le : carrier → carrier → Type b
  /-- The preorder relation is proposition-valued (subsingleton). -/
  le_isProp : ∀ i j : carrier, Subsingleton (le i j)
  /-- Reflexivity of the preorder. -/
  le_refl : ∀ i : carrier, le i i
  /-- Transitivity of the preorder. -/
  le_trans : ∀ {i j k : carrier}, le i j → le j k → le i k
  /-- The index type is propositionally inhabited. -/
  inhabited : Trunc carrier
  /-- Every pair of indices has a truncated common upper bound. -/
  dir : ∀ i j : carrier, Trunc (Σ k : carrier, le i k × le j k)

/-- Order values in a `DirectedPreorder` are subsingletons. -/
instance instSubsingletonDirectedPreorderLe (I : DirectedPreorder.{v, w}) (i j : I.carrier) :
    Subsingleton (I.le i j) :=
  I.le_isProp i j

/-- A directed diagram of `V`-dcpos and embedding-projection pairs indexed by a directed preorder
`idx`. -/
structure DirectedEPSystem.{c, a, b, d} : Type (max (c + 1) (a + 1) (b + 1) (d + 1)) where
  /-- The indexing directed preorder. -/
  idx : DirectedPreorder.{c, d}
  /-- The family of `V`-dcpos indexed by `idx.carrier`. -/
  obj : idx.carrier → DCPO.{c, a, b}
  /-- Transition embedding-projection pairs for `i ≤ j`. -/
  ep : ∀ {i j : idx.carrier}, idx.le i j → EPPair (obj i) (obj j)
  /-- Reflexive transition embeddings act as the identity. -/
  ep_refl_emb : ∀ (i : idx.carrier) (x : (obj i).carrier),
    (ep (idx.le_refl i)).emb.toFun x = x
  /-- Reflexive transition projections act as the identity. -/
  ep_refl_proj : ∀ (i : idx.carrier) (x : (obj i).carrier),
    (ep (idx.le_refl i)).proj.toFun x = x
  /-- Transition embeddings are functorial with respect to transitivity. -/
  ep_trans_emb : ∀ {i j k : idx.carrier} (hij : idx.le i j) (hjk : idx.le j k)
    (x : (obj i).carrier),
    (ep (idx.le_trans hij hjk)).emb.toFun x =
      (ep hjk).emb.toFun ((ep hij).emb.toFun x)
  /-- Transition projections are contravariantly functorial with respect to transitivity. -/
  ep_trans_proj : ∀ {i j k : idx.carrier} (hij : idx.le i j) (hjk : idx.le j k)
    (x : (obj k).carrier),
    (ep (idx.le_trans hij hjk)).proj.toFun x =
      (ep hij).proj.toFun ((ep hjk).proj.toFun x)

/-- Transition e-p pairs depend irrelevantly on the order witness. -/
@[constructive_zf]
theorem DirectedEPSystem.ep_irrel (S : DirectedEPSystem.{v, u, t, w}) {i j : S.idx.carrier}
    (h₁ h₂ : S.idx.le i j) : S.ep h₁ = S.ep h₂ :=
  congrArg S.ep (Subsingleton.elim h₁ h₂)

/-- Any reflexive transition embedding acts as the identity. -/
@[constructive_zf]
theorem DirectedEPSystem.ep_refl_emb_any (S : DirectedEPSystem.{v, u, t, w}) (i : S.idx.carrier)
    (h : S.idx.le i i) (x : (S.obj i).carrier) : (S.ep h).emb.toFun x = x := by
  rw [S.ep_irrel h (S.idx.le_refl i)]
  exact S.ep_refl_emb i x

/-- Any reflexive transition projection acts as the identity. -/
@[constructive_zf]
theorem DirectedEPSystem.ep_refl_proj_any (S : DirectedEPSystem.{v, u, t, w}) (i : S.idx.carrier)
    (h : S.idx.le i i) (x : (S.obj i).carrier) : (S.ep h).proj.toFun x = x := by
  rw [S.ep_irrel h (S.idx.le_refl i)]
  exact S.ep_refl_proj i x

/-- Functoriality of transition embeddings for any witness of `i ≤ k`. -/
@[constructive_zf]
theorem DirectedEPSystem.ep_trans_emb_any (S : DirectedEPSystem.{v, u, t, w})
    {i j k : S.idx.carrier} (hij : S.idx.le i j) (hjk : S.idx.le j k) (hik : S.idx.le i k)
    (x : (S.obj i).carrier) :
    (S.ep hik).emb.toFun x = (S.ep hjk).emb.toFun ((S.ep hij).emb.toFun x) := by
  rw [S.ep_irrel hik (S.idx.le_trans hij hjk)]
  exact S.ep_trans_emb hij hjk x

/-- Contravariant functoriality of transition projections for any witness of `i ≤ k`. -/
@[constructive_zf]
theorem DirectedEPSystem.ep_trans_proj_any (S : DirectedEPSystem.{v, u, t, w})
    {i j k : S.idx.carrier} (hij : S.idx.le i j) (hjk : S.idx.le j k) (hik : S.idx.le i k)
    (x : (S.obj k).carrier) :
    (S.ep hik).proj.toFun x = (S.ep hij).proj.toFun ((S.ep hjk).proj.toFun x) := by
  rw [S.ep_irrel hik (S.idx.le_trans hij hjk)]
  exact S.ep_trans_proj hij hjk x

/-! ### Construction of the bilimit `D_∞` -/

/-- An element of the bilimit `D_∞` of a directed e-p system `S`: a compatible thread
`σ : ∀ i, D_i` satisfying `π_{i, j}(σ_j) = σ_i` whenever `i ≤ j`. -/
structure DInftyElem (S : DirectedEPSystem.{v, u, t, w}) : Type (max u v w) where
  /-- The `i`-th coordinate in `D_i`. -/
  coord : ∀ i : S.idx.carrier, (S.obj i).carrier
  /-- Compatibility with all transition projections. -/
  compat : ∀ {i j : S.idx.carrier} (h : S.idx.le i j),
    (S.ep h).proj.toFun (coord j) = coord i

/-- Extensionality for elements of `D_∞`. -/
@[ext, constructive_zf]
theorem DInftyElem.ext {S : DirectedEPSystem.{v, u, t, w}} {σ τ : DInftyElem S}
    (h : ∀ i : S.idx.carrier, σ.coord i = τ.coord i) : σ = τ := by
  cases σ with | mk c₁ h₁ =>
  cases τ with | mk c₂ h₂ =>
  have hc : c₁ = c₂ := funext h
  cases hc
  rfl

/-- Pointwise order on elements of `D_∞`. -/
structure DInftyLe (S : DirectedEPSystem.{v, u, t, w}) (σ τ : DInftyElem S) :
    Type (max v t) where
  /-- Coordinatewise inequality in each `D_i`. -/
  le_at : ∀ i : S.idx.carrier, (S.obj i).le (σ.coord i) (τ.coord i)

/-- Pointwise order on `D_∞` is a subsingleton. -/
instance instSubsingletonDInftyLe (S : DirectedEPSystem.{v, u, t, w}) (σ τ : DInftyElem S) :
    Subsingleton (DInftyLe S σ τ) :=
  ⟨fun ⟨h₁⟩ ⟨h₂⟩ ↦ congrArg DInftyLe.mk (funext fun i ↦ Subsingleton.elim (h₁ i) (h₂ i))⟩

/-- The underlying poset of `D_∞` ordered coordinatewise. -/
@[expose] def dInftyPoset (S : DirectedEPSystem.{v, u, t, w}) :
    Poset.{max u v w, max v t} where
  carrier := DInftyElem S
  le := DInftyLe S
  le_isProp := inferInstance
  le_refl σ := ⟨fun i ↦ (S.obj i).le_refl (σ.coord i)⟩
  le_antisymm h₁ h₂ := DInftyElem.ext fun i ↦ (S.obj i).le_antisymm (h₁.le_at i) (h₂.le_at i)
  le_trans h₁ h₂ := ⟨fun i ↦ (S.obj i).le_trans (h₁.le_at i) (h₂.le_at i)⟩

/-- Coordinate projection of a directed family in `D_∞` is directed in each `D_i`. -/
def isDirected_dInftyCoord (S : DirectedEPSystem.{v, u, t, w}) {A : Type w'}
    (α : A → DInftyElem S) (h : IsDirected (P := dInftyPoset S) α) (i : S.idx.carrier) :
    IsDirected (fun a : A ↦ (α a).coord i) where
  inhabited := h.inhabited
  dir a₁ a₂ := truncMap (fun ⟨a₃, h₁, h₂⟩ ↦ ⟨a₃, h₁.le_at i, h₂.le_at i⟩) (h.dir a₁ a₂)

/-- The bilimit `V`-dcpo `D_∞` of a directed embedding-projection system `S`, with coordinatewise
order and coordinatewise directed suprema. -/
@[expose] def dInftyDCPO (S : DirectedEPSystem.{v, u, t, w}) :
    DCPO.{v, max u v w, max v t} where
  toPoset := dInftyPoset S
  sup α h :=
    { coord := fun i ↦
        (S.obj i).sup (fun a ↦ (α a).coord i) (isDirected_dInftyCoord S α h i)
      compat := fun {i j} hij ↦ by
        rw [(S.ep hij).proj.continuous.map_sup (fun a ↦ (α a).coord j)
          (isDirected_dInftyCoord S α h j)]
        exact (S.obj i).sup_congr _ _ fun a ↦ (α a).compat hij }
  isSup_sup α h :=
    { isUB := ⟨fun a ↦ ⟨fun i ↦
        (S.obj i).le_sup (fun b ↦ (α b).coord i) (isDirected_dInftyCoord S α h i) a⟩⟩
      least := fun _ hτ ↦ ⟨fun i ↦
        (S.obj i).sup_le (fun b ↦ (α b).coord i) (isDirected_dInftyCoord S α h i)
          (fun a ↦ (hτ.ub a).le_at i)⟩ }

/-- Coordinate formula for directed suprema in `dInftyDCPO S`. -/
@[simp, constructive_zf]
theorem dInftyDCPO_sup_coord (S : DirectedEPSystem.{v, u, t, w}) {A : Type v}
    (α : A → (dInftyDCPO S).carrier) (h : IsDirected (P := (dInftyDCPO S).toPoset) α)
    (i : S.idx.carrier) :
    ((dInftyDCPO S).sup α h).coord i =
      (S.obj i).sup (fun a ↦ (α a).coord i) (isDirected_dInftyCoord S α h i) := by
  rfl

/-! ### Canonical projections `π_{i, ∞}` and embeddings `ε_{i, ∞}` -/

/-- Canonical projection `π_{i, ∞} : D_∞ → D_i` mapping a thread to its `i`-th coordinate. -/
def piInfty (S : DirectedEPSystem.{v, u, t, w}) (i : S.idx.carrier) :
    ContinuousHom (dInftyDCPO S) (S.obj i) where
  toFun σ := σ.coord i
  continuous := ⟨fun α h ↦
    (S.obj i).isSup_sup (fun a ↦ (α a).coord i) (isDirected_dInftyCoord S α h i)⟩

/-- Action of `piInfty` on threads. -/
@[simp, constructive_zf]
theorem piInfty_apply (S : DirectedEPSystem.{v, u, t, w}) (i : S.idx.carrier)
    (σ : (dInftyDCPO S).carrier) : (piInfty S i).toFun σ = σ.coord i := by
  rfl

/-- Auxiliary transition map `κ_x(k, l_i, l_j) = π_{j, k}(ε_{i, k}(x))` is weakly constant across
all upper bounds `k` of `i` and `j`. -/
@[constructive_zf]
private theorem rhoKappa_weaklyConst (S : DirectedEPSystem.{v, u, t, w})
    (i j : S.idx.carrier) (x : (S.obj i).carrier)
    (p₁ p₂ : Σ k : S.idx.carrier, S.idx.le i k × S.idx.le j k) :
    (S.ep p₁.2.2).proj.toFun ((S.ep p₁.2.1).emb.toFun x) =
      (S.ep p₂.2.2).proj.toFun ((S.ep p₂.2.1).emb.toFun x) := by
  rcases p₁ with ⟨k₁, li₁, lj₁⟩
  rcases p₂ with ⟨k₂, li₂, lj₂⟩
  refine trunc_ind_prop (P := fun _ ↦ _) (fun ⟨m, h₁, h₂⟩ ↦ ?_) (S.idx.dir k₁ k₂)
  have e₁ :
      (S.ep lj₁).proj.toFun ((S.ep li₁).emb.toFun x) =
        (S.ep (S.idx.le_trans lj₁ h₁)).proj.toFun
          ((S.ep (S.idx.le_trans li₁ h₁)).emb.toFun x) := by
    rw [S.ep_trans_emb li₁ h₁ x, S.ep_trans_proj lj₁ h₁, (S.ep h₁).section_eq]
  have e₂ :
      (S.ep lj₂).proj.toFun ((S.ep li₂).emb.toFun x) =
        (S.ep (S.idx.le_trans lj₂ h₂)).proj.toFun
          ((S.ep (S.idx.le_trans li₂ h₂)).emb.toFun x) := by
    rw [S.ep_trans_emb li₂ h₂ x, S.ep_trans_proj lj₂ h₂, (S.ep h₂).section_eq]
  rw [e₁, e₂,
    S.ep_irrel (S.idx.le_trans lj₁ h₁) (S.idx.le_trans lj₂ h₂),
    S.ep_irrel (S.idx.le_trans li₁ h₁) (S.idx.le_trans li₂ h₂)]

/-- Canonical transition map `ρ_{i, j} : D_i → D_j` constructed via `truncLiftWeaklyConst` from
`(k, l_i, l_j) ↦ π_{j, k}(ε_{i, k}(x))`. -/
def rhoMap (S : DirectedEPSystem.{v, u, t, w}) (i j : S.idx.carrier)
    (x : (S.obj i).carrier) : (S.obj j).carrier :=
  truncLiftWeaklyConst
    (fun p : Σ k : S.idx.carrier, S.idx.le i k × S.idx.le j k ↦
      (S.ep p.2.2).proj.toFun ((S.ep p.2.1).emb.toFun x))
    (rhoKappa_weaklyConst S i j x)
    (S.idx.dir i j)

/-- Explicit formula for `rhoMap S i j x` given any common upper bound `k` of `i` and `j`. -/
@[constructive_zf]
theorem rhoMap_eq (S : DirectedEPSystem.{v, u, t, w}) {i j k : S.idx.carrier}
    (li : S.idx.le i k) (lj : S.idx.le j k) (x : (S.obj i).carrier) :
    rhoMap S i j x = (S.ep lj).proj.toFun ((S.ep li).emb.toFun x) := by
  unfold rhoMap
  rw [Subsingleton.elim (S.idx.dir i j) (Trunc.mk ⟨k, li, lj⟩), truncLiftWeaklyConst_mk]

/-- Compatibility of `j ↦ rhoMap S i j x` with the system's projections. -/
@[constructive_zf]
theorem rhoMap_compat (S : DirectedEPSystem.{v, u, t, w}) (i : S.idx.carrier)
    (x : (S.obj i).carrier) {j₁ j₂ : S.idx.carrier} (h : S.idx.le j₁ j₂) :
    (S.ep h).proj.toFun (rhoMap S i j₂ x) = rhoMap S i j₁ x := by
  refine trunc_ind_prop (P := fun _ ↦ _) (fun ⟨k, li, lj₂⟩ ↦ ?_) (S.idx.dir i j₂)
  rw [rhoMap_eq S li lj₂ x, rhoMap_eq S li (S.idx.le_trans h lj₂) x, S.ep_trans_proj h lj₂]

/-- Each transition map `rhoMap S i j : D_i → D_j` is Scott continuous. -/
def rhoMap_continuous (S : DirectedEPSystem.{v, u, t, w}) (i j : S.idx.carrier) :
    IsContinuous (rhoMap S i j) :=
  truncRecSubsingleton (S.idx.dir i j) fun ⟨_, li, lj⟩ ↦ by
    have hfun : rhoMap S i j = ((S.ep lj).proj.comp (S.ep li).emb).toFun :=
      funext fun x ↦ (rhoMap_eq S li lj x).trans (ContinuousHom.comp_apply _ _ x).symm
    exact hfun.symm ▸ ((S.ep lj).proj.comp (S.ep li).emb).continuous

/-- Canonical embedding `ε_{i, ∞} : D_i → D_∞` mapping `x` to `j ↦ ρ_{i, j}(x)`. -/
def epsInfty (S : DirectedEPSystem.{v, u, t, w}) (i : S.idx.carrier) :
    ContinuousHom (S.obj i) (dInftyDCPO S) where
  toFun x := ⟨fun j ↦ rhoMap S i j x, fun h ↦ rhoMap_compat S i x h⟩
  continuous :=
    ⟨fun α h ↦
      { isUB := ⟨fun a ↦ ⟨fun j ↦ ((rhoMap_continuous S i j).preservesSup α h).isUB.ub a⟩⟩
        least := fun τ hτ ↦ ⟨fun j ↦
          ((rhoMap_continuous S i j).preservesSup α h).least (τ.coord j)
            ⟨fun a ↦ (hτ.ub a).le_at j⟩⟩ }⟩

/-- Coordinate formula for `epsInfty S i`. -/
@[simp, constructive_zf]
theorem epsInfty_coord (S : DirectedEPSystem.{v, u, t, w}) (i j : S.idx.carrier)
    (x : (S.obj i).carrier) : ((epsInfty S i).toFun x).coord j = rhoMap S i j x := by
  rfl

/-- When `i ≤ j`, the `j`-th coordinate of `ε_{i, ∞}(x)` is `ε_{i, j}(x)`. -/
@[constructive_zf]
theorem epsInfty_coord_of_le (S : DirectedEPSystem.{v, u, t, w}) {i j : S.idx.carrier}
    (h : S.idx.le i j) (x : (S.obj i).carrier) :
    ((epsInfty S i).toFun x).coord j = (S.ep h).emb.toFun x := by
  rw [epsInfty_coord, rhoMap_eq S h (S.idx.le_refl j) x, S.ep_refl_proj]

/-- When `j ≤ i`, the `j`-th coordinate of `ε_{i, ∞}(x)` is `π_{j, i}(x)`. -/
@[constructive_zf]
theorem epsInfty_coord_of_ge (S : DirectedEPSystem.{v, u, t, w}) {i j : S.idx.carrier}
    (h : S.idx.le j i) (x : (S.obj i).carrier) :
    ((epsInfty S i).toFun x).coord j = (S.ep h).proj.toFun x := by
  rw [epsInfty_coord, rhoMap_eq S (S.idx.le_refl i) h x, S.ep_refl_emb]

/-- The `i`-th coordinate of `ε_{i, ∞}(x)` is `x`. -/
@[constructive_zf]
theorem epsInfty_coord_self (S : DirectedEPSystem.{v, u, t, w}) (i : S.idx.carrier)
    (x : (S.obj i).carrier) : ((epsInfty S i).toFun x).coord i = x := by
  rw [epsInfty_coord_of_le S (S.idx.le_refl i) x, S.ep_refl_emb]

/-! ### Limiting e-p pairs, commutation laws, and directed approximation in `D_∞` -/

/-- For every index `i`, `(ε_{i, ∞}, π_{i, ∞})` is an embedding-projection pair from `D_i` to
`D_∞`. -/
def epInfty (S : DirectedEPSystem.{v, u, t, w}) (i : S.idx.carrier) :
    EPPair (S.obj i) (dInftyDCPO S) where
  emb := epsInfty S i
  proj := piInfty S i
  section_eq x := epsInfty_coord_self S i x
  defl :=
    ⟨fun σ ↦ ⟨fun j ↦
      truncRecSubsingleton (S.idx.dir i j) fun ⟨k, li, lj⟩ ↦ by
        change (S.obj j).le (rhoMap S i j (σ.coord i)) (σ.coord j)
        rw [rhoMap_eq S li lj (σ.coord i), ← σ.compat li, ← σ.compat lj]
        exact (S.ep lj).proj.mono.mono ((S.ep li).defl.defl (σ.coord k))⟩⟩

/-- Embedding component of `epInfty`. -/
@[simp, constructive_zf]
theorem epInfty_emb (S : DirectedEPSystem.{v, u, t, w}) (i : S.idx.carrier) :
    (epInfty S i).emb = epsInfty S i := by
  rfl

/-- Projection component of `epInfty`. -/
@[simp, constructive_zf]
theorem epInfty_proj (S : DirectedEPSystem.{v, u, t, w}) (i : S.idx.carrier) :
    (epInfty S i).proj = piInfty S i := by
  rfl

/-- Projection cone commutation: `π_{i, j} ∘ π_{j, ∞} = π_{i, ∞}` whenever `i ≤ j`. -/
@[constructive_zf]
theorem pi_comm_infty (S : DirectedEPSystem.{v, u, t, w}) {i j : S.idx.carrier}
    (h : S.idx.le i j) (σ : (dInftyDCPO S).carrier) :
    (S.ep h).proj.toFun ((piInfty S j).toFun σ) = (piInfty S i).toFun σ :=
  σ.compat h

/-- Embedding cocone commutation: `ε_{j, ∞} ∘ ε_{i, j} = ε_{i, ∞}` whenever `i ≤ j`. -/
@[constructive_zf]
theorem eps_comm_infty (S : DirectedEPSystem.{v, u, t, w}) {i j : S.idx.carrier}
    (h : S.idx.le i j) (x : (S.obj i).carrier) :
    (epsInfty S j).toFun ((S.ep h).emb.toFun x) = (epsInfty S i).toFun x := by
  refine DInftyElem.ext fun r ↦ ?_
  refine trunc_ind_prop (P := fun _ ↦ _) (fun ⟨k, lj, lr⟩ ↦ ?_) (S.idx.dir j r)
  simp only [epsInfty_coord]
  rw [rhoMap_eq S lj lr ((S.ep h).emb.toFun x),
    rhoMap_eq S (S.idx.le_trans h lj) lr x,
    S.ep_trans_emb h lj x]

/-- Monotonicity of the approximating family `i ↦ ε_{i, ∞}(σ_i)` along the index preorder. -/
def epsInfty_coord_mono (S : DirectedEPSystem.{v, u, t, w}) (σ : DInftyElem S)
    {i j : S.idx.carrier} (h : S.idx.le i j) :
    DInftyLe S ((epsInfty S i).toFun (σ.coord i)) ((epsInfty S j).toFun (σ.coord j)) := by
  rw [← eps_comm_infty S h (σ.coord i), ← σ.compat h]
  exact (epsInfty S j).mono.mono ((S.ep h).defl.defl (σ.coord j))

/-- For every `σ : D_∞`, the family `i ↦ ε_{i, ∞}(σ_i)` is directed in `D_∞`. -/
def isDirected_epsInfty_coord (S : DirectedEPSystem.{v, u, t, w}) (σ : DInftyElem S) :
    IsDirected (P := (dInftyDCPO S).toPoset) (fun i ↦ (epsInfty S i).toFun (σ.coord i)) where
  inhabited := S.idx.inhabited
  dir i j := truncMap
    (fun ⟨k, hi, hj⟩ ↦ ⟨k, epsInfty_coord_mono S σ hi, epsInfty_coord_mono S σ hj⟩)
    (S.idx.dir i j)

/-- Every `σ : D_∞` is the supremum of the directed family `i ↦ ε_{i, ∞}(σ_i)`. -/
def dInfty_isSup_epsInfty (S : DirectedEPSystem.{v, u, t, w}) (σ : DInftyElem S) :
    IsSup (P := (dInftyDCPO S).toPoset) (fun i ↦ (epsInfty S i).toFun (σ.coord i)) σ where
  isUB := ⟨fun i ↦ (epInfty S i).defl.defl σ⟩
  least _ hτ :=
    ⟨fun j ↦ (epsInfty_coord_self S j (σ.coord j)) ▸ (hτ.ub j).le_at j⟩

/-- Every element `σ : D_∞` equals the directed supremum `⊔_i ε_{i, ∞}(σ_i)`. -/
@[constructive_zf]
theorem dInfty_eq_sup_epsInfty (S : DirectedEPSystem.{v, u, t, w}) (σ : DInftyElem S) :
    (dInftyDCPO S).sup (fun i ↦ (epsInfty S i).toFun (σ.coord i))
      (isDirected_epsInfty_coord S σ) = σ :=
  (dInftyDCPO S).sup_eq_of_isSup (isDirected_epsInfty_coord S σ) (dInfty_isSup_epsInfty S σ)

/-! ### Universal property of `D_∞` as a limit -/

/-- Mediating continuous map `f_∞ : E → D_∞` induced by a compatible projection cone
`f_i : E → D_i`, for a dcpo `E` in arbitrary universes `u'`, `t'`. -/
def limitMediator (S : DirectedEPSystem.{v, u, t, w}) (E : DCPO.{v, u', t'})
    (f : ∀ i : S.idx.carrier, ContinuousHom E (S.obj i))
    (hf : ∀ {i j : S.idx.carrier} (h : S.idx.le i j) (y : E.carrier),
      (S.ep h).proj.toFun ((f j).toFun y) = (f i).toFun y) :
    ContinuousHom E (dInftyDCPO S) where
  toFun y := ⟨fun i ↦ (f i).toFun y, fun h ↦ hf h y⟩
  continuous :=
    ⟨fun α hα ↦
      { isUB := ⟨fun a ↦ ⟨fun i ↦ ((f i).continuous.preservesSup α hα).isUB.ub a⟩⟩
        least := fun τ hτ ↦ ⟨fun i ↦
          ((f i).continuous.preservesSup α hα).least (τ.coord i)
            ⟨fun a ↦ (hτ.ub a).le_at i⟩⟩ }⟩

/-- Coordinate formula for `limitMediator`. -/
@[simp, constructive_zf]
theorem limitMediator_coord (S : DirectedEPSystem.{v, u, t, w}) (E : DCPO.{v, u', t'})
    (f : ∀ i : S.idx.carrier, ContinuousHom E (S.obj i))
    (hf : ∀ {i j : S.idx.carrier} (h : S.idx.le i j) (y : E.carrier),
      (S.ep h).proj.toFun ((f j).toFun y) = (f i).toFun y)
    (y : E.carrier) (i : S.idx.carrier) :
    ((limitMediator S E f hf).toFun y).coord i = (f i).toFun y := by
  rfl

/-- `limitMediator` commutes with every limiting projection `π_{i, ∞}`. -/
@[constructive_zf]
theorem limitMediator_comm (S : DirectedEPSystem.{v, u, t, w}) (E : DCPO.{v, u', t'})
    (f : ∀ i : S.idx.carrier, ContinuousHom E (S.obj i))
    (hf : ∀ {i j : S.idx.carrier} (h : S.idx.le i j) (y : E.carrier),
      (S.ep h).proj.toFun ((f j).toFun y) = (f i).toFun y)
    (i : S.idx.carrier) (y : E.carrier) :
    (piInfty S i).toFun ((limitMediator S E f hf).toFun y) = (f i).toFun y := by
  rfl

/-- `D_∞` with the projections `(π_{i, ∞})_{i : I}` is the limit of the projection diagram in the
category of `V`-dcpos and Scott continuous maps, across arbitrary universes `u'`, `t'`. -/
@[constructive_zf]
theorem dInfty_isLimit (S : DirectedEPSystem.{v, u, t, w}) (E : DCPO.{v, u', t'})
    (f : ∀ i : S.idx.carrier, ContinuousHom E (S.obj i))
    (hf : ∀ {i j : S.idx.carrier} (h : S.idx.le i j) (y : E.carrier),
      (S.ep h).proj.toFun ((f j).toFun y) = (f i).toFun y) :
    ∃! f_inf : ContinuousHom E (dInftyDCPO S),
      ∀ (i : S.idx.carrier) (y : E.carrier),
        (piInfty S i).toFun (f_inf.toFun y) = (f i).toFun y :=
  ⟨limitMediator S E f hf, limitMediator_comm S E f hf, fun _ hg ↦
    ContinuousHom.ext fun y ↦ DInftyElem.ext fun i ↦ hg i y⟩

/-! ### Universal property of `D_∞` as a colimit -/

/-- Monotonicity of `i ↦ g_i(σ_i)` along the index preorder for any embedding cocone `g`. -/
def cocone_coord_mono (S : DirectedEPSystem.{v, u, t, w}) (E : DCPO.{v, u', t'})
    (g : ∀ i : S.idx.carrier, ContinuousHom (S.obj i) E)
    (hg : ∀ {i j : S.idx.carrier} (h : S.idx.le i j) (x : (S.obj i).carrier),
      (g j).toFun ((S.ep h).emb.toFun x) = (g i).toFun x)
    (σ : DInftyElem S) {i j : S.idx.carrier} (h : S.idx.le i j) :
    E.le ((g i).toFun (σ.coord i)) ((g j).toFun (σ.coord j)) := by
  rw [← hg h (σ.coord i), ← σ.compat h]
  exact (g j).mono.mono ((S.ep h).defl.defl (σ.coord j))

/-- For any embedding cocone `g` and thread `σ : D_∞`, the family `i ↦ g_i(σ_i)` is directed
in `E`. -/
def isDirected_cocone (S : DirectedEPSystem.{v, u, t, w}) (E : DCPO.{v, u', t'})
    (g : ∀ i : S.idx.carrier, ContinuousHom (S.obj i) E)
    (hg : ∀ {i j : S.idx.carrier} (h : S.idx.le i j) (x : (S.obj i).carrier),
      (g j).toFun ((S.ep h).emb.toFun x) = (g i).toFun x)
    (σ : DInftyElem S) : IsDirected (fun i : S.idx.carrier ↦ (g i).toFun (σ.coord i)) where
  inhabited := S.idx.inhabited
  dir i j := truncMap
    (fun ⟨k, hi, hj⟩ ↦ ⟨k, cocone_coord_mono S E g hg σ hi, cocone_coord_mono S E g hg σ hj⟩)
    (S.idx.dir i j)

/-- Mediating continuous map `g_∞ : D_∞ → E` given by `σ ↦ ⊔_i g_i(σ_i)` for a compatible
embedding cocone `g_i : D_i → E`, across arbitrary universes `u'`, `t'`. -/
def colimitMediator (S : DirectedEPSystem.{v, u, t, w}) (E : DCPO.{v, u', t'})
    (g : ∀ i : S.idx.carrier, ContinuousHom (S.obj i) E)
    (hg : ∀ {i j : S.idx.carrier} (h : S.idx.le i j) (x : (S.obj i).carrier),
      (g j).toFun ((S.ep h).emb.toFun x) = (g i).toFun x) :
    ContinuousHom (dInftyDCPO S) E where
  toFun σ := E.sup (fun i ↦ (g i).toFun (σ.coord i)) (isDirected_cocone S E g hg σ)
  continuous :=
    ⟨fun α hα ↦
      { isUB := ⟨fun a ↦
          E.sup_mono (isDirected_cocone S E g hg (α a))
            (isDirected_cocone S E g hg ((dInftyDCPO S).sup α hα))
            (fun i ↦ (g i).mono.mono (((dInftyDCPO S).le_sup α hα a).le_at i))⟩
        least := fun u hu ↦
          E.sup_le _ _ fun i ↦
            ((g i).continuous.preservesSup (fun a ↦ (α a).coord i)
              (isDirected_dInftyCoord S α hα i)).least u
              ⟨fun a ↦ E.le_trans
                (E.le_sup (fun j ↦ (g j).toFun ((α a).coord j))
                  (isDirected_cocone S E g hg (α a)) i)
                (hu.ub a)⟩ }⟩

/-- Formula for `colimitMediator` applied to a thread `σ : D_∞`. -/
@[simp, constructive_zf]
theorem colimitMediator_apply (S : DirectedEPSystem.{v, u, t, w}) (E : DCPO.{v, u', t'})
    (g : ∀ i : S.idx.carrier, ContinuousHom (S.obj i) E)
    (hg : ∀ {i j : S.idx.carrier} (h : S.idx.le i j) (x : (S.obj i).carrier),
      (g j).toFun ((S.ep h).emb.toFun x) = (g i).toFun x)
    (σ : (dInftyDCPO S).carrier) :
    (colimitMediator S E g hg).toFun σ =
      E.sup (fun i ↦ (g i).toFun (σ.coord i)) (isDirected_cocone S E g hg σ) := by
  rfl

/-- `colimitMediator` commutes with every limiting embedding `ε_{i, ∞}`. -/
@[constructive_zf]
theorem colimitMediator_comm (S : DirectedEPSystem.{v, u, t, w}) (E : DCPO.{v, u', t'})
    (g : ∀ i : S.idx.carrier, ContinuousHom (S.obj i) E)
    (hg : ∀ {i j : S.idx.carrier} (h : S.idx.le i j) (x : (S.obj i).carrier),
      (g j).toFun ((S.ep h).emb.toFun x) = (g i).toFun x)
    (i : S.idx.carrier) (x : (S.obj i).carrier) :
    (colimitMediator S E g hg).toFun ((epsInfty S i).toFun x) = (g i).toFun x := by
  rw [colimitMediator_apply S E g hg]
  refine E.sup_eq_of_isSup _ ⟨⟨fun j ↦ ?_⟩, fun u hu ↦ ?_⟩
  · refine truncRecSubsingleton (S.idx.dir i j) fun ⟨k, li, lj⟩ ↦ ?_
    change E.le ((g j).toFun (rhoMap S i j x)) ((g i).toFun x)
    rw [rhoMap_eq S li lj x, ← hg lj, ← hg li x]
    exact (g k).mono.mono ((S.ep lj).defl.defl ((S.ep li).emb.toFun x))
  · have hi : E.le ((g i).toFun (((epsInfty S i).toFun x).coord i)) u := hu.ub i
    rw [epsInfty_coord_self S i x] at hi
    exact hi

/-- `D_∞` with the embeddings `(ε_{i, ∞})_{i : I}` is the colimit of the embedding diagram in the
category of `V`-dcpos and Scott continuous maps, across arbitrary universes `u'`, `t'`. -/
@[constructive_zf]
theorem dInfty_isColimit (S : DirectedEPSystem.{v, u, t, w}) (E : DCPO.{v, u', t'})
    (g : ∀ i : S.idx.carrier, ContinuousHom (S.obj i) E)
    (hg : ∀ {i j : S.idx.carrier} (h : S.idx.le i j) (x : (S.obj i).carrier),
      (g j).toFun ((S.ep h).emb.toFun x) = (g i).toFun x) :
    ∃! g_inf : ContinuousHom (dInftyDCPO S) E,
      ∀ (i : S.idx.carrier) (x : (S.obj i).carrier),
        g_inf.toFun ((epsInfty S i).toFun x) = (g i).toFun x := by
  refine ⟨colimitMediator S E g hg, colimitMediator_comm S E g hg, fun h hh ↦ ?_⟩
  refine ContinuousHom.ext fun σ ↦ ?_
  rw [colimitMediator_apply S E g hg]
  have hσ := dInfty_eq_sup_epsInfty S σ
  calc
    h.toFun σ = h.toFun ((dInftyDCPO S).sup
        (fun i ↦ (epsInfty S i).toFun (σ.coord i)) (isDirected_epsInfty_coord S σ)) :=
      congrArg h.toFun hσ.symm
    _ = E.sup (fun i ↦ h.toFun ((epsInfty S i).toFun (σ.coord i)))
        (continuous_preserves_directed h.continuous (isDirected_epsInfty_coord S σ)) :=
      h.continuous.map_sup _ (isDirected_epsInfty_coord S σ)
    _ = E.sup (fun i ↦ (g i).toFun (σ.coord i)) (isDirected_cocone S E g hg σ) :=
      E.sup_congr _ _ fun i ↦ hh i (σ.coord i)

/-! ### Preservation of local smallness and pointedness -/

/-- If every `D_i` in a directed e-p system is locally small, then the bilimit `D_∞` is locally
small. -/
def dInfty_isLocallySmall (S : DirectedEPSystem.{v, u, t, w})
    (hls : ∀ i : S.idx.carrier, IsLocallySmall (S.obj i)) :
    IsLocallySmall (dInftyDCPO S) where
  leSmall σ τ := ∀ i : S.idx.carrier, (hls i).leSmall (σ.coord i) (τ.coord i)
  leSmall_equiv σ τ :=
    { toFun := fun f ↦ ⟨fun i ↦ (hls i).leSmall_equiv (σ.coord i) (τ.coord i) (f i)⟩
      invFun := fun h i ↦ ((hls i).leSmall_equiv (σ.coord i) (τ.coord i)).symm (h.le_at i)
      left_inv := fun f ↦ funext fun i ↦
        ((hls i).leSmall_equiv (σ.coord i) (τ.coord i)).symm_apply_apply (f i)
      right_inv := fun ⟨h⟩ ↦ congrArg DInftyLe.mk (funext fun i ↦
        ((hls i).leSmall_equiv (σ.coord i) (τ.coord i)).apply_symm_apply (h i)) }

/-- If every `D_i` is pointed and all transition projections are strict, then `D_∞` is pointed
with coordinatewise least element `i ↦ ⊥_{D_i}`. -/
@[expose] def dInftyDCPO_isPointed (S : DirectedEPSystem.{v, u, t, w})
    (hpt : ∀ i : S.idx.carrier, IsPointed (S.obj i))
    (hstrict : ∀ {i j : S.idx.carrier} (h : S.idx.le i j),
      IsStrict (hpt j) (hpt i) (S.ep h).proj) :
    IsPointed (dInftyDCPO S) where
  bot := ⟨fun i ↦ (hpt i).bot, fun h ↦ (isStrict_iff _ _ _).mp (hstrict h)⟩
  bot_le σ := ⟨fun i ↦ (hpt i).bot_le (σ.coord i)⟩

/-- Coordinate formula for the least element of `dInftyDCPO_isPointed`. -/
@[simp, constructive_zf]
theorem dInftyDCPO_isPointed_bot_coord (S : DirectedEPSystem.{v, u, t, w})
    (hpt : ∀ i : S.idx.carrier, IsPointed (S.obj i))
    (hstrict : ∀ {i j : S.idx.carrier} (h : S.idx.le i j),
      IsStrict (hpt j) (hpt i) (S.ep h).proj)
    (i : S.idx.carrier) :
    ((dInftyDCPO_isPointed S hpt hstrict).bot).coord i = (hpt i).bot := by
  rfl

end Papers.arxiv_2008_01422

end
