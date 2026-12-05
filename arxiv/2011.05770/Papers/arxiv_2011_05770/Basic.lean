module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Avni, Jonathan Breuer, Gil Kalai, Barry
   Simon, "Periodic Boundary Conditions for Periodic Jacobi Matrices on Trees",
   arXiv:2011.05770v1, https://arxiv.org/abs/2011.05770. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.FreeGroup.Reduce
public import TauCeti.Combinatorics.Graph.Serre.Dist
public import TauCeti.Combinatorics.Graph.Serre.Multigraph
public import TauCeti.Combinatorics.Graph.Serre.Path.Group

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import TauCeti.GroupTheory.FreeGroup.Reduce

/-!
# Rose Covers, Simple Loops, and the Cayley Tree

Combinatorial infrastructure for covering multigraphs of the $\ell$-petal rose, reduced walks,
simple closed loops, and balls/spheres in the $2\ell$-regular Cayley tree $\calT_{2\ell}$ in
`arXiv:2011.05770v1`:

* `coverOfPerm`, `coverOfPermHom`, `IsLocallyInjective`, `pathGroupMap`,
  `injective_pathGroupMap`: Serre multigraph covers of the $\ell$-petal rose induced by $\ell$
  vertex permutations, together with injectivity of locally injective morphisms on
  `TauCeti.SerreGraph.PathGroup`.
* `walkEnd`, `walkWord`, `walkPerm`, `pathOfWord`, `wordOfPath`, `IsSimpleLoop`,
  `exists_simpleLoop_of_isReduced`: walk coordinate calculus and extraction of minimal simple
  closed loops from nontrivial reduced closed walks.
* `cayleyTree`, `isTree_cayleyTree`, `cayleyTree_dist`, `M_val`, `ballTree`, `sphereTree`,
  `Dangling`, `card_dangling`, `card_sphereTree`, `card_ballTree`, `card_ball_coverOfPerm_le`:
  the Cayley tree $\calT_{2\ell}$, exact counts `(2.1)` for $\Lambda_r$, $\partial\Lambda_r$, and
  dangling boundary half-edges, and the universal ball-size bound in `coverOfPerm`.

## Source correspondence

* Section 1: `cayleyTree`, `coverOfPerm`, `walkEnd`, `walkWord`.
* Section 2: `ballTree`, `sphereTree`, `M_val`, `Dangling`, `(2.1)`, `IsSimpleLoop`,
  `card_ball_coverOfPerm_le`.

## Formalization notes

None in the definitions and results below.
-/

@[expose] public section

open TauCeti

namespace Papers.arxiv_2011_05770

section CoverOfPerm

/-- A Serre multigraph covering the `ℓ`-petal rose on vertex type `V`, where generator `j` acts
via `σ j` in the positive direction. Permits self-loops and parallel edges. -/
@[instance_reducible]
def coverOfPerm {V : Type*} (ℓ : ℕ) (σ : Fin ℓ → Equiv.Perm V) : SerreGraph where
  V := V
  E := V × (Fin ℓ × Bool)
  src e := e.1
  rev e := ((cond e.2.2 (σ e.2.1) (σ e.2.1)⁻¹) e.1, (e.2.1, !e.2.2))
  rev_rev e := by
    rcases e with ⟨v, j, b⟩
    cases b <;> simp
  rev_ne e he := by
    have h := congrArg (fun x ↦ x.2.2) he
    cases e.2.2 <;> simp at h

/-- Definitional unfolding of `coverOfPerm`. -/
theorem coverOfPerm_def {V : Type*} (ℓ : ℕ) (σ : Fin ℓ → Equiv.Perm V) :
    coverOfPerm ℓ σ =
      { V := V
        E := V × (Fin ℓ × Bool)
        src := fun e ↦ e.1
        rev := fun e ↦ ((cond e.2.2 (σ e.2.1) (σ e.2.1)⁻¹) e.1, (e.2.1, !e.2.2))
        rev_rev := fun ⟨_, _, b⟩ ↦ by cases b <;> simp
        rev_ne := fun e he ↦ by
          have h := congrArg (fun x ↦ x.2.2) he
          cases e.2.2 <;> simp at h } := rfl

@[simp, grind =] theorem coverOfPerm_src {V : Type*} (ℓ : ℕ) (σ : Fin ℓ → Equiv.Perm V)
    (e : V × (Fin ℓ × Bool)) :
    (coverOfPerm ℓ σ).src e = e.1 := rfl

@[simp, grind =] theorem coverOfPerm_rev {V : Type*} (ℓ : ℕ) (σ : Fin ℓ → Equiv.Perm V)
    (e : V × (Fin ℓ × Bool)) :
    (coverOfPerm ℓ σ).rev e = ((cond e.2.2 (σ e.2.1) (σ e.2.1)⁻¹) e.1, (e.2.1, !e.2.2)) := rfl

@[simp, grind =] theorem coverOfPerm_tgt {V : Type*} (ℓ : ℕ) (σ : Fin ℓ → Equiv.Perm V)
    (e : V × (Fin ℓ × Bool)) :
    (coverOfPerm ℓ σ).tgt e = (cond e.2.2 (σ e.2.1) (σ e.2.1)⁻¹) e.1 := rfl

/-- The canonical covering morphism from `coverOfPerm ℓ σ` onto the `ℓ`-petal rose. -/
def coverOfPermHom {V : Type*} (ℓ : ℕ) (σ : Fin ℓ → Equiv.Perm V) :
    (coverOfPerm ℓ σ).Hom (SerreGraph.rose (Fin ℓ)) where
  mapV _ := PUnit.unit
  mapE e := e.2
  map_src _ := rfl
  map_rev e := by rcases e with ⟨v, j, b⟩; cases b <;> rfl

@[simp, grind =] theorem coverOfPermHom_mapV {V : Type*} (ℓ : ℕ) (σ : Fin ℓ → Equiv.Perm V)
    (v : V) :
    (coverOfPermHom ℓ σ).mapV v = PUnit.unit := rfl

@[simp, grind =] theorem coverOfPermHom_mapE {V : Type*} (ℓ : ℕ) (σ : Fin ℓ → Equiv.Perm V)
    (e : V × (Fin ℓ × Bool)) :
    (coverOfPermHom ℓ σ).mapE e = e.2 := rfl

/-- A Serre graph morphism is locally injective when two darts with the same source have
distinct images. -/
def IsLocallyInjective {Γ Δ : SerreGraph} (f : Γ.Hom Δ) : Prop :=
  ∀ e₁ e₂ : Γ.E, Γ.src e₁ = Γ.src e₂ → f.mapE e₁ = f.mapE e₂ → e₁ = e₂

/-- Characterization of `IsLocallyInjective`. -/
theorem isLocallyInjective_iff {Γ Δ : SerreGraph} (f : Γ.Hom Δ) :
    IsLocallyInjective f ↔
      ∀ e₁ e₂ : Γ.E, Γ.src e₁ = Γ.src e₂ → f.mapE e₁ = f.mapE e₂ → e₁ = e₂ :=
  Iff.rfl

/-- `coverOfPermHom ℓ σ` is locally injective at every vertex. -/
theorem isLocallyInjective_coverOfPermHom {V : Type*} (ℓ : ℕ) (σ : Fin ℓ → Equiv.Perm V) :
    IsLocallyInjective (coverOfPermHom ℓ σ) := by
  intro e₁ e₂ hsrc hmap
  exact Prod.ext hsrc hmap

/-- A locally injective Serre graph morphism preserves reduced paths. -/
theorem isReduced_mapPath_of_isLocallyInjective {Γ Δ : SerreGraph} {f : Γ.Hom Δ}
    (hf : IsLocallyInjective f) {a b : Γ.V} {p : Γ.Path a b}
    (hp : SerreGraph.Path.IsReduced Γ p) :
    SerreGraph.Path.IsReduced Δ (f.toPrefunctor.mapPath p) := by
  induction p with
  | nil => simp
  | cons p e ih =>
    cases p with
    | nil =>
      rw [Prefunctor.mapPath_cons, Prefunctor.mapPath_nil]
      exact SerreGraph.Path.isReduced_toPath Δ _
    | cons p d =>
      simp only [Prefunctor.mapPath_cons, SerreGraph.Path.isReduced_cons_cons,
        SerreGraph.Hom.toPrefunctor_map_val] at ih ⊢
      have hp' : SerreGraph.Path.IsReduced Γ (p.cons d) :=
        ((SerreGraph.Path.isReduced_cons_cons Γ p d e).mp hp).1
      refine ⟨ih hp', fun hrev ↦ ?_⟩
      have hsrc : Γ.src e.1 = Γ.src (Γ.rev d.1) := by
        simpa [SerreGraph.src_rev] using e.2.1.trans d.2.2.symm
      have hmap : f.mapE e.1 = f.mapE (Γ.rev d.1) := by
        simpa [f.map_rev] using hrev
      exact ((SerreGraph.Path.isReduced_cons_cons Γ p d e).mp hp).2 (hf e.1 (Γ.rev d.1) hsrc hmap)

private lemma homotopic_mapPath {Γ Δ : SerreGraph} (f : Γ.Hom Δ) {a b : Γ.V}
    {p₁ p₂ : Γ.Path a b} (hp : SerreGraph.Path.Homotopic Γ p₁ p₂) :
    SerreGraph.Path.Homotopic Δ (f.toPrefunctor.mapPath p₁) (f.toPrefunctor.mapPath p₂) := by
  induction hp with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cons _ e ih => exact ih.cons _
  | backtrack p e =>
    have hrev : f.toPrefunctor.map (Quiver.reverse e) =
        Quiver.reverse (f.toPrefunctor.map e) := by
      apply Subtype.ext
      rw [SerreGraph.Hom.toPrefunctor_map_val, SerreGraph.reverse_val, f.map_rev,
        SerreGraph.reverse_val, SerreGraph.Hom.toPrefunctor_map_val]
    rw [Prefunctor.mapPath_cons, Prefunctor.mapPath_cons, hrev]
    exact SerreGraph.Path.Homotopic.backtrack (f.toPrefunctor.mapPath p) (f.toPrefunctor.map e)

/-- A Serre graph morphism induces a group homomorphism on reduced path groups. -/
noncomputable def pathGroupMap {Γ Δ : SerreGraph} (f : Γ.Hom Δ) (v : Γ.V) :
    SerreGraph.PathGroup Γ v →* SerreGraph.PathGroup Δ (f.mapV v) where
  toFun p := SerreGraph.PathGroup.ofPath (f.toPrefunctor.mapPath p.toPath)
  map_one' := by
    change SerreGraph.PathGroup.ofPath
        (f.toPrefunctor.mapPath (1 : SerreGraph.PathGroup Γ v).toPath) = 1
    rw [SerreGraph.PathGroup.toPath_one, Prefunctor.mapPath_nil, SerreGraph.PathGroup.ofPath_nil]
  map_mul' p q := by
    have h1 : SerreGraph.PathGroup.ofPath (f.toPrefunctor.mapPath (p * q).toPath) =
        SerreGraph.PathGroup.ofPath (f.toPrefunctor.mapPath (p.toPath.comp q.toPath)) := by
      rw [SerreGraph.PathGroup.toPath_mul]
      exact (SerreGraph.PathGroup.ofPath_eq_iff_homotopic _ _).2
        (homotopic_mapPath f (SerreGraph.Path.homotopic_reduce Γ (p.toPath.comp q.toPath)).symm)
    change SerreGraph.PathGroup.ofPath (f.toPrefunctor.mapPath (p * q).toPath) =
      SerreGraph.PathGroup.ofPath (f.toPrefunctor.mapPath p.toPath) *
        SerreGraph.PathGroup.ofPath (f.toPrefunctor.mapPath q.toPath)
    rw [h1, Prefunctor.mapPath_comp, SerreGraph.PathGroup.ofPath_comp]

@[simp] theorem pathGroupMap_apply {Γ Δ : SerreGraph} (f : Γ.Hom Δ) (v : Γ.V)
    (p : SerreGraph.PathGroup Γ v) :
    pathGroupMap f v p = SerreGraph.PathGroup.ofPath (f.toPrefunctor.mapPath p.toPath) := rfl

/-- For a locally injective morphism `f : Γ → Δ`, `pathGroupMap f v` is injective. -/
theorem injective_pathGroupMap {Γ Δ : SerreGraph} {f : Γ.Hom Δ} (hf : IsLocallyInjective f)
    (v : Γ.V) :
    Function.Injective (pathGroupMap f v) := by
  refine (injective_iff_map_eq_one (pathGroupMap f v)).2 fun p hp ↦ ?_
  have hred : SerreGraph.Path.IsReduced Δ (f.toPrefunctor.mapPath p.toPath) :=
    isReduced_mapPath_of_isLocallyInjective hf p.isReduced
  have hnil : f.toPrefunctor.mapPath p.toPath = Quiver.Path.nil := by
    have hto := congrArg SerreGraph.PathGroup.toPath hp
    rw [pathGroupMap_apply, SerreGraph.PathGroup.toPath_ofPath,
      SerreGraph.Path.reduce_eq_self_of_isReduced Δ _ hred,
      SerreGraph.PathGroup.toPath_one] at hto
    exact hto
  have hlen : p.toPath.length = 0 := by
    have h0 := congrArg Quiver.Path.length hnil
    rw [Prefunctor.length_mapPath] at h0
    exact h0
  exact SerreGraph.PathGroup.ext
    ((Quiver.Path.eq_nil_of_length_zero _ hlen).trans (SerreGraph.PathGroup.toPath_one).symm)

end CoverOfPerm

section WalksAndSimpleLoops

/-- One step of a walk coordinate in `coverOfPerm ℓ σ`: `none` stays at the vertex,
`some (j, true)` moves by `σ j`, and `some (j, false)` moves by `(σ j)⁻¹`. -/
def stepTarget {V : Type*} {ℓ : ℕ} (σ : Fin ℓ → Equiv.Perm V) (v : V) :
    Option (Fin ℓ × Bool) → V
  | none => v
  | some (j, b) => (cond b (σ j) (σ j)⁻¹) v

/-- Definitional unfolding of `stepTarget`. -/
theorem stepTarget_def {V : Type*} {ℓ : ℕ} (σ : Fin ℓ → Equiv.Perm V) (v : V)
    (s : Option (Fin ℓ × Bool)) :
    stepTarget σ v s = match s with | none => v | some (j, b) => (cond b (σ j) (σ j)⁻¹) v :=
  rfl

@[simp, grind =] theorem stepTarget_none {V : Type*} {ℓ : ℕ} (σ : Fin ℓ → Equiv.Perm V)
    (v : V) : stepTarget σ v none = v := rfl

@[simp, grind =] theorem stepTarget_some {V : Type*} {ℓ : ℕ} (σ : Fin ℓ → Equiv.Perm V)
    (v : V) (j : Fin ℓ) (b : Bool) :
    stepTarget σ v (some (j, b)) = (cond b (σ j) (σ j)⁻¹) v := rfl

/-- Endpoint of a walk with coordinate sequence `steps` starting at `v`. -/
def walkEnd {V : Type*} {ℓ : ℕ} (σ : Fin ℓ → Equiv.Perm V) (v : V)
    (steps : List (Option (Fin ℓ × Bool))) : V :=
  steps.foldl (stepTarget σ) v

/-- Definitional unfolding of `walkEnd`. -/
theorem walkEnd_def {V : Type*} {ℓ : ℕ} (σ : Fin ℓ → Equiv.Perm V) (v : V)
    (steps : List (Option (Fin ℓ × Bool))) :
    walkEnd σ v steps = steps.foldl (stepTarget σ) v := rfl

@[simp] theorem walkEnd_nil {V : Type*} {ℓ : ℕ} (σ : Fin ℓ → Equiv.Perm V) (v : V) :
    walkEnd σ v [] = v := rfl

@[simp] theorem walkEnd_cons {V : Type*} {ℓ : ℕ} (σ : Fin ℓ → Equiv.Perm V) (v : V)
    (s : Option (Fin ℓ × Bool)) (steps : List (Option (Fin ℓ × Bool))) :
    walkEnd σ v (s :: steps) = walkEnd σ (stepTarget σ v s) steps := rfl

@[simp] theorem walkEnd_append {V : Type*} {ℓ : ℕ} (σ : Fin ℓ → Equiv.Perm V) (v : V)
    (s₁ s₂ : List (Option (Fin ℓ × Bool))) :
    walkEnd σ v (s₁ ++ s₂) = walkEnd σ (walkEnd σ v s₁) s₂ := by
  simp [walkEnd, List.foldl_append]

/-- The free-group element traced by a sequence of walk coordinates. -/
def walkWord {ℓ : ℕ} (steps : List (Option (Fin ℓ × Bool))) : FreeGroup (Fin ℓ) :=
  FreeGroup.mk (steps.filterMap id)

/-- Definitional unfolding of `walkWord`. -/
theorem walkWord_def {ℓ : ℕ} (steps : List (Option (Fin ℓ × Bool))) :
    walkWord steps = FreeGroup.mk (steps.filterMap id) := rfl

@[simp] theorem walkWord_nil {ℓ : ℕ} :
    walkWord ([] : List (Option (Fin ℓ × Bool))) = 1 := rfl

@[simp] theorem walkWord_cons_none {ℓ : ℕ} (steps : List (Option (Fin ℓ × Bool))) :
    walkWord (none :: steps) = walkWord steps := rfl

@[simp] theorem walkWord_cons_some {ℓ : ℕ} (p : Fin ℓ × Bool)
    (steps : List (Option (Fin ℓ × Bool))) :
    walkWord (some p :: steps) = FreeGroup.mk [p] * walkWord steps := by
  rw [walkWord_def, walkWord_def, List.filterMap_cons, id_eq, FreeGroup.mul_mk,
    List.singleton_append]

@[simp] theorem walkWord_append {ℓ : ℕ} (s₁ s₂ : List (Option (Fin ℓ × Bool))) :
    walkWord (s₁ ++ s₂) = walkWord s₁ * walkWord s₂ := by
  simp only [walkWord_def, List.filterMap_append, FreeGroup.mul_mk]

/-- Opposite-group permutation representation of `FreeGroup (Fin ℓ)` associated to `σ`. -/
def walkPerm {V : Type*} {ℓ : ℕ} (σ : Fin ℓ → Equiv.Perm V) :
    FreeGroup (Fin ℓ) →* (Equiv.Perm V)ᵐᵒᵖ :=
  FreeGroup.lift fun j ↦ MulOpposite.op (σ j)

@[simp] theorem walkPerm_of {V : Type*} {ℓ : ℕ} (σ : Fin ℓ → Equiv.Perm V) (j : Fin ℓ) :
    walkPerm σ (FreeGroup.of j) = MulOpposite.op (σ j) := by
  simp [walkPerm]

@[simp] theorem walkPerm_mk_singleton {V : Type*} {ℓ : ℕ} (σ : Fin ℓ → Equiv.Perm V)
    (j : Fin ℓ) (b : Bool) :
    (walkPerm σ (FreeGroup.mk [(j, b)])).unop = cond b (σ j) (σ j)⁻¹ := by
  cases b
  · have hinv : FreeGroup.mk [(j, false)] = (FreeGroup.mk [(j, true)])⁻¹ :=
      (FreeGroup.inv_mk_singleton (j, true)).symm
    rw [hinv, map_inv, MulOpposite.unop_inv]
    change (walkPerm σ (FreeGroup.of j)).unop⁻¹ = (σ j)⁻¹
    simp
  · change (walkPerm σ (FreeGroup.of j)).unop = σ j
    simp

/-- `walkEnd σ v steps` equals applying the permutation `walkPerm σ (walkWord steps)` to `v`. -/
theorem walkEnd_eq_walkPerm {V : Type*} {ℓ : ℕ} (σ : Fin ℓ → Equiv.Perm V) (v : V)
    (steps : List (Option (Fin ℓ × Bool))) :
    walkEnd σ v steps = (walkPerm σ (walkWord steps)).unop v := by
  induction steps generalizing v with
  | nil => simp
  | cons s steps ih =>
    cases s with
    | none => simp [ih]
    | some p =>
      rcases p with ⟨j, b⟩
      rw [walkEnd_cons, stepTarget_some, ih, walkWord_cons_some, map_mul, MulOpposite.unop_mul,
        Equiv.Perm.mul_apply, walkPerm_mk_singleton]

/-- Walks whose free-group word is trivial always return to their starting vertex. -/
theorem walkEnd_eq_self_of_walkWord_eq_one {V : Type*} {ℓ : ℕ} (σ : Fin ℓ → Equiv.Perm V)
    (v : V) {steps : List (Option (Fin ℓ × Bool))} (hw : walkWord steps = 1) :
    walkEnd σ v steps = v := by
  rw [walkEnd_eq_walkPerm, hw, map_one, MulOpposite.unop_one, Equiv.Perm.one_apply]

private lemma length_path_cast {V : Type*} [Quiver V] {a b a' b' : V}
    (ha : a = a') (hb : b = b') (p : Quiver.Path a b) :
    (p.cast ha hb).length = p.length := by
  subst ha hb
  rfl

/-- Construct a Serre path in `coverOfPerm ℓ σ` from a word `L : List (Fin ℓ × Bool)`. -/
def pathOfWord {V : Type*} {ℓ : ℕ} (σ : Fin ℓ → Equiv.Perm V) (v : V) :
    ∀ L : List (Fin ℓ × Bool),
      (coverOfPerm ℓ σ).Path v (walkEnd σ v (L.map some))
  | [] => (Quiver.Path.nil : (coverOfPerm ℓ σ).Path v v).cast rfl (by simp)
  | (j, b) :: L =>
    let e : @Quiver.Hom (coverOfPerm ℓ σ).V (coverOfPerm ℓ σ).toQuiver
        v ((cond b (σ j) (σ j)⁻¹) v) := ⟨(v, (j, b)), rfl, rfl⟩
    (e.toPath.comp (pathOfWord σ ((cond b (σ j) (σ j)⁻¹) v) L)).cast rfl (by simp)

@[simp] theorem length_pathOfWord {V : Type*} {ℓ : ℕ} (σ : Fin ℓ → Equiv.Perm V) (v : V)
    (L : List (Fin ℓ × Bool)) :
    (pathOfWord σ v L).length = L.length := by
  induction L generalizing v with
  | nil =>
    dsimp only [pathOfWord]
    rw [length_path_cast, Quiver.Path.length_nil, List.length_nil]
  | cons a L ih =>
    rcases a with ⟨j, b⟩
    dsimp only [pathOfWord]
    rw [length_path_cast, Quiver.Path.length_comp, Quiver.Path.length_toPath, ih,
      List.length_cons]
    ring

/-- Darts traversed by `pathOfWord` project via `Prod.snd` to the input word `L`. -/
@[simp] theorem darts_map_snd_pathOfWord {V : Type*} {ℓ : ℕ} (σ : Fin ℓ → Equiv.Perm V) (v : V)
    (L : List (Fin ℓ × Bool)) :
    (SerreGraph.Path.darts (coverOfPerm ℓ σ) (pathOfWord σ v L)).map Prod.snd = L := by
  induction L generalizing v with
  | nil =>
    dsimp only [pathOfWord]
    rw [SerreGraph.Path.darts_cast, SerreGraph.Path.darts_nil, List.map_nil]
  | cons a L ih =>
    rcases a with ⟨j, b⟩
    dsimp only [pathOfWord]
    rw [SerreGraph.Path.darts_cast, SerreGraph.Path.darts_comp, List.map_append,
      SerreGraph.Path.darts_toPath, List.map_singleton, ih]
    rfl

/-- A reduced word produces a reduced Serre path in `coverOfPerm ℓ σ`. -/
theorem isReduced_pathOfWord {V : Type*} {ℓ : ℕ} (σ : Fin ℓ → Equiv.Perm V) (v : V)
    {L : List (Fin ℓ × Bool)} (hL : FreeGroup.IsReduced L) :
    SerreGraph.Path.IsReduced (coverOfPerm ℓ σ) (pathOfWord σ v L) := by
  induction L generalizing v with
  | nil =>
    dsimp only [pathOfWord]
    rw [SerreGraph.Path.isReduced_cast]
    exact SerreGraph.Path.isReduced_nil (coverOfPerm ℓ σ) v
  | cons a L ih =>
    rcases a with ⟨j, b⟩
    have htail : FreeGroup.IsReduced L := by
      cases L with
      | nil => exact FreeGroup.IsReduced.nil
      | cons c L' => exact (FreeGroup.isReduced_cons_cons.mp hL).2
    have hred_tail : SerreGraph.Path.IsReduced (coverOfPerm ℓ σ)
        (pathOfWord σ ((cond b (σ j) (σ j)⁻¹) v) L) := ih _ htail
    dsimp only [pathOfWord]
    rw [SerreGraph.Path.isReduced_cast, SerreGraph.Path.isReduced_comp_iff]
    refine ⟨SerreGraph.Path.isReduced_toPath _ _, hred_tail, ?_⟩
    intro e he f hf hrev
    rw [SerreGraph.Path.darts_toPath, List.getLast?_singleton, Option.mem_def,
      Option.some.injEq] at he
    subst he
    have hf2 : f.2 ∈ L.head? := by
      rw [← darts_map_snd_pathOfWord σ ((cond b (σ j) (σ j)⁻¹) v) L, List.head?_map]
      exact Option.mem_map_of_mem _ hf
    have hrev2 : f.2 = (j, !b) := by
      rw [hrev]
      rfl
    rw [hrev2] at hf2
    cases L with
    | nil => simp at hf2
    | cons c L' =>
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hf2
      have hL' : FreeGroup.IsReduced ((j, b) :: c :: L') := hL
      exact False.elim (FreeGroup.ne_inv_of_isReduced_cons_cons hL' hf2)

/-- The word of generator labels extracted from a Serre path in `coverOfPerm ℓ σ`. -/
def wordOfPath {V : Type*} {ℓ : ℕ} {σ : Fin ℓ → Equiv.Perm V}
    {a b : V} (p : (coverOfPerm ℓ σ).Path a b) : List (Fin ℓ × Bool) :=
  (SerreGraph.Path.darts (coverOfPerm ℓ σ) p).map Prod.snd

/-- Definitional unfolding of `wordOfPath`. -/
theorem wordOfPath_def {V : Type*} {ℓ : ℕ} {σ : Fin ℓ → Equiv.Perm V}
    {a b : V} (p : (coverOfPerm ℓ σ).Path a b) :
    wordOfPath p = (SerreGraph.Path.darts (coverOfPerm ℓ σ) p).map Prod.snd := rfl

@[simp] theorem length_wordOfPath {V : Type*} {ℓ : ℕ} {σ : Fin ℓ → Equiv.Perm V}
    {a b : V} (p : (coverOfPerm ℓ σ).Path a b) :
    (wordOfPath p).length = p.length := by
  rw [wordOfPath_def, List.length_map, SerreGraph.Path.length_darts]

@[simp] theorem wordOfPath_nil {V : Type*} {ℓ : ℕ} {σ : Fin ℓ → Equiv.Perm V} (a : V) :
    wordOfPath (Quiver.Path.nil : (coverOfPerm ℓ σ).Path a a) = [] := by
  rw [wordOfPath_def, SerreGraph.Path.darts_nil, List.map_nil]

@[simp] theorem wordOfPath_cons {V : Type*} {ℓ : ℕ} {σ : Fin ℓ → Equiv.Perm V}
    {a b c : V} (p : (coverOfPerm ℓ σ).Path a b)
    (e : @Quiver.Hom (coverOfPerm ℓ σ).V (coverOfPerm ℓ σ).toQuiver b c) :
    wordOfPath (p.cons e) = wordOfPath p ++ [e.1.2] := by
  rw [wordOfPath_def, wordOfPath_def, SerreGraph.Path.darts_cons, List.map_append,
    List.map_singleton]

/-- Walking along `wordOfPath p` from `a` reaches `b`. -/
theorem walkEnd_wordOfPath {V : Type*} {ℓ : ℕ} {σ : Fin ℓ → Equiv.Perm V}
    {a b : V} (p : (coverOfPerm ℓ σ).Path a b) :
    walkEnd σ a ((wordOfPath p).map some) = b := by
  induction p with
  | nil =>
    rw [wordOfPath_nil, List.map_nil, walkEnd_nil]
  | cons p e ih =>
    rcases e with ⟨⟨v, j, d⟩, hs, ht⟩
    change v = _ at hs
    change (cond d (σ j) (σ j)⁻¹) v = _ at ht
    rw [wordOfPath_cons, List.map_append, walkEnd_append, ih, List.map_cons, List.map_nil,
      walkEnd_cons, walkEnd_nil, stepTarget_some]
    subst hs
    exact ht

private lemma isReduced_wordOfPath_aux {V : Type*} {ℓ : ℕ} {σ : Fin ℓ → Equiv.Perm V}
    {a b : (coverOfPerm ℓ σ).V} {p : (coverOfPerm ℓ σ).Path a b}
    (hp : SerreGraph.Path.IsReduced (coverOfPerm ℓ σ) p) :
    FreeGroup.IsReduced (wordOfPath p) := by
  induction p with
  | nil =>
    rw [wordOfPath_nil]
    exact FreeGroup.IsReduced.nil
  | cons p e ih =>
    cases p with
    | nil =>
      rw [wordOfPath_cons, wordOfPath_nil, List.nil_append]
      exact List.isChain_singleton _
    | cons p d =>
      rw [SerreGraph.Path.isReduced_cons_cons] at hp
      have htail : FreeGroup.IsReduced (wordOfPath (p.cons d)) := ih hp.1
      change FreeGroup.IsReduced (wordOfPath ((p.cons d).cons e))
      rw [wordOfPath_cons]
      rw [wordOfPath_cons] at htail ⊢
      refine List.isChain_append.mpr ⟨htail, List.isChain_singleton _, ?_⟩
      intro x hx y hy
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.mem_def,
        Option.some.injEq] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hx hy
      intro hfst
      by_contra hsnd
      apply hp.2
      have hsrc : (coverOfPerm ℓ σ).src e.1 =
          (coverOfPerm ℓ σ).src ((coverOfPerm ℓ σ).rev d.1) :=
        e.2.1.trans d.2.2.symm
      refine Prod.ext hsrc ?_
      rw [coverOfPerm_rev]
      have hfst' : e.1.2.1 = d.1.2.1 := hfst.symm
      have hbool : e.1.2.2 = !d.1.2.2 := Bool.eq_not.mpr (Ne.symm hsnd)
      exact Prod.ext hfst' hbool

/-- The word of a reduced Serre path in `coverOfPerm ℓ σ` is a reduced free-group word. -/
theorem isReduced_wordOfPath {V : Type*} {ℓ : ℕ} {σ : Fin ℓ → Equiv.Perm V}
    {a b : V} {p : (coverOfPerm ℓ σ).Path a b}
    (hp : SerreGraph.Path.IsReduced (coverOfPerm ℓ σ) p) :
    FreeGroup.IsReduced (wordOfPath p) :=
  isReduced_wordOfPath_aux hp

/-- Construct a Serre path in `coverOfPerm ℓ σ` from a walk coordinate sequence. -/
def pathOfSteps {V : Type*} {ℓ : ℕ} (σ : Fin ℓ → Equiv.Perm V) (v : V)
    (steps : List (Option (Fin ℓ × Bool))) :
    (coverOfPerm ℓ σ).Path v (walkEnd σ v steps) :=
  have heq : walkEnd σ v ((steps.filterMap id).map some) = walkEnd σ v steps := by
    rw [walkEnd_eq_walkPerm, walkEnd_eq_walkPerm]
    congr 2
    simp [walkWord_def]
  (pathOfWord σ v (steps.filterMap id)).cast rfl heq

@[simp] theorem length_pathOfSteps {V : Type*} {ℓ : ℕ} (σ : Fin ℓ → Equiv.Perm V) (v : V)
    (steps : List (Option (Fin ℓ × Bool))) :
    (pathOfSteps σ v steps).length = (steps.filterMap id).length := by
  dsimp only [pathOfSteps]
  rw [length_path_cast, length_pathOfWord]

@[simp] theorem wordOfPath_pathOfSteps {V : Type*} {ℓ : ℕ} (σ : Fin ℓ → Equiv.Perm V) (v : V)
    (steps : List (Option (Fin ℓ × Bool))) :
    wordOfPath (pathOfSteps σ v steps) = steps.filterMap id := by
  dsimp only [pathOfSteps, wordOfPath]
  rw [SerreGraph.Path.darts_cast]
  exact darts_map_snd_pathOfWord σ v (steps.filterMap id)

private lemma walkWord_eq_of_homotopic_aux {V : Type*} {ℓ : ℕ} {σ : Fin ℓ → Equiv.Perm V} :
    ∀ {a b : (coverOfPerm ℓ σ).V} {p₁ p₂ : (coverOfPerm ℓ σ).Path a b},
      SerreGraph.Path.Homotopic (coverOfPerm ℓ σ) p₁ p₂ →
      FreeGroup.mk (wordOfPath p₁) = FreeGroup.mk (wordOfPath p₂) := by
  intro a b p₁ p₂ h
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cons _ e ih =>
    rw [wordOfPath_cons, wordOfPath_cons, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ih]
  | backtrack p e =>
    rw [wordOfPath_cons, wordOfPath_cons, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, mul_assoc]
    have hinv : FreeGroup.mk [e.1.2] * FreeGroup.mk [(Quiver.reverse e).1.2] = 1 := by
      have hs : (Quiver.reverse e).1 = (coverOfPerm ℓ σ).rev e.1 :=
        SerreGraph.reverse_val (coverOfPerm ℓ σ) e
      have hr : (Quiver.reverse e).1.2 = (e.1.2.1, !e.1.2.2) := by
        rw [hs, coverOfPerm_rev]
      rw [hr, ← FreeGroup.inv_mk_singleton, mul_inv_cancel]
    rw [hinv, mul_one]

/-- Homotopic paths in `coverOfPerm ℓ σ` determine the same element of `FreeGroup (Fin ℓ)`. -/
theorem walkWord_eq_of_homotopic {V : Type*} {ℓ : ℕ} {σ : Fin ℓ → Equiv.Perm V}
    {a b : V} {p₁ p₂ : (coverOfPerm ℓ σ).Path a b}
    (h : SerreGraph.Path.Homotopic (coverOfPerm ℓ σ) p₁ p₂) :
    FreeGroup.mk (wordOfPath p₁) = FreeGroup.mk (wordOfPath p₂) :=
  walkWord_eq_of_homotopic_aux h

/-- If a path in `coverOfPerm ℓ σ` reduces to `nil`, its free-group word is `1`. -/
theorem walkWord_eq_one_of_reduce_eq_nil {V : Type*} {ℓ : ℕ} {σ : Fin ℓ → Equiv.Perm V}
    {a : V} {p : (coverOfPerm ℓ σ).Path a a}
    (h : SerreGraph.Path.reduce (coverOfPerm ℓ σ) p = Quiver.Path.nil) :
    FreeGroup.mk (wordOfPath p) = 1 := by
  have hh := walkWord_eq_of_homotopic (SerreGraph.Path.homotopic_reduce (coverOfPerm ℓ σ) p)
  rw [h, wordOfPath_nil, ← FreeGroup.one_eq_mk] at hh
  exact hh

/-- The list of starting vertices of each dart along a Serre path `p`. -/
def pathVerticesInit (Γ : SerreGraph) {a : Γ.V} : ∀ {b : Γ.V}, Γ.Path a b → List Γ.V
  | _, .nil => []
  | _, .cons (b := c) p _ => pathVerticesInit Γ p ++ [c]

@[simp] theorem pathVerticesInit_nil (Γ : SerreGraph) (a : Γ.V) :
    pathVerticesInit Γ (Quiver.Path.nil : Γ.Path a a) = [] := rfl

@[simp] theorem pathVerticesInit_cons (Γ : SerreGraph) {a b c : Γ.V}
    (p : Γ.Path a b) (e : @Quiver.Hom Γ.V Γ.toQuiver b c) :
    pathVerticesInit Γ (p.cons e) = pathVerticesInit Γ p ++ [b] := rfl

@[simp] theorem pathVerticesInit_comp (Γ : SerreGraph) {a b c : Γ.V}
    (p : Γ.Path a b) (q : Γ.Path b c) :
    pathVerticesInit Γ (p.comp q) = pathVerticesInit Γ p ++ pathVerticesInit Γ q := by
  induction q with
  | nil => simp
  | cons q e ih => simp [Quiver.Path.comp_cons, ih]

@[simp] theorem length_pathVerticesInit (Γ : SerreGraph) {a b : Γ.V} (p : Γ.Path a b) :
    (pathVerticesInit Γ p).length = p.length := by
  induction p with
  | nil => simp
  | cons p e ih => simp [ih]

/-- Every vertex in `pathVerticesInit Γ p` is within distance `p.length` of the start `a`. -/
theorem dist_le_length_of_mem_pathVerticesInit (Γ : SerreGraph) {a b w : Γ.V}
    (p : Γ.Path a b) (hw : w ∈ pathVerticesInit Γ p) :
    Γ.dist a w ≤ p.length ∧ Nonempty (Γ.Path a w) := by
  induction p with
  | nil => simp at hw
  | @cons c d p e ih =>
    simp only [pathVerticesInit_cons, List.mem_append, List.mem_singleton,
      Quiver.Path.length_cons] at hw ⊢
    rcases hw with hw | rfl
    · obtain ⟨hd, hp⟩ := ih hw
      exact ⟨hd.trans (Nat.le_succ _), hp⟩
    · exact ⟨(SerreGraph.dist_le_length p).trans (Nat.le_succ _), ⟨p⟩⟩

private lemma exists_split_path_at (Γ : SerreGraph) {a b : Γ.V} (p : Γ.Path a b)
    (i : ℕ) (hi : i < p.length) :
    ∃ (w : Γ.V) (p₁ : Γ.Path a w) (p₂ : Γ.Path w b),
      p = p₁.comp p₂ ∧ p₁.length = i ∧ (pathVerticesInit Γ p)[i]'(by simpa) = w := by
  induction p generalizing i with
  | nil => simp at hi
  | @cons c d p e ih =>
    simp only [Quiver.Path.length_cons] at hi
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi' | rfl
    · obtain ⟨w, p₁, p₂, rfl, hlen, hget⟩ := ih i hi'
      refine ⟨w, p₁, p₂.cons e, rfl, hlen, ?_⟩
      simp only [pathVerticesInit_cons]
      rw [List.getElem_append_left (by simpa [hlen] using hi'), hget]
    · refine ⟨c, p, e.toPath, rfl, rfl, ?_⟩
      simp only [pathVerticesInit_cons]
      rw [List.getElem_append_right (by simp)]
      simp

private lemma exists_split_path_two (Γ : SerreGraph) {a b : Γ.V} (p : Γ.Path a b)
    {i j : ℕ} (hij : i < j) (hj : j < p.length) :
    ∃ (w₁ w₂ : Γ.V) (p₁ : Γ.Path a w₁) (p₂ : Γ.Path w₁ w₂) (p₃ : Γ.Path w₂ b),
      p = (p₁.comp p₂).comp p₃ ∧ p₁.length = i ∧ p₂.length = j - i ∧
      (pathVerticesInit Γ p)[i]'(by simpa using hij.trans hj) = w₁ ∧
      (pathVerticesInit Γ p)[j]'(by simpa using hj) = w₂ := by
  obtain ⟨w₂, q, p₃, rfl, hq, hgetj⟩ := exists_split_path_at Γ p j hj
  have hi' : i < q.length := hq.symm ▸ hij
  obtain ⟨w₁, p₁, p₂, rfl, hp₁, hgeti⟩ := exists_split_path_at Γ q i hi'
  refine ⟨w₁, w₂, p₁, p₂, p₃, rfl, hp₁, ?_, ?_, hgetj⟩
  · simp only [Quiver.Path.length_comp, hp₁] at hq
    omega
  · simp only [pathVerticesInit_comp] at hgeti ⊢
    rw [List.getElem_append_left
      (by rw [← pathVerticesInit_comp, length_pathVerticesInit, hq]; exact hij)]
    exact hgeti

/-- A closed Serre path `p : Γ.Path u u` is a simple loop when it has positive length, is
reduced, visits no undirected edge twice, and visits no interior vertex twice. -/
def IsSimpleLoop (Γ : SerreGraph) {u : Γ.V} (p : Γ.Path u u) : Prop :=
  1 ≤ p.length ∧ SerreGraph.Path.IsReduced Γ p ∧
    ((SerreGraph.Path.darts Γ p).map Γ.edge).Nodup ∧ (pathVerticesInit Γ p).Nodup

/-- Characterization of `IsSimpleLoop`. -/
theorem isSimpleLoop_iff (Γ : SerreGraph) {u : Γ.V} (p : Γ.Path u u) :
    IsSimpleLoop Γ p ↔
      1 ≤ p.length ∧ SerreGraph.Path.IsReduced Γ p ∧
        ((SerreGraph.Path.darts Γ p).map Γ.edge).Nodup ∧ (pathVerticesInit Γ p).Nodup :=
  Iff.rfl

private lemma darts_getElem_src_tgt (Γ : SerreGraph) {a b : Γ.V} (p : Γ.Path a b)
    (i : ℕ) (hi : i < p.length) :
    Γ.src ((SerreGraph.Path.darts Γ p)[i]'(by rw [SerreGraph.Path.length_darts]; exact hi)) =
      (pathVerticesInit Γ p)[i]'(by rw [length_pathVerticesInit]; exact hi) ∧
    (∀ (hi1 : i + 1 < p.length),
      Γ.tgt ((SerreGraph.Path.darts Γ p)[i]'(by rw [SerreGraph.Path.length_darts]; exact hi)) =
        (pathVerticesInit Γ p)[i + 1]'(by rw [length_pathVerticesInit]; exact hi1)) ∧
    (i + 1 = p.length →
      Γ.tgt ((SerreGraph.Path.darts Γ p)[i]'(by rw [SerreGraph.Path.length_darts]; exact hi)) =
        b) := by
  induction p generalizing i with
  | nil => simp at hi
  | @cons c d p e ih =>
    have hip : i < p.length + 1 := by simpa [Quiver.Path.length_cons] using hi
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hip) with hi' | rfl
    · obtain ⟨hs, ht1, ht2⟩ := ih i hi'
      simp only [SerreGraph.Path.darts_cons, pathVerticesInit_cons]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.getElem_append_left (by rw [SerreGraph.Path.length_darts]; exact hi'), hs,
          List.getElem_append_left (by rw [length_pathVerticesInit]; exact hi')]
      · intro hi1
        have hi1' : i + 1 < p.length + 1 := by
          simp only [Quiver.Path.length_cons] at hi1
          exact hi1
        rw [List.getElem_append_left (by rw [SerreGraph.Path.length_darts]; exact hi')]
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi1') with hlt | heq
        · rw [ht1 hlt, List.getElem_append_left (by rw [length_pathVerticesInit]; exact hlt)]
        · rw [ht2 heq, List.getElem_append_right (by rw [length_pathVerticesInit, heq])]
          simp [length_pathVerticesInit, heq]
      · intro hcontr
        have : p.length + 1 = i + 1 := by simpa [Quiver.Path.length_cons] using hcontr.symm
        omega
    · simp only [SerreGraph.Path.darts_cons, pathVerticesInit_cons]
      refine ⟨?_, fun hi1 ↦ ?_, fun _ ↦ ?_⟩
      · rw [List.getElem_append_right (by rw [SerreGraph.Path.length_darts]),
          List.getElem_append_right (by rw [length_pathVerticesInit])]
        simp [SerreGraph.Path.length_darts, length_pathVerticesInit, e.2.1]
      · exfalso
        simp [Quiver.Path.length_cons] at hi1
      · rw [List.getElem_append_right (by rw [SerreGraph.Path.length_darts])]
        simp [SerreGraph.Path.length_darts, e.2.2]

private lemma nodup_edges_of_nodup_vertices (Γ : SerreGraph) {u : Γ.V} (p : Γ.Path u u)
    (hred : SerreGraph.Path.IsReduced Γ p) (hnodup : (pathVerticesInit Γ p).Nodup) :
    ((SerreGraph.Path.darts Γ p).map Γ.edge).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij
  have hi' : i < p.length := by simpa [SerreGraph.Path.length_darts] using hi
  have hj' : j < p.length := by simpa [SerreGraph.Path.length_darts] using hj
  simp only [List.getElem_map] at hij
  rcases lt_trichotomy i j with hlt | rfl | hlt
  · exfalso
    have hverts := List.nodup_iff_injective_getElem.mp hnodup
    have hed : (SerreGraph.Path.darts Γ p)[i]'(by rw [SerreGraph.Path.length_darts]; exact hi') =
        (SerreGraph.Path.darts Γ p)[j]'(by rw [SerreGraph.Path.length_darts]; exact hj') ∨
        (SerreGraph.Path.darts Γ p)[i]'(by rw [SerreGraph.Path.length_darts]; exact hi') =
          Γ.rev ((SerreGraph.Path.darts Γ p)[j]'(by
            rw [SerreGraph.Path.length_darts]; exact hj')) :=
      (Γ.edge_eq_iff _ _).mp hij
    have his := darts_getElem_src_tgt Γ p i hi'
    have hjs := darts_getElem_src_tgt Γ p j hj'
    rcases hed with heq | hrev
    · have hvs : (pathVerticesInit Γ p)[i]'(by rw [length_pathVerticesInit]; exact hi') =
          (pathVerticesInit Γ p)[j]'(by rw [length_pathVerticesInit]; exact hj') := by
        rw [← his.1, ← hjs.1, heq]
      have hij' := congrArg Fin.val
        (@hverts ⟨i, by rw [length_pathVerticesInit]; exact hi'⟩
          ⟨j, by rw [length_pathVerticesInit]; exact hj'⟩ hvs)
      dsimp only at hij'
      omega
    · have hchain := (SerreGraph.Path.isReduced_iff_isChain Γ p).mp hred
      have hnotrev : ∀ k (hk : k + 1 < p.length),
          (SerreGraph.Path.darts Γ p)[k + 1]'(by rw [SerreGraph.Path.length_darts]; exact hk) ≠
            Γ.rev ((SerreGraph.Path.darts Γ p)[k]'(by
              rw [SerreGraph.Path.length_darts]; omega)) := fun k hk ↦
        List.isChain_iff_getElem.mp hchain k (by rw [SerreGraph.Path.length_darts]; exact hk)
      have hsrcj : Γ.src ((SerreGraph.Path.darts Γ p)[j]'(by
            rw [SerreGraph.Path.length_darts]; exact hj')) =
          Γ.tgt ((SerreGraph.Path.darts Γ p)[i]'(by
            rw [SerreGraph.Path.length_darts]; exact hi')) := by
        have := congrArg Γ.tgt hrev
        simpa [Γ.tgt_rev] using this.symm
      have hi1 : i + 1 < p.length := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) hj'
      have hj_eq : j = i + 1 := by
        have hvs : (pathVerticesInit Γ p)[j]'(by rw [length_pathVerticesInit]; exact hj') =
            (pathVerticesInit Γ p)[i + 1]'(by rw [length_pathVerticesInit]; exact hi1) := by
          rw [← hjs.1, hsrcj, his.2.1 hi1]
        exact congrArg Fin.val
          (@hverts ⟨j, by rw [length_pathVerticesInit]; exact hj'⟩
            ⟨i + 1, by rw [length_pathVerticesInit]; exact hi1⟩ hvs)
      subst hj_eq
      exact hnotrev i hj' (by rw [hrev, Γ.rev_rev])
  · rfl
  · exfalso
    have hij' : Γ.edge ((SerreGraph.Path.darts Γ p)[j]'(by
          rw [SerreGraph.Path.length_darts]; exact hj')) =
        Γ.edge ((SerreGraph.Path.darts Γ p)[i]'(by
          rw [SerreGraph.Path.length_darts]; exact hi')) := hij.symm
    have hverts := List.nodup_iff_injective_getElem.mp hnodup
    have hed : (SerreGraph.Path.darts Γ p)[j]'(by rw [SerreGraph.Path.length_darts]; exact hj') =
        (SerreGraph.Path.darts Γ p)[i]'(by rw [SerreGraph.Path.length_darts]; exact hi') ∨
        (SerreGraph.Path.darts Γ p)[j]'(by rw [SerreGraph.Path.length_darts]; exact hj') =
          Γ.rev ((SerreGraph.Path.darts Γ p)[i]'(by
            rw [SerreGraph.Path.length_darts]; exact hi')) :=
      (Γ.edge_eq_iff _ _).mp hij'
    have his := darts_getElem_src_tgt Γ p i hi'
    have hjs := darts_getElem_src_tgt Γ p j hj'
    rcases hed with heq | hrev
    · have hvs : (pathVerticesInit Γ p)[j]'(by rw [length_pathVerticesInit]; exact hj') =
          (pathVerticesInit Γ p)[i]'(by rw [length_pathVerticesInit]; exact hi') := by
        rw [← hjs.1, ← his.1, heq]
      have hij'' := congrArg Fin.val
        (@hverts ⟨j, by rw [length_pathVerticesInit]; exact hj'⟩
          ⟨i, by rw [length_pathVerticesInit]; exact hi'⟩ hvs)
      dsimp only at hij''
      omega
    · have hchain := (SerreGraph.Path.isReduced_iff_isChain Γ p).mp hred
      have hnotrev : ∀ k (hk : k + 1 < p.length),
          (SerreGraph.Path.darts Γ p)[k + 1]'(by rw [SerreGraph.Path.length_darts]; exact hk) ≠
            Γ.rev ((SerreGraph.Path.darts Γ p)[k]'(by
              rw [SerreGraph.Path.length_darts]; omega)) := fun k hk ↦
        List.isChain_iff_getElem.mp hchain k (by rw [SerreGraph.Path.length_darts]; exact hk)
      have hj1 : j + 1 < p.length := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) hi'
      have hsrci : Γ.src ((SerreGraph.Path.darts Γ p)[i]'(by
            rw [SerreGraph.Path.length_darts]; exact hi')) =
          Γ.tgt ((SerreGraph.Path.darts Γ p)[j]'(by
            rw [SerreGraph.Path.length_darts]; exact hj')) := by
        have := congrArg Γ.tgt hrev
        simpa [Γ.tgt_rev] using this.symm
      have hi_eq : i = j + 1 := by
        have hvs : (pathVerticesInit Γ p)[i]'(by rw [length_pathVerticesInit]; exact hi') =
            (pathVerticesInit Γ p)[j + 1]'(by rw [length_pathVerticesInit]; exact hj1) := by
          rw [← his.1, hsrci, hjs.2.1 hj1]
        exact congrArg Fin.val
          (@hverts ⟨i, by rw [length_pathVerticesInit]; exact hi'⟩
            ⟨j + 1, by rw [length_pathVerticesInit]; exact hj1⟩ hvs)
      subst hi_eq
      exact hnotrev j hi' (by rw [hrev, Γ.rev_rev])

/-- Every nonempty reduced closed path in a Serre graph contains a simple closed loop whose
length, darts, and vertices are bounded by those of the original path. -/
theorem exists_simpleLoop_of_isReduced (Γ : SerreGraph) :
    ∀ n : ℕ, ∀ {u : Γ.V} (p : Γ.Path u u), p.length = n → 1 ≤ p.length →
      SerreGraph.Path.IsReduced Γ p →
      ∃ (v : Γ.V) (c : Γ.Path v v),
        IsSimpleLoop Γ c ∧ c.length ≤ p.length ∧
        (∀ e ∈ SerreGraph.Path.darts Γ c, e ∈ SerreGraph.Path.darts Γ p) ∧
        (∀ w ∈ pathVerticesInit Γ c, w ∈ pathVerticesInit Γ p) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u p hlen hpos hred
    subst hlen
    by_cases hnodup : (pathVerticesInit Γ p).Nodup
    · exact ⟨u, p, ⟨hpos, hred, nodup_edges_of_nodup_vertices Γ p hred hnodup, hnodup⟩,
        le_rfl, fun _ h ↦ h, fun _ h ↦ h⟩
    · rw [List.nodup_iff_injective_getElem] at hnodup
      simp only [Function.Injective, not_forall] at hnodup
      obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, hij_eq, hij_ne⟩ := hnodup
      have hij_ne' : i ≠ j := fun h ↦ hij_ne (Fin.ext h)
      rcases lt_or_gt_of_ne hij_ne' with hij | hji
      · have hj' : j < p.length := by simpa using hj
        obtain ⟨w₁, w₂, p₁, q, p₃, hp, _, hq, hgi, hgj⟩ :=
          exists_split_path_two Γ p hij hj'
        have hw : w₁ = w₂ := hgi.symm.trans (hij_eq.trans hgj)
        subst hw
        have hq_red : SerreGraph.Path.IsReduced Γ q := by
          rw [hp] at hred
          exact (hred.of_comp_left Γ).of_comp_right Γ
        have hq_pos : 1 ≤ q.length := by omega
        have hq_lt : q.length < p.length := by omega
        obtain ⟨v, c, hc_simp, hc_len, hc_darts, hc_verts⟩ :=
          ih q.length hq_lt q rfl hq_pos hq_red
        refine ⟨v, c, hc_simp, hc_len.trans hq_lt.le, ?_, ?_⟩
        · intro e he
          have heq := hc_darts e he
          rw [hp]
          simp [heq]
        · intro w hw
          have hwq := hc_verts w hw
          rw [hp]
          simp [hwq]
      · have hi' : i < p.length := by simpa using hi
        obtain ⟨w₁, w₂, p₁, q, p₃, hp, _, hq, hgj, hgi⟩ :=
          exists_split_path_two Γ p hji hi'
        have hw : w₁ = w₂ := hgj.symm.trans (hij_eq.symm.trans hgi)
        subst hw
        have hq_red : SerreGraph.Path.IsReduced Γ q := by
          rw [hp] at hred
          exact (hred.of_comp_left Γ).of_comp_right Γ
        have hq_pos : 1 ≤ q.length := by omega
        have hq_lt : q.length < p.length := by omega
        obtain ⟨v, c, hc_simp, hc_len, hc_darts, hc_verts⟩ :=
          ih q.length hq_lt q rfl hq_pos hq_red
        refine ⟨v, c, hc_simp, hc_len.trans hq_lt.le, ?_, ?_⟩
        · intro e he
          have heq := hc_darts e he
          rw [hp]
          simp [heq]
        · intro w hw
          have hwq := hc_verts w hw
          rw [hp]
          simp [hwq]

end WalksAndSimpleLoops

section CayleyTreeAndBalls

/-- The right-multiplication action of `FreeGroup (Fin ℓ)` defining the Cayley tree `T_{2ℓ}`. -/
def cayleyPerm (ℓ : ℕ) : Fin ℓ → Equiv.Perm (FreeGroup (Fin ℓ)) :=
  fun j ↦ Equiv.mulRight (FreeGroup.of j)

@[simp] theorem cayleyPerm_apply (ℓ : ℕ) (j : Fin ℓ) (x : FreeGroup (Fin ℓ)) :
    cayleyPerm ℓ j x = x * FreeGroup.of j := rfl

@[simp] theorem cayleyPerm_symm_apply (ℓ : ℕ) (j : Fin ℓ) (x : FreeGroup (Fin ℓ)) :
    (cayleyPerm ℓ j)⁻¹ x = x * (FreeGroup.of j)⁻¹ := rfl

/-- Walking along `steps` in `cayleyPerm ℓ` from `u` multiplies `u` on the right by `walkWord`. -/
@[simp] theorem walkEnd_cayleyPerm (ℓ : ℕ) (u : FreeGroup (Fin ℓ))
    (steps : List (Option (Fin ℓ × Bool))) :
    walkEnd (cayleyPerm ℓ) u steps = u * walkWord steps := by
  induction steps generalizing u with
  | nil => simp
  | cons s steps ih =>
    cases s with
    | none => simp [ih]
    | some p =>
      rcases p with ⟨j, b⟩
      cases b
      · have hinv : FreeGroup.mk [(j, false)] = (FreeGroup.of j)⁻¹ :=
          (FreeGroup.inv_mk_singleton (j, true)).symm
        rw [walkEnd_cons, stepTarget_some, ih, walkWord_cons_some, Bool.cond_false,
          cayleyPerm_symm_apply, mul_assoc, hinv]
      · rw [walkEnd_cons, stepTarget_some, ih, walkWord_cons_some, Bool.cond_true,
          cayleyPerm_apply, mul_assoc]
        rfl

/-- The `2ℓ`-regular Cayley tree of `FreeGroup (Fin ℓ)` as a Serre multigraph. -/
def cayleyTree (ℓ : ℕ) : SerreGraph :=
  coverOfPerm ℓ (cayleyPerm ℓ)

/-- Definitional unfolding of `cayleyTree`. -/
theorem cayleyTree_def (ℓ : ℕ) : cayleyTree ℓ = coverOfPerm ℓ (cayleyPerm ℓ) := rfl

/-- `cayleyTree ℓ` is a Serre tree. -/
theorem isTree_cayleyTree (ℓ : ℕ) : (cayleyTree ℓ).IsTree := by
  rw [SerreGraph.isTree_iff]
  refine ⟨(cayleyTree ℓ).connected_iff.mpr ⟨⟨(1 : FreeGroup (Fin ℓ))⟩,
    (cayleyTree ℓ).preconnected_iff.mpr ?_⟩, ?_⟩
  · intro (a : FreeGroup (Fin ℓ)) (b : FreeGroup (Fin ℓ))
    have hend : walkEnd (cayleyPerm ℓ) a ((a⁻¹ * b).toWord.map some) = b := by
      rw [walkEnd_cayleyPerm, walkWord_def, List.filterMap_map]
      simp [FreeGroup.mk_toWord]
    exact ⟨(pathOfWord (cayleyPerm ℓ) a (a⁻¹ * b).toWord).cast rfl hend⟩
  · rw [SerreGraph.isAcyclic_iff]
    intro (u : FreeGroup (Fin ℓ)) p hp
    have hred : FreeGroup.IsReduced (wordOfPath p) := isReduced_wordOfPath hp
    have hwe : walkEnd (cayleyPerm ℓ) u ((wordOfPath p).map some) = u := walkEnd_wordOfPath p
    rw [walkEnd_cayleyPerm, walkWord_def, List.filterMap_map] at hwe
    have hfm : List.filterMap (id ∘ some) (wordOfPath p) = wordOfPath p := by
      simp
    rw [hfm] at hwe
    have hmk : FreeGroup.mk (wordOfPath p) = FreeGroup.mk [] :=
      (mul_eq_left.mp hwe).trans FreeGroup.one_eq_mk
    have hnil : wordOfPath p = [] := hred.eq_of_mk_eq FreeGroup.IsReduced.nil hmk
    have hlen : p.length = 0 := by
      have hwl : p.length = (wordOfPath p).length := (length_wordOfPath p).symm
      rw [hnil, List.length_nil] at hwl
      exact hwl
    exact Quiver.Path.eq_nil_of_length_zero p hlen

/-- Distance in `cayleyTree ℓ` equals word length of `u⁻¹ * v`. -/
theorem cayleyTree_dist (ℓ : ℕ) (u v : FreeGroup (Fin ℓ)) :
    (cayleyTree ℓ).dist u v = (u⁻¹ * v).toWord.length := by
  have hend : walkEnd (cayleyPerm ℓ) u ((u⁻¹ * v).toWord.map some) = v := by
    rw [walkEnd_cayleyPerm, walkWord_def, List.filterMap_map]
    simp [FreeGroup.mk_toWord]
  let q : (coverOfPerm ℓ (cayleyPerm ℓ)).Path u v :=
    (pathOfWord (cayleyPerm ℓ) u (u⁻¹ * v).toWord).cast rfl hend
  have hq : SerreGraph.Path.IsReduced (coverOfPerm ℓ (cayleyPerm ℓ)) q :=
    (SerreGraph.Path.isReduced_cast _ rfl hend _).mpr
      (isReduced_pathOfWord (cayleyPerm ℓ) u FreeGroup.isReduced_toWord)
  have hdist : (coverOfPerm ℓ (cayleyPerm ℓ)).dist u v = q.length :=
    (isTree_cayleyTree ℓ).isAcyclic.dist_eq_length hq
  have hlen : q.length = (u⁻¹ * v).toWord.length := by
    dsimp only [q]
    rw [length_path_cast, length_pathOfWord]
  exact hdist.trans hlen

/-- Branching factor `M_r = (2 * ℓ - 1) ^ r`. -/
def M_val (ℓ r : ℕ) : ℕ := (2 * ℓ - 1) ^ r

/-- Definitional unfolding of `M_val`. -/
theorem M_val_def (ℓ r : ℕ) : M_val ℓ r = (2 * ℓ - 1) ^ r := rfl

@[simp] theorem M_val_zero (ℓ : ℕ) : M_val ℓ 0 = 1 := pow_zero _

@[simp] theorem M_val_succ (ℓ r : ℕ) : M_val ℓ (r + 1) = (2 * ℓ - 1) * M_val ℓ r := pow_succ' _ _

/-- Closed ball `Λ_r` of radius `r` around `1` in `FreeGroup (Fin ℓ)`. -/
def ballTree (ℓ r : ℕ) : Type :=
  {w : FreeGroup (Fin ℓ) // w.toWord.length ≤ r}

/-- Sphere `∂Λ_r` of radius `r` around `1` in `FreeGroup (Fin ℓ)`. -/
def sphereTree (ℓ r : ℕ) : Type :=
  {w : FreeGroup (Fin ℓ) // w.toWord.length = r}

instance (ℓ r : ℕ) : DecidableEq (ballTree ℓ r) :=
  Subtype.instDecidableEq

instance (ℓ r : ℕ) : DecidableEq (sphereTree ℓ r) :=
  Subtype.instDecidableEq

/-- Predicate that a dart `(j, b)` out of `u : ballTree ℓ r` leaves `ballTree ℓ r`. -/
def isDangling (ℓ r : ℕ) (u : ballTree ℓ r) (j : Fin ℓ) (b : Bool) : Prop :=
  r < (u.1 * FreeGroup.mk [(j, b)]).toWord.length

/-- Definitional unfolding of `isDangling`. -/
theorem isDangling_def (ℓ r : ℕ) (u : ballTree ℓ r) (j : Fin ℓ) (b : Bool) :
    isDangling ℓ r u j b ↔ r < (u.1 * FreeGroup.mk [(j, b)]).toWord.length := Iff.rfl

instance (ℓ r : ℕ) (u : ballTree ℓ r) (j : Fin ℓ) (b : Bool) :
    Decidable (isDangling ℓ r u j b) :=
  inferInstanceAs (Decidable (r < (u.1 * FreeGroup.mk [(j, b)]).toWord.length))

/-- The subtype of vertices in `ballTree ℓ r` whose `(j, b)` dart leaves `ballTree ℓ r`. -/
def Dangling (ℓ r : ℕ) (j : Fin ℓ) (b : Bool) : Type :=
  {u : ballTree ℓ r // isDangling ℓ r u j b}

instance (ℓ r : ℕ) (j : Fin ℓ) (b : Bool) : DecidableEq (Dangling ℓ r j b) :=
  Subtype.instDecidableEq

/-- Word of `w * mk [(j, b)]` when `w` does not end in `(j, !b)`. -/
theorem toWord_mul_singleton_of_getLast?_ne {ℓ : ℕ} (w : FreeGroup (Fin ℓ))
    (j : Fin ℓ) (b : Bool) (h : w.toWord.getLast? ≠ some (j, !b)) :
    (w * FreeGroup.mk [(j, b)]).toWord = w.toWord ++ [(j, b)] := by
  have hred : FreeGroup.IsReduced (w.toWord ++ [(j, b)]) := by
    refine List.isChain_append.mpr ⟨FreeGroup.isReduced_toWord, List.isChain_singleton _, ?_⟩
    intro x hx y hy hxy
    simp only [Option.mem_def] at hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    rcases x with ⟨jx, bx⟩
    dsimp only at hxy
    subst hxy
    by_contra hne
    apply h
    rw [hx]
    have hbx : bx = !b := by cases bx <;> cases b <;> simp_all
    simp [hbx]
  nth_rw 1 [← FreeGroup.mk_toWord (x := w)]
  rw [FreeGroup.mul_mk, FreeGroup.toWord_mk, hred.reduce_eq]

private lemma toWord_mul_singleton_of_getLast?_eq {ℓ : ℕ} (w : FreeGroup (Fin ℓ))
    (j : Fin ℓ) (b : Bool) (h : w.toWord.getLast? = some (j, !b)) :
    (w * FreeGroup.mk [(j, b)]).toWord = w.toWord.dropLast := by
  have hne : w.toWord ≠ [] := by
    intro he
    simp [he] at h
  have hsplit : w.toWord = w.toWord.dropLast ++ [(j, !b)] := by
    have hlast : w.toWord.getLast hne = (j, !b) := by
      rw [← Option.some_inj, ← List.getLast?_eq_getLast_of_ne_nil hne, h]
    rw [← hlast]
    exact (List.dropLast_append_getLast hne).symm
  have hred : FreeGroup.IsReduced w.toWord.dropLast := by
    have hr : FreeGroup.IsReduced (w.toWord.dropLast ++ [(j, !b)]) :=
      hsplit ▸ FreeGroup.isReduced_toWord (x := w)
    exact hr.infix ⟨[], [(j, !b)], by simp⟩
  have hmul : w * FreeGroup.mk [(j, b)] = FreeGroup.mk w.toWord.dropLast := by
    rw [← eq_mul_inv_iff_mul_eq, FreeGroup.inv_mk_singleton, FreeGroup.mul_mk, ← hsplit,
      FreeGroup.mk_toWord]
  rw [hmul, FreeGroup.toWord_mk, hred.reduce_eq]

/-- Characterization of `isDangling` via word length and final letter. -/
theorem isDangling_iff (ℓ r : ℕ) (u : ballTree ℓ r) (j : Fin ℓ) (b : Bool) :
    isDangling ℓ r u j b ↔ u.1.toWord.length = r ∧ u.1.toWord.getLast? ≠ some (j, !b) := by
  rw [isDangling_def]
  by_cases hlast : u.1.toWord.getLast? = some (j, !b)
  · rw [toWord_mul_singleton_of_getLast?_eq u.1 j b hlast, List.length_dropLast]
    have h1 : u.1.toWord.length - 1 ≤ r := (Nat.sub_le _ _).trans u.2
    simp [hlast, h1.not_gt]
  · rw [toWord_mul_singleton_of_getLast?_ne u.1 j b hlast, List.length_append,
      List.length_singleton]
    have hu := u.2
    constructor
    · intro hlt
      exact ⟨by omega, hlast⟩
    · rintro ⟨hlen, _⟩
      omega

private lemma dangling_sigma_ext {α : Type*} {P : α → Type*}
    {a₁ a₂ : α} {u₁ : P a₁} {u₂ : P a₂} (ha : a₁ = a₂) (hu : HEq u₁ u₂) :
    (⟨a₁, u₁⟩ : Sigma P) = ⟨a₂, u₂⟩ := by
  subst ha
  subst hu
  rfl

private lemma heq_dangling_of_val_eq {ℓ r : ℕ} {c₁ c₂ : Fin ℓ × Bool} (hc : c₁ = c₂)
    {u₁ : Dangling ℓ r c₁.1 c₁.2} {u₂ : Dangling ℓ r c₂.1 c₂.2} (hu : u₁.1.1 = u₂.1.1) :
    HEq u₁ u₂ := by
  subst hc
  exact heq_of_eq (Subtype.ext (Subtype.ext hu))

private lemma heq_dangling_sub_of_val_eq {ℓ r : ℕ} {j : Fin ℓ} {b : Bool}
    {c₁ c₂ : {c : Fin ℓ × Bool // c ≠ (j, !b)}}
    (hc : c₁ = c₂) {u₁ : Dangling ℓ r c₁.1.1 c₁.1.2} {u₂ : Dangling ℓ r c₂.1.1 c₂.1.2}
    (hu : u₁.1.1 = u₂.1.1) :
    HEq u₁ u₂ := by
  subst hc
  exact heq_of_eq (Subtype.ext (Subtype.ext hu))

/-- Equivalence between `Dangling ℓ 0 j b` and `Unit`. -/
def danglingZeroEquiv (ℓ : ℕ) (j : Fin ℓ) (b : Bool) : Dangling ℓ 0 j b ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨⟨1, by simp⟩, (isDangling_iff ℓ 0 ⟨1, by simp⟩ j b).2 (by simp)⟩
  left_inv u := by
    apply Subtype.ext
    apply Subtype.ext
    have h0 : u.1.1.toWord.length = 0 := Nat.le_zero.mp u.1.2
    have hnil : u.1.1.toWord = [] := List.length_eq_zero_iff.mp h0
    rw [← FreeGroup.mk_toWord (x := u.1.1), hnil, ← FreeGroup.one_eq_mk]
  right_inv _ := rfl

/-- Recursive decomposition of `Dangling ℓ (r + 1) j b`. -/
def danglingSuccEquiv (ℓ r : ℕ) (j : Fin ℓ) (b : Bool) :
    Dangling ℓ (r + 1) j b ≃
      Σ c : {c : Fin ℓ × Bool // c ≠ (j, !b)}, Dangling ℓ r c.1.1 c.1.2 where
  toFun u :=
    let hu := (isDangling_iff ℓ (r + 1) u.1 j b).1 u.2
    have hne : u.1.1.toWord ≠ [] := by
      intro h0
      simp [h0] at hu
    let c : Fin ℓ × Bool := u.1.1.toWord.getLast hne
    have hc : c ≠ (j, !b) := by
      intro heq
      apply hu.2
      rw [List.getLast?_eq_getLast_of_ne_nil hne]
      exact congrArg some heq
    let v : FreeGroup (Fin ℓ) := FreeGroup.mk u.1.1.toWord.dropLast
    have hv_word : v.toWord = u.1.1.toWord.dropLast := by
      have hsplit : u.1.1.toWord.dropLast ++ [c] = u.1.1.toWord :=
        List.dropLast_append_getLast hne
      have hred : FreeGroup.IsReduced u.1.1.toWord.dropLast :=
        FreeGroup.isReduced_toWord.infix ⟨[], [c], by simpa using hsplit⟩
      rw [FreeGroup.toWord_mk, hred.reduce_eq]
    have hv_len : v.toWord.length = r := by
      rw [hv_word, List.length_dropLast, hu.1]
      simp
    have hv_last : v.toWord.getLast? ≠ some (c.1, !c.2) := by
      intro hlast
      have hsplit : u.1.1.toWord = u.1.1.toWord.dropLast ++ [c] :=
        (List.dropLast_append_getLast hne).symm
      have hred : FreeGroup.IsReduced (u.1.1.toWord.dropLast ++ [c]) := by
        simpa [← hsplit] using FreeGroup.isReduced_toWord (x := u.1.1)
      have hdrop_ne : u.1.1.toWord.dropLast ≠ [] := by
        intro h0
        rw [hv_word, h0] at hlast
        simp at hlast
      have hc2 : u.1.1.toWord.dropLast.getLast hdrop_ne = (c.1, !c.2) := by
        rw [← Option.some_inj, ← List.getLast?_eq_getLast_of_ne_nil hdrop_ne, ← hv_word, hlast]
      have hadj := List.isChain_append.mp hred |>.2.2 _
        (List.getLast?_eq_getLast_of_ne_nil hdrop_ne) c rfl
      have hfst : (u.1.1.toWord.dropLast.getLast hdrop_ne).1 = c.1 := by rw [hc2]
      have hsnd := hadj hfst
      rw [hc2] at hsnd
      cases hc2_b : c.2 <;> simp [hc2_b] at hsnd
    ⟨⟨c, hc⟩, ⟨⟨v, hv_len.le⟩, (isDangling_iff ℓ r ⟨v, hv_len.le⟩ c.1 c.2).2 ⟨hv_len, hv_last⟩⟩⟩
  invFun
    | ⟨⟨c, hc⟩, ⟨v, hv⟩⟩ =>
      have hv' := (isDangling_iff ℓ r v c.1 c.2).1 hv
      have hword : (v.1 * FreeGroup.mk [c]).toWord = v.1.toWord ++ [c] :=
        toWord_mul_singleton_of_getLast?_ne v.1 c.1 c.2 hv'.2
      have hlen : (v.1 * FreeGroup.mk [c]).toWord.length = r + 1 := by
        rw [hword, List.length_append, List.length_singleton, hv'.1]
      have hlast : (v.1 * FreeGroup.mk [c]).toWord.getLast? ≠ some (j, !b) := by
        rw [hword, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
        simpa using hc
      ⟨⟨v.1 * FreeGroup.mk [c], hlen.le⟩,
        (isDangling_iff ℓ (r + 1) _ j b).2 ⟨hlen, hlast⟩⟩
  left_inv u := by
    apply Subtype.ext
    apply Subtype.ext
    have hu := (isDangling_iff ℓ (r + 1) u.1 j b).1 u.2
    have hne : u.1.1.toWord ≠ [] := by intro h0; simp [h0] at hu
    simp only
    rw [FreeGroup.mul_mk, List.dropLast_append_getLast hne, FreeGroup.mk_toWord]
  right_inv x := by
    rcases x with ⟨⟨c, hc⟩, ⟨⟨v, hv⟩, hvd⟩⟩
    have hv' := (isDangling_iff ℓ r ⟨v, hv⟩ c.1 c.2).1 hvd
    have hword : (v * FreeGroup.mk [c]).toWord = v.toWord ++ [c] :=
      toWord_mul_singleton_of_getLast?_ne v c.1 c.2 hv'.2
    have hne : (v * FreeGroup.mk [c]).toWord ≠ [] := by
      rw [hword]
      exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    have hlast : (v * FreeGroup.mk [c]).toWord.getLast hne = c := by
      rw [← Option.some_inj, ← List.getLast?_eq_getLast_of_ne_nil hne, hword,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
    have hdrop : (v * FreeGroup.mk [c]).toWord.dropLast = v.toWord := by
      rw [hword, List.dropLast_append_of_ne_nil (List.cons_ne_nil c []),
        List.dropLast_singleton, List.append_nil]
    refine dangling_sigma_ext (Subtype.ext hlast)
      (heq_dangling_sub_of_val_eq (Subtype.ext hlast) ?_)
    dsimp only
    rw [hdrop, FreeGroup.mk_toWord]

/-- Recursive `Fintype` instance witness for `Dangling ℓ r j b`. -/
@[instance_reducible]
def fintypeDangling (ℓ : ℕ) : ∀ r j b, Fintype (Dangling ℓ r j b)
  | 0, j, b => Fintype.ofEquiv Unit (danglingZeroEquiv ℓ j b).symm
  | r + 1, j, b =>
    let _ := fun c : {c : Fin ℓ × Bool // c ≠ (j, !b)} ↦ fintypeDangling ℓ r c.1.1 c.1.2
    Fintype.ofEquiv _ (danglingSuccEquiv ℓ r j b).symm

instance (ℓ r : ℕ) (j : Fin ℓ) (b : Bool) : Fintype (Dangling ℓ r j b) :=
  fintypeDangling ℓ r j b

/-- Exact cardinality of `Dangling ℓ r j b`: `(2 * ℓ - 1) ^ r`. -/
theorem card_dangling (ℓ r : ℕ) (j : Fin ℓ) (b : Bool) :
    Fintype.card (Dangling ℓ r j b) = M_val ℓ r := by
  induction r generalizing j b with
  | zero =>
    rw [Fintype.card_congr (danglingZeroEquiv ℓ j b), Fintype.card_unit, M_val_zero]
  | succ r ih =>
    rw [Fintype.card_congr (danglingSuccEquiv ℓ r j b), Fintype.card_sigma]
    simp only [ih, Finset.sum_const, Finset.card_univ, smul_eq_mul, M_val_succ]
    congr 1
    rw [Fintype.card_subtype_compl, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_unique]
    ring_nf

/-- Equivalence between `sphereTree ℓ (r + 1)` and `Σ c : Fin ℓ × Bool, Dangling ℓ r c.1 c.2`. -/
def sphereSuccEquiv (ℓ r : ℕ) :
    sphereTree ℓ (r + 1) ≃ Σ c : Fin ℓ × Bool, Dangling ℓ r c.1 c.2 where
  toFun u :=
    have hne : u.1.toWord ≠ [] := by
      intro h0
      have h2 := u.2
      rw [h0, List.length_nil] at h2
      omega
    let c : Fin ℓ × Bool := u.1.toWord.getLast hne
    let v : FreeGroup (Fin ℓ) := FreeGroup.mk u.1.toWord.dropLast
    have hv_word : v.toWord = u.1.toWord.dropLast := by
      have hsplit : u.1.toWord.dropLast ++ [c] = u.1.toWord :=
        List.dropLast_append_getLast hne
      have hred : FreeGroup.IsReduced u.1.toWord.dropLast :=
        FreeGroup.isReduced_toWord.infix ⟨[], [c], by simpa using hsplit⟩
      rw [FreeGroup.toWord_mk, hred.reduce_eq]
    have hv_len : v.toWord.length = r := by
      rw [hv_word, List.length_dropLast, u.2]
      simp
    have hv_last : v.toWord.getLast? ≠ some (c.1, !c.2) := by
      intro hlast
      have hsplit : u.1.toWord = u.1.toWord.dropLast ++ [c] :=
        (List.dropLast_append_getLast hne).symm
      have hred : FreeGroup.IsReduced (u.1.toWord.dropLast ++ [c]) := by
        simpa [← hsplit] using FreeGroup.isReduced_toWord (x := u.1)
      have hdrop_ne : u.1.toWord.dropLast ≠ [] := by
        intro h0
        rw [hv_word, h0] at hlast
        simp at hlast
      have hc2 : u.1.toWord.dropLast.getLast hdrop_ne = (c.1, !c.2) := by
        rw [← Option.some_inj, ← List.getLast?_eq_getLast_of_ne_nil hdrop_ne, ← hv_word, hlast]
      have hadj := List.isChain_append.mp hred |>.2.2 _
        (List.getLast?_eq_getLast_of_ne_nil hdrop_ne) c rfl
      have hfst : (u.1.toWord.dropLast.getLast hdrop_ne).1 = c.1 := by rw [hc2]
      have hsnd := hadj hfst
      rw [hc2] at hsnd
      cases hc2_b : c.2 <;> simp [hc2_b] at hsnd
    ⟨c, ⟨⟨v, hv_len.le⟩, (isDangling_iff ℓ r ⟨v, hv_len.le⟩ c.1 c.2).2 ⟨hv_len, hv_last⟩⟩⟩
  invFun
    | ⟨c, ⟨v, hv⟩⟩ =>
      have hv' := (isDangling_iff ℓ r v c.1 c.2).1 hv
      have hword : (v.1 * FreeGroup.mk [c]).toWord = v.1.toWord ++ [c] :=
        toWord_mul_singleton_of_getLast?_ne v.1 c.1 c.2 hv'.2
      have hlen : (v.1 * FreeGroup.mk [c]).toWord.length = r + 1 := by
        rw [hword, List.length_append, List.length_singleton, hv'.1]
      ⟨v.1 * FreeGroup.mk [c], hlen⟩
  left_inv u := by
    apply Subtype.ext
    have hne : u.1.toWord ≠ [] := by
      intro h0
      have h2 := u.2
      rw [h0, List.length_nil] at h2
      omega
    simp only
    rw [FreeGroup.mul_mk, List.dropLast_append_getLast hne, FreeGroup.mk_toWord]
  right_inv x := by
    rcases x with ⟨c, ⟨⟨v, hv⟩, hvd⟩⟩
    have hv' := (isDangling_iff ℓ r ⟨v, hv⟩ c.1 c.2).1 hvd
    have hword : (v * FreeGroup.mk [c]).toWord = v.toWord ++ [c] :=
      toWord_mul_singleton_of_getLast?_ne v c.1 c.2 hv'.2
    have hne : (v * FreeGroup.mk [c]).toWord ≠ [] := by
      rw [hword]
      exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    have hlast : (v * FreeGroup.mk [c]).toWord.getLast hne = c := by
      rw [← Option.some_inj, ← List.getLast?_eq_getLast_of_ne_nil hne, hword,
        List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
    have hdrop : (v * FreeGroup.mk [c]).toWord.dropLast = v.toWord := by
      rw [hword, List.dropLast_append_of_ne_nil (List.cons_ne_nil c []),
        List.dropLast_singleton, List.append_nil]
    refine dangling_sigma_ext hlast (heq_dangling_of_val_eq hlast ?_)
    change FreeGroup.mk (v * FreeGroup.mk [c]).toWord.dropLast = v
    rw [hdrop, FreeGroup.mk_toWord]

/-- Equivalence between `sphereTree ℓ 0` and `Unit`. -/
def sphereZeroEquiv (ℓ : ℕ) : sphereTree ℓ 0 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨1, by simp⟩
  left_inv u := by
    apply Subtype.ext
    have hnil : u.1.toWord = [] := List.length_eq_zero_iff.mp u.2
    rw [← FreeGroup.mk_toWord (x := u.1), hnil, ← FreeGroup.one_eq_mk]
  right_inv _ := rfl

instance (ℓ r : ℕ) : Fintype (sphereTree ℓ r) :=
  match r with
  | 0 => Fintype.ofEquiv Unit (sphereZeroEquiv ℓ).symm
  | r + 1 => Fintype.ofEquiv _ (sphereSuccEquiv ℓ r).symm

/-- Decomposition of `ballTree ℓ r` into spheres of radii `0 ≤ k ≤ r`. -/
def ballTreeEquivSigma (ℓ r : ℕ) :
    ballTree ℓ r ≃ Σ k : Fin (r + 1), sphereTree ℓ k.1 where
  toFun u := ⟨⟨u.1.toWord.length, Nat.lt_succ_of_le u.2⟩, ⟨u.1, rfl⟩⟩
  invFun x := ⟨x.2.1, by have h1 := x.1.2; have h2 := x.2.2; omega⟩
  left_inv u := by apply Subtype.ext; rfl
  right_inv x := by
    rcases x with ⟨⟨k, hk⟩, ⟨w, hw⟩⟩
    dsimp only at hw
    subst hw
    rfl

instance (ℓ r : ℕ) : Fintype (ballTree ℓ r) :=
  Fintype.ofEquiv _ (ballTreeEquivSigma ℓ r).symm

/-- Equation `(2.1)` for `∂Λ_r`: `#(∂Λ_r) = 2 * ℓ * (2 * ℓ - 1) ^ (r - 1)` for `r ≥ 1`. -/
theorem card_sphereTree (ℓ : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    Fintype.card (sphereTree ℓ r) = 2 * ℓ * M_val ℓ (r - 1) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  rw [Fintype.card_congr (sphereSuccEquiv ℓ r'), Fintype.card_sigma]
  simp only [card_dangling, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, smul_eq_mul, Nat.succ_sub_one]
  ring

/-- Equation `(2.1)` for `Λ_r`: `(ℓ - 1) * #(Λ_r) = ℓ * M_r - 1` for `2 ≤ ℓ`. -/
theorem card_ballTree {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (r : ℕ) :
    (ℓ - 1) * Fintype.card (ballTree ℓ r) = ℓ * M_val ℓ r - 1 := by
  induction r with
  | zero =>
    rw [Fintype.card_congr (ballTreeEquivSigma ℓ 0), Fintype.card_sigma]
    simp [Fintype.card_congr (sphereZeroEquiv ℓ)]
  | succ r ih =>
    have hsplit : Fintype.card (ballTree ℓ (r + 1)) =
        Fintype.card (ballTree ℓ r) + Fintype.card (sphereTree ℓ (r + 1)) := by
      rw [Fintype.card_congr (ballTreeEquivSigma ℓ (r + 1)),
        Fintype.card_congr (ballTreeEquivSigma ℓ r), Fintype.card_sigma, Fintype.card_sigma,
        Fin.sum_univ_castSucc]
      simp
    rw [hsplit, mul_add, ih, card_sphereTree ℓ (Nat.succ_pos r), Nat.succ_sub_one]
    have hℓ1 : 1 ≤ ℓ := by omega
    have hpos1 : 1 ≤ ℓ * M_val ℓ r :=
      Nat.succ_le_of_lt (Nat.mul_pos (by omega) (pow_pos (by omega) r))
    have hpos2 : 1 ≤ ℓ * ((2 * ℓ - 1) * M_val ℓ r) :=
      Nat.succ_le_of_lt (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (pow_pos (by omega) r)))
    rw [M_val_succ]
    zify [hℓ1, hℓ, hpos1, hpos2, show 1 ≤ 2 * ℓ by omega]
    ring

/-- Universal ball-size bound: in any `coverOfPerm ℓ σ`, the reachable ball of radius `R` around
`α` has cardinality at most `#(ballTree ℓ R)`. -/
theorem card_ball_coverOfPerm_le {V : Type*} (ℓ : ℕ) (σ : Fin ℓ → Equiv.Perm V) (α : V) (R : ℕ) :
    Nat.card {w : V // Nonempty ((coverOfPerm ℓ σ).Path α w) ∧ (coverOfPerm ℓ σ).dist α w ≤ R} ≤
      Fintype.card (ballTree ℓ R) := by
  let f : ballTree ℓ R → V := fun u ↦ walkEnd σ α (u.1.toWord.map some)
  have hsurj : ∀ w : {w : V // Nonempty ((coverOfPerm ℓ σ).Path α w) ∧
      (coverOfPerm ℓ σ).dist α w ≤ R}, ∃ u : ballTree ℓ R, f u = w.1 := by
    rintro ⟨w, hpath, hdist⟩
    obtain ⟨p, hp⟩ := SerreGraph.exists_length_eq_dist hpath
    let q := SerreGraph.Path.reduce (coverOfPerm ℓ σ) p
    have hq_red : SerreGraph.Path.IsReduced (coverOfPerm ℓ σ) q :=
      SerreGraph.Path.isReduced_reduce _ _
    have hq_len : q.length ≤ R :=
      (SerreGraph.Path.length_reduce_le _ p).trans (hp.symm ▸ hdist)
    have hword_red : FreeGroup.IsReduced (wordOfPath q) := isReduced_wordOfPath hq_red
    have hword_len : (FreeGroup.mk (wordOfPath q)).toWord.length ≤ R := by
      rw [FreeGroup.toWord_mk, hword_red.reduce_eq, length_wordOfPath]
      exact hq_len
    refine ⟨⟨FreeGroup.mk (wordOfPath q), hword_len⟩, ?_⟩
    change walkEnd σ α ((FreeGroup.mk (wordOfPath q)).toWord.map some) = w
    rw [FreeGroup.toWord_mk, hword_red.reduce_eq]
    exact walkEnd_wordOfPath q
  let f' : {w : V // Nonempty ((coverOfPerm ℓ σ).Path α w) ∧
      (coverOfPerm ℓ σ).dist α w ≤ R} → ballTree ℓ R := fun w ↦ (hsurj w).choose
  have hf'_inj : Function.Injective f' := fun w₁ w₂ heq ↦ by
    apply Subtype.ext
    have h1 : f (f' w₁) = w₁.1 := (hsurj w₁).choose_spec
    have h2 : f (f' w₂) = w₂.1 := (hsurj w₂).choose_spec
    rw [← h1, ← h2, heq]
  exact (Nat.card_le_card_of_injective f' hf'_inj).trans (by simp)

end CayleyTreeAndBalls

end Papers.arxiv_2011_05770
