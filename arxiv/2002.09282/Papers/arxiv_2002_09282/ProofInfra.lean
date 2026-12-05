module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Chen, "Homotopy Type Theory in
   Isabelle", arXiv:2002.09282, https://arxiv.org/abs/2002.09282. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.DFS.TopologicalSort
public import Papers.arxiv_2002_09282.ObjectLogic

/-!
# Proof Infrastructure: Implicits, Proof-Term Abstraction, Topological Sorting & Calculational Types

Formalizes Section 3 (`sec:proof-infrastructure`, `main.tex:241-293`) of Joshua Chen,
*Homotopy Type Theory in Isabelle* (`arXiv:2002.09282`).

## Main definitions

* `Papers.arxiv_2002_09282.idImplicit`: implicit identity notation `x ={} y` (`main.tex:257`).
* `Papers.arxiv_2002_09282.TelescopeOver`, `iterPi`, `iterLam`, `iterApp`: dependent telescopes
  and iterated `Π`-abstraction / application (`main.tex:266-275`).
* `Papers.arxiv_2002_09282.depRel`, `depAdj`, `sortIndices`: subterm dependency relation `≲`
  and topological sorting of unordered Isar contexts (`main.tex:283`) via
  `Cslib.Algorithms.Lean.DFS.topologicalSort`.
* `Papers.arxiv_2002_09282.CalculationalType`, `CalcChain`, `ObjCalculationalType`:
  calculational types `(T, ⋄)` and transitive chains for propositional equality and homotopies
  (`main.tex:291-293`).

## Main results

* `idImplicit_elaborate`: instantiating implicit holes resolves `Id_i` to `Id A x y`.
* `abstract_open_to_closed`, `instantiate_closed_to_open`, `abstract_instantiate_conv`:
  isomorphism via `Π`-introduction/elimination between open derivations in a telescope and closed
  `Π`-terms (`main.tex:271`), plus pushing sorted assumptions into elimination motives
  (`main.tex:278-284`).
* `sortIndices_isTopologicalOrder_iff`: `sortIndices` yields a dependency-respecting ordering iff
  the subterm dependency relation `≲` is acyclic (`main.tex:283`).
* `CalcChain.eval`, `CalculationalType.homotopy`: transitive chain composition and closure of
  calculational types under pointwise homotopy (`main.tex:291-293`).
-/

public section

namespace Papers.arxiv_2002_09282

/-! ### Implicits and Elaboration (`main.tex:252-265`) -/

/-- Implicit equality template `x ={} y` (`Id_i`, `main.tex:257`) with hole `?0` for the type. -/
@[expose] public def idImplicit (x y : Term) : Term :=
  .idTy (.metaVar 0) x y

/-- Applying a metavariable substitution to a hole-free term leaves it unchanged. -/
theorem Term.substMeta_eq_of_metaVars_empty {σ : ℕ → Term} {t : Term} (ht : t.metaVars = ∅) :
    Term.substMeta σ t = t := by
  induction t with
  | bvar _ | fvar _ | univ _ => rfl
  | metaVar m =>
      exfalso
      have hm : m ∈ (Term.metaVar m).metaVars := by simp
      rw [ht] at hm
      exact Finset.notMem_empty m hm
  | pi A B ihA ihB =>
      rcases Finset.union_eq_empty.mp ht with ⟨h1, h2⟩
      simp [ihA h1, ihB h2]
  | lam A b ihA ihb =>
      rcases Finset.union_eq_empty.mp ht with ⟨h1, h2⟩
      simp [ihA h1, ihb h2]
  | app f a ihf iha =>
      rcases Finset.union_eq_empty.mp ht with ⟨h1, h2⟩
      simp [ihf h1, iha h2]
  | sig A B ihA ihB =>
      rcases Finset.union_eq_empty.mp ht with ⟨h1, h2⟩
      simp [ihA h1, ihB h2]
  | pair a b iha ihb =>
      rcases Finset.union_eq_empty.mp ht with ⟨h1, h2⟩
      simp [iha h1, ihb h2]
  | sigInd A B C f p ihA ihB ihC ihf ihp =>
      rcases Finset.union_eq_empty.mp ht with ⟨h1, h5⟩
      rcases Finset.union_eq_empty.mp h1 with ⟨h1, h4⟩
      rcases Finset.union_eq_empty.mp h1 with ⟨h1, h3⟩
      rcases Finset.union_eq_empty.mp h1 with ⟨h1, h2⟩
      simp [ihA h1, ihB h2, ihC h3, ihf h4, ihp h5]
  | idTy A a b ihA iha ihb =>
      rcases Finset.union_eq_empty.mp ht with ⟨h1, h3⟩
      rcases Finset.union_eq_empty.mp h1 with ⟨h1, h2⟩
      simp [ihA h1, iha h2, ihb h3]
  | refl A a ihA iha =>
      rcases Finset.union_eq_empty.mp ht with ⟨h1, h2⟩
      simp [ihA h1, iha h2]
  | idInd A C d a b p ihA ihC ihd iha ihb ihp =>
      rcases Finset.union_eq_empty.mp ht with ⟨h1, h6⟩
      rcases Finset.union_eq_empty.mp h1 with ⟨h1, h5⟩
      rcases Finset.union_eq_empty.mp h1 with ⟨h1, h4⟩
      rcases Finset.union_eq_empty.mp h1 with ⟨h1, h3⟩
      rcases Finset.union_eq_empty.mp h1 with ⟨h1, h2⟩
      simp [ihA h1, ihC h2, ihd h3, iha h4, ihb h5, ihp h6]

/-- Elaborating `idImplicit x y` with `?0 := A` yields `Id A x y` with no remaining holes
(`main.tex:257-260`). -/
theorem idImplicit_elaborate (A x y : Term)
    (hA : A.metaVars = ∅) (hx : x.metaVars = ∅) (hy : y.metaVars = ∅) :
    Term.substMeta (fun _ ↦ A) (idImplicit x y) = .idTy A x y ∧
      (Term.substMeta (fun _ ↦ A) (idImplicit x y)).metaVars = ∅ := by
  have heq : Term.substMeta (fun _ ↦ A) (idImplicit x y) = .idTy A x y := by
    simp [idImplicit, Term.substMeta_eq_of_metaVars_empty hx,
      Term.substMeta_eq_of_metaVars_empty hy]
  refine ⟨heq, ?_⟩
  rw [heq]
  simp [hA, hx, hy]

/-! ### Proof Terms & `Π`-Abstraction Isomorphism (`main.tex:266-275`) -/

/-- Well-formed dependent telescope `Δ` extending a base context `Γ₀` (stored innermost-first:
head `(x, A)` is the innermost variable, whose type `A` is well-formed in `Δ' ++ Γ₀`). -/
inductive TelescopeOver (Γ₀ : Ctx) : Ctx → Prop where
  /-- Empty telescope over `Γ₀`. -/
  | nil : TelescopeOver Γ₀ []
  /-- Extend a telescope with a fresh variable `x : A` typed in `Δ ++ Γ₀`. -/
  | cons {Δ : Ctx} {x : ℕ} {A : Term} {i : Lvl} :
      TelescopeOver Γ₀ Δ →
      x ∉ ctxFreeVars (Δ ++ Γ₀) →
      x ∉ A.freeVars →
      Derives (Δ ++ Γ₀) A (.univ i) →
      TelescopeOver Γ₀ ((x, A) :: Δ)

/-- Iterated `Π`-type closure over an innermost-first telescope `Δ` (`main.tex:271, 282`). -/
@[expose] public def iterPi : Ctx → Term → Term
  | [], B => B
  | (x, A) :: Δ, B => iterPi Δ (.pi A (Term.close0 x B))

/-- Iterated `λ`-abstraction over an innermost-first telescope `Δ` (`main.tex:271-275`). -/
@[expose] public def iterLam : Ctx → Term → Term
  | [], t => t
  | (x, A) :: Δ, t => iterLam Δ (.lam A (Term.close0 x t))

/-- Iterated application of a closed `Π`-term `f` to the variables of `Δ` (`main.tex:271`). -/
@[expose] public def iterApp (f : Term) : Ctx → Term
  | [] => f
  | (x, _) :: Δ => .app (iterApp f Δ) (.fvar x)

private theorem not_mem_ctxFreeVars_all {Γ : Ctx} {x : ℕ} (hx : x ∉ ctxFreeVars Γ) :
    ∀ p ∈ Γ, p.1 ≠ x ∧ x ∉ p.2.freeVars := by
  induction Γ with
  | nil => intro p hp; exact absurd hp (List.not_mem_nil)
  | cons q qs ih =>
      rcases q with ⟨y, A⟩
      simp only [ctxFreeVars_cons, Finset.mem_insert, Finset.mem_union, not_or] at hx
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨Ne.symm hx.1, hx.2.1⟩
      · exact ih hx.2.2 p hp

/-- Single-step `Π`-introduction closing a fresh head variable `x` from `(x, A) :: Γ`. -/
theorem Derives.piIntro_close {Γ : Ctx} {x : ℕ} {A t B : Term} {i : Lvl}
    (hxΓ : x ∉ ctxFreeVars Γ) (hxA : x ∉ A.freeVars)
    (hA : Derives Γ A (.univ i)) (ht : Derives ((x, A) :: Γ) t B) :
    Derives Γ (.lam A (Term.close0 x t)) (.pi A (Term.close0 x B)) := by
  obtain ⟨dA⟩ := hA
  have hlcT : Term.LocallyClosed t := ht.lc.1
  have hlcB : Term.LocallyClosed B := ht.lc.2
  have hlcA : Term.LocallyClosed A := dA.lc.1
  have hfreshΓ := not_mem_ctxFreeVars_all hxΓ
  let L : Finset ℕ := insert x (ctxFreeVars Γ ∪ A.freeVars ∪ t.freeVars ∪ B.freeVars)
  have hbody : ∀ y, y ∉ L →
      Derives ((y, A) :: Γ)
        (Term.open0 (.fvar y) (Term.close0 x t))
        (Term.open0 (.fvar y) (Term.close0 x B)) := by
    intro y hy
    have hne : y ≠ x := fun h ↦ hy (by simp [L, h])
    change Derives ((y, A) :: Γ) (Term.openBVar 0 (.fvar y) (Term.closeFVar 0 x t))
      (Term.openBVar 0 (.fvar y) (Term.closeFVar 0 x B))
    rw [Term.openBVar_closeFVar_eq_substFVar hlcT,
      Term.openBVar_closeFVar_eq_substFVar hlcB]
    have hvar : Derives ((y, A) :: Γ) (.fvar y) A := ⟨.var (List.mem_cons_self ..) hlcA⟩
    have htWeak : Derives ((x, A) :: (y, A) :: Γ) t B :=
      ht.mono fun p hp ↦ by
        rcases List.mem_cons.mp hp with rfl | hp
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)
    have hΓ' : ∀ p ∈ (y, A) :: Γ, p.1 ≠ x ∧ x ∉ p.2.freeVars := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hne, hxA⟩
      · exact hfreshΓ p hp
    exact Derives.subst_head hxA hΓ' hvar htWeak
  exact ⟨.piIntro L dA fun y hy ↦ Classical.choice (hbody y hy)⟩

/-- Proof-term abstraction (`(def)` modifier / pushing assumptions into `Π`, `main.tex:271-284`):
any open derivation `Δ ++ Γ₀ ⊢ t : B` over a telescope `Δ` abstracts to a derivation
`Γ₀ ⊢ iterLam Δ t : iterPi Δ B`. -/
theorem abstract_open_to_closed {Γ₀ Δ : Ctx} (hTel : TelescopeOver Γ₀ Δ) {t B : Term}
    (ht : Derives (Δ ++ Γ₀) t B) :
    Derives Γ₀ (iterLam Δ t) (iterPi Δ B) := by
  induction hTel generalizing t B with
  | nil => exact ht
  | cons hTel' hxΓ hxA hA ih =>
      exact ih (Derives.piIntro_close hxΓ hxA hA ht)

/-- Reverse direction of the `Π`-abstraction isomorphism (`main.tex:271`): any derivation
`Γ₀ ⊢ f : iterPi Δ B` instantiates to an open derivation `Δ ++ Γ₀ ⊢ iterApp f Δ : B`. -/
theorem instantiate_closed_to_open {Γ₀ Δ : Ctx} (hTel : TelescopeOver Γ₀ Δ) {f B : Term}
    (hf : Derives Γ₀ f (iterPi Δ B)) (hlcB : Term.LocallyClosed B) :
    Derives (Δ ++ Γ₀) (iterApp f Δ) B := by
  induction hTel generalizing B with
  | nil => exact hf
  | @cons Δ' x A i hTel' _ _ hA ih =>
      have hlcA : Term.LocallyClosed A := hA.lc.1
      have hlcPi : Term.LocallyClosed (.pi A (Term.close0 x B)) :=
        ⟨hlcA, Term.lcAt_closeFVar hlcB⟩
      have hstep : Derives (Δ' ++ Γ₀) (iterApp f Δ') (.pi A (Term.close0 x B)) := ih hf hlcPi
      obtain ⟨df⟩ := hstep
      have df' : Deriv ((x, A) :: Δ' ++ Γ₀) (iterApp f Δ') (.pi A (Term.close0 x B)) :=
        df.mono fun _ hp ↦ List.mem_cons_of_mem _ hp
      have dx : Deriv ((x, A) :: Δ' ++ Γ₀) (.fvar x) A := .var (List.mem_cons_self ..) hlcA
      have happ : Deriv ((x, A) :: Δ' ++ Γ₀) (.app (iterApp f Δ') (.fvar x))
          (Term.openBVar 0 (.fvar x) (Term.closeFVar 0 x B)) := .piElim df' dx
      rw [Term.openBVar_closeFVar_self hlcB] at happ
      exact ⟨happ⟩

/-- Every type occurring in a well-formed telescope `TelescopeOver Γ₀ Δ` is locally closed. -/
theorem TelescopeOver.lc {Γ₀ Δ : Ctx} (hTel : TelescopeOver Γ₀ Δ) :
    ∀ p ∈ Δ, Term.LocallyClosed p.2 := by
  induction hTel with
  | nil => intro p hp; exact absurd hp (List.not_mem_nil)
  | cons _ _ _ hA ih =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hA.lc.1
      · exact ih p hp

/-- Applying the abstracted proof term `iterLam Δ t` back to the context variables of `Δ`
reduces judgmentally to `t` (`main.tex:271`). -/
theorem abstract_instantiate_conv {Δ : Ctx} (hΔ : ∀ p ∈ Δ, Term.LocallyClosed p.2)
    {t : Term} (hlc : Term.LocallyClosed t) :
    Conv (iterApp (iterLam Δ t) Δ) t := by
  induction Δ generalizing t with
  | nil => exact .refl t
  | cons p Δ' ih =>
      rcases p with ⟨x, A⟩
      have hlcA : Term.LocallyClosed A := hΔ (x, A) (List.mem_cons_self ..)
      have hΔ' : ∀ q ∈ Δ', Term.LocallyClosed q.2 :=
        fun q hq ↦ hΔ q (List.mem_cons_of_mem _ hq)
      have hlcLam : Term.LocallyClosed (.lam A (Term.close0 x t)) :=
        ⟨hlcA, Term.lcAt_closeFVar hlc⟩
      have h1 : Conv (iterApp (iterLam Δ' (.lam A (Term.close0 x t))) Δ')
          (.lam A (Term.close0 x t)) := ih hΔ' hlcLam
      have h2 : Conv (.app (iterApp (iterLam Δ' (.lam A (Term.close0 x t))) Δ') (.fvar x))
          (.app (.lam A (Term.close0 x t)) (.fvar x)) := .congApp h1 (.refl _)
      have h3 : Conv (.app (.lam A (Term.close0 x t)) (.fvar x)) t := by
        simpa [Term.openBVar_closeFVar_self hlc] using
          (Conv.betaPi A (Term.close0 x t) (.fvar x) (Term.lcAt_closeFVar hlc) trivial)
      exact .trans h2 h3

/-- Pushing a sorted telescope `Δ` of free-floating Isar assumptions into an elimination motive
`C` yields an equivalent elimination goal (`main.tex:278-284`). -/
theorem elim_push_assumptions_iff {Γ₀ Δ : Ctx} {a : ℕ} {A C : Term}
    (hTel : TelescopeOver ((a, A) :: Γ₀) Δ) (hlcC : Term.LocallyClosed C) :
    (∃ t : Term, Derives (Δ ++ (a, A) :: Γ₀) t C) ↔
      (∃ e : Term, Derives ((a, A) :: Γ₀) e (iterPi Δ C)) :=
  ⟨fun ⟨t, ht⟩ ↦ ⟨iterLam Δ t, abstract_open_to_closed hTel ht⟩,
    fun ⟨e, he⟩ ↦ ⟨iterApp e Δ, instantiate_closed_to_open hTel he hlcC⟩⟩

/-! ### Context Dependency Relation `≲` & Topological Sort (`main.tex:282-284`) -/

/-- Subterm dependency relation `≲` on an indexed unordered Isar context (`main.tex:283`):
premise `i` precedes premise `j` (`t_i : T_i ≲ t_j : T_j`) iff `fvar (ctx i).1` is a subterm of
`(ctx j).2`. -/
@[expose] public def depRel {n : ℕ} (ctx : Fin n → ℕ × Term) (i j : Fin n) : Prop :=
  Term.isSubterm (.fvar (ctx i).1) (ctx j).2

/-- Executable adjacency list for the dependency graph `(Fin n, depRel ctx)`, feeding directly
into `Cslib.Algorithms.Lean.DFS.topologicalSort`. -/
@[expose] public def depAdj {n : ℕ} (ctx : Fin n → ℕ × Term) (i : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun j ↦ decide ((ctx i).1 ∈ (ctx j).2.freeVars))

/-- `Edge (depAdj ctx)` coincides exactly with the subterm dependency relation `depRel ctx`. -/
theorem edge_depAdj_iff {n : ℕ} (ctx : Fin n → ℕ × Term) (i j : Fin n) :
    Cslib.Algorithms.Lean.DFS.Edge (depAdj ctx) i j ↔ depRel ctx i j := by
  simp [Cslib.Algorithms.Lean.DFS.Edge, depAdj, depRel, Term.isSubterm_fvar_iff]

/-- Topologically sorted premise indices (outermost-first) computed via
`Cslib.Algorithms.Lean.DFS.topologicalSort` (`main.tex:283`). -/
@[expose] public def sortIndices {n : ℕ} (ctx : Fin n → ℕ × Term) : List (Fin n) :=
  Cslib.Algorithms.Lean.DFS.topologicalSort (depAdj ctx) (List.finRange n)

/-- Ordered Isar context (innermost-first, ready for `iterPi` / `iterLam`) produced by
topological sorting of `ctx` along `≲` (`main.tex:282-284`). -/
@[expose] public def sortContext {n : ℕ} (ctx : Fin n → ℕ × Term) : Ctx :=
  ((sortIndices ctx).map ctx).reverse

/-- **Topological Sort Correctness for Unordered Isar Contexts (`main.tex:283`)**:
`sortIndices ctx` is a valid topological order respecting all subterm dependencies `≲` if and only
if the dependency relation `depRel ctx` is acyclic (proved directly via
`Cslib.Algorithms.Lean.DFS.isTopologicalOrder_topologicalSort_iff`). -/
theorem sortIndices_isTopologicalOrder_iff {n : ℕ} (ctx : Fin n → ℕ × Term) :
    Cslib.Algorithms.Lean.DFS.IsTopologicalOrder (depAdj ctx) (sortIndices ctx) ↔
      Relation.Acyclic (depRel ctx) := by
  have hrel : Cslib.Algorithms.Lean.DFS.Edge (depAdj ctx) = depRel ctx := by
    funext i j
    exact propext (edge_depAdj_iff ctx i j)
  rw [← hrel]
  exact Cslib.Algorithms.Lean.DFS.isTopologicalOrder_topologicalSort_iff List.mem_finRange

/-- Every acyclic unordered Isar context sorts into a duplicate-free permutation of all `n`
premises in which every typing dependency `t_i : T_i ≲ t_j : T_j` places `i` before `j`
(`main.tex:283`). -/
theorem sortIndices_respects_dep {n : ℕ} (ctx : Fin n → ℕ × Term)
    (hacyc : Relation.Acyclic (depRel ctx)) :
    (sortIndices ctx).Nodup ∧
      (∀ i : Fin n, i ∈ sortIndices ctx) ∧
      (sortIndices ctx).length = n ∧
      (∀ i j : Fin n, depRel ctx i j → List.Sublist [i, j] (sortIndices ctx)) := by
  have hord := (sortIndices_isTopologicalOrder_iff ctx).mpr hacyc
  refine ⟨hord.nodup, hord.mem,
    Cslib.Algorithms.Lean.DFS.length_topologicalSort_finRange (depAdj ctx), ?_⟩
  intro i j hij
  exact hord.sublist i j ((edge_depAdj_iff ctx i j).mpr hij)

/-! ### Calculational Types and Transitive Chains (`main.tex:286-293`) -/

universe u v w

/-- A semantic calculational type on `A` (`main.tex:291`): a binary family `rel : A → A → Type v`
equipped with transitive composition `comp`. -/
structure CalculationalType (A : Type u) : Type (max u (v + 1)) where
  /-- Binary relation type family `T(x, y)`. -/
  rel : A → A → Type v
  /-- Composition operator `⋄ : T(x, y) → T(y, z) → T(x, z)` expressing transitivity. -/
  comp : ∀ {x y z : A}, rel x y → rel y z → rel x z

/-- A finite nonempty calculational chain `x₀ ~ x₁ ~ … ~ xₙ` modeling Isar's
`have … also have … finally show` chains (`main.tex:292`). -/
inductive CalcChain {A : Type u} (T : CalculationalType.{u, v} A) :
    A → A → Type (max u v) where
  /-- Single-step chain `x ~ y`. -/
  | single {x y : A} (r : T.rel x y) : CalcChain T x y
  /-- Multi-step chain extending `x ~ y` by `y ~ … ~ z`. -/
  | cons {x y z : A} (r : T.rel x y) (rest : CalcChain T y z) : CalcChain T x z

/-- Collapse a calculational chain into a single proof of `T.rel x y` (`main.tex:292`). -/
@[expose] public def CalcChain.eval {A : Type u} {T : CalculationalType.{u, v} A} :
    {x y : A} → CalcChain T x y → T.rel x y
  | _, _, .single r => r
  | _, _, .cons r rest => T.comp r rest.eval

/-- Pointwise homotopy `(x : A) → T.rel (f x) (g x)` inherits a calculational type structure
(`main.tex:293`: supporting chains of homotopies `f ~ g`). -/
@[expose] public def CalculationalType.homotopy {A : Type u} {B : A → Type v}
    (T : ∀ x : A, CalculationalType.{v, w} (B x)) :
    CalculationalType.{max u v, max u w} (∀ x : A, B x) where
  rel f g := ∀ x : A, (T x).rel (f x) (g x)
  comp h₁ h₂ x := (T x).comp (h₁ x) (h₂ x)

/-- Object-logic calculational type `T : A → A → U i` with composition operator
`comp : Π (x y z : A), T x y → T y z → T x z` inside `IsabelleHoTTSystem` (`main.tex:291`). -/
structure ObjCalculationalType (Γ : Ctx) (A : Term) (i : Lvl) : Type where
  /-- Binary type family `T` (`bvar 1` for `x`, `bvar 0` for `y`). -/
  rel : Term
  /-- Proof term for transitivity `⋄`. -/
  comp : Term
  /-- Type formation `Γ ⊢ A : U i`. -/
  hA : Derives Γ A (.univ i)
  /-- Family formation `Γ ⊢ T(x, y) : U i` for `x, y : A`. -/
  hRel : ∀ x y : Term, Derives Γ x A → Derives Γ y A → Derives Γ (Term.open2 x y rel) (.univ i)
  /-- Transitivity rule `Γ ⊢ comp(x, y, z, r₁, r₂) : T(x, z)`. -/
  hComp : ∀ x y z r₁ r₂ : Term,
    Derives Γ x A → Derives Γ y A → Derives Γ z A →
    Derives Γ r₁ (Term.open2 x y rel) → Derives Γ r₂ (Term.open2 y z rel) →
    Derives Γ (.app (.app (.app (.app (.app comp x) y) z) r₁) r₂) (Term.open2 x z rel)

/-- Composing a finite list of object-logic calculational steps in `ObjCalculationalType`
(`main.tex:291-292`). -/
theorem ObjCalculationalType.chain_derives {Γ : Ctx} {A : Term} {i : Lvl}
    (T : ObjCalculationalType Γ A i) :
    ∀ (steps : List (Term × Term × Term)) (hne : steps ≠ []),
      (∀ s ∈ steps, Derives Γ s.1 A ∧ Derives Γ s.2.1 A ∧
        Derives Γ s.2.2 (Term.open2 s.1 s.2.1 T.rel)) →
      (∀ k : ℕ, (hk : k + 1 < steps.length) →
        (steps[k]'(Nat.lt_of_succ_lt hk)).2.1 = (steps[k + 1]'hk).1) →
      ∃ p : Term,
        Derives Γ p (Term.open2 (steps.head hne).1 (steps.getLast hne).2.1 T.rel) := by
  intro steps
  induction steps with
  | nil => intro hne; exact absurd rfl hne
  | cons s rest ih =>
      intro _ hall hlink
      cases rest with
      | nil =>
          have hs := hall s (List.mem_cons_self ..)
          exact ⟨s.2.2, hs.2.2⟩
      | cons s' rest' =>
          have hne' : s' :: rest' ≠ [] := List.cons_ne_nil _ _
          have hall' : ∀ u ∈ s' :: rest', Derives Γ u.1 A ∧ Derives Γ u.2.1 A ∧
              Derives Γ u.2.2 (Term.open2 u.1 u.2.1 T.rel) :=
            fun u hu ↦ hall u (List.mem_cons_of_mem _ hu)
          have hlink' : ∀ k : ℕ, (hk : k + 1 < (s' :: rest').length) →
              ((s' :: rest')[k]'(Nat.lt_of_succ_lt hk)).2.1 = ((s' :: rest')[k + 1]'hk).1 := by
            intro k hk
            exact hlink (k + 1) (Nat.succ_lt_succ hk)
          obtain ⟨p, hp⟩ := ih hne' hall' hlink'
          have hs := hall s (List.mem_cons_self ..)
          have hlast := hall' ((s' :: rest').getLast hne') (List.getLast_mem hne')
          have hjoin : s.2.1 = s'.1 := hlink 0 (by simp)
          rw [hjoin] at hs
          refine ⟨.app (.app (.app (.app (.app T.comp s.1) s'.1)
            ((s' :: rest').getLast hne').2.1) s.2.2) p, ?_⟩
          simpa [List.head_cons, List.getLast_cons hne'] using
            T.hComp s.1 s'.1 ((s' :: rest').getLast hne').2.1 s.2.2 p
              hs.1 hs.2.1 hlast.2.1 hs.2.2 hp

end Papers.arxiv_2002_09282
