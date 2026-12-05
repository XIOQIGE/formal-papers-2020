module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Pardo G. and Gabriel A. Silva,
   "A category theory approach using preradicals to model information flows in networks",
   arXiv:2012.02886 (v1), https://arxiv.org/abs/2012.02886. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied. See
   README.md. -/

public import Papers.arxiv_2012_02886.Preliminaries
public import Papers.arxiv_2012_02886.Preradicals

/-!
# Multi-Source Multi-Sink Persistence, Corollary 4.4, and $\omega$ Indirect Information

Formalization of Section 4 (lines 343–427) of Pardo G. and Silva (`arXiv:2012.02886v1`,
`main.tex`) under standard Lean axioms:
1. **Cone/cocone factorization** (lines 343–368): `cone_factorizes_through_source`,
   `cone_source_factorizations_eq`, `cocone_factorizes_through_sink`,
   `cocone_sink_factorizations_eq`.
2. **Source product $\delta$ & $\underline{M}$** (lines 369–382): `DagSource`, `DagSink`,
   `coneSourceProductMap`, `proj_comp_coneSourceProductMap`, `coneSourceProductMap_unique`,
   `sourceProj_surjective`, `comap_cone_π_top_eq_comap_sourceProductMap`, `limitSourceProductMap`,
   `underlineSubmodule`, `underlineSubmodule_eq_top`.
3. **Extended diagram & Prop. 4.3** (lines 384–409): `ExtendedDagVertex`,
   `extendedDag`, `isAcyclic_extendedDag`, `isSource_extendedDag_iff`, `isSink_extendedDag_iff`,
   `extendedGModuleRep`, `isCommutativeRep_extendedGModuleRep`, `extendedCommutativeGModule`,
   `extendedDag_path_lim_colim_decomp`, `multiSource_persistence_eq_diagramAlpha`.
4. **Corollary 4.4 & $l = 0$ erratum** (lines 411–418): `sourceSubsetPaths`,
   `sourceSubset_diagramAlphaRestricted_eq_iSup`, `corollary_sourceSubset_persistence_eq`,
   `sourceSubset_diagramAlphaRestricted_empty`, `exists_multiSource_empty_subset_ne_persistence`,
   `sinkSubsetPaths`, `sinkSubset_diagramAlphaRestricted_eq_iSup`, `sinkSubset_persistence_eq`.
5. **$\omega$-preradicals** (lines 420–426): `omegaPreradical_persistenceMap_comm`,
   `extendedDiagram_omega_comm`, `extendedDiagram_omega_limNode_eq`.

## Formalization notes
- **Corollary 4.4 boundary erratum (`arXiv:2012.02886v1`, lines 411–418)**: Corollary 4.4 allows
  $l = 0$ ($T = \emptyset$), where restricted $\alpha$ is $\bot$
  (`sourceSubset_diagramAlphaRestricted_empty`), yet a 2-source 2-sink hourglass over $\mathbb{Q}$
  (`exists_multiSource_empty_subset_ne_persistence`) has $P(M) \neq \bot$; nonempty subsets
  ($1 \le l < n$) recover $P(M)$.
- **Sink/source wording (line 411) & connectivity**: Line 411 mentions "sinks" before writing the
  source-subset formula (both versions are proved); Proposition 4.3 and Corollary 4.4 assume $D$ is
  finite, nonempty, acyclic, and weakly preconnected.
-/

public section

universe u v w

namespace Papers.arxiv_2012_02886

open CategoryTheory CategoryTheory.Limits

/-! ### 1. Finite DAG Reachability and Cone/Cocone Factorization -/

section ConeCoconeFactorization
variable {K : Type u} [Ring K] {V : Type v} {D : Digraph V}

private theorem exists_isSource_path [Finite V] (hacyc : D.IsAcyclic) (j : V) :
    ∃ s : V, D.IsSource s ∧ Nonempty (Quiver.Path (⟨s⟩ : DagVertex D) ⟨j⟩) := by
  have : IsTrans V (Relation.TransGen D.Adj) := ⟨fun _ _ _ ↦ Relation.TransGen.trans⟩
  have : Std.Irrefl (Relation.TransGen D.Adj) := ⟨hacyc⟩
  refine (Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen D.Adj)).induction
    (C := fun v ↦ ∃ s : V, D.IsSource s ∧ Nonempty (Quiver.Path (⟨s⟩ : DagVertex D) ⟨v⟩)) j
    fun v ih ↦ ?_
  by_cases hv : D.IsSource v
  · exact ⟨v, hv, ⟨.nil⟩⟩
  · rw [Digraph.isSource_iff] at hv; push Not at hv
    obtain ⟨u, huv⟩ := hv; obtain ⟨s, hs, ⟨p⟩⟩ := ih u (.single huv)
    exact ⟨s, hs, ⟨p.cons (DagVertex.homOfAdj huv)⟩⟩

private theorem exists_isSink_path [Finite V] (hacyc : D.IsAcyclic) (j : V) :
    ∃ t : V, D.IsSink t ∧ Nonempty (Quiver.Path (⟨j⟩ : DagVertex D) ⟨t⟩) := by
  have : IsTrans V (flip (Relation.TransGen D.Adj)) := ⟨fun _ _ _ h₁ h₂ ↦ h₂.trans h₁⟩
  have : Std.Irrefl (flip (Relation.TransGen D.Adj)) := ⟨hacyc⟩
  refine (Finite.wellFounded_of_trans_of_irrefl (flip (Relation.TransGen D.Adj))).induction
    (C := fun v ↦ ∃ t : V, D.IsSink t ∧ Nonempty (Quiver.Path (⟨v⟩ : DagVertex D) ⟨t⟩)) j
    fun v ih ↦ ?_
  by_cases hv : D.IsSink v
  · exact ⟨v, hv, ⟨.nil⟩⟩
  · rw [Digraph.isSink_iff] at hv; push Not at hv
    obtain ⟨w, hvw⟩ := hv; obtain ⟨t, ht, ⟨q⟩⟩ := ih w (.single hvw)
    exact ⟨t, ht, ⟨(DagVertex.homOfAdj hvw).toPath.comp q⟩⟩

/-- Every leg `c.π.app ⟨j⟩` of a cone `c` over `M.rep` on a finite acyclic `D` factorizes through
`c.π.app ⟨s⟩` for some source `s` of `D`. -/
theorem cone_factorizes_through_source [Finite V] (hacyc : D.IsAcyclic)
    (M : CommutativeGModule.{u, v, max u v w} K D) (c : Cone M.rep) (j : V) :
    ∃ (s : V) (_ : D.IsSource s) (p : Quiver.Path (⟨s⟩ : DagVertex D) ⟨j⟩),
      c.π.app ⟨s⟩ ≫ M.rep.map p = c.π.app ⟨j⟩ := by
  obtain ⟨s, hs, ⟨p⟩⟩ := exists_isSource_path hacyc j; exact ⟨s, hs, p, c.w p⟩

/-- Any two factorizations of `c.π.app ⟨j⟩` through paths from `s₁` and `s₂` agree. -/
theorem cone_source_factorizations_eq (M : CommutativeGModule.{u, v, max u v w} K D)
    (c : Cone M.rep) (s₁ s₂ j : V) (p₁ : Quiver.Path (⟨s₁⟩ : DagVertex D) ⟨j⟩)
    (p₂ : Quiver.Path (⟨s₂⟩ : DagVertex D) ⟨j⟩) :
    c.π.app ⟨s₁⟩ ≫ M.rep.map p₁ = c.π.app ⟨s₂⟩ ≫ M.rep.map p₂ := (c.w p₁).trans (c.w p₂).symm

/-- Every co-leg `k.ι.app ⟨j⟩` of a cocone `k` under `M.rep` on a finite acyclic `D` factorizes
through `k.ι.app ⟨t⟩` for some sink `t` of `D`. -/
theorem cocone_factorizes_through_sink [Finite V] (hacyc : D.IsAcyclic)
    (M : CommutativeGModule.{u, v, max u v w} K D) (k : Cocone M.rep) (j : V) :
    ∃ (t : V) (_ : D.IsSink t) (q : Quiver.Path (⟨j⟩ : DagVertex D) ⟨t⟩),
      M.rep.map q ≫ k.ι.app ⟨t⟩ = k.ι.app ⟨j⟩ := by
  obtain ⟨t, ht, ⟨q⟩⟩ := exists_isSink_path hacyc j; exact ⟨t, ht, q, k.w q⟩

/-- Any two factorizations of `k.ι.app ⟨j⟩` through paths into `t₁` and `t₂` agree. -/
theorem cocone_sink_factorizations_eq (M : CommutativeGModule.{u, v, max u v w} K D)
    (k : Cocone M.rep) (j t₁ t₂ : V) (q₁ : Quiver.Path (⟨j⟩ : DagVertex D) ⟨t₁⟩)
    (q₂ : Quiver.Path (⟨j⟩ : DagVertex D) ⟨t₂⟩) :
    M.rep.map q₁ ≫ k.ι.app ⟨t₁⟩ = M.rep.map q₂ ≫ k.ι.app ⟨t₂⟩ := (k.w q₁).trans (k.w q₂).symm

end ConeCoconeFactorization

/-! ### 2. Product of Source Objects, Canonical Map $\delta$, and $\underline{M}$ -/

section SourceProduct

/-- Subtype of source vertices of `D`. -/
abbrev DagSource {V : Type v} (D : Digraph V) : Type v := {s : V // D.IsSource s}
/-- Subtype of sink vertices of `D`. -/
abbrev DagSink {V : Type v} (D : Digraph V) : Type v := {t : V // D.IsSink t}

variable {K : Type u} [Ring K] {V : Type v} {D : Digraph V}

/-- Canonical `K`-linear map $\delta : C \to \prod_{s} W_s$ induced by a cone `c` over `M.rep`. -/
def coneSourceProductMap (M : CommutativeGModule.{u, v, max u v w} K D) (c : Cone M.rep) :
    c.pt →ₗ[K] (∀ s : DagSource D, ↥(M.rep.obj ⟨s.1⟩)) :=
  LinearMap.pi fun s ↦ (c.π.app ⟨s.1⟩).hom
/-- Definitional unfolding of `coneSourceProductMap`. -/
lemma coneSourceProductMap_def (M : CommutativeGModule.{u, v, max u v w} K D) (c : Cone M.rep) :
    coneSourceProductMap M c = LinearMap.pi fun s : DagSource D ↦ (c.π.app ⟨s.1⟩).hom := by rfl
@[simp, grind =] theorem coneSourceProductMap_apply (M : CommutativeGModule.{u, v, max u v w} K D)
    (c : Cone M.rep) (x : c.pt) (s : DagSource D) :
    coneSourceProductMap M c x s = (c.π.app ⟨s.1⟩).hom x := by rfl

/-- Coordinate projection $\rho_s \circ \delta = \eta_s$ for every source `s : DagSource D`. -/
@[simp, grind =] theorem proj_comp_coneSourceProductMap
    (M : CommutativeGModule.{u, v, max u v w} K D) (c : Cone M.rep) (s : DagSource D) :
    (LinearMap.proj s).comp (coneSourceProductMap M c) = (c.π.app ⟨s.1⟩).hom := by ext x; rfl

/-- Uniqueness of `coneSourceProductMap M c`. -/
theorem coneSourceProductMap_unique (M : CommutativeGModule.{u, v, max u v w} K D)
    (c : Cone M.rep) (δ : c.pt →ₗ[K] (∀ s : DagSource D, ↥(M.rep.obj ⟨s.1⟩)))
    (hδ : ∀ s : DagSource D, (LinearMap.proj s).comp δ = (c.π.app ⟨s.1⟩).hom) :
    δ = coneSourceProductMap M c := by
  ext x s; exact congrArg (fun f : c.pt →ₗ[K] ↥(M.rep.obj ⟨s.1⟩) ↦ f x) (hδ s)

/-- Every coordinate projection $\rho_s : \prod_i W_{s_i} \to W_s$ onto a source is surjective. -/
theorem sourceProj_surjective (M : CommutativeGModule.{u, v, max u v w} K D) (s : DagSource D) :
    Function.Surjective
      (LinearMap.proj (R := K) (φ := fun i : DagSource D ↦ ↥(M.rep.obj ⟨i.1⟩)) s) := by
  classical
  intro y; exact ⟨Pi.single s y, by simp [LinearMap.proj_apply]⟩

/-- Verification of $\eta_s^{-1}(W_s) = (\rho_s \circ \delta)^{-1}(W_s) =
\delta^{-1}(\rho_s^{-1}(W_s)) = \delta^{-1}(\prod W_{s_i})$. -/
theorem comap_cone_π_top_eq_comap_sourceProductMap
    (M : CommutativeGModule.{u, v, max u v w} K D) (c : Cone M.rep) (s : DagSource D) :
    (⊤ : Submodule K ↥(M.rep.obj ⟨s.1⟩)).comap (c.π.app ⟨s.1⟩).hom =
      (⊤ : Submodule K (∀ i : DagSource D, ↥(M.rep.obj ⟨i.1⟩))).comap
        (coneSourceProductMap M c) :=
  (congrArg (Submodule.comap · ⊤) (proj_comp_coneSourceProductMap M c s).symm).trans <|
    (Submodule.comap_comp _ _ _).trans <|
      congrArg (Submodule.comap (coneSourceProductMap M c)) (Submodule.comap_top _)

/-- Canonical map $\delta : \lim(M) \to \prod_s W_s$ for the limiting cone of `M.rep`. -/
noncomputable def limitSourceProductMap (M : CommutativeGModule.{u, v, max u v w} K D) :
    ↥(limit M.rep) →ₗ[K] (∀ s : DagSource D, ↥(M.rep.obj ⟨s.1⟩)) :=
  coneSourceProductMap M (limit.cone M.rep)
/-- Definitional unfolding of `limitSourceProductMap`. -/
lemma limitSourceProductMap_def (M : CommutativeGModule.{u, v, max u v w} K D) :
    limitSourceProductMap M = coneSourceProductMap M (limit.cone M.rep) := by rfl
@[simp, grind =] theorem limitSourceProductMap_apply
    (M : CommutativeGModule.{u, v, max u v w} K D) (x : ↥(limit M.rep)) (s : DagSource D) :
    limitSourceProductMap M x s = (limit.π M.rep ⟨s.1⟩).hom x := by rfl

/-- The submodule $\underline{M} := \delta^{-1}\!\left(\prod_s W_s\right) \le \lim(M)$. -/
noncomputable def underlineSubmodule (M : CommutativeGModule.{u, v, max u v w} K D) :
    Submodule K ↥(limit M.rep) :=
  (⊤ : Submodule K (∀ s : DagSource D, ↥(M.rep.obj ⟨s.1⟩))).comap (limitSourceProductMap M)
/-- Definitional unfolding of `underlineSubmodule`. -/
lemma underlineSubmodule_def (M : CommutativeGModule.{u, v, max u v w} K D) :
    underlineSubmodule M = (⊤ : Submodule K _).comap (limitSourceProductMap M) := by rfl
/-- $\underline{M}$ coincides with the full submodule $\top \le \lim(M)$. -/
@[simp, grind =] theorem underlineSubmodule_eq_top
    (M : CommutativeGModule.{u, v, max u v w} K D) : underlineSubmodule M = ⊤ := by
  rw [underlineSubmodule_def, Submodule.comap_top]

end SourceProduct

/-! ### 3. Extended Single-Source Single-Sink Diagram and Proposition 4.3 -/

section ExtendedDiagram
variable {K : Type u} [Ring K] {V : Type v} {D : Digraph V}

/-- Vertex type adjoining $\lim(M)$ (`limNode`) and $\mathrm{colim}(M)$ (`colimNode`) to `V`. -/
inductive ExtendedDagVertex (V : Type v) : Type v
  | limNode | inner : V → ExtendedDagVertex V | colimNode
  deriving DecidableEq

/-- Extended digraph adding edges `limNode → inner s` (`D.IsSource s`) and
`inner t → colimNode` (`D.IsSink t`). -/
@[expose] def extendedDag {V : Type v} (D : Digraph V) : Digraph (ExtendedDagVertex V) where
  Adj x y := match x, y with
    | .limNode, .inner s => D.IsSource s
    | .inner u, .inner v => D.Adj u v
    | .inner t, .colimNode => D.IsSink t
    | _, _ => False
/-- Definitional unfolding of `extendedDag`. -/
lemma extendedDag_def (D : Digraph V) :
    extendedDag D = ⟨fun x y ↦ match x, y with
      | .limNode, .inner s => D.IsSource s
      | .inner u, .inner v => D.Adj u v
      | .inner t, .colimNode => D.IsSink t
      | _, _ => False⟩ := rfl
@[simp, grind =] theorem extendedDag_adj_limNode_inner (D : Digraph V) (s : V) :
    (extendedDag D).Adj .limNode (.inner s) ↔ D.IsSource s := .rfl
@[simp, grind =] theorem extendedDag_adj_inner_inner (D : Digraph V) (u v : V) :
    (extendedDag D).Adj (.inner u) (.inner v) ↔ D.Adj u v := .rfl
@[simp, grind =] theorem extendedDag_adj_inner_colimNode (D : Digraph V) (t : V) :
    (extendedDag D).Adj (.inner t) .colimNode ↔ D.IsSink t := .rfl
@[simp, grind =] theorem extendedDag_adj_to_limNode (D : Digraph V) (x : ExtendedDagVertex V) :
    (extendedDag D).Adj x .limNode ↔ False := by cases x <;> rfl
@[simp, grind =] theorem extendedDag_adj_colimNode_from (D : Digraph V) (y : ExtendedDagVertex V) :
    (extendedDag D).Adj .colimNode y ↔ False := by cases y <;> rfl
@[simp, grind =] theorem extendedDag_adj_limNode_colimNode (D : Digraph V) :
    (extendedDag D).Adj .limNode .colimNode ↔ False := .rfl

private theorem transGen_extendedDag_inner {u : V} {y : ExtendedDagVertex V}
    (h : Relation.TransGen (extendedDag D).Adj (.inner u) y) :
    y = .colimNode ∨ ∃ v : V, y = .inner v ∧ Relation.TransGen D.Adj u v := by
  induction h with
  | single hadj =>
    rename_i z; rcases z with _ | v | _
    · exact False.elim ((extendedDag_adj_to_limNode D _).mp hadj)
    · exact Or.inr ⟨v, rfl, .single hadj⟩
    · exact Or.inl rfl
  | @tail b z _ hbz ih =>
    rcases ih with rfl | ⟨w, rfl, huw⟩
    · exact False.elim ((extendedDag_adj_colimNode_from D _).mp hbz)
    · rcases z with _ | v | _
      · exact False.elim ((extendedDag_adj_to_limNode D _).mp hbz)
      · exact Or.inr ⟨v, rfl, huw.tail hbz⟩
      · exact Or.inl rfl

/-- Extending an acyclic digraph `D` by `limNode` and `colimNode` preserves acyclicity. -/
theorem isAcyclic_extendedDag (hacyc : D.IsAcyclic) : (extendedDag D).IsAcyclic := by
  intro x hxx; rcases x with _ | u | _
  · obtain ⟨_, _, h⟩ := Relation.TransGen.tail'_iff.mp hxx
    exact (extendedDag_adj_to_limNode D _).mp h
  · rcases transGen_extendedDag_inner hxx with h | ⟨v, hv, huv⟩
    · cases h
    · cases hv; exact hacyc u huv
  · obtain ⟨_, h, _⟩ := Relation.TransGen.head'_iff.mp hxx
    exact (extendedDag_adj_colimNode_from D _).mp h

/-- On a finite nonempty acyclic `D`, `.limNode` is the unique source of `extendedDag D`. -/
theorem isSource_extendedDag_iff [Finite V] [Nonempty V] (hacyc : D.IsAcyclic)
    (x : ExtendedDagVertex V) : (extendedDag D).IsSource x ↔ x = .limNode := by
  refine ⟨fun hx ↦ ?_, fun hx u hu ↦ by subst hx; cases u <;> exact hu⟩
  rcases x with _ | v | _
  · rfl
  · by_cases hv : D.IsSource v
    · exact False.elim (hx .limNode hv)
    · rw [Digraph.isSource_iff] at hv; push Not at hv
      obtain ⟨u, huv⟩ := hv; exact False.elim (hx (.inner u) huv)
  · obtain ⟨t, ht⟩ := hacyc.exists_isSink; exact False.elim (hx (.inner t) ht)

/-- On a finite nonempty acyclic `D`, `.colimNode` is the unique sink of `extendedDag D`. -/
theorem isSink_extendedDag_iff [Finite V] [Nonempty V] (hacyc : D.IsAcyclic)
    (x : ExtendedDagVertex V) : (extendedDag D).IsSink x ↔ x = .colimNode := by
  refine ⟨fun hx ↦ ?_, fun hx v hv ↦ by subst hx; cases v <;> exact hv⟩
  rcases x with _ | v | _
  · obtain ⟨s, hs⟩ := hacyc.exists_isSource; exact False.elim (hx (.inner s) hs)
  · by_cases hv : D.IsSink v
    · exact False.elim (hx .colimNode hv)
    · rw [Digraph.isSink_iff] at hv; push Not at hv
      obtain ⟨w, hvw⟩ := hv; exact False.elim (hx (.inner w) hvw)
  · rfl

/-- Directed edge `⟨.limNode⟩ ⟶ ⟨.inner s⟩` in `DagVertex (extendedDag D)` for a source `s`. -/
@[expose] def limToSourceEdge {s : V} (hs : D.IsSource s) :
    (⟨.limNode⟩ : DagVertex (extendedDag D)) ⟶ ⟨.inner s⟩ := ⟨hs⟩
/-- Directed edge `⟨.inner t⟩ ⟶ ⟨.colimNode⟩` in `DagVertex (extendedDag D)` for a sink `t`. -/
@[expose] def sinkToColimEdge {t : V} (ht : D.IsSink t) :
    (⟨.inner t⟩ : DagVertex (extendedDag D)) ⟶ ⟨.colimNode⟩ := ⟨ht⟩

/-- Embed a directed path in `DagVertex D` into `DagVertex (extendedDag D)`. -/
@[expose] def innerPath {u : DagVertex D} :
    ∀ {v : DagVertex D}, Quiver.Path u v →
      Quiver.Path (⟨.inner u.val⟩ : DagVertex (extendedDag D)) ⟨.inner v.val⟩
  | _, .nil => .nil
  | _, .cons p e =>
    (innerPath p).cons (⟨e.down⟩ : (⟨.inner _⟩ : DagVertex (extendedDag D)) ⟶ ⟨.inner _⟩)
@[simp, grind =] theorem innerPath_nil (u : DagVertex D) :
    innerPath (.nil : Quiver.Path u u) = .nil := rfl
@[simp, grind =] theorem innerPath_cons {u v z : DagVertex D} (p : Quiver.Path u v) (e : v ⟶ z) :
    innerPath (p.cons e) = (innerPath p).cons
      (⟨e.down⟩ : (⟨.inner v.val⟩ : DagVertex (extendedDag D)) ⟶ ⟨.inner z.val⟩) := rfl

/-- Extended single-source single-sink representation on `DagVertex (extendedDag D)` adjoining
`limit M.rep`, `limit.π`, `colimit M.rep`, and `colimit.ι`. -/
@[expose] noncomputable def extendedGModuleRep (M : CommutativeGModule.{u, v, max u v w} K D) :
    CategoryTheory.Paths (DagVertex (extendedDag D)) ⥤ ModuleCat.{max u v w} K :=
  CategoryTheory.Paths.lift
    ({ obj := fun x ↦ match x with
         | ⟨.limNode⟩ => limit M.rep
         | ⟨.inner v⟩ => M.rep.obj ⟨v⟩
         | ⟨.colimNode⟩ => colimit M.rep
       map := fun {x y} e ↦ match x, y, e with
         | ⟨.limNode⟩, ⟨.inner s⟩, _ => limit.π M.rep ⟨s⟩
         | ⟨.inner u⟩, ⟨.inner v⟩, e =>
           M.rep.map (DagVertex.homOfAdj (u := u) (v := v) e.down).toPath
         | ⟨.inner t⟩, ⟨.colimNode⟩, _ => colimit.ι M.rep ⟨t⟩
         | ⟨.limNode⟩, ⟨.limNode⟩, e | ⟨.limNode⟩, ⟨.colimNode⟩, e
         | ⟨.inner _⟩, ⟨.limNode⟩, e | ⟨.colimNode⟩, ⟨.limNode⟩, e
         | ⟨.colimNode⟩, ⟨.inner _⟩, e | ⟨.colimNode⟩, ⟨.colimNode⟩, e =>
           False.elim e.down } :
      DagVertex (extendedDag D) ⥤q ModuleCat.{max u v w} K)
@[simp, grind =] theorem extendedGModuleRep_obj_limNode
    (M : CommutativeGModule.{u, v, max u v w} K D) :
    (extendedGModuleRep M).obj ⟨.limNode⟩ = limit M.rep := rfl
@[simp, grind =] theorem extendedGModuleRep_obj_inner
    (M : CommutativeGModule.{u, v, max u v w} K D) (v : V) :
    (extendedGModuleRep M).obj ⟨.inner v⟩ = M.rep.obj ⟨v⟩ := rfl
@[simp, grind =] theorem extendedGModuleRep_obj_colimNode
    (M : CommutativeGModule.{u, v, max u v w} K D) :
    (extendedGModuleRep M).obj ⟨.colimNode⟩ = colimit M.rep := rfl
@[simp, grind =] theorem extendedGModuleRep_map_lim_inner
    (M : CommutativeGModule.{u, v, max u v w} K D) {s : V}
    (e : (⟨.limNode⟩ : DagVertex (extendedDag D)) ⟶ ⟨.inner s⟩) :
    (extendedGModuleRep M).map e.toPath = limit.π M.rep ⟨s⟩ := CategoryTheory.Paths.lift_toPath _ e
@[simp, grind =] theorem extendedGModuleRep_map_inner_inner
    (M : CommutativeGModule.{u, v, max u v w} K D) {u v : V}
    (e : (⟨.inner u⟩ : DagVertex (extendedDag D)) ⟶ ⟨.inner v⟩) :
    (extendedGModuleRep M).map e.toPath =
      M.rep.map (DagVertex.homOfAdj (u := u) (v := v) e.down).toPath :=
  CategoryTheory.Paths.lift_toPath _ e
@[simp, grind =] theorem extendedGModuleRep_map_inner_colim
    (M : CommutativeGModule.{u, v, max u v w} K D) {t : V}
    (e : (⟨.inner t⟩ : DagVertex (extendedDag D)) ⟶ ⟨.colimNode⟩) :
    (extendedGModuleRep M).map e.toPath = colimit.ι M.rep ⟨t⟩ :=
  CategoryTheory.Paths.lift_toPath _ e
@[simp, grind =] theorem extendedGModuleRep_map_innerPath
    (M : CommutativeGModule.{u, v, max u v w} K D) {u v : DagVertex D} (q : Quiver.Path u v) :
    (extendedGModuleRep M).map (innerPath q) = M.rep.map q := by
  induction q with
  | nil => rw [innerPath_nil]; exact ((extendedGModuleRep M).map_id _).trans (M.rep.map_id _).symm
  | @cons b c q e ih =>
    let e' : (⟨.inner b.val⟩ : DagVertex (extendedDag D)) ⟶ ⟨.inner c.val⟩ := ⟨e.down⟩
    have h1 := (extendedGModuleRep M).map_comp (innerPath q) e'.toPath
    have h2 := M.rep.map_comp q (DagVertex.homOfAdj e.down).toPath
    exact (h1.trans (by rw [ih, extendedGModuleRep_map_inner_inner]; rfl)).trans h2.symm

private theorem extendedGModuleRep_map_lim_to_inner
    (M : CommutativeGModule.{u, v, max u v w} K D) {s v : V} (hs : D.IsSource s)
    (q : Quiver.Path (⟨s⟩ : DagVertex D) ⟨v⟩) :
    (extendedGModuleRep M).map ((limToSourceEdge hs).toPath.comp (innerPath q)) =
      limit.π M.rep ⟨s⟩ ≫ M.rep.map q :=
  ((extendedGModuleRep M).map_comp (limToSourceEdge hs).toPath (innerPath q)).trans <| by
    rw [extendedGModuleRep_map_lim_inner, extendedGModuleRep_map_innerPath]; rfl

private theorem extendedGModuleRep_map_lim_to_colim
    (M : CommutativeGModule.{u, v, max u v w} K D) {s t : V} (hs : D.IsSource s)
    (ht : D.IsSink t) (q : Quiver.Path (⟨s⟩ : DagVertex D) ⟨t⟩) :
    (extendedGModuleRep M).map
        (((limToSourceEdge hs).toPath.comp (innerPath q)).cons (sinkToColimEdge ht)) =
      limit.π M.rep ⟨s⟩ ≫ M.rep.map q ≫ colimit.ι M.rep ⟨t⟩ :=
  ((extendedGModuleRep M).map_comp _ (sinkToColimEdge ht).toPath).trans <|
    (congrArg (· ≫ (extendedGModuleRep M).map (sinkToColimEdge ht).toPath)
      (extendedGModuleRep_map_lim_to_inner M hs q)).trans <|
      (congrArg ((limit.π M.rep ⟨s⟩ ≫ M.rep.map q) ≫ ·)
        (extendedGModuleRep_map_inner_colim M (sinkToColimEdge ht))).trans (Category.assoc _ _ _)

private theorem path_from_colim_eq {z : DagVertex (extendedDag D)}
    (r : Quiver.Path (⟨.colimNode⟩ : DagVertex (extendedDag D)) z) :
    z = ⟨.colimNode⟩ ∧ HEq r (Quiver.Path.nil :
      Quiver.Path (⟨.colimNode⟩ : DagVertex (extendedDag D)) ⟨.colimNode⟩) := by
  induction r with
  | nil => exact ⟨rfl, HEq.rfl⟩
  | @cons w y _ e ih =>
    have hadj : (extendedDag D).Adj w.val y.val := e.down
    rw [congrArg DagVertex.val ih.1] at hadj
    exact False.elim ((extendedDag_adj_colimNode_from D y.val).mp hadj)

private theorem path_from_inner_inner {u : V} {y : DagVertex (extendedDag D)}
    (p : Quiver.Path (⟨.inner u⟩ : DagVertex (extendedDag D)) y) :
    match y with
    | ⟨.limNode⟩ => False
    | ⟨.inner v⟩ => ∃ q : Quiver.Path (⟨u⟩ : DagVertex D) ⟨v⟩,
        ∀ p' : Quiver.Path (⟨.inner u⟩ : DagVertex (extendedDag D)) ⟨.inner v⟩,
          HEq p p' → p' = innerPath q
    | ⟨.colimNode⟩ => ∃ (t : V) (ht : D.IsSink t) (q : Quiver.Path (⟨u⟩ : DagVertex D) ⟨t⟩),
        ∀ p' : Quiver.Path (⟨.inner u⟩ : DagVertex (extendedDag D)) ⟨.colimNode⟩,
          HEq p p' → p' = (innerPath q).cons (sinkToColimEdge ht) := by
  induction p with
  | nil => exact ⟨.nil, fun _ hp ↦ eq_of_heq hp.symm⟩
  | @cons z y p' e ih =>
    rcases z with ⟨_ | w | _⟩
    · exact False.elim ih
    · obtain ⟨q, hq⟩ := ih; have hp' := hq p' HEq.rfl; rcases y with ⟨_ | v | _⟩
      · exact False.elim e.down
      · refine ⟨q.cons ⟨e.down⟩, fun r hr ↦ ?_⟩
        rw [← eq_of_heq hr, hp', innerPath_cons, Subsingleton.elim e ⟨e.down⟩]
      · refine ⟨w, e.down, q, fun r hr ↦ ?_⟩
        rw [← eq_of_heq hr, hp', Subsingleton.elim e (sinkToColimEdge e.down)]
    · exact False.elim e.down

private theorem path_from_lim_decomp {y : DagVertex (extendedDag D)}
    (p : Quiver.Path (⟨.limNode⟩ : DagVertex (extendedDag D)) y) :
    match y with
    | ⟨.limNode⟩ => p = .nil
    | ⟨.inner v⟩ => ∃ (s : V) (hs : D.IsSource s) (q : Quiver.Path (⟨s⟩ : DagVertex D) ⟨v⟩),
        p = (limToSourceEdge hs).toPath.comp (innerPath q)
    | ⟨.colimNode⟩ => ∃ (s t : V) (hs : D.IsSource s) (ht : D.IsSink t)
        (q : Quiver.Path (⟨s⟩ : DagVertex D) ⟨t⟩),
        p = ((limToSourceEdge hs).toPath.comp (innerPath q)).cons (sinkToColimEdge ht) := by
  induction p with
  | nil => rfl
  | @cons z y p' e ih =>
    rcases z with ⟨_ | w | _⟩
    · have hp' : p' = .nil := ih; rcases y with ⟨_ | v | _⟩
      · exact False.elim e.down
      · refine ⟨v, e.down, .nil, ?_⟩
        rw [hp', innerPath_nil, Quiver.Path.comp_nil]
        exact congrArg (Quiver.Path.cons .nil) (Subsingleton.elim e (limToSourceEdge e.down))
      · exact False.elim e.down
    · obtain ⟨s, hs, q, hp'⟩ := ih; rcases y with ⟨_ | v | _⟩
      · exact False.elim e.down
      · refine ⟨s, hs, q.cons ⟨e.down⟩, ?_⟩
        rw [hp', innerPath_cons, ← Quiver.Path.comp_cons, Subsingleton.elim e ⟨e.down⟩]
      · exact ⟨s, w, hs, e.down, q, hp' ▸ congrArg (Quiver.Path.cons _)
          (Subsingleton.elim e (sinkToColimEdge e.down))⟩
    · exact False.elim e.down

/-- **Path decomposition in `extendedDag D`**: every path `p : ⟨.limNode⟩ ⟶ ⟨.colimNode⟩`
factors through `limNode → inner s → ... → inner t → colimNode`, so its action equals
`limit.π M.rep ⟨s⟩ ≫ colimit.ι M.rep ⟨s⟩`. -/
theorem extendedDag_path_lim_colim_decomp (M : CommutativeGModule.{u, v, max u v w} K D)
    (p : Quiver.Path (⟨.limNode⟩ : DagVertex (extendedDag D)) ⟨.colimNode⟩) :
    ∃ (s t : V) (hs : D.IsSource s) (ht : D.IsSink t)
      (q : Quiver.Path (⟨s⟩ : DagVertex D) ⟨t⟩),
      p = ((limToSourceEdge hs).toPath.comp (innerPath q)).cons (sinkToColimEdge ht) ∧
        (extendedGModuleRep M).map p = limit.π M.rep ⟨s⟩ ≫ M.rep.map q ≫ colimit.ι M.rep ⟨t⟩ ∧
        (extendedGModuleRep M).map p = limit.π M.rep ⟨s⟩ ≫ colimit.ι M.rep ⟨s⟩ := by
  obtain ⟨s, t, hs, ht, q, hp⟩ := path_from_lim_decomp p
  have h1 := (congrArg (extendedGModuleRep M).map hp).trans
    (extendedGModuleRep_map_lim_to_colim M hs ht q)
  exact ⟨s, t, hs, ht, q, hp, h1, h1.trans (congrArg (limit.π M.rep ⟨s⟩ ≫ ·) (colimit.w M.rep q))⟩

/-- When `D` is weakly preconnected, `extendedGModuleRep M` is path-commutative. -/
theorem isCommutativeRep_extendedGModuleRep (M : CommutativeGModule.{u, v, max u v w} K D)
    (hconn : D.toSimpleGraphInclusive.Preconnected) :
    IsCommutativeRep (extendedGModuleRep M) := by
  intro ⟨x⟩ ⟨y⟩ p₁ p₂; cases x <;> cases y
  · rw [path_from_lim_decomp p₁, path_from_lim_decomp p₂]
  · obtain ⟨s₁, hs₁, q₁, rfl⟩ := path_from_lim_decomp p₁
    obtain ⟨s₂, hs₂, q₂, rfl⟩ := path_from_lim_decomp p₂
    exact ((extendedGModuleRep_map_lim_to_inner M hs₁ q₁).trans (limit.w M.rep q₁)).trans
      ((extendedGModuleRep_map_lim_to_inner M hs₂ q₂).trans (limit.w M.rep q₂)).symm
  · obtain ⟨s₁, _, _, _, _, _, _, h₁⟩ := extendedDag_path_lim_colim_decomp M p₁
    obtain ⟨s₂, _, _, _, _, _, _, h₂⟩ := extendedDag_path_lim_colim_decomp M p₂
    exact h₁.trans ((limit_π_comp_colimit_ι_eq M.rep hconn ⟨s₁⟩ ⟨s₂⟩).trans h₂.symm)
  · exact False.elim (path_from_inner_inner p₁)
  · obtain ⟨q₁, hq₁⟩ := path_from_inner_inner p₁; obtain ⟨q₂, hq₂⟩ := path_from_inner_inner p₂
    rw [hq₁ p₁ HEq.rfl, hq₂ p₂ HEq.rfl, extendedGModuleRep_map_innerPath,
      extendedGModuleRep_map_innerPath, M.comm q₁ q₂]
  · obtain ⟨t₁, ht₁, q₁, hq₁⟩ := path_from_inner_inner p₁
    obtain ⟨t₂, ht₂, q₂, hq₂⟩ := path_from_inner_inner p₂
    have hstep : ∀ {u t : V} (ht : D.IsSink t) (q : Quiver.Path (⟨u⟩ : DagVertex D) ⟨t⟩),
        (extendedGModuleRep M).map ((innerPath q).cons (sinkToColimEdge ht)) =
          colimit.ι M.rep ⟨u⟩ := fun ht q ↦
      ((extendedGModuleRep M).map_comp (innerPath q) (sinkToColimEdge ht).toPath).trans <|
        (congrArg (· ≫ (extendedGModuleRep M).map (sinkToColimEdge ht).toPath)
          (extendedGModuleRep_map_innerPath M q)).trans <|
          (congrArg (M.rep.map q ≫ ·)
            (extendedGModuleRep_map_inner_colim M (sinkToColimEdge ht))).trans (colimit.w M.rep q)
    exact ((congrArg (extendedGModuleRep M).map (hq₁ p₁ HEq.rfl)).trans (hstep ht₁ q₁)).trans
      ((congrArg (extendedGModuleRep M).map (hq₂ p₂ HEq.rfl)).trans (hstep ht₂ q₂)).symm
  · cases (path_from_colim_eq p₁).1
  · cases (path_from_colim_eq p₁).1
  · rw [eq_of_heq (path_from_colim_eq p₁).2, eq_of_heq (path_from_colim_eq p₂).2]

/-- Extended representation packaged as `CommutativeGModule K (extendedDag D)`. -/
noncomputable def extendedCommutativeGModule (M : CommutativeGModule.{u, v, max u v w} K D)
    (hconn : D.toSimpleGraphInclusive.Preconnected) :
    CommutativeGModule.{u, v, max u v w} K (extendedDag D) where
  rep := extendedGModuleRep M
  comm := isCommutativeRep_extendedGModuleRep M hconn
@[simp, grind =] theorem extendedCommutativeGModule_rep
    (M : CommutativeGModule.{u, v, max u v w} K D)
    (hconn : D.toSimpleGraphInclusive.Preconnected) :
    (extendedCommutativeGModule M hconn).rep = extendedGModuleRep M := by rfl

/-- **Proposition 4.3**: for `M` on a finite nonempty weakly
preconnected acyclic digraph `D`, `diagramAlpha (extendedGModuleRep M) ⟨.limNode⟩
(underlineSubmodule M) ⟨.colimNode⟩ = persistence M hconn`. -/
theorem multiSource_persistence_eq_diagramAlpha [Finite V] [Nonempty V] (hacyc : D.IsAcyclic)
    (hconn : D.toSimpleGraphInclusive.Preconnected)
    (M : CommutativeGModule.{u, v, max u v w} K D) :
    diagramAlpha (extendedGModuleRep M) ⟨.limNode⟩ (underlineSubmodule M) ⟨.colimNode⟩ =
      persistence M hconn := by
  refine (diagramAlpha_def (extendedGModuleRep M) ⟨.limNode⟩
    (underlineSubmodule M) ⟨.colimNode⟩).trans ?_
  rw [underlineSubmodule_eq_top, persistence_def]
  refine le_antisymm (iSup_le fun p ↦ ?_) ?_
  · obtain ⟨_, _, _, _, q, _, hmap, _⟩ := extendedDag_path_lim_colim_decomp M p
    exact (hmap.trans (persistenceMap_eq_of_path M hconn q).symm) ▸
      (Submodule.map_top (persistenceMap M hconn).hom).le
  · obtain ⟨s, hs⟩ := hacyc.exists_isSource; obtain ⟨t, ht, ⟨q⟩⟩ := exists_isSink_path hacyc s
    have hp := (extendedGModuleRep_map_lim_to_colim M hs ht q).trans
      (persistenceMap_eq_of_path M hconn q).symm
    exact (Submodule.map_top (persistenceMap M hconn).hom).symm.trans_le (hp ▸ le_iSup
      (fun p' : Quiver.Path (⟨.limNode⟩ : DagVertex (extendedDag D)) ⟨.colimNode⟩ ↦
        (⊤ : Submodule K ↥(limit M.rep)).map ((extendedGModuleRep M).map p').hom)
      (((limToSourceEdge hs).toPath.comp (innerPath q)).cons (sinkToColimEdge ht)))

end ExtendedDiagram

/-! ### 4. Corollary 4.4 (Source/Sink Subsets) and the $l = 0$ Boundary Erratum -/

section SubsetCorollaryAndErratum
variable {K : Type u} [Ring K] {V : Type v} {D : Digraph V}

/-- Paths from `⟨.limNode⟩` factoring through `limNode → inner s` for some source `s ∈ T`. -/
def sourceSubsetPaths (D : Digraph V) (T : Set (DagSource D)) (v : DagVertex (extendedDag D)) :
    Set (Quiver.Path (⟨.limNode⟩ : DagVertex (extendedDag D)) v) :=
  {p | ∃ s ∈ T, ∃ q : Quiver.Path (⟨.inner s.1⟩ : DagVertex (extendedDag D)) v,
    p = (limToSourceEdge s.2).toPath.comp q}
/-- Definitional unfolding of `sourceSubsetPaths`. -/
lemma sourceSubsetPaths_def (D : Digraph V) (T : Set (DagSource D))
    (v : DagVertex (extendedDag D)) : sourceSubsetPaths D T v =
      {p | ∃ s ∈ T, ∃ q : Quiver.Path (⟨.inner s.1⟩ : DagVertex (extendedDag D)) v,
        p = (limToSourceEdge s.2).toPath.comp q} := by rfl
@[simp, grind =] theorem mem_sourceSubsetPaths_iff (D : Digraph V) (T : Set (DagSource D))
    {v : DagVertex (extendedDag D)}
    (p : Quiver.Path (⟨.limNode⟩ : DagVertex (extendedDag D)) v) :
    p ∈ sourceSubsetPaths D T v ↔
      ∃ s ∈ T, ∃ q : Quiver.Path (⟨.inner s.1⟩ : DagVertex (extendedDag D)) v,
        p = (limToSourceEdge s.2).toPath.comp q := .rfl
/-- `sourceSubsetPaths D T` is closed under postcomposition. -/
theorem sourceSubsetPaths_postcomp (D : Digraph V) (T : Set (DagSource D))
    ⦃v w : DagVertex (extendedDag D)⦄
    {p : Quiver.Path (⟨.limNode⟩ : DagVertex (extendedDag D)) v}
    (r : Quiver.Path v w) (hp : p ∈ sourceSubsetPaths D T v) :
    p.comp r ∈ sourceSubsetPaths D T w := by
  obtain ⟨s, hs, q, rfl⟩ := hp; exact ⟨s, hs, q.comp r, Quiver.Path.comp_assoc _ _ _⟩

private theorem map_top_eq_range_of_eq (M : CommutativeGModule.{u, v, max u v w} K D)
    {p : Quiver.Path (⟨.limNode⟩ : DagVertex (extendedDag D)) ⟨.colimNode⟩} {v : V}
    (hmap : (extendedGModuleRep M).map p = limit.π M.rep ⟨v⟩ ≫ colimit.ι M.rep ⟨v⟩) :
    (⊤ : Submodule K ↥(limit M.rep)).map ((extendedGModuleRep M).map p).hom =
      LinearMap.range (limit.π M.rep ⟨v⟩ ≫ colimit.ι M.rep ⟨v⟩).hom :=
  (congrArg (fun f : limit M.rep ⟶ colimit M.rep ↦
    (⊤ : Submodule K ↥(limit M.rep)).map f.hom) hmap).trans (Submodule.map_top _)

private theorem iSup_vertex_range_eq_persistence [Nonempty V]
    (hconn : D.toSimpleGraphInclusive.Preconnected)
    (M : CommutativeGModule.{u, v, max u v w} K D) {α : Type v} (f : α → V) {S : Set α}
    (hS : S.Nonempty) :
    (⨆ a ∈ S, LinearMap.range (limit.π M.rep ⟨f a⟩ ≫ colimit.ι M.rep ⟨f a⟩).hom) =
      persistence M hconn := by
  refine le_antisymm (iSup_le fun a ↦ iSup_le fun _ ↦
    (persistence_eq_range_vertex M hconn (f a)).ge) ?_
  obtain ⟨a, ha⟩ := hS; rw [persistence_eq_range_vertex M hconn (f a)]
  exact le_biSup (fun a' : α ↦
    LinearMap.range (limit.π M.rep ⟨f a'⟩ ≫ colimit.ι M.rep ⟨f a'⟩).hom) ha

/-- General source-subset formula (valid without connectivity): restricting to
`sourceSubsetPaths D T` yields
`⨆ s ∈ T, LinearMap.range (limit.π M.rep ⟨s.1⟩ ≫ colimit.ι M.rep ⟨s.1⟩).hom`. -/
theorem sourceSubset_diagramAlphaRestricted_eq_iSup [Finite V] (hacyc : D.IsAcyclic)
    (M : CommutativeGModule.{u, v, max u v w} K D) (T : Set (DagSource D)) :
    diagramAlphaRestricted (extendedGModuleRep M) ⟨.limNode⟩ (underlineSubmodule M)
        (sourceSubsetPaths D T) ⟨.colimNode⟩ =
      ⨆ s ∈ T, LinearMap.range (limit.π M.rep ⟨s.1⟩ ≫ colimit.ι M.rep ⟨s.1⟩).hom := by
  refine (diagramAlphaRestricted_def (extendedGModuleRep M) ⟨.limNode⟩
    (underlineSubmodule M) (sourceSubsetPaths D T) ⟨.colimNode⟩).trans ?_
  rw [underlineSubmodule_eq_top]
  refine le_antisymm (iSup_le fun p ↦ iSup_le fun hp ↦ ?_) (iSup_le fun s ↦ iSup_le fun hs ↦ ?_)
  · obtain ⟨s, hs, q, rfl⟩ := hp; obtain ⟨t, ht, q', hq⟩ := path_from_inner_inner q
    have hp_eq : (limToSourceEdge s.2).toPath.comp q =
        ((limToSourceEdge s.2).toPath.comp (innerPath q')).cons (sinkToColimEdge ht) :=
      (congrArg _ (hq q HEq.rfl)).trans (Quiver.Path.comp_cons _ _ _)
    have hmap := ((congrArg (extendedGModuleRep M).map hp_eq).trans
      (extendedGModuleRep_map_lim_to_colim M s.2 ht q')).trans
      (congrArg (limit.π M.rep ⟨s.1⟩ ≫ ·) (colimit.w M.rep q'))
    exact (map_top_eq_range_of_eq M hmap).le.trans (le_biSup (fun s' : DagSource D ↦
      LinearMap.range (limit.π M.rep ⟨s'.1⟩ ≫ colimit.ι M.rep ⟨s'.1⟩).hom) hs)
  · obtain ⟨t, ht, ⟨q'⟩⟩ := exists_isSink_path hacyc s.1
    have hmap := ((congrArg (extendedGModuleRep M).map (Quiver.Path.comp_cons
        (limToSourceEdge s.2).toPath (innerPath q') (sinkToColimEdge ht))).trans
      (extendedGModuleRep_map_lim_to_colim M s.2 ht q')).trans
      (congrArg (limit.π M.rep ⟨s.1⟩ ≫ ·) (colimit.w M.rep q'))
    exact (map_top_eq_range_of_eq M hmap).symm.trans_le
      (le_biSup (fun p' : Quiver.Path (⟨.limNode⟩ : DagVertex (extendedDag D)) ⟨.colimNode⟩ ↦
        (⊤ : Submodule K ↥(limit M.rep)).map ((extendedGModuleRep M).map p').hom)
        ⟨s, hs, (innerPath q').cons (sinkToColimEdge ht), rfl⟩)

/-- **Corollary 4.4 (Nonempty Source Subset Persistence)**: on a finite nonempty weakly preconnected
acyclic digraph, any nonempty source subset `T` ($1 \le |T| \le n$) recovers `persistence M hconn`.
-/
theorem corollary_sourceSubset_persistence_eq [Finite V] [Nonempty V] (hacyc : D.IsAcyclic)
    (hconn : D.toSimpleGraphInclusive.Preconnected)
    (M : CommutativeGModule.{u, v, max u v w} K D) {T : Set (DagSource D)} (hT : T.Nonempty) :
    diagramAlphaRestricted (extendedGModuleRep M) ⟨.limNode⟩ (underlineSubmodule M)
        (sourceSubsetPaths D T) ⟨.colimNode⟩ = persistence M hconn :=
  (sourceSubset_diagramAlphaRestricted_eq_iSup hacyc M T).trans
    (iSup_vertex_range_eq_persistence hconn M Subtype.val hT)

/-- Boundary case $l = 0$ (`T = ∅`): the empty-source-subset $\alpha$-subrepresentation is `⊥`. -/
theorem sourceSubset_diagramAlphaRestricted_empty (M : CommutativeGModule.{u, v, max u v w} K D) :
    diagramAlphaRestricted (extendedGModuleRep M) ⟨.limNode⟩ (underlineSubmodule M)
        (sourceSubsetPaths D ∅) ⟨.colimNode⟩ = ⊥ :=
  (diagramAlphaRestricted_def (extendedGModuleRep M) ⟨.limNode⟩ (underlineSubmodule M)
    (sourceSubsetPaths D ∅) ⟨.colimNode⟩).trans <|
    eq_bot_iff.mpr (iSup_le fun _ ↦ iSup_le fun ⟨_, hs, _⟩ ↦ hs.elim)

/-- Paths from `⟨.limNode⟩` ending at `⟨.colimNode⟩` via `inner t → colimNode` for `t ∈ S`. -/
def sinkSubsetPaths (D : Digraph V) (S : Set (DagSink D)) :
    ∀ v : DagVertex (extendedDag D),
      Set (Quiver.Path (⟨.limNode⟩ : DagVertex (extendedDag D)) v)
  | ⟨.colimNode⟩ =>
      {p | ∃ t ∈ S, ∃ q : Quiver.Path (⟨.limNode⟩ : DagVertex (extendedDag D)) ⟨.inner t.1⟩,
        p = q.cons (sinkToColimEdge t.2)}
  | _ => ∅
@[simp, grind =] theorem mem_sinkSubsetPaths_colimNode_iff (D : Digraph V) (S : Set (DagSink D))
    (p : Quiver.Path (⟨.limNode⟩ : DagVertex (extendedDag D)) ⟨.colimNode⟩) :
    p ∈ sinkSubsetPaths D S ⟨.colimNode⟩ ↔
      ∃ t ∈ S, ∃ q : Quiver.Path (⟨.limNode⟩ : DagVertex (extendedDag D)) ⟨.inner t.1⟩,
        p = q.cons (sinkToColimEdge t.2) := by rfl
/-- `sinkSubsetPaths D S` is closed under postcomposition. -/
theorem sinkSubsetPaths_postcomp (D : Digraph V) (S : Set (DagSink D))
    ⦃v w : DagVertex (extendedDag D)⦄
    {p : Quiver.Path (⟨.limNode⟩ : DagVertex (extendedDag D)) v}
    (r : Quiver.Path v w) (hp : p ∈ sinkSubsetPaths D S v) :
    p.comp r ∈ sinkSubsetPaths D S w := by
  rcases v with ⟨_ | _ | _⟩
  · exact hp.elim
  · exact hp.elim
  · cases r with
    | nil => exact hp
    | @cons b _ r' e =>
      have hadj : (extendedDag D).Adj b.val w.val := e.down
      rw [congrArg DagVertex.val (path_from_colim_eq r').1] at hadj
      exact False.elim ((extendedDag_adj_colimNode_from D w.val).mp hadj)

/-- General sink-subset formula (valid without connectivity). -/
theorem sinkSubset_diagramAlphaRestricted_eq_iSup [Finite V] (hacyc : D.IsAcyclic)
    (M : CommutativeGModule.{u, v, max u v w} K D) (S : Set (DagSink D)) :
    diagramAlphaRestricted (extendedGModuleRep M) ⟨.limNode⟩ (underlineSubmodule M)
        (sinkSubsetPaths D S) ⟨.colimNode⟩ =
      ⨆ t ∈ S, LinearMap.range (limit.π M.rep ⟨t.1⟩ ≫ colimit.ι M.rep ⟨t.1⟩).hom := by
  refine (diagramAlphaRestricted_def (extendedGModuleRep M) ⟨.limNode⟩
    (underlineSubmodule M) (sinkSubsetPaths D S) ⟨.colimNode⟩).trans ?_
  rw [underlineSubmodule_eq_top]
  refine le_antisymm (iSup_le fun p ↦ iSup_le fun hp ↦ ?_) (iSup_le fun t ↦ iSup_le fun ht ↦ ?_)
  · obtain ⟨t, ht, q, rfl⟩ := hp; obtain ⟨s, hs, q', hq⟩ := path_from_lim_decomp q
    have hmap := ((congrArg (extendedGModuleRep M).map (congrArg (Quiver.Path.cons · _) hq)).trans
      (extendedGModuleRep_map_lim_to_colim M hs t.2 q')).trans
      (congrArg (· ≫ colimit.ι M.rep ⟨t.1⟩) (limit.w M.rep q'))
    exact (map_top_eq_range_of_eq M hmap).le.trans (le_biSup (fun t' : DagSink D ↦
      LinearMap.range (limit.π M.rep ⟨t'.1⟩ ≫ colimit.ι M.rep ⟨t'.1⟩).hom) ht)
  · obtain ⟨s, hs, ⟨q'⟩⟩ := exists_isSource_path hacyc t.1
    have hmap := (extendedGModuleRep_map_lim_to_colim M hs t.2 q').trans
      (congrArg (· ≫ colimit.ι M.rep ⟨t.1⟩) (limit.w M.rep q'))
    exact (map_top_eq_range_of_eq M hmap).symm.trans_le
      (le_biSup (fun p' : Quiver.Path (⟨.limNode⟩ : DagVertex (extendedDag D)) ⟨.colimNode⟩ ↦
        (⊤ : Submodule K ↥(limit M.rep)).map ((extendedGModuleRep M).map p').hom)
        ⟨t, ht, (limToSourceEdge hs).toPath.comp (innerPath q'), rfl⟩)

/-- **Dual Corollary 4.4 (Nonempty Sink Subset Persistence)**: for any nonempty subset `S` of sinks,
restricting to morphisms ending via `S` recovers `persistence M hconn`. -/
theorem sinkSubset_persistence_eq [Finite V] [Nonempty V] (hacyc : D.IsAcyclic)
    (hconn : D.toSimpleGraphInclusive.Preconnected)
    (M : CommutativeGModule.{u, v, max u v w} K D) {S : Set (DagSink D)} (hS : S.Nonempty) :
    diagramAlphaRestricted (extendedGModuleRep M) ⟨.limNode⟩ (underlineSubmodule M)
        (sinkSubsetPaths D S) ⟨.colimNode⟩ = persistence M hconn :=
  (sinkSubset_diagramAlphaRestricted_eq_iSup hacyc M S).trans
    (iSup_vertex_range_eq_persistence hconn M Subtype.val hS)

/-- **Counterexample to the $l = 0$ boundary of Corollary 4.4**: on the 2-source 2-sink hourglass
`0 → 2, 1 → 2, 2 → 3, 2 → 4` over `ℚ` with identity maps, `persistence M hconn ≠ ⊥`, so `T = ∅`
gives `⊥ ≠ persistence M hconn`, whereas `{0}` and `{1}` each equal `persistence M hconn`. -/
theorem exists_multiSource_empty_subset_ne_persistence :
    ∃ (D : Digraph (Fin 5)) (_ : D.IsAcyclic) (hconn : D.toSimpleGraphInclusive.Preconnected)
      (M : CommutativeGModule.{0, 0, 0} ℚ D) (hs0 : D.IsSource 0) (hs1 : D.IsSource 1),
      (∀ s : Fin 5, D.IsSource s ↔ s = 0 ∨ s = 1) ∧
      (∀ t : Fin 5, D.IsSink t ↔ t = 3 ∨ t = 4) ∧ persistence M hconn ≠ ⊥ ∧
      diagramAlphaRestricted (extendedGModuleRep M) ⟨.limNode⟩ (underlineSubmodule M)
          (sourceSubsetPaths D ∅) ⟨.colimNode⟩ ≠ persistence M hconn ∧
      diagramAlphaRestricted (extendedGModuleRep M) ⟨.limNode⟩ (underlineSubmodule M)
          (sourceSubsetPaths D {⟨0, hs0⟩}) ⟨.colimNode⟩ = persistence M hconn ∧
      diagramAlphaRestricted (extendedGModuleRep M) ⟨.limNode⟩ (underlineSubmodule M)
          (sourceSubsetPaths D {⟨1, hs1⟩}) ⟨.colimNode⟩ = persistence M hconn := by
  let D : Digraph (Fin 5) := ⟨fun u v ↦ ((u = 0 ∨ u = 1) ∧ v = 2) ∨ (u = 2 ∧ (v = 3 ∨ v = 4))⟩
  have hacyc : D.IsAcyclic := Digraph.isAcyclic_iff_exists_linearOrder.mpr
    ⟨inferInstance, fun u v h ↦ by revert h; fin_cases u <;> fin_cases v <;> decide⟩
  have hreach2 : ∀ u : Fin 5, D.toSimpleGraphInclusive.Reachable u 2 := fun u ↦ by
    fin_cases u <;> first
      | exact SimpleGraph.Reachable.refl 2
      | exact SimpleGraph.Adj.reachable ⟨by decide, by dsimp [D]; decide⟩
  have hconn : D.toSimpleGraphInclusive.Preconnected := fun u v ↦ (hreach2 u).trans (hreach2 v).symm
  have hpath : ∀ {u v : DagVertex D} (p : Quiver.Path u v),
      pathMapOfEdgeMaps ℚ (fun _ : Fin 5 ↦ ℚ) (fun _ _ _ ↦ LinearMap.id) p = LinearMap.id := by
    intro u v p; induction p with | nil => rfl | cons _ _ ih => rw [pathMapOfEdgeMaps_cons, ih]; rfl
  let M : CommutativeGModule.{0, 0, 0} ℚ D :=
    CommutativeGModule.ofEdgeMaps ℚ (fun _ : Fin 5 ↦ ℚ) (fun _ _ _ ↦ LinearMap.id)
      (fun _ _ p q ↦ (hpath p).trans (hpath q).symm)
  have hsrc : ∀ s : Fin 5, D.IsSource s ↔ s = 0 ∨ s = 1 := fun s ↦ by
    rw [Digraph.isSource_iff]; fin_cases s <;> decide
  have hsnk : ∀ t : Fin 5, D.IsSink t ↔ t = 3 ∨ t = 4 := fun t ↦ by
    rw [Digraph.isSink_iff]; fin_cases t <;> decide
  have hs0 : D.IsSource 0 := (hsrc 0).mpr (Or.inl rfl)
  have hs1 : D.IsSource 1 := (hsrc 1).mpr (Or.inr rfl)
  have hne : persistence M hconn ≠ ⊥ := by
    intro hbot; let Q0 : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
    have hm : ∀ {u v : DagVertex D} (p : Quiver.Path u v), M.rep.map p = 𝟙 Q0 := fun p ↦
      (repOfEdgeMaps_map ℚ (fun _ : Fin 5 ↦ ℚ) _ p).trans (congrArg ModuleCat.ofHom (hpath p))
    let c : Cone M.rep := ⟨Q0, ⟨fun _ ↦ 𝟙 Q0, fun _ _ p ↦ by simp [hm p]; rfl⟩⟩
    let k : Cocone M.rep := ⟨Q0, ⟨fun _ ↦ 𝟙 Q0, fun _ _ p ↦ by simp [hm p]; rfl⟩⟩
    have hId : limit.lift M.rep c ≫ persistenceMap M hconn ≫ colimit.desc M.rep k = 𝟙 Q0 := by
      rw [persistenceMap_eq M hconn 0, Category.assoc, colimit.ι_desc k ⟨0⟩, ← Category.assoc,
        limit.lift_π c ⟨0⟩]; exact Category.id_comp _
    have hmem : (persistenceMap M hconn).hom ((limit.lift M.rep c).hom (1 : ℚ)) ∈
        persistence M hconn := ⟨_, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    have h1 : (1 : ℚ) = 0 := by simpa [hmem] using congr(($hId).hom (1 : ℚ)).symm
    exact one_ne_zero h1
  refine ⟨D, hacyc, hconn, M, hs0, hs1, hsrc, hsnk, hne, ?_, ?_, ?_⟩
  · rw [sourceSubset_diagramAlphaRestricted_empty]; exact hne.symm
  · exact corollary_sourceSubset_persistence_eq hacyc hconn M ⟨⟨0, hs0⟩, Set.mem_singleton _⟩
  · exact corollary_sourceSubset_persistence_eq hacyc hconn M ⟨⟨1, hs1⟩, Set.mem_singleton _⟩

end SubsetCorollaryAndErratum

/-! ### 5. $\omega$-Preradical Indirect Information -/

section OmegaIndirectInformation
variable {K : Type u} [Ring K] {V : Type v} {D : Digraph V}

/-- **Indirect information via $\omega$-preradicals** (lines 420–426):
`ω := ModuleCat.omegaPreradical (M.rep.obj ⟨j⟩) L_j` induces a commutative restriction square
along `persistenceMap M hconn : limit M.rep ⟶ colimit M.rep`. -/
theorem omegaPreradical_persistenceMap_comm [Nonempty V]
    (hconn : D.toSimpleGraphInclusive.Preconnected) (M : CommutativeGModule.{u, v, max u v w} K D)
    (j : V) (L_j : Submodule K ↥(M.rep.obj ⟨j⟩)) :
    let ω := ModuleCat.omegaPreradical (M.rep.obj ⟨j⟩) L_j
    ModuleCat.ofHom (modulePreradicalRestrictionMap ω (persistenceMap M hconn)) ≫
        ModuleCat.ofHom (ω (colimit M.rep)).subtype =
      ModuleCat.ofHom (ω (limit M.rep)).subtype ≫ persistenceMap M hconn :=
  modulePreradicalRestrictionMap_comm _ (persistenceMap M hconn)

/-- Diagram-restricted $\omega$-subrepresentation naturality square along any path
`p : ⟨.limNode⟩ ⟶ ⟨.colimNode⟩`, together with `diagramOmega_map_le`. -/
theorem extendedDiagram_omega_comm (M : CommutativeGModule.{u, v, max u v w} K D) (j : V)
    (L_j : Submodule K ↥(M.rep.obj ⟨j⟩))
    (p : Quiver.Path (⟨.limNode⟩ : DagVertex (extendedDag D)) ⟨.colimNode⟩) :
    (diagramOmegaFunctor (extendedGModuleRep M) ⟨.inner j⟩ L_j).map p ≫
          (diagramOmegaι (extendedGModuleRep M) ⟨.inner j⟩ L_j).app ⟨.colimNode⟩ =
        (diagramOmegaι (extendedGModuleRep M) ⟨.inner j⟩ L_j).app ⟨.limNode⟩ ≫
          (extendedGModuleRep M).map p ∧
      (diagramOmega (extendedGModuleRep M) ⟨.inner j⟩ L_j ⟨.limNode⟩).map
          ((extendedGModuleRep M).map p).hom ≤
        diagramOmega (extendedGModuleRep M) ⟨.inner j⟩ L_j ⟨.colimNode⟩ :=
  ⟨(diagramOmegaι (extendedGModuleRep M) ⟨.inner j⟩ L_j).naturality p,
    diagramOmega_map_le (extendedGModuleRep M) ⟨.inner j⟩ L_j p⟩

/-- On a finite acyclic digraph `D`, `diagramOmega (extendedGModuleRep M) ⟨.inner j⟩ L_j ⟨.limNode⟩`
equals `L_j.comap (limit.π M.rep ⟨j⟩).hom` and contains the ambient `omegaPreradical`. -/
theorem extendedDiagram_omega_limNode_eq [Finite V] (hacyc : D.IsAcyclic)
    (M : CommutativeGModule.{u, v, max u v w} K D) (j : V)
    (L_j : Submodule K ↥(M.rep.obj ⟨j⟩)) :
    diagramOmega (extendedGModuleRep M) ⟨.inner j⟩ L_j ⟨.limNode⟩ =
        L_j.comap (limit.π M.rep ⟨j⟩).hom ∧
      ModuleCat.omegaPreradical (M.rep.obj ⟨j⟩) L_j (limit M.rep) ≤
        diagramOmega (extendedGModuleRep M) ⟨.inner j⟩ L_j ⟨.limNode⟩ := by
  refine ⟨?_, omegaPreradical_le_diagramOmega (extendedGModuleRep M) ⟨.inner j⟩ L_j ⟨.limNode⟩⟩
  refine (diagramOmega_def (extendedGModuleRep M) ⟨.inner j⟩ L_j ⟨.limNode⟩).trans ?_
  refine le_antisymm ?_ (le_iInf fun p ↦ ?_)
  · obtain ⟨s, hs, ⟨q⟩⟩ := exists_isSource_path hacyc j
    have hp₀ := (extendedGModuleRep_map_lim_to_inner M hs q).trans (limit.w M.rep q)
    exact (iInf_le (fun p : Quiver.Path (⟨.limNode⟩ : DagVertex (extendedDag D)) ⟨.inner j⟩ ↦
      L_j.comap ((extendedGModuleRep M).map p).hom)
      ((limToSourceEdge hs).toPath.comp (innerPath q))).trans
      (le_of_eq (congrArg (fun f : limit M.rep ⟶ M.rep.obj ⟨j⟩ ↦ L_j.comap f.hom) hp₀))
  · obtain ⟨s, hs, q, rfl⟩ := path_from_lim_decomp p
    exact le_of_eq (congrArg (fun f : limit M.rep ⟶ M.rep.obj ⟨j⟩ ↦ L_j.comap f.hom)
      ((extendedGModuleRep_map_lim_to_inner M hs q).trans (limit.w M.rep q))).symm

end OmegaIndirectInformation

end Papers.arxiv_2012_02886
