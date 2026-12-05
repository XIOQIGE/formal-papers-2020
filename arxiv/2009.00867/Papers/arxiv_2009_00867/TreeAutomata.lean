module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurice Tchoupé Tchendji, Milliam Maxime
   Zekeng Ndadji, "Tree Automata for Extracting Consensus from Partial Replicas of a Structured
   Document", arXiv:2009.00867, https://arxiv.org/abs/2009.00867, DOI:
   https://doi.org/10.4236/jsea.2017.105025. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_00867.Defs
import Mathlib.Data.List.Forall2
import Mathlib.Data.Set.Lattice.Indexed

/-!
# Descending Tree Automata and Synchronous Product

Formalizes Definitions 4 and 5 and the grammar-automaton correspondence from Section 2.1 of
*Tree Automata for Extracting Consensus from Partial Replicas of a Structured Document*
(`arXiv:2009.00867`, `paper.md`):

- **Definition 4** (`paper.md:122-130`): Descending tree automata `TreeAutomaton`, final
  transitions, top-down and bottom-up determinism, tree acceptance `TreeAutomaton.Accepts`
  ($\mathcal{A} \vDash t \triangleright q$), tree language `TreeAutomaton.lang`
  ($\mathscr{L}(\mathcal{A}, q)$), and accepting runs `TreeAutomaton.IsRun`.
- **Grammar automaton $\mathcal{A}_\mathbb{G}$** (`paper.md:128`): `grammarAutomaton`,
  `lang_grammarAutomaton`, and `grammarAutomaton_isTopDownDet`.
- **Definition 5** (`paper.md:140-147`): Synchronous product `syncProd`
  ($\bigotimes_{i=1}^k \mathcal{A}^{(i)}$), intersection language theorem `lang_syncProd`,
  and preservation of top-down determinism `syncProd_isTopDownDet`.
-/

public section

namespace Papers.arxiv_2009_00867

universe u v w

/-! ### Definition 4: Descending Tree Automata -/

/-- A descending (top-down) tree automaton `𝒜 = (α, Q, R, q₀)` over label alphabet `α` and state
set `Q` (`paper.md:122`, Def. 4). -/
@[ext]
public structure TreeAutomaton (α : Type u) (Q : Type v) where
  /-- Initial state `q₀ ∈ Q`. -/
  init : Q
  /-- Transition relation `R ⊆ Q × α × Q*`, written `q → (σ, [q₁, ..., qₙ])`. -/
  trans : Q → α → List Q → Prop

/-- A final transition has the form `q → (σ, [])` (`paper.md:125`). -/
public def TreeAutomaton.IsFinalTrans {α : Type u} {Q : Type v}
    (A : TreeAutomaton α Q) (q : Q) (a : α) : Prop :=
  A.trans q a []

/-- A final state admits at least one final transition (`paper.md:125`). -/
public def TreeAutomaton.IsFinalState {α : Type u} {Q : Type v}
    (A : TreeAutomaton α Q) (q : Q) : Prop :=
  ∃ a, A.IsFinalTrans q a

/-- Top-down determinism: each `(q, a)` determines at most one target state list `qs`. -/
public def TreeAutomaton.IsTopDownDet {α : Type u} {Q : Type v}
    (A : TreeAutomaton α Q) : Prop :=
  ∀ q a qs₁ qs₂, A.trans q a qs₁ → A.trans q a qs₂ → qs₁ = qs₂

/-- Characterization of top-down determinism. -/
public theorem TreeAutomaton.isTopDownDet_iff {α : Type u} {Q : Type v}
    (A : TreeAutomaton α Q) :
    A.IsTopDownDet ↔ ∀ q a qs₁ qs₂, A.trans q a qs₁ → A.trans q a qs₂ → qs₁ = qs₂ := Iff.rfl

/-- Bottom-up determinism: each `(a, qs)` determines at most one parent state `q`. -/
public def TreeAutomaton.IsBottomUpDet {α : Type u} {Q : Type v}
    (A : TreeAutomaton α Q) : Prop :=
  ∀ q₁ q₂ a qs, A.trans q₁ a qs → A.trans q₂ a qs → q₁ = q₂

/-- Characterization of bottom-up determinism. -/
public theorem TreeAutomaton.isBottomUpDet_iff {α : Type u} {Q : Type v}
    (A : TreeAutomaton α Q) :
    A.IsBottomUpDet ↔ ∀ q₁ q₂ a qs, A.trans q₁ a qs → A.trans q₂ a qs → q₁ = q₂ := Iff.rfl

/-- Tree acceptance `𝒜 ⊨ t ▷ q` from state `q` (`paper.md:130`). -/
public inductive TreeAutomaton.Accepts {α : Type u} {Q : Type v}
    (A : TreeAutomaton α Q) : Q → LTree α → Prop
  | node {q : Q} {a : α} {qs : List Q} {cs : List (LTree α)}
      (ht : A.trans q a qs)
      (hcs : List.Forall₂ A.Accepts qs cs) :
      A.Accepts q (.node a cs)

/-- Tree language `ℒ(𝒜, q)` recognized by `A` starting from state `q` (`paper.md:130`). -/
public def TreeAutomaton.lang {α : Type u} {Q : Type v}
    (A : TreeAutomaton α Q) (q : Q) : Set (LTree α) :=
  { t | A.Accepts q t }

/-- Membership in `A.lang q` is acceptance from `q` (`paper.md:130`). -/
public theorem TreeAutomaton.mem_lang_iff {α : Type u} {Q : Type v}
    (A : TreeAutomaton α Q) (q : Q) (t : LTree α) :
    t ∈ A.lang q ↔ A.Accepts q t := Iff.rfl

/-- An accepting run (state labelling) `ρ : LTree Q` of `A` on `t` starting at `q`
(`paper.md:376`). -/
public inductive TreeAutomaton.IsRun {α : Type u} {Q : Type v}
    (A : TreeAutomaton α Q) : Q → LTree α → LTree Q → Prop
  | node {q : Q} {a : α} {cs : List (LTree α)} {rs : List (LTree Q)}
      (ht : A.trans q a (rs.map LTree.root))
      (hrs : List.Forall₂ (fun c r ↦ A.IsRun r.root c r) cs rs) :
      A.IsRun q (.node a cs) (.node q rs)

/-- The root of an accepting run from `q` is `q`. -/
public theorem TreeAutomaton.IsRun.root_eq {α : Type u} {Q : Type v} {A : TreeAutomaton α Q}
    {q : Q} {t : LTree α} {ρ : LTree Q} (h : A.IsRun q t ρ) : ρ.root = q := by
  cases h; rfl

/-- Acceptance `A.Accepts q t` is equivalent to existence of an accepting run `ρ`
(`paper.md:376`). -/
public theorem TreeAutomaton.accepts_iff_exists_run {α : Type u} {Q : Type v}
    (A : TreeAutomaton α Q) (q : Q) (t : LTree α) :
    A.Accepts q t ↔ ∃ ρ, A.IsRun q t ρ := by
  induction t using LTree.recOn' generalizing q with
  | hnode a cs ih =>
    constructor
    · intro hacc
      cases hacc with
      | @node _ _ qs _ ht hcs =>
        have hlen := hcs.length_eq
        have hex : ∀ i (hi : i < cs.length), ∃ r, A.IsRun (qs[i]'(by omega)) cs[i] r := by
          intro i hi
          exact (ih cs[i] (List.getElem_mem hi) _).mp
            ((List.forall₂_iff_get.mp hcs).2 i (by omega) hi)
        classical
        let rs : List (LTree Q) := (List.finRange cs.length).map fun (j : Fin cs.length) ↦
          Classical.choose (hex j.val j.isLt)
        have hrs_len : rs.length = cs.length := by simp [rs]
        have hrs_roots : rs.map LTree.root = qs := by
          refine List.ext_getElem (by simp [rs, hlen]) fun i hi₁ hi₂ ↦ ?_
          have hi_cs : i < cs.length := by omega
          have hspec := Classical.choose_spec (hex i hi_cs)
          have hget : (rs.map LTree.root)[i] = (Classical.choose (hex i hi_cs)).root := by
            simp [rs]
          rw [hget, hspec.root_eq]
        refine ⟨.node q rs, .node (hrs_roots.symm ▸ ht) ?_⟩
        refine List.forall₂_of_length_eq_of_get hrs_len.symm fun i hi₁ hi₂ ↦ ?_
        simp only [List.get_eq_getElem]
        have hspec := Classical.choose_spec (hex i hi₁)
        have hget : rs[i] = Classical.choose (hex i hi₁) := by simp [rs]
        rw [hget, hspec.root_eq]
        exact hspec
    · rintro ⟨ρ, hrun⟩
      cases hrun with
      | @node _ _ _ rs ht hrs =>
        refine .node ht ?_
        refine List.forall₂_of_length_eq_of_get (by simp [hrs.length_eq]) fun i hi₁ hi₂ ↦ ?_
        simp only [List.get_eq_getElem, List.getElem_map]
        have hi_rs : i < rs.length := by simpa using hi₁
        exact (ih cs[i] (List.getElem_mem hi₂) _).mpr
          ⟨rs[i], (List.forall₂_iff_get.mp hrs).2 i hi₂ hi_rs⟩

/-- Under top-down determinism, accepting runs are unique (`paper.md:376`). -/
public theorem TreeAutomaton.IsTopDownDet.run_unique {α : Type u} {Q : Type v}
    {A : TreeAutomaton α Q} (hdet : A.IsTopDownDet) {q : Q} {t : LTree α} {ρ₁ ρ₂ : LTree Q}
    (h₁ : A.IsRun q t ρ₁) (h₂ : A.IsRun q t ρ₂) : ρ₁ = ρ₂ := by
  induction t using LTree.recOn' generalizing q ρ₁ ρ₂ with
  | hnode a cs ih =>
    cases h₁ with
    | @node _ _ _ rs₁ ht₁ hrs₁ =>
      cases h₂ with
      | @node _ _ _ rs₂ ht₂ hrs₂ =>
        have hroots : rs₁.map LTree.root = rs₂.map LTree.root := hdet q a _ _ ht₁ ht₂
        have hlen₁ := hrs₁.length_eq
        have hlen₂ := hrs₂.length_eq
        congr 1
        refine List.ext_getElem (by omega) fun i hi₁ hi₂ ↦ ?_
        have hi_cs : i < cs.length := by omega
        have hroot_i : rs₁[i].root = rs₂[i].root := by
          have := congrArg (fun l ↦ l[i]?) hroots
          simpa [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] using this
        have hr₁ := (List.forall₂_iff_get.mp hrs₁).2 i hi_cs hi₁
        have hr₂ := (List.forall₂_iff_get.mp hrs₂).2 i hi_cs hi₂
        exact ih cs[i] (List.getElem_mem hi_cs) hr₁ (hroot_i ▸ hr₂)

/-- Under top-down determinism, if two accepted trees agree on all strict prefixes of a common
Dewey address `w`, then their accepting runs assign the exact same state at `w`
(`paper.md:396`). -/
public theorem TreeAutomaton.IsTopDownDet.state_eq_of_prefix_agree {α : Type u} {Q : Type v}
    {A : TreeAutomaton α Q} (hdet : A.IsTopDownDet) {q : Q} {t₁ t₂ : LTree α} {ρ₁ ρ₂ : LTree Q}
    (h₁ : A.IsRun q t₁ ρ₁) (h₂ : A.IsRun q t₂ ρ₂) {w : List ℕ}
    (hw₁ : w ∈ t₁.dom) (hw₂ : w ∈ t₂.dom)
    (hagree : ∀ u, u <+: w → u ≠ w → t₁.labelAt u = t₂.labelAt u) :
    ∃ qf, ρ₁.labelAt w = some qf ∧ ρ₂.labelAt w = some qf ∧
      (∃ a₁ qs₁, t₁.labelAt w = some a₁ ∧ A.trans qf a₁ qs₁) ∧
      (∃ a₂ qs₂, t₂.labelAt w = some a₂ ∧ A.trans qf a₂ qs₂) := by
  induction w generalizing q t₁ t₂ ρ₁ ρ₂ with
  | nil =>
    cases h₁ with
    | @node _ a₁ _ rs₁ ht₁ _ =>
      cases h₂ with
      | @node _ a₂ _ rs₂ ht₂ _ =>
        exact ⟨q, rfl, rfl, ⟨a₁, rs₁.map LTree.root, rfl, ht₁⟩,
          ⟨a₂, rs₂.map LTree.root, rfl, ht₂⟩⟩
  | cons k u ih =>
    cases h₁ with
    | @node _ a₁ cs₁ rs₁ ht₁ hrs₁ =>
      cases h₂ with
      | @node _ a₂ cs₂ rs₂ ht₂ hrs₂ =>
        have ha : a₁ = a₂ := Option.some.inj (hagree [] List.nil_prefix (List.cons_ne_nil k u).symm)
        subst ha
        have hroots : rs₁.map LTree.root = rs₂.map LTree.root := hdet q a₁ _ _ ht₁ ht₂
        cases k with
        | zero =>
          simp [LTree.mem_dom_iff] at hw₁
        | succ i =>
          rw [LTree.mem_dom_iff_subtreeAt, LTree.subtreeAt_succ] at hw₁ hw₂
          cases hc₁ : cs₁[i]? with
          | none => simp [hc₁] at hw₁
          | some c₁ =>
            cases hc₂ : cs₂[i]? with
            | none => simp [hc₂] at hw₂
            | some c₂ =>
              simp only [hc₁, Option.bind_some] at hw₁
              simp only [hc₂, Option.bind_some] at hw₂
              have hi₁ : i < cs₁.length := by
                by_contra hge
                simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hc₁
              have hi₂ : i < cs₂.length := by
                by_contra hge
                simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hc₂
              have hlen₁ := hrs₁.length_eq
              have hlen₂ := hrs₂.length_eq
              have hri₁ : i < rs₁.length := by omega
              have hri₂ : i < rs₂.length := by omega
              have hroot_i : rs₁[i].root = rs₂[i].root := by
                have := congrArg (fun l ↦ l[i]?) hroots
                simpa [List.getElem?_eq_getElem hri₁, List.getElem?_eq_getElem hri₂] using this
              have hc₁_eq : cs₁[i] = c₁ :=
                Option.some.inj (by rw [← List.getElem?_eq_getElem hi₁, hc₁])
              have hc₂_eq : cs₂[i] = c₂ :=
                Option.some.inj (by rw [← List.getElem?_eq_getElem hi₂, hc₂])
              have hr₁ := (List.forall₂_iff_get.mp hrs₁).2 i hi₁ hri₁
              have hr₂ := (List.forall₂_iff_get.mp hrs₂).2 i hi₂ hri₂
              simp only [List.get_eq_getElem] at hr₁ hr₂
              rw [hc₁_eq] at hr₁
              rw [hc₂_eq] at hr₂
              have hagree' : ∀ v, v <+: u → v ≠ u → c₁.labelAt v = c₂.labelAt v := by
                intro v hv hne
                have h := hagree ((i + 1) :: v) (List.cons_prefix_cons.mpr ⟨rfl, hv⟩)
                  (fun hEq ↦ hne (List.cons.inj hEq).2)
                rw [LTree.labelAt_succ, LTree.labelAt_succ, hc₁, hc₂] at h
                exact h
              obtain ⟨qf, hq₁, hq₂, ⟨b₁, qs₁, hb₁, htb₁⟩, ⟨b₂, qs₂, hb₂, htb₂⟩⟩ :=
                ih hr₁ (hroot_i ▸ hr₂) ((LTree.mem_dom_iff_subtreeAt c₁ u).mpr hw₁)
                  ((LTree.mem_dom_iff_subtreeAt c₂ u).mpr hw₂) hagree'
              refine ⟨qf, ?_, ?_, ⟨b₁, qs₁, ?_, htb₁⟩, ⟨b₂, qs₂, ?_, htb₂⟩⟩
              · rw [LTree.labelAt_succ, List.getElem?_eq_getElem hri₁]
                exact hq₁
              · rw [LTree.labelAt_succ, List.getElem?_eq_getElem hri₂]
                exact hq₂
              · rw [LTree.labelAt_succ, hc₁]
                exact hb₁
              · rw [LTree.labelAt_succ, hc₂]
                exact hb₂

/-! ### Grammar Automaton `𝒜_𝔾` -/

/-- The descending tree automaton `𝒜_𝔾` derived from an abstract CFG `G` (`paper.md:128`). -/
public def grammarAutomaton {S : Type u} (G : AbstractCFG S) : TreeAutomaton (Production S) S where
  init := G.axiomSym
  trans q p qs := p ∈ G.productions ∧ p.lhs = q ∧ p.rhs = qs

/-- The language accepted by `grammarAutomaton G` from sort `x` is exactly `AST(𝔾, x)`
(`paper.md:128-130`). -/
public theorem lang_grammarAutomaton {S : Type u} (G : AbstractCFG S) (x : S) :
    (grammarAutomaton G).lang x = { t | IsAST G x t } := by
  ext t
  rw [TreeAutomaton.mem_lang_iff]
  change (grammarAutomaton G).Accepts x t ↔ IsAST G x t
  induction t using LTree.recOn' generalizing x with
  | hnode p cs ih =>
    constructor
    · intro hacc
      cases hacc with
      | @node _ _ qs _ ht hcs =>
        rcases ht with ⟨hp, rfl, rfl⟩
        refine IsAST.node hp (List.forall₂_of_length_eq_of_get hcs.length_eq fun i hi₁ hi₂ ↦ ?_)
        exact (ih cs[i] (List.getElem_mem hi₂) _).mp ((List.forall₂_iff_get.mp hcs).2 i hi₁ hi₂)
    · intro hast
      cases hast with
      | node hp hcs =>
        refine TreeAutomaton.Accepts.node ⟨hp, rfl, rfl⟩ ?_
        refine List.forall₂_of_length_eq_of_get hcs.length_eq fun i hi₁ hi₂ ↦ ?_
        exact (ih cs[i] (List.getElem_mem hi₂) _).mpr ((List.forall₂_iff_get.mp hcs).2 i hi₁ hi₂)

/-- Every grammar automaton `𝒜_𝔾` is top-down deterministic. -/
public theorem grammarAutomaton_isTopDownDet {S : Type u} (G : AbstractCFG S) :
    (grammarAutomaton G).IsTopDownDet := by
  intro _ _ _ _ h₁ h₂
  exact h₁.2.2.symm.trans h₂.2.2

/-! ### Definition 5: Synchronous Product of `k` Tree Automata -/

/-- Synchronous product `⊗_{i} 𝒜^{(i)}` of an indexed family of descending tree automata over a
common label alphabet `α` (`paper.md:140-147`, Def. 5). -/
public def syncProd {α : Type u} {ι : Type w} {Q : ι → Type v}
    (A : ∀ i, TreeAutomaton α (Q i)) : TreeAutomaton α (∀ i, Q i) where
  init i := (A i).init
  trans q a qs := ∀ i, (A i).trans (q i) a (qs.map fun r ↦ r i)

/-- A tree is accepted by `syncProd A` from state vector `q` if and only if it is accepted by
every component automaton `A i` from `q i` (`paper.md:132-147`). -/
public theorem accepts_syncProd_iff {α : Type u} {ι : Type w} {Q : ι → Type v}
    (A : ∀ i, TreeAutomaton α (Q i)) (q : ∀ i, Q i) (t : LTree α) :
    (syncProd A).Accepts q t ↔ ∀ i, (A i).Accepts (q i) t := by
  induction t using LTree.recOn' generalizing q with
  | hnode a cs ih =>
    constructor
    · intro hacc i
      cases hacc with
      | @node _ _ qs _ ht hcs =>
        refine .node (ht i) ?_
        refine List.forall₂_of_length_eq_of_get (by simp [hcs.length_eq]) fun j hj₁ hj₂ ↦ ?_
        have hj_qs : j < qs.length := by simpa using hj₁
        simp only [List.get_eq_getElem, List.getElem_map]
        exact (ih cs[j] (List.getElem_mem hj₂) qs[j]).mp
          ((List.forall₂_iff_get.mp hcs).2 j hj_qs hj₂) i
    · intro hall
      have hex : ∀ i, ∃ qs_i, (A i).trans (q i) a qs_i ∧ List.Forall₂ (A i).Accepts qs_i cs := by
        intro i
        cases hall i with
        | @node _ _ qs_i _ ht hcs => exact ⟨qs_i, ht, hcs⟩
      classical
      let qsOf : ∀ i, List (Q i) := fun i ↦ Classical.choose (hex i)
      have hspec : ∀ i, (A i).trans (q i) a (qsOf i) ∧ List.Forall₂ (A i).Accepts (qsOf i) cs :=
        fun i ↦ Classical.choose_spec (hex i)
      let qs : List (∀ i, Q i) := (List.finRange cs.length).map fun (j : Fin cs.length) i ↦
        (qsOf i)[j.val]'((hspec i).2.length_eq.symm ▸ j.isLt)
      have hmap : ∀ i, qs.map (fun r ↦ r i) = qsOf i := by
        intro i
        refine List.ext_getElem (by simp [qs, (hspec i).2.length_eq]) fun j hj₁ hj₂ ↦ ?_
        have hj_cs : j < cs.length := by simpa [qs] using hj₁
        simp [qs]
      refine .node (fun i ↦ (hmap i).symm ▸ (hspec i).1) ?_
      refine List.forall₂_of_length_eq_of_get (by simp [qs]) fun j hj₁ hj₂ ↦ ?_
      refine (ih cs[j] (List.getElem_mem hj₂) qs[j]).mpr fun i ↦ ?_
      have hget : qs[j] i = (qsOf i)[j]'((hspec i).2.length_eq.symm ▸ hj₂) := by
        simp [qs]
      rw [hget]
      exact (List.forall₂_iff_get.mp (hspec i).2).2 j ((hspec i).2.length_eq.symm ▸ hj₂) hj₂

/-- The synchronous product recognizes the exact intersection of the component languages
(`paper.md:132-147`). -/
public theorem lang_syncProd {α : Type u} {ι : Type w} {Q : ι → Type v}
    (A : ∀ i, TreeAutomaton α (Q i)) (q : ∀ i, Q i) :
    (syncProd A).lang q = ⋂ i, (A i).lang (q i) := by
  ext t
  simp only [TreeAutomaton.mem_lang_iff, Set.mem_iInter]
  exact accepts_syncProd_iff A q t

/-- Synchronous product of a nonempty family of top-down deterministic tree automata is top-down
deterministic (`paper.md:379`, footnote 18). -/
public theorem syncProd_isTopDownDet {α : Type u} {ι : Type w} [Nonempty ι] {Q : ι → Type v}
    (A : ∀ i, TreeAutomaton α (Q i)) (hdet : ∀ i, (A i).IsTopDownDet) :
    (syncProd A).IsTopDownDet := by
  intro q a qs₁ qs₂ h₁ h₂
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hlen : qs₁.length = qs₂.length := by
    have heq₀ := hdet i₀ (q i₀) a _ _ (h₁ i₀) (h₂ i₀)
    have := congrArg List.length heq₀
    simpa using this
  refine List.ext_getElem hlen fun j hj₁ hj₂ ↦ funext fun i ↦ ?_
  have heqi := hdet i (q i) a _ _ (h₁ i) (h₂ i)
  have := congrArg (fun l ↦ l[j]?) heqi
  simpa [List.getElem?_eq_getElem hj₁, List.getElem?_eq_getElem hj₂] using this

end Papers.arxiv_2009_00867
