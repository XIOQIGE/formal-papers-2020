module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Acclavio, Ross Horne, Lutz
   Straßburger, "An Analytic Propositional Proof System on Graphs", arXiv:2012.01102,
   https://arxiv.org/abs/2012.01102, DOI: https://doi.org/10.46298/lmcs-18(4:1)2022. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_01102.Defs_System

/-!
# Sections 1–3 Preliminaries: Cographs, Modules, and Gallai Decomposition

Faithful formalization of all definitions, lemmas, examples, and theorems in Sections 1–3 of
Acclavio, Horne, and Straßburger (2022), *An Analytic Propositional Proof System on Graphs*.
-/

namespace Papers.arxiv_2012_01102

open SimpleGraph LinearLogic

public section

/-! ### Section 1 examples: cographs vs `P₄` (`eq:ex1`, `eq:ex2`) -/

/-- The formula `P = (a ⊗ b) ⅋ (c ⊗ d)` in `eq:ex1` is unit-free. -/
public theorem ex1_formulaP_isUnitFree : formulaPIntro.IsUnitFree := by
  simp [formulaPIntro_def]

/-- The formula `Q = (a ⅋ c) ⊗ (b ⅋ d)` in `eq:ex1` is unit-free. -/
public theorem ex1_formulaQ_isUnitFree : formulaQIntro.IsUnitFree := by
  simp [formulaQIntro_def]

/-- The graph of `P = (a ⊗ b) ⅋ (c ⊗ d)` in `eq:ex1` is a cograph. -/
public theorem ex1_P_isCograph : IsCograph formulaPIntro.toGraph :=
  LinearLogic.CographFormula.toGraph_isCograph formulaPIntro

/-- The graph of `Q = (a ⅋ c) ⊗ (b ⅋ d)` in `eq:ex1` is a cograph. -/
public theorem ex1_Q_isCograph : IsCograph formulaQIntro.toGraph :=
  LinearLogic.CographFormula.toGraph_isCograph formulaQIntro

/-- The graph of `P = (a ⊗ b) ⅋ (c ⊗ d)` in `eq:ex1` is `P₄`-free. -/
public theorem ex1_P_isP4Free : IsP4Free formulaPIntro.toGraph :=
  ex1_P_isCograph

/-- The graph of `Q = (a ⅋ c) ⊗ (b ⅋ d)` in `eq:ex1` is `P₄`-free. -/
public theorem ex1_Q_isP4Free : IsP4Free formulaQIntro.toGraph :=
  ex1_Q_isCograph

/-- Explicit induced subgraph embedding of `pathGraph 4` into `P4Graph l₀ l₁ l₂ l₃`. -/
@[expose] public def P4Graph_embedding (l₀ l₁ l₂ l₃ : Atom) :
    SimpleGraph.pathGraph 4 ↪g (P4Graph l₀ l₁ l₂ l₃).graph :=
  let F : Fin 4 → Graph := ![atomGraph l₀, atomGraph l₁, atomGraph l₂, atomGraph l₃]
  let hF : ∀ k : Fin 4, SimpleGraph.FinVertexLabeledGraph.card (F k) = 1 :=
    fun k ↦ by fin_cases k <;> rfl
  let iso := SimpleGraph.FinVertexLabeledGraph.composeIso (SimpleGraph.pathGraph 4) F
  let e0 : SimpleGraph.pathGraph 4 ↪g
      (SimpleGraph.FinVertexLabeledGraph.compose (SimpleGraph.pathGraph 4) F).graph :=
    { toFun := fun i ↦ iso.symm ⟨i, ⟨0, (hF i).symm ▸ Nat.zero_lt_one⟩⟩
      inj' := fun i j h ↦ (Sigma.mk.inj_iff.mp (iso.symm.injective h)).1
      map_rel_iff' := fun {i j} ↦ by
        change (SimpleGraph.FinVertexLabeledGraph.compose (SimpleGraph.pathGraph 4) F).graph.Adj
            (iso.symm ⟨i, ⟨0, (hF i).symm ▸ Nat.zero_lt_one⟩⟩)
            (iso.symm ⟨j, ⟨0, (hF j).symm ▸ Nat.zero_lt_one⟩⟩) ↔
          (SimpleGraph.pathGraph 4).Adj i j
        rw [iso.symm.map_adj_iff, SimpleGraph.LabeledGraph.compose_graph]
        rcases eq_or_ne i j with rfl | hij
        · rw [SimpleGraph.subst_adj_mk_same]
          simp
        · rw [SimpleGraph.subst_adj_mk_of_ne hij] }
  let eqIso :=
    (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq (P4Graph_def l₀ l₁ l₂ l₃).symm).toSimpleGraphIso
  eqIso.toEmbedding.comp e0

/-- `P4Graph l₀ l₁ l₂ l₃` is not `P₄`-free (`eq:ex2`, `eq:ex3`). -/
public theorem not_isP4Free_P4Graph (l₀ l₁ l₂ l₃ : Atom) :
    ¬ IsP4Free (P4Graph l₀ l₁ l₂ l₃) :=
  fun h ↦ h.elim (P4Graph_embedding l₀ l₁ l₂ l₃)

/-- `P4Graph l₀ l₁ l₂ l₃` is not a cograph. -/
public theorem not_isCograph_P4Graph (l₀ l₁ l₂ l₃ : Atom) :
    ¬ IsCograph (P4Graph l₀ l₁ l₂ l₃) :=
  not_isP4Free_P4Graph l₀ l₁ l₂ l₃

/-- The 4-vertex path `P₄(a, b, c, d)` in `eq:ex2` is not `P₄`-free. -/
public theorem ex2_P4_not_isP4Free : ¬ IsP4Free P4Intro :=
  not_isP4Free_P4Graph litA litB litC litD

/-- The 4-vertex path `P₄(a, b, c, d)` in `eq:ex2` is not a cograph. -/
public theorem ex2_P4_not_cograph : ¬ IsCograph P4Intro :=
  not_isCograph_P4Graph litA litB litC litD

/-- The 4-vertex path `P₄(a, b, c, d)` in `eq:ex2` cannot be represented by any formula. -/
public theorem ex2_P4_no_formula : ∀ φ : Formula, ¬ GraphEquiv φ.toGraph P4Intro := by
  intro φ ⟨e⟩
  exact ex2_P4_not_cograph
    (e.toSimpleGraphIso.isCograph_iff.mp (LinearLogic.CographFormula.toGraph_isCograph φ))

/-! ### Section 2: Graph isomorphism, ACU equivalence, and Duffin's theorem
(`thm:cograph:AC`, `thm:cograph`) -/

/-- Graph isomorphism is reflexive (`def:iso`). -/
@[expose] public def def_iso_refl (G : Graph) : GraphIso G G :=
  SimpleGraph.FinVertexLabeledGraph.Iso.refl G

/-- Graph isomorphism is symmetric (`def:iso`). -/
@[expose] public def def_iso_symm {G H : Graph} (e : GraphIso G H) : GraphIso H G :=
  SimpleGraph.FinVertexLabeledGraph.Iso.symm e

/-- Graph isomorphism is transitive (`def:iso`). -/
@[expose] public def def_iso_trans {G H K : Graph} (e₁ : GraphIso G H) (e₂ : GraphIso H K) :
    GraphIso G K :=
  SimpleGraph.FinVertexLabeledGraph.Iso.trans e₁ e₂

/-- Propositional graph isomorphism is reflexive (`def:iso`). -/
public theorem def_equiv_refl (G : Graph) : GraphEquiv G G :=
  SimpleGraph.FinVertexLabeledGraph.equiv_refl G

/-- Propositional graph isomorphism is symmetric (`def:iso`). -/
public theorem def_equiv_symm {G H : Graph} (h : GraphEquiv G H) : GraphEquiv H G :=
  SimpleGraph.FinVertexLabeledGraph.equiv_symm h

/-- Propositional graph isomorphism is transitive (`def:iso`). -/
public theorem def_equiv_trans {G H K : Graph} (h₁ : GraphEquiv G H) (h₂ : GraphEquiv H K) :
    GraphEquiv G K :=
  SimpleGraph.FinVertexLabeledGraph.equiv_trans h₁ h₂

/-- Isomorphic graphs have equal numbers of vertices (`def:iso`). -/
public theorem def_equiv_card_eq {G H : Graph} (h : GraphEquiv G H) : G.card = H.card :=
  h.card_eq

/-- Commutativity of parallel composition `G ⅋ H ≃ H ⅋ G` (`def:par`). -/
public theorem def_par_comm (G H : Graph) : GraphEquiv (parGraph G H) (parGraph H G) :=
  ⟨SimpleGraph.FinVertexLabeledGraph.Iso.parComm (G := G) (H := H)⟩

/-- Associativity of parallel composition `(G ⅋ H) ⅋ K ≃ G ⅋ (H ⅋ K)` (`def:par`). -/
public theorem def_par_assoc (G H K : Graph) :
    GraphEquiv (parGraph (parGraph G H) K) (parGraph G (parGraph H K)) :=
  ⟨@SimpleGraph.FinVertexLabeledGraph.Iso.parAssoc Atom G H K⟩

/-- Unit law for parallel composition `G ⅋ ◦ ≃ G` (`def:par`). -/
public theorem def_par_unit (G : Graph) : GraphEquiv (parGraph G unitGraph) G :=
  ⟨SimpleGraph.FinVertexLabeledGraph.Iso.parEmpty G⟩

/-- Commutativity of tensor composition `G ⊗ H ≃ H ⊗ G` (`def:par`). -/
public theorem def_tens_comm (G H : Graph) : GraphEquiv (tensGraph G H) (tensGraph H G) :=
  ⟨SimpleGraph.FinVertexLabeledGraph.Iso.tensComm (G := G) (H := H)⟩

/-- Associativity of tensor composition `(G ⊗ H) ⊗ K ≃ G ⊗ (H ⊗ K)` (`def:par`). -/
public theorem def_tens_assoc (G H K : Graph) :
    GraphEquiv (tensGraph (tensGraph G H) K) (tensGraph G (tensGraph H K)) :=
  ⟨@SimpleGraph.FinVertexLabeledGraph.Iso.tensAssoc Atom G H K⟩

/-- Unit law for tensor composition `G ⊗ ◦ ≃ G` (`def:par`). -/
public theorem def_tens_unit (G : Graph) : GraphEquiv (tensGraph G unitGraph) G :=
  ⟨SimpleGraph.FinVertexLabeledGraph.Iso.tensEmpty G⟩

/-- Theorem `thm:cograph:AC`: two formulas are ACU-equivalent iff their graphs are isomorphic. -/
public theorem thm_cograph_AC (φ ψ : Formula) :
    φ.Equiv ψ ↔ GraphEquiv φ.toGraph ψ.toGraph :=
  LinearLogic.CographFormula.equiv_iff_toGraph_equiv φ ψ

/-- Equivalence between `P₄`-freeness and `IsCograph` (`eq:ex3`). -/
public theorem isP4Free_iff_isCograph (G : Graph) : IsP4Free G ↔ IsCograph G :=
  Iff.rfl

/-- Theorem `thm:cograph` (Duffin 1965): a graph is isomorphic to `⟦ϕ⟧` for some formula `ϕ` iff
it is `P₄`-free. -/
public theorem thm_cograph (G : Graph) :
    (∃ φ : Formula, GraphEquiv φ.toGraph G) ↔ IsP4Free G :=
  LinearLogic.CographFormula.exists_toGraph_equiv_iff_isCograph G

/-! ### Section 3: Modules, contexts, prime graphs, and Gallai decomposition -/

/-- Unfolding characterization of `IsModule` (`def:module`). -/
public theorem isModule_iff (G : Graph) (M : Set (Fin G.card)) :
    IsModule G M ↔
      ∀ ⦃v : Fin G.card⦄, v ∉ M → ∀ ⦃x y : Fin G.card⦄, x ∈ M → y ∈ M →
        (G.graph.Adj v x ↔ G.graph.Adj v y) :=
  Iff.rfl

/-- The empty vertex set is a module of `G` (`def:module`). -/
public theorem isModule_empty (G : Graph) : IsModule G ∅ :=
  G.graph.isModule_empty

/-- Every singleton vertex set `{v}` is a module of `G` (`def:module`). -/
public theorem isModule_singleton (G : Graph) (v : Fin G.card) : IsModule G {v} :=
  G.graph.isModule_singleton v

/-- The full vertex set `Set.univ` is a module of `G` (`def:module`). -/
public theorem isModule_univ (G : Graph) : IsModule G Set.univ :=
  G.graph.isModule_univ

/-- Context reconstruction (`not:context`): if `M` is a module of `G`, then `G ≃ C[G|_M]_R`
where `C = G|_{V_G \ M}` and `R` is the neighborhood of `M` in `C`. -/
public theorem not_context_plug_of_module (G : Graph) (M : Set (Fin G.card))
    (hM : IsModule G M) :
    ∃ (C : Graph) (R : Set (Fin C.card)), GraphEquiv G (contextPlug C R (G.induce M)) :=
  ⟨G.induce Mᶜ, _, ⟨SimpleGraph.FinVertexLabeledGraph.plugIsoOfModule G hM⟩⟩

private theorem par_adj_fin_iff (G H : Graph) (u v : Fin (G.card + H.card)) :
    (parGraph G H).simple.Adj u v ↔
      match finSumFinEquiv.symm u, finSumFinEquiv.symm v with
      | .inl x, .inl y => G.simple.Adj x y
      | .inr x, .inr y => H.simple.Adj x y
      | _, _ => False := by
  have h := (SimpleGraph.FinVertexLabeledGraph.parIso G H).map_adj_iff (u := u) (v := v)
  change (G.toLabeledGraph.par H.toLabeledGraph).graph.Adj
      (SimpleGraph.FinVertexLabeledGraph.parIso G H u)
      (SimpleGraph.FinVertexLabeledGraph.parIso G H v) ↔
      (parGraph G H).simple.Adj u v at h
  rw [SimpleGraph.FinVertexLabeledGraph.parIso_apply,
    SimpleGraph.FinVertexLabeledGraph.parIso_apply] at h
  rw [← h, SimpleGraph.LabeledGraph.par_graph]
  rcases finSumFinEquiv.symm u with x | x <;> rcases finSumFinEquiv.symm v with y | y <;> simp

private theorem tens_adj_fin_iff (G H : Graph) (u v : Fin (G.card + H.card)) :
    (tensGraph G H).simple.Adj u v ↔
      match finSumFinEquiv.symm u, finSumFinEquiv.symm v with
      | .inl x, .inl y => G.simple.Adj x y
      | .inr x, .inr y => H.simple.Adj x y
      | _, _ => True := by
  have h := (SimpleGraph.FinVertexLabeledGraph.tensIso G H).map_adj_iff (u := u) (v := v)
  change (G.toLabeledGraph.tens H.toLabeledGraph).graph.Adj
      (SimpleGraph.FinVertexLabeledGraph.tensIso G H u)
      (SimpleGraph.FinVertexLabeledGraph.tensIso G H v) ↔
      (tensGraph G H).simple.Adj u v at h
  rw [SimpleGraph.FinVertexLabeledGraph.tensIso_apply,
    SimpleGraph.FinVertexLabeledGraph.tensIso_apply] at h
  rw [← h, SimpleGraph.LabeledGraph.tens_graph]
  rcases finSumFinEquiv.symm u with x | x <;> rcases finSumFinEquiv.symm v with y | y <;> simp

private theorem plug_adj_fin_iff (C : Graph) (R : Set (Fin C.card)) (M : Graph)
    (u v : Fin (C.card + M.card)) :
    (contextPlug C R M).simple.Adj u v ↔
      match finSumFinEquiv.symm u, finSumFinEquiv.symm v with
      | .inl x, .inl y => C.simple.Adj x y
      | .inr x, .inr y => M.simple.Adj x y
      | .inl x, .inr _ => x ∈ R
      | .inr _, .inl y => y ∈ R := by
  have h := (SimpleGraph.FinVertexLabeledGraph.plugIso C R M).map_adj_iff (u := u) (v := v)
  change (C.toLabeledGraph.plug R M.toLabeledGraph).graph.Adj
      (SimpleGraph.FinVertexLabeledGraph.plugIso C R M u)
      (SimpleGraph.FinVertexLabeledGraph.plugIso C R M v) ↔
      (contextPlug C R M).simple.Adj u v at h
  rw [SimpleGraph.FinVertexLabeledGraph.plugIso_apply,
    SimpleGraph.FinVertexLabeledGraph.plugIso_apply] at h
  rw [← h]
  rcases finSumFinEquiv.symm u with x | x <;> rcases finSumFinEquiv.symm v with y | y
  · exact SimpleGraph.LabeledGraph.plug_adj_inl_inl
  · exact SimpleGraph.LabeledGraph.plug_adj_inl_inr
  · exact SimpleGraph.LabeledGraph.plug_adj_inr_inl
  · exact SimpleGraph.LabeledGraph.plug_adj_inr_inr

private theorem single_adj_false (a : Atom)
    {x y : Fin (SimpleGraph.FinVertexLabeledGraph.single a).card}
    (h : (SimpleGraph.FinVertexLabeledGraph.single a).graph.Adj x y) : False := by
  have hbot : (SimpleGraph.FinVertexLabeledGraph.single a).graph = ⊥ :=
    SimpleGraph.FinVertexLabeledGraph.single_graph a
  have hadj := congrArg
    (fun G : SimpleGraph (Fin (SimpleGraph.FinVertexLabeledGraph.single a).card) ↦ G.Adj x y) hbot
  exact hadj.mp h

private theorem finSumFinEquiv_symm_eq_inl_val {m n : ℕ} {k : Fin (m + n)} {x : Fin m}
    (h : finSumFinEquiv.symm k = Sum.inl x) : k.1 = x.1 := by
  have h1 := (Equiv.symm_apply_eq finSumFinEquiv).mp h
  rw [h1]
  simp

private theorem finSumFinEquiv_symm_eq_inr_val {m n : ℕ} {k : Fin (m + n)} {y : Fin n}
    (h : finSumFinEquiv.symm k = Sum.inr y) : k.1 = m + y.1 := by
  have h1 := (Equiv.symm_apply_eq finSumFinEquiv).mp h
  rw [h1]
  simp

private theorem exa_context_base_adj (i j : Fin exContextBase.card) :
    exContextBase.simple.Adj i j ↔
      (i.1 = 1 ∧ (j.1 = 2 ∨ j.1 = 3)) ∨ (j.1 = 1 ∧ (i.1 = 2 ∨ i.1 = 3)) := by
  let B := atomGraph litB
  let nB := atomGraph (atomDual litB)
  let C := atomGraph litC
  let nC := atomGraph (atomDual litC)
  let CC := parGraph C nC
  let R := tensGraph nB CC
  have hG : exContextBase = parGraph B R := exContextBase_def
  let fi : Fin (B.card + R.card) :=
    (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq hG : exContextBase.Iso (parGraph B R)) i
  let fj : Fin (B.card + R.card) :=
    (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq hG : exContextBase.Iso (parGraph B R)) j
  have eG := (SimpleGraph.FinVertexLabeledGraph.Iso.ofEq hG).map_adj_iff (u := i) (v := j)
  change (parGraph B R).simple.Adj fi fj ↔ exContextBase.simple.Adj i j at eG
  rw [← eG, par_adj_fin_iff B R fi fj]
  have hval : ∀ x : Fin exContextBase.card,
      ((SimpleGraph.FinVertexLabeledGraph.Iso.ofEq hG : exContextBase.Iso (parGraph B R)) x).1 =
        x.1 := fun x ↦ by
    rw [SimpleGraph.FinVertexLabeledGraph.Iso.ofEq_apply, Fin.val_cast]
  have hi : fi.1 = i.1 := hval i
  have hj : fj.1 = j.1 := hval j
  have hc4 : exContextBase.card = 4 := exContextBase_card
  have hcB : B.card = 1 := SimpleGraph.FinVertexLabeledGraph.single_card litB
  have hcnB : nB.card = 1 := SimpleGraph.FinVertexLabeledGraph.single_card (atomDual litB)
  have hcCC : CC.card = 2 := by
    simp [CC, C, nC, SimpleGraph.FinVertexLabeledGraph.par_card,
      SimpleGraph.FinVertexLabeledGraph.single_card]
  have hcR : R.card = 3 := by
    simp [R, SimpleGraph.FinVertexLabeledGraph.tens_card, hcnB, hcCC]
  rcases h1 : finSumFinEquiv.symm fi with u | u <;>
    rcases h2 : finSumFinEquiv.symm fj with v | v
  · exact ⟨fun hadj ↦ False.elim (single_adj_false litB hadj), fun h ↦ by
      have h1' := finSumFinEquiv_symm_eq_inl_val h1
      have h2' := finSumFinEquiv_symm_eq_inl_val h2
      have hu1 : u.1 < 1 := hcB ▸ u.isLt
      have hv1 : v.1 < 1 := hcB ▸ v.isLt
      omega⟩
  · have h1' := finSumFinEquiv_symm_eq_inl_val h1
    have h2' := finSumFinEquiv_symm_eq_inr_val h2
    have hu1 : u.1 < 1 := hcB ▸ u.isLt
    have hv3 : v.1 < 3 := hcR ▸ v.isLt
    have hi0 : i.1 = 0 := by omega
    have hj123 : j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 := by omega
    simp only
    rcases hj123 with h | h | h <;> simp [hi0, h]
  · have h1' := finSumFinEquiv_symm_eq_inr_val h1
    have h2' := finSumFinEquiv_symm_eq_inl_val h2
    have hu3 : u.1 < 3 := hcR ▸ u.isLt
    have hv1 : v.1 < 1 := hcB ▸ v.isLt
    have hj0 : j.1 = 0 := by omega
    have hi123 : i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by omega
    simp only
    rcases hi123 with h | h | h <;> simp [hj0, h]
  · have h1' := finSumFinEquiv_symm_eq_inr_val h1
    have h2' := finSumFinEquiv_symm_eq_inr_val h2
    have hu3 : u.1 < 3 := hcR ▸ u.isLt
    have hv3 : v.1 < 3 := hcR ▸ v.isLt
    have hiVal : i.1 = 1 + u.1 := by omega
    have hjVal : j.1 = 1 + v.1 := by omega
    simp only
    have hR : (tensGraph nB CC).simple.Adj u v ↔
        (u.1 = 0 ∧ (v.1 = 1 ∨ v.1 = 2)) ∨ (v.1 = 0 ∧ (u.1 = 1 ∨ u.1 = 2)) := by
      let u' : Fin (nB.card + CC.card) :=
        Fin.cast (by simp [R, SimpleGraph.FinVertexLabeledGraph.tens_card, hcnB, hcCC]) u
      let v' : Fin (nB.card + CC.card) :=
        Fin.cast (by simp [R, SimpleGraph.FinVertexLabeledGraph.tens_card, hcnB, hcCC]) v
      have hu'v : u'.1 = u.1 := Fin.val_cast _ u
      have hv'v : v'.1 = v.1 := Fin.val_cast _ v
      change (tensGraph nB CC).simple.Adj u' v' ↔ _
      rw [tens_adj_fin_iff nB CC u' v']
      rcases g1 : finSumFinEquiv.symm u' with u1 | u1 <;>
        rcases g2 : finSumFinEquiv.symm v' with v1 | v1
      · exact ⟨fun hadj ↦ False.elim (single_adj_false (atomDual litB) hadj), fun h ↦ by
          have g1' := finSumFinEquiv_symm_eq_inl_val g1
          have g2' := finSumFinEquiv_symm_eq_inl_val g2
          have hu1' : u1.1 < 1 := hcnB ▸ u1.isLt
          have hv1' : v1.1 < 1 := hcnB ▸ v1.isLt
          omega⟩
      · have g1' := finSumFinEquiv_symm_eq_inl_val g1
        have g2' := finSumFinEquiv_symm_eq_inr_val g2
        have hu1' : u1.1 < 1 := hcnB ▸ u1.isLt
        have hv2' : v1.1 < 2 := hcCC ▸ v1.isLt
        have hu0 : u.1 = 0 := by omega
        have hv12 : v.1 = 1 ∨ v.1 = 2 := by omega
        simp only
        rcases hv12 with h | h <;> simp [hu0, h]
      · have g1' := finSumFinEquiv_symm_eq_inr_val g1
        have g2' := finSumFinEquiv_symm_eq_inl_val g2
        have hu2' : u1.1 < 2 := hcCC ▸ u1.isLt
        have hv1' : v1.1 < 1 := hcnB ▸ v1.isLt
        have hv0 : v.1 = 0 := by omega
        have hu12 : u.1 = 1 ∨ u.1 = 2 := by omega
        simp only
        rcases hu12 with h | h <;> simp [hv0, h]
      · have g1' := finSumFinEquiv_symm_eq_inr_val g1
        have g2' := finSumFinEquiv_symm_eq_inr_val g2
        have hu2' : u1.1 < 2 := hcCC ▸ u1.isLt
        have hv2' : v1.1 < 2 := hcCC ▸ v1.isLt
        have hu12 : u.1 = 1 ∨ u.1 = 2 := by omega
        have hv12 : v.1 = 1 ∨ v.1 = 2 := by omega
        simp only
        let u2 : Fin (C.card + nC.card) :=
          Fin.cast (by simp [CC, SimpleGraph.FinVertexLabeledGraph.par_card]) u1
        let v2 : Fin (C.card + nC.card) :=
          Fin.cast (by simp [CC, SimpleGraph.FinVertexLabeledGraph.par_card]) v1
        have hCC0 : ¬ CC.simple.Adj u1 v1 := by
          change ¬ (parGraph C nC).simple.Adj u2 v2
          rw [par_adj_fin_iff C nC u2 v2]
          rcases k1 : finSumFinEquiv.symm u2 with x1 | x1 <;>
            rcases k2 : finSumFinEquiv.symm v2 with y1 | y1
          · exact single_adj_false litC
          · simp
          · simp
          · exact single_adj_false (atomDual litC)
        rcases hu12 with hu12 | hu12 <;> rcases hv12 with hv12 | hv12 <;>
          simp [hCC0, hu12, hv12]
    change (tensGraph nB CC).simple.Adj u v ↔ _
    rw [hR, hiVal, hjVal]
    rcases (by omega : u.1 = 0 ∨ u.1 = 1 ∨ u.1 = 2) with hu | hu | hu <;>
      rcases (by omega : v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2) with hv | hv | hv <;>
      simp [hu, hv]

/-- Section 3 context example: `C` has 4 vertices `{b, b̄, c, c̄}` and edges `b̄ - c`, `b̄ - c̄`. -/
public theorem exa_context_base_spec :
    exContextBase.card = 4 ∧
    exContextBase.label ⟨0, by decide⟩ = litB ∧
    exContextBase.label ⟨1, by decide⟩ = atomDual litB ∧
    exContextBase.label ⟨2, by decide⟩ = litC ∧
    exContextBase.label ⟨3, by decide⟩ = atomDual litC ∧
    (∀ i j : Fin exContextBase.card,
      exContextBase.simple.Adj i j ↔
        (i.1 = 1 ∧ (j.1 = 2 ∨ j.1 = 3)) ∨ (j.1 = 1 ∧ (i.1 = 2 ∨ i.1 = 3))) :=
  ⟨exContextBase_card, rfl, rfl, rfl, rfl, exa_context_base_adj⟩

/-- Section 3 context example: plugging `∅` into `C[·]_{b, c, c̄}` yields a 4-vertex graph
isomorphic to `C`. -/
public theorem exa_context_plug_unit :
    (contextPlug exContextBase exContextSet unitGraph).card = 4 ∧
    GraphEquiv (contextPlug exContextBase exContextSet unitGraph) exContextBase :=
  ⟨by simp [SimpleGraph.FinVertexLabeledGraph.plug_card],
   ⟨SimpleGraph.FinVertexLabeledGraph.Iso.plugEmpty exContextBase exContextSet⟩⟩

/-- Section 3 context example: plugging `a ⅋ ā` into `C[·]_{b, c, c̄}` produces a 6-vertex graph
on `{b, b̄, c, c̄, a, ā}` with edges from `{a, ā}` to `{b, c, c̄}` plus `b̄ - c` and `b̄ - c̄`. -/
public theorem exa_context_plug_atom_par :
    let plugged := contextPlug exContextBase exContextSet
      (parGraph (atomGraph litA) (atomGraph (atomDual litA)))
    plugged.card = 6 ∧
    plugged.label ⟨0, by decide⟩ = litB ∧
    plugged.label ⟨1, by decide⟩ = atomDual litB ∧
    plugged.label ⟨2, by decide⟩ = litC ∧
    plugged.label ⟨3, by decide⟩ = atomDual litC ∧
    plugged.label ⟨4, by decide⟩ = litA ∧
    plugged.label ⟨5, by decide⟩ = atomDual litA ∧
    (∀ i j : Fin plugged.card,
      plugged.simple.Adj i j ↔
        ((i.1 = 4 ∨ i.1 = 5) ∧ (j.1 = 0 ∨ j.1 = 2 ∨ j.1 = 3)) ∨
        ((j.1 = 4 ∨ j.1 = 5) ∧ (i.1 = 0 ∨ i.1 = 2 ∨ i.1 = 3)) ∨
        (i.1 = 1 ∧ (j.1 = 2 ∨ j.1 = 3)) ∨
        (j.1 = 1 ∧ (i.1 = 2 ∨ i.1 = 3))) := by
  dsimp only
  let AA := parGraph (atomGraph litA) (atomGraph (atomDual litA))
  have hcA : (atomGraph litA).card = 1 := SimpleGraph.FinVertexLabeledGraph.single_card litA
  have hcnA : (atomGraph (atomDual litA)).card = 1 :=
    SimpleGraph.FinVertexLabeledGraph.single_card (atomDual litA)
  have hcAA : AA.card = 2 := by
    simp [AA, SimpleGraph.FinVertexLabeledGraph.par_card,
      SimpleGraph.FinVertexLabeledGraph.single_card]
  have hc4 : exContextBase.card = 4 := exContextBase_card
  have hcard : (contextPlug exContextBase exContextSet AA).card = 6 := by
    simp [SimpleGraph.FinVertexLabeledGraph.plug_card, exContextBase_card, hcAA]
  refine ⟨hcard, rfl, rfl, rfl, rfl, rfl, rfl, fun i j ↦ ?_⟩
  let i' : Fin (exContextBase.card + AA.card) :=
    Fin.cast (SimpleGraph.FinVertexLabeledGraph.plug_card exContextBase exContextSet AA) i
  let j' : Fin (exContextBase.card + AA.card) :=
    Fin.cast (SimpleGraph.FinVertexLabeledGraph.plug_card exContextBase exContextSet AA) j
  have hi'v : i'.1 = i.1 := Fin.val_cast _ i
  have hj'v : j'.1 = j.1 := Fin.val_cast _ j
  change (contextPlug exContextBase exContextSet AA).simple.Adj i' j' ↔ _
  rw [plug_adj_fin_iff exContextBase exContextSet AA i' j']
  rcases h1 : finSumFinEquiv.symm i' with u | u <;> rcases h2 : finSumFinEquiv.symm j' with v | v
  · have h1' := finSumFinEquiv_symm_eq_inl_val h1
    have h2' := finSumFinEquiv_symm_eq_inl_val h2
    have hu4 : u.1 < 4 := hc4 ▸ u.isLt
    have hv4 : v.1 < 4 := hc4 ▸ v.isLt
    simp only [exa_context_base_adj]
    omega
  · have h1' := finSumFinEquiv_symm_eq_inl_val h1
    have h2' := finSumFinEquiv_symm_eq_inr_val h2
    have hu4 : u.1 < 4 := hc4 ▸ u.isLt
    have hv2 : v.1 < 2 := hcAA ▸ v.isLt
    simp only [mem_exContextSet_iff]
    omega
  · have h1' := finSumFinEquiv_symm_eq_inr_val h1
    have h2' := finSumFinEquiv_symm_eq_inl_val h2
    have hu2 : u.1 < 2 := hcAA ▸ u.isLt
    have hv4 : v.1 < 4 := hc4 ▸ v.isLt
    simp only [mem_exContextSet_iff]
    omega
  · have h1' := finSumFinEquiv_symm_eq_inr_val h1
    have h2' := finSumFinEquiv_symm_eq_inr_val h2
    have hu2 : u.1 < 2 := hcAA ▸ u.isLt
    have hv2 : v.1 < 2 := hcAA ▸ v.isLt
    have hi45 : i.1 = 4 ∨ i.1 = 5 := by omega
    have hj45 : j.1 = 4 ∨ j.1 = 5 := by omega
    let u' : Fin ((atomGraph litA).card + (atomGraph (atomDual litA)).card) :=
      Fin.cast (SimpleGraph.FinVertexLabeledGraph.par_card (atomGraph litA)
        (atomGraph (atomDual litA))) u
    let v' : Fin ((atomGraph litA).card + (atomGraph (atomDual litA)).card) :=
      Fin.cast (SimpleGraph.FinVertexLabeledGraph.par_card (atomGraph litA)
        (atomGraph (atomDual litA))) v
    have hAA0 : ¬ AA.simple.Adj u v := by
      change ¬ (parGraph (atomGraph litA) (atomGraph (atomDual litA))).simple.Adj u' v'
      rw [par_adj_fin_iff (atomGraph litA) (atomGraph (atomDual litA)) u' v']
      rcases k1 : finSumFinEquiv.symm u' with x | x <;>
        rcases k2 : finSumFinEquiv.symm v' with y | y
      · exact single_adj_false litA
      · simp
      · simp
      · exact single_adj_false (atomDual litA)
    simp only
    rcases hi45 with hi45 | hi45 <;> rcases hj45 with hj45 | hj45 <;>
      simp [hAA0, hi45, hj45]

/-- Lemma `lem:module`(1): the intersection of two modules of `G` is a module of `G`. -/
public theorem lem_module_inter (G : Graph) {M N : Set (Fin G.card)}
    (hM : IsModule G M) (hN : IsModule G N) : IsModule G (M ∩ N) :=
  hM.inter hN

/-- Lemma `lem:module`(2): the union of two intersecting modules of `G` is a module of `G`. -/
public theorem lem_module_union (G : Graph) {M N : Set (Fin G.card)}
    (hM : IsModule G M) (hN : IsModule G N) (hne : (M ∩ N).Nonempty) : IsModule G (M ∪ N) :=
  hM.union_of_nonempty_inter hN hne

/-- Lemma `lem:module`(3): if `M` and `N` are modules of `G` and `N ⊈ M`, then `M \ N` is a
module of `G`. -/
public theorem lem_module_sdiff (G : Graph) {M N : Set (Fin G.card)}
    (hM : IsModule G M) (hN : IsModule G N) (hsub : ¬ N ⊆ M) : IsModule G (M \ N) :=
  hM.sdiff_of_not_subset hN hsub

/-- Every proper module of a finite graph is contained in a maximal module (`sec:modules`). -/
public theorem exists_maximalModule_of_proper (G : Graph) {M : Set (Fin G.card)}
    (hM : IsModule G M) (hne : M ≠ Set.univ) :
    ∃ M' : Set (Fin G.card), IsMaximalModule G M' ∧ M ⊆ M' := by
  let S : Set (Set (Fin G.card)) :=
    {K | K ≠ Set.univ ∧ G.graph.IsModule K ∧ M ⊆ K}
  have hS_ne : S.Nonempty := ⟨M, hne, hM, Set.Subset.rfl⟩
  obtain ⟨M', ⟨hM'_ne, hM'_mod, hsub⟩, hmax⟩ :=
    Set.Finite.exists_maximal (Set.toFinite S) hS_ne
  refine ⟨M', ⟨hM'_ne, hM'_mod, fun K hK_ne hK_mod hMK ↦ ?_⟩, hsub⟩
  exact Set.Subset.antisymm hMK (hmax ⟨hK_ne, hK_mod, hsub.trans hMK⟩ hMK)

/-- When `|V_G| ≥ 2`, every vertex of `G` belongs to at least one maximal module (`lem:newhope`). -/
public theorem mem_maximalModule_of_two_le_card (G : Graph) (hcard : 2 ≤ G.card)
    (v : Fin G.card) :
    ∃ M : Set (Fin G.card), IsMaximalModule G M ∧ v ∈ M := by
  have hne : ({v} : Set (Fin G.card)) ≠ Set.univ := by
    intro huniv
    obtain ⟨w, hw⟩ : ∃ w : Fin G.card, w ≠ v := by
      refine ⟨⟨(v.1 + 1) % G.card, Nat.mod_lt _ (by omega)⟩, fun h ↦ ?_⟩
      have hv1 : (v.1 + 1) % G.card = v.1 := congrArg Fin.val h
      have hvlt : v.1 < G.card := v.isLt
      by_cases hlt : v.1 + 1 < G.card
      · rw [Nat.mod_eq_of_lt hlt] at hv1
        omega
      · have heq : v.1 + 1 = G.card := by omega
        rw [heq, Nat.mod_self] at hv1
        omega
    have hmem : w ∈ ({v} : Set (Fin G.card)) := huniv ▸ Set.mem_univ w
    exact hw (Set.mem_singleton_iff.mp hmem)
  obtain ⟨M, hmax, hsub⟩ := exists_maximalModule_of_proper G (isModule_singleton G v) hne
  exact ⟨M, hmax, hsub (Set.mem_singleton v)⟩

/-- Unfolding characterization of prime graphs (`sec:modules`): `|V_G| ≥ 2` and every module
is trivial. -/
public theorem isPrime_iff_trivial_modules (G : Graph) :
    IsPrime G ↔ 2 ≤ G.card ∧ ∀ M : Set (Fin G.card), IsModule G M → IsTrivialModule G M :=
  Iff.rfl

/-- There are no prime graphs on `3` vertices (`lem:newhope` proof). -/
public theorem not_isPrime_card_three (G : Graph) (hcard : G.card = 3) : ¬ IsPrime G := by
  intro ⟨_, hprime⟩
  exact SimpleGraph.not_isPrimeGraph_of_card_eq_three (by simpa using hcard) hprime

/-- Any graph on `2` vertices has underlying graph equal to `⊥` or `⊤` (`eq:par-tens`). -/
public theorem card_two_graph_cases (G : Graph) (hcard : G.card = 2) :
    G.graph = ⊥ ∨ G.graph = ⊤ :=
  SimpleGraph.two_vertex_eq_bot_or_top (by simpa using hcard) G.graph

private theorem pathGraph_four_isPrimeGraph :
    (SimpleGraph.pathGraph 4).IsPrimeGraph := by
  have hfourth : ∀ a b c : Fin 4, ∃ w : Fin 4, a ≠ w ∧ w ≠ b ∧ w ≠ c := by
    decide
  have hpair4 : ∀ v w x y : Fin 4, v ≠ w → v ≠ x → v ≠ y → w ≠ x → w ≠ y → x ≠ y →
      ((SimpleGraph.pathGraph 4).Adj v x ↔ (SimpleGraph.pathGraph 4).Adj v y) →
      ¬ ((SimpleGraph.pathGraph 4).Adj w x ↔ (SimpleGraph.pathGraph 4).Adj w y) := by
    decide
  have htriple4 : ∀ v x y w : Fin 4, v ≠ x → v ≠ y → v ≠ w → x ≠ y → x ≠ w → y ≠ w →
      ((SimpleGraph.pathGraph 4).Adj v x ↔ (SimpleGraph.pathGraph 4).Adj v y) →
      ¬ ((SimpleGraph.pathGraph 4).Adj v x ↔ (SimpleGraph.pathGraph 4).Adj v w) := by
    decide
  intro M hM
  by_contra hnot
  rw [SimpleGraph.isTrivialModule_iff, not_or] at hnot
  obtain ⟨v, hv⟩ : ∃ v, v ∉ M := by
    by_contra hall
    push Not at hall
    exact hnot.1 (Set.eq_univ_iff_forall.mpr hall)
  obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x ∈ M, ∃ y ∈ M, x ≠ y := by
    by_contra hsub
    push Not at hsub
    exact hnot.2 hsub
  have hvnx : v ≠ x := fun h ↦ hv (h ▸ hx)
  have hvny : v ≠ y := fun h ↦ hv (h ▸ hy)
  obtain ⟨w, hvw, hwx, hwy⟩ := hfourth v x y
  by_cases hw : w ∈ M
  · exact htriple4 v x y w hvnx hvny (fun h ↦ hv (h ▸ hw)) hxy
      hwx.symm hwy.symm (hM hv hx hy) (hM hv hx hw)
  · exact hpair4 v w x y hvw hvnx hvny hwx hwy hxy (hM hv hx hy) (hM hw hx hy)

/-- Every 4-vertex path `P₄[l₀, l₁, l₂, l₃]` is prime (`sec:modules`). -/
public theorem isPrime_P4Graph (l₀ l₁ l₂ l₃ : Atom) : IsPrime (P4Graph l₀ l₁ l₂ l₃) := by
  let F : Fin 4 → Graph := fun k ↦ atomGraph (![l₀, l₁, l₂, l₃] k)
  have hFeq : ![atomGraph l₀, atomGraph l₁, atomGraph l₂, atomGraph l₃] = F := by
    funext k
    fin_cases k <;> rfl
  rw [P4Graph_def, skeletonCompose_def, hFeq]
  refine ⟨by simp [SimpleGraph.FinVertexLabeledGraph.compose_card, F], ?_⟩
  let iso := (SimpleGraph.FinVertexLabeledGraph.composeIso (SimpleGraph.pathGraph 4) F).symm
  let e : SimpleGraph.pathGraph 4 ≃g
      (SimpleGraph.FinVertexLabeledGraph.compose (SimpleGraph.pathGraph 4) F).graph :=
    { toFun := fun i ↦ iso ⟨i, (0 : Fin 1)⟩
      invFun := fun v ↦ (iso.symm v).1
      left_inv := fun i ↦ by
        change (iso.symm (iso ⟨i, (0 : Fin 1)⟩)).1 = i
        rw [iso.symm_apply_apply]
      right_inv := fun v ↦ by
        have hu : ((0 : Fin 1) : Fin (SimpleGraph.FinVertexLabeledGraph.card (F (iso.symm v).1))) =
            (iso.symm v).2 :=
          Subsingleton.elim _ _
        have hpair :
            (⟨(iso.symm v).1, (0 : Fin 1)⟩ : (j : Fin 4) × Fin (F j).card) = iso.symm v :=
          Sigma.ext (rfl : (iso.symm v).1 = (iso.symm v).1) (heq_of_eq hu)
        exact (congrArg iso hpair).trans (iso.apply_symm_apply v)
      map_rel_iff' := fun {i j} ↦ by
        have hadj := iso.map_adj_iff
          (u := (⟨i, (0 : Fin 1)⟩ : (k : Fin 4) × Fin (F k).card))
          (v := (⟨j, (0 : Fin 1)⟩ : (k : Fin 4) × Fin (F k).card))
        have hsub :
            (SimpleGraph.LabeledGraph.compose (SimpleGraph.pathGraph 4)
              (fun k ↦ (F k).toLabeledGraph)).graph.Adj ⟨i, (0 : Fin 1)⟩ ⟨j, (0 : Fin 1)⟩ ↔
            (SimpleGraph.pathGraph 4).Adj i j := by
          rw [SimpleGraph.LabeledGraph.compose_graph]
          rcases eq_or_ne i j with rfl | hij
          · erw [SimpleGraph.subst_adj_mk_same]
            simp only [Fin.isValue, SimpleGraph.irrefl, iff_false]
            exact (F i).toLabeledGraph.graph.loopless.irrefl (0 : Fin 1)
          · erw [SimpleGraph.subst_adj_mk_of_ne hij]
        exact hadj.trans hsub }
  exact e.isPrimeGraph_iff.mp pathGraph_four_isPrimeGraph

/-- Binary composition via the edgeless 2-vertex graph `⅋` equals `G ⅋ H` (`eq:par-tens`). -/
public theorem def_compose_par_two (G H : Graph) :
    GraphEquiv (skeletonCompose (⊥ : SimpleGraph (Fin 2)) ![G, H]) (parGraph G H) :=
  ⟨SimpleGraph.FinVertexLabeledGraph.composeBotTwoIso ![G, H]⟩

/-- Binary composition via the complete 2-vertex graph `⊗` equals `G ⊗ H` (`eq:par-tens`). -/
public theorem def_compose_tens_two (G H : Graph) :
    GraphEquiv (skeletonCompose (⊤ : SimpleGraph (Fin 2)) ![G, H]) (tensGraph G H) :=
  ⟨SimpleGraph.FinVertexLabeledGraph.composeTopTwoIso ![G, H]⟩

/-- Case (i) of Gallai's decomposition (`lem:newhope`): `G` is a singleton graph (`|V_G| = 1`). -/
@[expose] public def GallaiCase1 (G : Graph) : Prop := G.card = 1

public theorem GallaiCase1_def (G : Graph) : GallaiCase1 G = (G.card = 1) := rfl
@[simp] public theorem gallaiCase1_iff (G : Graph) : GallaiCase1 G ↔ G.card = 1 := Iff.rfl

/-- Case (ii) of Gallai's decomposition (`lem:newhope`): `G ≃ A ⅋ B` for nonempty `A, B`. -/
@[expose] public def GallaiCase2 (G : Graph) : Prop :=
  ∃ A B : Graph, 0 < A.card ∧ 0 < B.card ∧ A.card < G.card ∧ B.card < G.card ∧
    GraphEquiv G (parGraph A B)

public theorem GallaiCase2_def (G : Graph) :
    GallaiCase2 G = (∃ A B : Graph, 0 < A.card ∧ 0 < B.card ∧ A.card < G.card ∧
      B.card < G.card ∧ GraphEquiv G (parGraph A B)) := rfl

@[simp] public theorem gallaiCase2_iff (G : Graph) :
    GallaiCase2 G ↔ ∃ A B : Graph, 0 < A.card ∧ 0 < B.card ∧ A.card < G.card ∧
      B.card < G.card ∧ GraphEquiv G (parGraph A B) := Iff.rfl

/-- Case (iii) of Gallai's decomposition (`lem:newhope`): `G ≃ A ⊗ B` for nonempty `A, B`. -/
@[expose] public def GallaiCase3 (G : Graph) : Prop :=
  ∃ A B : Graph, 0 < A.card ∧ 0 < B.card ∧ A.card < G.card ∧ B.card < G.card ∧
    GraphEquiv G (tensGraph A B)

public theorem GallaiCase3_def (G : Graph) :
    GallaiCase3 G = (∃ A B : Graph, 0 < A.card ∧ 0 < B.card ∧ A.card < G.card ∧
      B.card < G.card ∧ GraphEquiv G (tensGraph A B)) := rfl

@[simp] public theorem gallaiCase3_iff (G : Graph) :
    GallaiCase3 G ↔ ∃ A B : Graph, 0 < A.card ∧ 0 < B.card ∧ A.card < G.card ∧
      B.card < G.card ∧ GraphEquiv G (tensGraph A B) := Iff.rfl

/-- Case (iv) of Gallai's decomposition (`lem:newhope`): `G ≃ P[A₁, …, Aₙ]` for a prime
graph `P` with `n ≥ 4` and nonempty `Aᵢ`. -/
@[expose] public def GallaiCase4 (G : Graph) : Prop :=
  ∃ (n : ℕ) (P : SimpleGraph (Fin n)) (A : Fin n → Graph),
    4 ≤ n ∧ P.IsPrimeGraph ∧ (∀ i : Fin n, 0 < (A i).card ∧ (A i).card < G.card) ∧
      GraphEquiv G (skeletonCompose P A)

public theorem GallaiCase4_def (G : Graph) :
    GallaiCase4 G = (∃ (n : ℕ) (P : SimpleGraph (Fin n)) (A : Fin n → Graph),
      4 ≤ n ∧ P.IsPrimeGraph ∧ (∀ i : Fin n, 0 < (A i).card ∧ (A i).card < G.card) ∧
        GraphEquiv G (skeletonCompose P A)) := rfl

@[simp] public theorem gallaiCase4_iff (G : Graph) :
    GallaiCase4 G ↔ ∃ (n : ℕ) (P : SimpleGraph (Fin n)) (A : Fin n → Graph),
      4 ≤ n ∧ P.IsPrimeGraph ∧ (∀ i : Fin n, 0 < (A i).card ∧ (A i).card < G.card) ∧
        GraphEquiv G (skeletonCompose P A) := Iff.rfl

/-- Existence part of Lemma `lem:newhope` (Gallai 1967): every nonempty graph satisfies at least
one of the four structural cases. -/
public theorem lem_newhope_exists (G : Graph) (hcard : 0 < G.card) :
    GallaiCase1 G ∨ GallaiCase2 G ∨ GallaiCase3 G ∨ GallaiCase4 G :=
  SimpleGraph.FinVertexLabeledGraph.exists_gallai_decomp hcard

/-- Mutual exclusivity of the four Gallai cases in Lemma `lem:newhope`. -/
public theorem lem_newhope_exclusive (G : Graph) :
    ¬ (GallaiCase1 G ∧ GallaiCase2 G) ∧
    ¬ (GallaiCase1 G ∧ GallaiCase3 G) ∧
    ¬ (GallaiCase1 G ∧ GallaiCase4 G) ∧
    ¬ (GallaiCase2 G ∧ GallaiCase3 G) ∧
    ¬ (GallaiCase2 G ∧ GallaiCase4 G) ∧
    ¬ (GallaiCase3 G ∧ GallaiCase4 G) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, A, B, hA, hB, _, _, hEq⟩
    have hc : G.card = A.card + B.card :=
      hEq.card_eq.trans (SimpleGraph.FinVertexLabeledGraph.par_card A B)
    rw [gallaiCase1_iff] at h1
    omega
  · rintro ⟨h1, A, B, hA, hB, _, _, hEq⟩
    have hc : G.card = A.card + B.card :=
      hEq.card_eq.trans (SimpleGraph.FinVertexLabeledGraph.tens_card A B)
    rw [gallaiCase1_iff] at h1
    omega
  · rintro ⟨h1, n, P, A, hn, _, hAi, hEq⟩
    have hsum : n ≤ ∑ i : Fin n, (A i).card := by
      have hle : ∀ i ∈ (Finset.univ : Finset (Fin n)), 1 ≤ (A i).card := fun i _ ↦ (hAi i).1
      simpa using Finset.sum_le_sum hle
    have hc : G.card = ∑ i : Fin n, (A i).card :=
      hEq.card_eq.trans (SimpleGraph.FinVertexLabeledGraph.compose_card P A)
    rw [gallaiCase1_iff] at h1
    omega
  · rintro ⟨⟨A₁, B₁, hA₁, hB₁, _, _, ⟨e₁⟩⟩, ⟨A₂, B₂, hA₂, hB₂, _, _, ⟨e₂⟩⟩⟩
    exact (SimpleGraph.FinVertexLabeledGraph.not_par_iso_tens hA₁ hB₁ hA₂ hB₂).false
      (e₁.symm.trans e₂)
  · rintro ⟨⟨A, B, hA, hB, _, _, ⟨e₁⟩⟩, ⟨n, P, M, hn, hP, hM, ⟨e₂⟩⟩⟩
    exact (SimpleGraph.FinVertexLabeledGraph.not_par_iso_prime_compose hA hB hn hP
      (fun i ↦ (hM i).1)).false (e₁.symm.trans e₂)
  · rintro ⟨⟨A, B, hA, hB, _, _, ⟨e₁⟩⟩, ⟨n, P, M, hn, hP, hM, ⟨e₂⟩⟩⟩
    exact (SimpleGraph.FinVertexLabeledGraph.not_tens_iso_prime_compose hA hB hn hP
      (fun i ↦ (hM i).1)).false (e₁.symm.trans e₂)

/-- Complete Lemma `lem:newhope` (Gallai 1967): every nonempty graph satisfies *exactly one* of the
four modular decomposition cases (existence plus pairwise mutual exclusivity). -/
public theorem lem_newhope (G : Graph) (hcard : 0 < G.card) :
    (GallaiCase1 G ∨ GallaiCase2 G ∨ GallaiCase3 G ∨ GallaiCase4 G) ∧
    (¬ (GallaiCase1 G ∧ GallaiCase2 G) ∧
     ¬ (GallaiCase1 G ∧ GallaiCase3 G) ∧
     ¬ (GallaiCase1 G ∧ GallaiCase4 G) ∧
     ¬ (GallaiCase2 G ∧ GallaiCase3 G) ∧
     ¬ (GallaiCase2 G ∧ GallaiCase4 G) ∧
     ¬ (GallaiCase3 G ∧ GallaiCase4 G)) :=
  ⟨lem_newhope_exists G hcard, lem_newhope_exclusive G⟩

/-- Uniqueness of the prime skeleton and fiber isomorphisms in Gallai's decomposition. -/
public theorem gallai_prime_uniqueness {n₁ n₂ : ℕ} {G : Graph}
    {P₁ : SimpleGraph (Fin n₁)} {P₂ : SimpleGraph (Fin n₂)}
    {H₁ : Fin n₁ → Graph} {H₂ : Fin n₂ → Graph}
    (hn₁ : 2 ≤ n₁) (hP₁ : P₁.IsPrimeGraph) (hH₁ : ∀ i : Fin n₁, 0 < (H₁ i).card)
    (iso₁ : GraphIso G (skeletonCompose P₁ H₁))
    (hn₂ : 2 ≤ n₂) (hP₂ : P₂.IsPrimeGraph) (hH₂ : ∀ j : Fin n₂, 0 < (H₂ j).card)
    (iso₂ : GraphIso G (skeletonCompose P₂ H₂)) :
    Nonempty (P₁ ≃g P₂) ∧
      (4 ≤ n₁ → ∃ e : P₁ ≃g P₂, ∀ i : Fin n₁, GraphEquiv (H₁ i) (H₂ (e i))) :=
  SimpleGraph.FinVertexLabeledGraph.unique_prime_compose_iso
    hn₁ hP₁ hH₁ iso₁ hn₂ hP₂ hH₂ iso₂

/-- Example `ex:modDec`: the 12-vertex graph falls into Case (iv) of Gallai's decomposition
over the prime 4-vertex path `P₄`. -/
public theorem ex_modDec_gallaiCase4 : GallaiCase4 exModDecGraph := by
  refine ⟨4, SimpleGraph.pathGraph 4,
    ![parGraph (atomGraph litF) (atomGraph litG),
      P4Graph litA litB litC litD,
      tensGraph (atomGraph (atomDual litF)) (atomGraph (atomDual litG)),
      P4Graph (atomDual litA) (atomDual litB) (atomDual litC) (atomDual litD)],
    by omega, pathGraph_four_isPrimeGraph, ?_,
    ⟨SimpleGraph.FinVertexLabeledGraph.Iso.refl exModDecGraph⟩⟩
  intro i
  fin_cases i <;> simp

/-! ### Standing-hypothesis non-vacuity witnesses (§1–§4) -/

/-- Non-vacuity witness for nonempty graphs (`0 < G.card`). -/
public theorem witness_standing_graph_nonempty : ∃ G : Graph, 0 < G.card :=
  ⟨atomGraph litA, by simp⟩

/-- Non-vacuity witness for prime graphs (`IsPrime G`). -/
public theorem witness_standing_prime : ∃ G : Graph, IsPrime G :=
  ⟨P4Intro, isPrime_P4Graph litA litB litC litD⟩

/-- Non-vacuity witness for non-cograph graphs (`¬ IsCograph G`). -/
public theorem witness_standing_non_cograph : ∃ G : Graph, ¬ IsCograph G :=
  ⟨P4Intro, ex2_P4_not_cograph⟩

/-- Non-vacuity witness for maximal modules (`IsMaximalModule G M`). -/
public theorem witness_standing_maximal_module :
    ∃ (G : Graph) (M : Set (Fin G.card)), IsMaximalModule G M := by
  obtain ⟨M, hmax, _⟩ := mem_maximalModule_of_two_le_card P4Intro (by simp [P4Intro_def])
    ⟨0, by simp [P4Intro_def]⟩
  exact ⟨P4Intro, M, hmax⟩

end

end Papers.arxiv_2012_01102
