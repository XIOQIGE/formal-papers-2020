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

public import PaperLib.Combinatorics.StructuralDecomposition.LabeledModular
public import PaperLib.Logic.LinearLogic.CographFormula
public import PaperLib.Logic.LinearLogic.GraphOpenDeduction

/-!
# Core Graph, Cograph Formula, and Modular Decomposition Definitions

Shared Section 1–3 definitions and canonical carriers for Acclavio, Horne, and Straßburger (2022),
*An Analytic Propositional Proof System on Graphs*.
-/

namespace Papers.arxiv_2012_01102

open SimpleGraph LinearLogic

public section

/-! ### Propositional variables, literals (atoms), and graphs (§1–§2) -/

/-- Countable set of propositional variables `𝒱`. -/
public abbrev AtomVar := ℕ

/-- Atoms `𝒜 = 𝒱 ⊎ 𝒱̄` formed by positive and negative literals. -/
public abbrev Atom := LinearLogic.Literal AtomVar

/-- Involutive duality `a ↦ ā` on atoms. -/
@[expose] public def atomDual : Atom → Atom := LinearLogic.Literal.dual

public theorem atomDual_def : atomDual = LinearLogic.Literal.dual := rfl
@[simp] public theorem atomDual_pos (a : AtomVar) : atomDual (.pos a) = .neg a := rfl
@[simp] public theorem atomDual_neg (a : AtomVar) : atomDual (.neg a) = .pos a := rfl
@[simp] public theorem atomDual_dual (a : Atom) : atomDual (atomDual a) = a :=
  LinearLogic.Literal.dual_dual a
public theorem atomDual_involutive : Function.Involutive atomDual :=
  LinearLogic.Literal.dual_involutive
public theorem atomDual_ne_self (a : Atom) : atomDual a ≠ a :=
  LinearLogic.Literal.dual_ne_self a

/-- Standard propositional variable `a`. -/
public abbrev varA : AtomVar := 0
/-- Standard propositional variable `b`. -/
public abbrev varB : AtomVar := 1
/-- Standard propositional variable `c`. -/
public abbrev varC : AtomVar := 2
/-- Standard propositional variable `d`. -/
public abbrev varD : AtomVar := 3
/-- Standard propositional variable `f`. -/
public abbrev varF : AtomVar := 4
/-- Standard propositional variable `g`. -/
public abbrev varG : AtomVar := 5

/-- Positive literal `a`. -/
public abbrev litA : Atom := .pos varA
/-- Positive literal `b`. -/
public abbrev litB : Atom := .pos varB
/-- Positive literal `c`. -/
public abbrev litC : Atom := .pos varC
/-- Positive literal `d`. -/
public abbrev litD : Atom := .pos varD
/-- Positive literal `f`. -/
public abbrev litF : Atom := .pos varF
/-- Positive literal `g`. -/
public abbrev litG : Atom := .pos varG

/-- Arbitrary `L`-labeled simple undirected graph (`def:graph`). -/
public abbrev LabeledGraphOf (V L : Type*) := SimpleGraph.LabeledGraph V L

/-- Finite, undirected, atom-labeled simple graph (`def:graph`, Section 2 convention). -/
public abbrev Graph := SimpleGraph.FinVertexLabeledGraph Atom

/-- Graph isomorphism `G ≃ H` preserving adjacency and vertex labels (`def:iso`). -/
public abbrev GraphIso (G H : Graph) := G.Iso H

/-- Propositional graph isomorphism `G ≃ H` (`def:iso`). -/
public abbrev GraphEquiv (G H : Graph) : Prop := G.Equiv H

/-- Number of vertices `|V_G|` of a finite graph. -/
public abbrev Graph.card (G : Graph) : ℕ := SimpleGraph.FinVertexLabeledGraph.card G

/-- Underlying simple graph of `G` on `Fin G.card`. -/
public abbrev Graph.simple (G : Graph) : SimpleGraph (Fin G.card) :=
  SimpleGraph.FinVertexLabeledGraph.graph G

/-- Vertex labeling `Fin G.card → Atom` of `G`. -/
public abbrev Graph.label (G : Graph) : Fin G.card → Atom :=
  SimpleGraph.FinVertexLabeledGraph.label G

/-- Number of edges `|E_G|` of a finite graph. -/
public noncomputable abbrev Graph.edgeCount (G : Graph) : ℕ :=
  SimpleGraph.FinVertexLabeledGraph.edgeCount G

/-- Number of non-edges (edges in `Gᶜ`) of a finite graph. -/
public noncomputable abbrev Graph.complEdgeCount (G : Graph) : ℕ :=
  SimpleGraph.FinVertexLabeledGraph.complEdgeCount G

/-- Induced subgraph `G[S]` on a subset `S ⊆ Fin G.card` (`def:graph`). -/
public noncomputable abbrev Graph.induce (G : Graph) (S : Set (Fin G.card)) : Graph :=
  SimpleGraph.FinVertexLabeledGraph.induce G S

/-- Subgraph relation `H ⊆ G` (`def:graph`: injective vertex map preserving labels and edges). -/
@[expose] public def IsSubgraph (H G : Graph) : Prop :=
  ∃ f : Fin H.card ↪ Fin G.card,
    (∀ u v : Fin H.card, H.simple.Adj u v → G.simple.Adj (f u) (f v)) ∧
    (∀ u : Fin H.card, G.label (f u) = H.label u)

public theorem IsSubgraph_def (H G : Graph) :
    IsSubgraph H G =
      (∃ f : Fin H.card ↪ Fin G.card,
        (∀ u v : Fin H.card, H.simple.Adj u v → G.simple.Adj (f u) (f v)) ∧
        (∀ u : Fin H.card, G.label (f u) = H.label u)) := rfl

@[simp] public theorem isSubgraph_iff (H G : Graph) :
    IsSubgraph H G ↔
      ∃ f : Fin H.card ↪ Fin G.card,
        (∀ u v : Fin H.card, H.simple.Adj u v → G.simple.Adj (f u) (f v)) ∧
        (∀ u : Fin H.card, G.label (f u) = H.label u) :=
  Iff.rfl

/-- Induced subgraph relation `H ⊆_ind G` (`def:graph`). -/
public abbrev IsInducedSubgraph (H G : Graph) : Prop :=
  H.toLabeledGraph.IsInducedSubgraph G.toLabeledGraph

/-- Convert any finite `LabeledGraph V Atom` into the canonical `Graph` carrier. -/
@[expose] public noncomputable def Graph.ofLabeled {V : Type*} [Fintype V]
    (G : SimpleGraph.LabeledGraph V Atom) : Graph :=
  SimpleGraph.FinVertexLabeledGraph.ofLabeledGraph G

public theorem Graph.ofLabeled_def {V : Type*} [Fintype V]
    (G : SimpleGraph.LabeledGraph V Atom) :
    Graph.ofLabeled G = SimpleGraph.FinVertexLabeledGraph.ofLabeledGraph G := rfl

/-! ### Formulas, structural equivalence, graph operations, and cographs (§2) -/

/-- Unit-par-tensor formulas generated by `ϕ, ψ ::= ◦ | a | ā | ϕ ⅋ ψ | ϕ ⊗ ψ` (`eq:gram`). -/
public abbrev Formula := LinearLogic.CographFormula Atom

/-- De Morgan negation `ϕ̄` on formulas (`sec:formulas`). -/
@[expose] public def Formula.neg (φ : Formula) : Formula :=
  LinearLogic.CographFormula.neg atomDual φ

public theorem Formula.neg_def (φ : Formula) :
    φ.neg = LinearLogic.CographFormula.neg atomDual φ := rfl
@[simp] public theorem Formula.neg_unit : Formula.neg .unit = .unit := rfl
@[simp] public theorem Formula.neg_atom (a : Atom) :
    Formula.neg (.atom a) = .atom (atomDual a) := rfl
@[simp] public theorem Formula.neg_par (φ ψ : Formula) :
    Formula.neg (.par φ ψ) = .tens φ.neg ψ.neg := rfl
@[simp] public theorem Formula.neg_tens (φ ψ : Formula) :
    Formula.neg (.tens φ ψ) = .par φ.neg ψ.neg := rfl
@[simp] public theorem Formula.neg_neg (φ : Formula) : φ.neg.neg = φ :=
  LinearLogic.CographFormula.neg_neg atomDual_involutive φ

/-- Associative-commutative-unital structural equivalence `ϕ ≡ ψ` (`eq:fequiv`). -/
public abbrev Formula.Equiv (φ ψ : Formula) : Prop := LinearLogic.CographFormula.Equiv φ ψ

/-- Predicate expressing that a formula contains no occurrence of the unit `◦`. -/
public abbrev Formula.IsUnitFree (φ : Formula) : Prop :=
  LinearLogic.CographFormula.IsUnitFree φ

/-- Empty graph `◦` (zero vertices). -/
public abbrev unitGraph : Graph := SimpleGraph.FinVertexLabeledGraph.empty

/-- Single-vertex graph with vertex labeled by `a : Atom`. -/
public abbrev atomGraph (a : Atom) : Graph := SimpleGraph.FinVertexLabeledGraph.single a

/-- Parallel composition `G ⅋ H` (disjoint union, `def:par`). -/
public abbrev parGraph (G H : Graph) : Graph := SimpleGraph.FinVertexLabeledGraph.par G H

/-- Tensor composition `G ⊗ H` (complete join, `def:par`). -/
public abbrev tensGraph (G H : Graph) : Graph := SimpleGraph.FinVertexLabeledGraph.tens G H

/-- Dual graph `Ḡ` (`def:dual`): complement edge relation and dualized vertex labels. -/
public abbrev dualGraph (G : Graph) : Graph :=
  SimpleGraph.FinVertexLabeledGraph.dual atomDual G

/-- Linear implication `G ⊸ H := Ḡ ⅋ H` (`def:dual`). -/
public abbrev impGraph (G H : Graph) : Graph := LinearLogic.graphImp atomDual G H

/-- Graph `⟦ϕ⟧` associated to a formula `ϕ` (`sec:formulas`). -/
public abbrev Formula.toGraph (φ : Formula) : Graph :=
  LinearLogic.CographFormula.toGraph φ

/-- A graph `G` is `P₄`-free iff it admits no induced subgraph isomorphic to `P₄` (`eq:ex3`). -/
@[expose] public def IsP4Free (G : Graph) : Prop :=
  IsEmpty (SimpleGraph.pathGraph 4 ↪g G.graph)

public theorem IsP4Free_def (G : Graph) :
    IsP4Free G = IsEmpty (SimpleGraph.pathGraph 4 ↪g G.graph) := rfl

public theorem isP4Free_iff (G : Graph) :
    IsP4Free G ↔ ∀ _ : SimpleGraph.pathGraph 4 ↪g G.graph, False :=
  isEmpty_iff

/-- A graph `G` is a cograph (`G.graph.IsCograph`). -/
public abbrev IsCograph (G : Graph) : Prop := G.graph.IsCograph

/-! ### Modules, contexts, prime graphs, modular composition, and size (§3–§4) -/

/-- A subset `M ⊆ V_G` is a module of `G` iff every `v ∉ M` has uniform adjacency to `M`
(`def:module`). -/
public abbrev IsModule (G : Graph) (M : Set (Fin G.card)) : Prop := G.graph.IsModule M

/-- A module `M` is trivial iff `M = ∅`, `M` is a singleton, or `M = V_G` (`sec:modules`). -/
public abbrev IsTrivialModule (G : Graph) (M : Set (Fin G.card)) : Prop :=
  SimpleGraph.IsTrivialModule M

/-- A module `M` of `G` is maximal iff `M ≠ V_G` and no proper module `M' ≠ V_G` strictly
contains `M` (`sec:modules`). -/
@[expose] public def IsMaximalModule (G : Graph) (M : Set (Fin G.card)) : Prop :=
  M ≠ Set.univ ∧ G.graph.IsModule M ∧
    ∀ M' : Set (Fin G.card), M' ≠ Set.univ → G.graph.IsModule M' → M ⊆ M' → M = M'

public theorem IsMaximalModule_def (G : Graph) (M : Set (Fin G.card)) :
    IsMaximalModule G M = (M ≠ Set.univ ∧ G.graph.IsModule M ∧
      ∀ M' : Set (Fin G.card), M' ≠ Set.univ → G.graph.IsModule M' → M ⊆ M' → M = M') := rfl

@[simp] public theorem isMaximalModule_iff (G : Graph) (M : Set (Fin G.card)) :
    IsMaximalModule G M ↔ M ≠ Set.univ ∧ G.graph.IsModule M ∧
      ∀ M' : Set (Fin G.card), M' ≠ Set.univ → G.graph.IsModule M' → M ⊆ M' → M = M' :=
  Iff.rfl

/-- A graph `G` is prime iff `|V_G| ≥ 2` and all modules of `G` are trivial (`sec:modules`). -/
@[expose] public def IsPrime (G : Graph) : Prop := 2 ≤ G.card ∧ G.graph.IsPrimeGraph

public theorem IsPrime_def (G : Graph) : IsPrime G = (2 ≤ G.card ∧ G.graph.IsPrimeGraph) := rfl

@[simp] public theorem isPrime_iff (G : Graph) :
    IsPrime G ↔ 2 ≤ G.card ∧ G.graph.IsPrimeGraph := Iff.rfl

/-- Context plugging `C[M]_R` (`not:context`): substitutes `M` for the hole connected to `R`. -/
public abbrev contextPlug (C : Graph) (R : Set (Fin C.card)) (M : Graph) : Graph :=
  SimpleGraph.FinVertexLabeledGraph.plug C R M

/-- Composition `G[H₁, …, Hₙ]` via a graph `G` (`def:graphCompisitionVia`). -/
public abbrev graphCompose (G : Graph) (H : Fin G.card → Graph) : Graph :=
  SimpleGraph.FinVertexLabeledGraph.compose G.graph H

/-- Composition `Q[H₁, …, Hₙ]` via an unlabeled simple graph skeleton `Q : SimpleGraph (Fin n)`. -/
public abbrev skeletonCompose {n : ℕ} (Q : SimpleGraph (Fin n)) (H : Fin n → Graph) : Graph :=
  SimpleGraph.FinVertexLabeledGraph.compose Q H

public theorem skeletonCompose_def {n : ℕ} (Q : SimpleGraph (Fin n)) (H : Fin n → Graph) :
    skeletonCompose Q H = SimpleGraph.FinVertexLabeledGraph.compose Q H := rfl

/-- `n`-ary parallel composition `H₁ ⅋ ⋯ ⅋ Hₙ`. -/
public abbrev bigParGraph {n : ℕ} (F : Fin n → Graph) : Graph :=
  LinearLogic.graphBigPar F

/-- `n`-ary tensor composition `H₁ ⊗ ⋯ ⊗ Hₙ`. -/
public abbrev bigTensGraph {n : ℕ} (F : Fin n → Graph) : Graph :=
  LinearLogic.graphBigTens F

/-- Canonical `4`-vertex path graph `P₄[l₀, l₁, l₂, l₃]` with edges `0-1-2-3`. -/
@[expose] public def P4Graph (l₀ l₁ l₂ l₃ : Atom) : Graph :=
  skeletonCompose (SimpleGraph.pathGraph 4) ![atomGraph l₀, atomGraph l₁, atomGraph l₂,
    atomGraph l₃]

public theorem P4Graph_def (l₀ l₁ l₂ l₃ : Atom) :
    P4Graph l₀ l₁ l₂ l₃ =
      skeletonCompose (SimpleGraph.pathGraph 4)
        ![atomGraph l₀, atomGraph l₁, atomGraph l₂, atomGraph l₃] := rfl

@[simp] public theorem P4Graph_card (l₀ l₁ l₂ l₃ : Atom) :
    (P4Graph l₀ l₁ l₂ l₃).card = 4 := by
  simp [P4Graph_def, Fin.sum_univ_four]

/-- Lexicographic size measure `( |V_G|, |E_{Ḡ}| )` (`def:size`). -/
public noncomputable abbrev graphSize (G : Graph) : ℕ × ℕ :=
  SimpleGraph.FinVertexLabeledGraph.lexSize G

@[simp] public theorem graphSize_def (G : Graph) :
    graphSize G = (G.card, G.complEdgeCount) :=
  SimpleGraph.FinVertexLabeledGraph.lexSize_def G

/-- Strict lexicographic size comparison `G < H` (`def:size`). -/
public abbrev GraphSizeLT (G H : Graph) : Prop :=
  SimpleGraph.FinVertexLabeledGraph.LexLT G H

public theorem graphSizeLT_iff (G H : Graph) :
    GraphSizeLT G H ↔ G.card < H.card ∨ (G.card = H.card ∧ G.complEdgeCount < H.complEdgeCount) :=
  SimpleGraph.FinVertexLabeledGraph.lexLT_iff

public theorem graphSizeLT_wf : WellFounded GraphSizeLT :=
  SimpleGraph.FinVertexLabeledGraph.lexLT_wf

/-! ### Concrete paper graphs and standing-hypothesis witnesses (§1, §3, §4) -/

/-- Formula `P = (a ⊗ b) ⅋ (c ⊗ d)` from Introduction `eq:ex1`. -/
@[expose] public def formulaPIntro : Formula :=
  .par (.tens (.atom litA) (.atom litB)) (.tens (.atom litC) (.atom litD))

public theorem formulaPIntro_def :
    formulaPIntro = .par (.tens (.atom litA) (.atom litB)) (.tens (.atom litC) (.atom litD)) := rfl

/-- Formula `Q = (a ⅋ c) ⊗ (b ⅋ d)` from Introduction `eq:ex1`. -/
@[expose] public def formulaQIntro : Formula :=
  .tens (.par (.atom litA) (.atom litC)) (.par (.atom litB) (.atom litD))

public theorem formulaQIntro_def :
    formulaQIntro = .tens (.par (.atom litA) (.atom litC)) (.par (.atom litB) (.atom litD)) := rfl

/-- Graph `P₄(a, b, c, d)` from Introduction `eq:ex2` and `eq:introex`. -/
@[expose] public def P4Intro : Graph := P4Graph litA litB litC litD

public theorem P4Intro_def : P4Intro = P4Graph litA litB litC litD := rfl

/-- Graph `P₃(b, c, d)` (path `b - c - d`) from Introduction `eq:introex`. -/
@[expose] public def P3Intro : Graph :=
  skeletonCompose (SimpleGraph.pathGraph 3) ![atomGraph litB, atomGraph litC, atomGraph litD]

public theorem P3Intro_def :
    P3Intro =
      skeletonCompose (SimpleGraph.pathGraph 3) ![atomGraph litB, atomGraph litC, atomGraph litD] :=
  rfl

/-- Right-hand graph `a ⅋ P₃(b, c, d)` of the second implication in `eq:introex`. -/
@[expose] public def introRightValid : Graph := parGraph (atomGraph litA) P3Intro

public theorem introRightValid_def :
    introRightValid = parGraph (atomGraph litA) P3Intro := rfl

/-- Context `C` on `{b, b̄, c, c̄}` with edges `b̄ - c` and `b̄ - c̄` from Section 3 example. -/
@[expose] public def exContextBase : Graph :=
  parGraph (atomGraph litB)
    (tensGraph (atomGraph (atomDual litB)) (parGraph (atomGraph litC) (atomGraph (atomDual litC))))

public theorem exContextBase_def :
    exContextBase =
      parGraph (atomGraph litB)
        (tensGraph (atomGraph (atomDual litB))
          (parGraph (atomGraph litC) (atomGraph (atomDual litC)))) := rfl

@[simp] public theorem exContextBase_card : exContextBase.card = 4 := by
  simp [exContextBase_def, SimpleGraph.FinVertexLabeledGraph.par_card,
    SimpleGraph.FinVertexLabeledGraph.tens_card, SimpleGraph.FinVertexLabeledGraph.single_card]

/-- Attachment set `R = {b, c, c̄}` (vertices `0, 2, 3`) of the Section 3 context example. -/
@[expose] public def exContextSet : Set (Fin exContextBase.card) :=
  Set.ofPred (fun v : Fin exContextBase.card ↦ v.1 = 0 ∨ v.1 = 2 ∨ v.1 = 3)

public theorem exContextSet_def :
    exContextSet = Set.ofPred (fun v : Fin exContextBase.card ↦ v.1 = 0 ∨ v.1 = 2 ∨ v.1 = 3) := rfl

@[simp] public theorem mem_exContextSet_iff (v : Fin exContextBase.card) :
    v ∈ exContextSet ↔ v.1 = 0 ∨ v.1 = 2 ∨ v.1 = 3 := Iff.rfl

/-- Graph `A₁` from Section 4 example `eq:exa1`: `(ā ⅋ a) ⊗ (b ⅋ b̄)`. -/
@[expose] public def graphExA1 : Graph :=
  tensGraph (parGraph (atomGraph (atomDual litA)) (atomGraph litA))
    (parGraph (atomGraph litB) (atomGraph (atomDual litB)))

public theorem graphExA1_def :
    graphExA1 =
      tensGraph (parGraph (atomGraph (atomDual litA)) (atomGraph litA))
        (parGraph (atomGraph litB) (atomGraph (atomDual litB))) := rfl

/-- Graph `A₃` from Section 4 example `eq:exa1`: `(ā ⊗ b) ⅋ (a ⊗ b̄)`. -/
@[expose] public def graphExA3 : Graph :=
  parGraph (tensGraph (atomGraph (atomDual litA)) (atomGraph litB))
    (tensGraph (atomGraph litA) (atomGraph (atomDual litB)))

public theorem graphExA3_def :
    graphExA3 =
      parGraph (tensGraph (atomGraph (atomDual litA)) (atomGraph litB))
        (tensGraph (atomGraph litA) (atomGraph (atomDual litB))) := rfl

/-- Graph `A₂` from Section 4 example `eq:exa1`: `P₄(b, ā, b̄, a)`. -/
@[expose] public def graphExA2 : Graph := P4Graph litB (atomDual litA) (atomDual litB) litA

public theorem graphExA2_def : graphExA2 = P4Graph litB (atomDual litA) (atomDual litB) litA := rfl

/-- Self-dual graph `A₄` from Section 4 example `eq:exa4`: `P₄(a, ā, ā, a)`. -/
@[expose] public def graphExA4 : Graph := P4Graph litA (atomDual litA) (atomDual litA) litA

public theorem graphExA4_def : graphExA4 = P4Graph litA (atomDual litA) (atomDual litA) litA := rfl

/-- 12-vertex modular decomposition graph from Example `ex:modDec` (`eq:spaghetti`,
`eq:modform`). -/
@[expose] public def exModDecGraph : Graph :=
  skeletonCompose (SimpleGraph.pathGraph 4)
    ![parGraph (atomGraph litF) (atomGraph litG),
      P4Graph litA litB litC litD,
      tensGraph (atomGraph (atomDual litF)) (atomGraph (atomDual litG)),
      P4Graph (atomDual litA) (atomDual litB) (atomDual litC) (atomDual litD)]

public theorem exModDecGraph_def :
    exModDecGraph =
      skeletonCompose (SimpleGraph.pathGraph 4)
        ![parGraph (atomGraph litF) (atomGraph litG),
          P4Graph litA litB litC litD,
          tensGraph (atomGraph (atomDual litF)) (atomGraph (atomDual litG)),
          P4Graph (atomDual litA) (atomDual litB) (atomDual litC) (atomDual litD)] := rfl

@[simp] public theorem exModDecGraph_card : exModDecGraph.card = 12 := by
  simp [exModDecGraph_def, Fin.sum_univ_four]

end

end Papers.arxiv_2012_01102
