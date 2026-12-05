module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Richardson, Joseph Y Halpern,
   "Probabilistic Dependency Graphs", arXiv:2012.10800 (v1), https://arxiv.org/abs/2012.10800v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Data.Fintype.Pi

/-!
# Probabilistic Dependency Graphs: Syntax and Set-of-Distributions Semantics

This module formalizes the syntax and set-of-distributions semantics of Probabilistic Dependency
Graphs (PDGs) under standard Lean axioms, corresponding to Section 2 and Subsection 3.1 of
Oliver Richardson and Joseph Y. Halpern, *Probabilistic Dependency Graphs* (`arXiv:2012.10800v1`).

## Main declarations

- `Papers.arxiv_2012_10800.PDGMultigraph`: variable-typed finite directed multigraph
  $\mathcal{G} = (\mathcal{N}, \mathcal{E}, \mathcal{V})$ with source and target endpoints.
- `Papers.arxiv_2012_10800.UnweightedPDG`: unweighted PDG
  $\mathcal{N} = (\mathcal{G}, \mathbf{p})$ assigning a conditional probability distribution
  `PMF (val (tgt e))` to each edge and parent value.
- `Papers.arxiv_2012_10800.PDG` and `Papers.arxiv_2012_10800.NonnegPDG`: weighted PDGs
  $\mathcal{M} = (\mathcal{G}, \mathbf{p}, \alpha, \beta)$ with qualitative weights $\alpha_L \ge 0$
  and positive reliability weights $\beta_L > 0$ (as well as nonnegative weights $\beta_L \ge 0$
  used in Section 4.3), plus `UnweightedPDG.toPDG` ($\alpha = \beta = 1$) and `PDG.ofBeta`
  ($\alpha = 1$).
- `Papers.arxiv_2012_10800.UnweightedPDG.IsDeterministicEdge`,
  `Papers.arxiv_2012_10800.hyperedgeReduction`: double-headed deterministic edges and
  Construction 2.2 reducing multi-tailed hyperedges via product nodes and projections.
- `Papers.arxiv_2012_10800.MatchesEdgeCPD`,
  `Papers.arxiv_2012_10800.UnweightedPDG.setSemantics`,
  `Papers.arxiv_2012_10800.PDG.setSemantics`, `Papers.arxiv_2012_10800.PDG.IsConsistent`,
  `Papers.arxiv_2012_10800.PDG.IsInconsistent`: set-of-distributions semantics
  $[\![\mathcal{M}]\!]_{\mathrm{sd}}$.

## Source correspondence

In `pdg-arXiv-stripped.tex` (`arXiv:2012.10800v1`):
- Definition 2.1 (, lines 732–769): `PDGMultigraph`, `UnweightedPDG`, `PDG`,
  `NonnegPDG`, `UnweightedPDG.toPDG`, `PDG.ofBeta`, `UnweightedPDG.IsDeterministicEdge`.
- Construction 2.2 (, lines 786–820): `HyperedgeNode`,
  `HyperedgeEdge`, `hyperedgeVal`, `hyperedgeMultigraph`, `hyperedgeReduction`,
  `isDeterministicEdge_hyperedgeReduction_projFst`,
  `isDeterministicEdge_hyperedgeReduction_projSnd`.
- Definition 3.1 (, lines 840–857): `MatchesEdgeCPD`,
  `UnweightedPDG.setSemantics`, `PDG.setSemantics`, `PDG.IsConsistent`, `PDG.IsInconsistent`,
  `PDG.setSemantics_eq_unweighted`.

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2012_10800/README.md` for formalization notes on
nonnegative edge weights $\beta_L \ge 0$ in Section 4.3 (`NonnegPDG`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2012_10800

/-! ### 1. Finite Variable-Typed Multigraphs and Probabilistic Dependency Graphs -/

/-- Joint outcome space ("worlds") $\mathcal{V}(\mathcal{N}) =
\prod_{X \in \mathcal{N}} \mathcal{V}(X)$ associated to `val : N → Type*`. -/
abbrev World {N : Type*} (val : N → Type*) : Type _ := ∀ X : N, val X

/-- Coordinate evaluation $w \mapsto w(X)$ of variable $X$ on a world $w$. -/
@[expose]
def worldCoord {N : Type*} (val : N → Type*) (X : N) (w : World val) : val X := w X

/-- Definitional unfolding of `worldCoord`. -/
lemma worldCoord_def {N : Type*} (val : N → Type*) (X : N) :
    worldCoord val X = fun w ↦ w X := (rfl)

/-- Pointwise evaluation of `worldCoord val X` at world `w`. -/
@[simp, grind =]
lemma worldCoord_apply {N : Type*} (val : N → Type*) (X : N) (w : World val) :
    worldCoord val X w = w X := (rfl)

/-- A variable-typed directed multigraph $\mathcal{G} = (\mathcal{N}, \mathcal{E}, \mathcal{V})$
over node index type `N`, edge label type `E`, and variable value spaces `val : N → Type*`,
associating a source variable `src e` and target variable `tgt e` to each labeled edge `e : E`. -/
@[ext]
structure PDGMultigraph (N E : Type*) (val : N → Type*) where
  /-- Source variable of a labeled directed edge. -/
  src : E → N
  /-- Target variable of a labeled directed edge. -/
  tgt : E → N

namespace PDGMultigraph

variable {N E : Type*} {val : N → Type*}

/-- Pair projection $w \mapsto (w(\mathrm{src}(e)), w(\mathrm{tgt}(e)))$ along an edge $e$. -/
@[expose]
def edgeProj (G : PDGMultigraph N E val) (e : E) (w : World val) :
    val (G.src e) × val (G.tgt e) :=
  (w (G.src e), w (G.tgt e))

/-- Definitional unfolding of `PDGMultigraph.edgeProj`. -/
lemma edgeProj_def (G : PDGMultigraph N E val) (e : E) :
    G.edgeProj e = fun w ↦ (w (G.src e), w (G.tgt e)) := (rfl)

/-- Pointwise evaluation of `G.edgeProj e` at world `w`. -/
@[simp, grind =]
lemma edgeProj_apply (G : PDGMultigraph N E val) (e : E) (w : World val) :
    G.edgeProj e w = (w (G.src e), w (G.tgt e)) := (rfl)

end PDGMultigraph

/-- An unweighted Probabilistic Dependency Graph $\mathcal{N} = (\mathcal{G}, \mathbf{p})$ over
nodes `N`, edges `E`, and variable state spaces `val : N → Type*`, associating to each edge
$L : X \to Y$ and source value $x \in \mathcal{V}(X)$ a conditional probability mass function
$\mathbf{p}_L(x)$ on $\mathcal{V}(Y)$. -/
@[ext]
structure UnweightedPDG (N E : Type*) (val : N → Type*) extends PDGMultigraph N E val where
  /-- Edge conditional probability distribution
  $\mathbf{p}_L : \mathcal{V}(X) \to \Delta\mathcal{V}(Y)$. -/
  cpd : ∀ e : E, val (src e) → PMF (val (tgt e))

/-- A (weighted) Probabilistic Dependency Graph
$\mathcal{M} = (\mathcal{G}, \mathbf{p}, \alpha, \beta)$ with qualitative confidence weights
$\alpha_L \ge 0$ and quantitative reliability weights $\beta_L > 0$ on edges. -/
@[ext]
structure PDG (N E : Type*) (val : N → Type*) extends UnweightedPDG N E val where
  /-- Qualitative functional-dependence weight $\alpha_L \ge 0$ for each edge $L$. -/
  alpha : E → ℝ
  /-- Quantitative reliability weight $\beta_L$ for each edge $L$. -/
  beta : E → ℝ
  /-- Every qualitative edge weight $\alpha_L$ is nonnegative. -/
  alpha_nonneg : ∀ e : E, 0 ≤ alpha e
  /-- Every quantitative edge reliability $\beta_L$ is strictly positive. -/
  beta_pos : ∀ e : E, 0 < beta e

/-- A generalized Probabilistic Dependency Graph allowing nonnegative reliability weights
$\beta_L \ge 0$, used in Section 4.3 where factor weights $\theta_J \ge 0$ or edge weight vectors
$\mathbf{v} \ge 0$ may vanish on individual edges. -/
@[ext]
structure NonnegPDG (N E : Type*) (val : N → Type*) extends UnweightedPDG N E val where
  /-- Qualitative functional-dependence weight $\alpha_L \ge 0$ for each edge $L$. -/
  alpha : E → ℝ
  /-- Nonnegative quantitative reliability weight $\beta_L \ge 0$ for each edge $L$. -/
  beta : E → ℝ
  /-- Every qualitative edge weight $\alpha_L$ is nonnegative. -/
  alpha_nonneg : ∀ e : E, 0 ≤ alpha e
  /-- Every quantitative edge weight $\beta_L$ is nonnegative. -/
  beta_nonneg : ∀ e : E, 0 ≤ beta e

namespace UnweightedPDG

variable {N E : Type*} {val : N → Type*}

/-- An edge $e$ of an unweighted PDG is *deterministic* ($A \twoheadrightarrow B$) if its CPD puts
all probability mass on `f x` for some function `f : val (src e) → val (tgt e)`. -/
def IsDeterministicEdge (U : UnweightedPDG N E val) (e : E) : Prop :=
  ∃ f : val (U.src e) → val (U.tgt e), ∀ x, U.cpd e x = PMF.pure (f x)

/-- Definitional unfolding of `UnweightedPDG.IsDeterministicEdge`. -/
lemma isDeterministicEdge_def (U : UnweightedPDG N E val) (e : E) :
    U.IsDeterministicEdge e =
      ∃ f : val (U.src e) → val (U.tgt e), ∀ x, U.cpd e x = PMF.pure (f x) := (rfl)

/-- Characterization of `UnweightedPDG.IsDeterministicEdge`. -/
@[simp, grind =]
lemma isDeterministicEdge_iff {U : UnweightedPDG N E val} {e : E} :
    U.IsDeterministicEdge e ↔
      ∃ f : val (U.src e) → val (U.tgt e), ∀ x, U.cpd e x = PMF.pure (f x) := Iff.rfl

/-- Canonical weighted PDG $(\mathcal{G}, \mathbf{p}, \mathbf{1}, \mathbf{1})$ associated to an
unweighted PDG $(\mathcal{G}, \mathbf{p})$ by setting $\alpha_L = \beta_L = 1$ for all edges. -/
@[expose]
def toPDG (U : UnweightedPDG N E val) : PDG N E val where
  toUnweightedPDG := U
  alpha := fun _ ↦ 1
  beta := fun _ ↦ 1
  alpha_nonneg := fun _ ↦ zero_le_one
  beta_pos := fun _ ↦ zero_lt_one

/-- Definitional unfolding of `UnweightedPDG.toPDG`. -/
lemma toPDG_def (U : UnweightedPDG N E val) :
    U.toPDG =
      { toUnweightedPDG := U
        alpha := fun _ ↦ 1
        beta := fun _ ↦ 1
        alpha_nonneg := fun _ ↦ zero_le_one
        beta_pos := fun _ ↦ zero_lt_one } := (rfl)

/-- Underlying unweighted PDG of `U.toPDG`. -/
@[simp, grind =]
lemma toPDG_toUnweightedPDG (U : UnweightedPDG N E val) : U.toPDG.toUnweightedPDG = U := (rfl)

/-- Underlying multigraph of `U.toPDG`. -/
@[grind =]
lemma toPDG_toPDGMultigraph (U : UnweightedPDG N E val) :
    U.toPDG.toPDGMultigraph = U.toPDGMultigraph := (rfl)

/-- Alpha weight of `U.toPDG` is identically `1`. -/
@[simp, grind =]
lemma toPDG_alpha (U : UnweightedPDG N E val) (e : E) : U.toPDG.alpha e = 1 := (rfl)

/-- Beta weight of `U.toPDG` is identically `1`. -/
@[simp, grind =]
lemma toPDG_beta (U : UnweightedPDG N E val) (e : E) : U.toPDG.beta e = 1 := (rfl)

/-- Construct a `NonnegPDG` $(\mathcal{N}, \alpha, \beta)$ from an unweighted PDG and nonnegative
edge weight vectors $\alpha, \beta \ge 0$. -/
@[expose]
def withWeights (U : UnweightedPDG N E val) (alpha beta : E → ℝ)
    (halpha : ∀ e, 0 ≤ alpha e) (hbeta : ∀ e, 0 ≤ beta e) : NonnegPDG N E val where
  toUnweightedPDG := U
  alpha := alpha
  beta := beta
  alpha_nonneg := halpha
  beta_nonneg := hbeta

/-- Definitional unfolding of `UnweightedPDG.withWeights`. -/
lemma withWeights_def (U : UnweightedPDG N E val) (alpha beta : E → ℝ)
    (halpha : ∀ e, 0 ≤ alpha e) (hbeta : ∀ e, 0 ≤ beta e) :
    U.withWeights alpha beta halpha hbeta =
      { toUnweightedPDG := U
        alpha := alpha
        beta := beta
        alpha_nonneg := halpha
        beta_nonneg := hbeta } := (rfl)

/-- Alpha weights of `U.withWeights`. -/
@[simp, grind =]
lemma withWeights_alpha (U : UnweightedPDG N E val) (alpha beta : E → ℝ)
    (halpha : ∀ e, 0 ≤ alpha e) (hbeta : ∀ e, 0 ≤ beta e) (e : E) :
    (U.withWeights alpha beta halpha hbeta).alpha e = alpha e := (rfl)

/-- Beta weights of `U.withWeights`. -/
@[simp, grind =]
lemma withWeights_beta (U : UnweightedPDG N E val) (alpha beta : E → ℝ)
    (halpha : ∀ e, 0 ≤ alpha e) (hbeta : ∀ e, 0 ≤ beta e) (e : E) :
    (U.withWeights alpha beta halpha hbeta).beta e = beta e := (rfl)

/-- Underlying unweighted PDG of `U.withWeights`. -/
@[simp, grind =]
lemma withWeights_toUnweightedPDG (U : UnweightedPDG N E val) (alpha beta : E → ℝ)
    (halpha : ∀ e, 0 ≤ alpha e) (hbeta : ∀ e, 0 ≤ beta e) :
    (U.withWeights alpha beta halpha hbeta).toUnweightedPDG = U := (rfl)

end UnweightedPDG

namespace PDG

variable {N E : Type*} {val : N → Type*}

/-- Every weighted PDG with $\beta_L > 0$ is in particular a `NonnegPDG` with $\beta_L \ge 0$. -/
@[expose]
def toNonnegPDG (M : PDG N E val) : NonnegPDG N E val where
  toUnweightedPDG := M.toUnweightedPDG
  alpha := M.alpha
  beta := M.beta
  alpha_nonneg := M.alpha_nonneg
  beta_nonneg := fun e ↦ (M.beta_pos e).le

/-- Definitional unfolding of `PDG.toNonnegPDG`. -/
lemma toNonnegPDG_def (M : PDG N E val) :
    M.toNonnegPDG =
      { toUnweightedPDG := M.toUnweightedPDG
        alpha := M.alpha
        beta := M.beta
        alpha_nonneg := M.alpha_nonneg
        beta_nonneg := fun e ↦ (M.beta_pos e).le } := (rfl)

/-- Underlying unweighted PDG of `M.toNonnegPDG`. -/
@[simp, grind =]
lemma toNonnegPDG_toUnweightedPDG (M : PDG N E val) :
    M.toNonnegPDG.toUnweightedPDG = M.toUnweightedPDG := (rfl)

/-- Underlying multigraph of `M.toNonnegPDG`. -/
@[grind =]
lemma toNonnegPDG_toPDGMultigraph (M : PDG N E val) :
    M.toNonnegPDG.toPDGMultigraph = M.toPDGMultigraph := (rfl)

/-- Alpha weights of `M.toNonnegPDG`. -/
@[simp, grind =]
lemma toNonnegPDG_alpha (M : PDG N E val) : M.toNonnegPDG.alpha = M.alpha := (rfl)

/-- Beta weights of `M.toNonnegPDG`. -/
@[simp, grind =]
lemma toNonnegPDG_beta (M : PDG N E val) : M.toNonnegPDG.beta = M.beta := (rfl)

/-- Construct a weighted PDG $(\mathcal{G}, \mathbf{p}, \mathbf{1}, \beta)$ with default qualitative
weights $\alpha_L = 1$ and positive reliability weights $\beta_L > 0$. -/
@[expose]
def ofBeta (U : UnweightedPDG N E val) (beta : E → ℝ) (hbeta : ∀ e, 0 < beta e) :
    PDG N E val where
  toUnweightedPDG := U
  alpha := fun _ ↦ 1
  beta := beta
  alpha_nonneg := fun _ ↦ zero_le_one
  beta_pos := hbeta

/-- Definitional unfolding of `PDG.ofBeta`. -/
lemma ofBeta_def (U : UnweightedPDG N E val) (beta : E → ℝ) (hbeta : ∀ e, 0 < beta e) :
    ofBeta U beta hbeta =
      { toUnweightedPDG := U
        alpha := fun _ ↦ 1
        beta := beta
        alpha_nonneg := fun _ ↦ zero_le_one
        beta_pos := hbeta } := (rfl)

/-- Alpha weights of `PDG.ofBeta` equal `1`. -/
@[simp, grind =]
lemma ofBeta_alpha (U : UnweightedPDG N E val) (beta : E → ℝ) (hbeta : ∀ e, 0 < beta e) (e : E) :
    (ofBeta U beta hbeta).alpha e = 1 := (rfl)

/-- Beta weights of `PDG.ofBeta`. -/
@[simp, grind =]
lemma ofBeta_beta (U : UnweightedPDG N E val) (beta : E → ℝ) (hbeta : ∀ e, 0 < beta e) (e : E) :
    (ofBeta U beta hbeta).beta e = beta e := (rfl)

/-- Underlying unweighted PDG of `PDG.ofBeta`. -/
@[simp, grind =]
lemma ofBeta_toUnweightedPDG (U : UnweightedPDG N E val) (beta : E → ℝ) (hbeta : ∀ e, 0 < beta e) :
    (ofBeta U beta hbeta).toUnweightedPDG = U := (rfl)

end PDG

/-! ### 2. Construction 2.2: Multi-Tailed Hyperedge Reduction -/

/-- Extended node set $\mathcal{N} \oplus \{A \times B\}$ for Construction 2.2, adjoining a junction
node `Option.none` representing the joint value of two tail nodes `A` and `B`. -/
abbrev HyperedgeNode (N : Type*) : Type _ := Option N

/-- Extended edge set for Construction 2.2: existing edges of `E`, two deterministic coordinate
projections `(A × B) ↠ A` and `(A × B) ↠ B`, and the joint CPD edge `(A × B) → C`. -/
inductive HyperedgeEdge (E : Type*) : Type _
  /-- Existing edge from the base PDG. -/
  | base (e : E) : HyperedgeEdge E
  /-- First coordinate projection edge $(A \times B) \twoheadrightarrow A$. -/
  | projFst : HyperedgeEdge E
  /-- Second coordinate projection edge $(A \times B) \twoheadrightarrow B$. -/
  | projSnd : HyperedgeEdge E
  /-- Joint conditional distribution edge $(A \times B) \to C$. -/
  | jointHead : HyperedgeEdge E
  deriving DecidableEq

/-- Finite-type instance for `HyperedgeEdge E` when `E` is finite. -/
scoped instance instFintypeHyperedgeEdge {E : Type*} [Fintype E] : Fintype (HyperedgeEdge E) :=
  Fintype.ofEquiv (E ⊕ Fin 3)
    { toFun := fun
        | .inl e => .base e
        | .inr 0 => .projFst
        | .inr 1 => .projSnd
        | .inr 2 => .jointHead
      invFun := fun
        | .base e => .inl e
        | .projFst => .inr 0
        | .projSnd => .inr 1
        | .jointHead => .inr 2
      left_inv := fun x ↦ by rcases x with e | ⟨i, hi⟩ <;> [rfl; interval_cases i <;> rfl]
      right_inv := fun x ↦ by cases x <;> rfl }

/-- Variable value spaces for Construction 2.2: original variables keep `val X`, while the junction
node `none` takes values in `val A × val B`. -/
@[expose]
def hyperedgeVal {N : Type*} (val : N → Type*) (A B : N) : HyperedgeNode N → Type _
  | some X => val X
  | none => val A × val B

/-- At the junction node `none`, `hyperedgeVal val A B none` is `val A × val B`. -/
@[simp, grind =]
lemma hyperedgeVal_none {N : Type*} (val : N → Type*) (A B : N) :
    hyperedgeVal val A B none = (val A × val B) := (rfl)

/-- At an original node `some X`, `hyperedgeVal val A B (some X)` is `val X`. -/
@[simp, grind =]
lemma hyperedgeVal_some {N : Type*} (val : N → Type*) (A B X : N) :
    hyperedgeVal val A B (some X) = val X := (rfl)

/-- Multigraph obtained in Construction 2.2 by adjoining a product junction node
`Option.none` with value space `val A × val B`, projection edges to `A` and `B`, and an edge
from the junction node to `C`. -/
@[expose]
def hyperedgeMultigraph {N E : Type*} {val : N → Type*} (G : PDGMultigraph N E val) (A B C : N) :
    PDGMultigraph (HyperedgeNode N) (HyperedgeEdge E) (hyperedgeVal val A B) where
  src
    | .base e => some (G.src e)
    | .projFst => none
    | .projSnd => none
    | .jointHead => none
  tgt
    | .base e => some (G.tgt e)
    | .projFst => some A
    | .projSnd => some B
    | .jointHead => some C

/-- Construction 2.2: reduction of a two-tailed hyperedge
$(A, B) \to C$ with joint CPD `jointCPD : val A × val B → PMF (val C)` to a standard unweighted
PDG by inserting a product node $A \times B$ with deterministic coordinate projections to $A$ and
$B$. -/
@[expose]
def hyperedgeReduction {N E : Type*} {val : N → Type*} (U : UnweightedPDG N E val) (A B C : N)
    (jointCPD : val A × val B → PMF (val C)) :
    UnweightedPDG (HyperedgeNode N) (HyperedgeEdge E) (hyperedgeVal val A B) where
  toPDGMultigraph := hyperedgeMultigraph U.toPDGMultigraph A B C
  cpd
    | .base e => U.cpd e
    | .projFst => fun ab ↦ PMF.pure ab.1
    | .projSnd => fun ab ↦ PMF.pure ab.2
    | .jointHead => jointCPD

/-- In Construction 2.2, the first projection edge `(A × B) ↠ A` is deterministic and assigns
probability $1$ to the first coordinate. -/
theorem isDeterministicEdge_hyperedgeReduction_projFst {N E : Type*} {val : N → Type*}
    (U : UnweightedPDG N E val) (A B C : N) (jointCPD : val A × val B → PMF (val C)) :
    (hyperedgeReduction U A B C jointCPD).IsDeterministicEdge .projFst :=
  ⟨Prod.fst, fun _ ↦ rfl⟩

/-- In Construction 2.2, the second projection edge `(A × B) ↠ B` is deterministic and assigns
probability $1$ to the second coordinate. -/
theorem isDeterministicEdge_hyperedgeReduction_projSnd {N E : Type*} {val : N → Type*}
    (U : UnweightedPDG N E val) (A B C : N) (jointCPD : val A × val B → PMF (val C)) :
    (hyperedgeReduction U A B C jointCPD).IsDeterministicEdge .projSnd :=
  ⟨Prod.snd, fun _ ↦ rfl⟩

/-! ### 3. Set-of-Distributions Semantics (Section 3.1) -/

/-- Marginal probability $\mu(X = x) \in \mathbb{R}$ of variable $X$ taking value $x$ under a joint
distribution $\mu : \mathrm{PMF}(\mathcal{V}(\mathcal{G}))$. -/
def varMarginalReal {N : Type*} {val : N → Type*} (μ : PMF (World val)) (X : N) (x : val X) : ℝ :=
  (μ.map (worldCoord val X) x).toReal

/-- Definitional unfolding of `varMarginalReal`. -/
lemma varMarginalReal_def {N : Type*} {val : N → Type*} (μ : PMF (World val)) (X : N)
    (x : val X) : varMarginalReal μ X x = (μ.map (worldCoord val X) x).toReal := (rfl)

/-- Pointwise evaluation of `varMarginalReal`. -/
@[simp, grind =]
lemma varMarginalReal_apply {N : Type*} {val : N → Type*} (μ : PMF (World val)) (X : N)
    (x : val X) : varMarginalReal μ X x = (μ.map (worldCoord val X) x).toReal := (rfl)

/-- Pair marginal probability $\mu(X = x, Y = y) \in \mathbb{R}$ along an edge $e : X \to Y$. -/
def edgeJointReal {N E : Type*} {val : N → Type*} (G : PDGMultigraph N E val)
    (μ : PMF (World val)) (e : E) (x : val (G.src e)) (y : val (G.tgt e)) : ℝ :=
  (μ.map (G.edgeProj e) (x, y)).toReal

/-- Definitional unfolding of `edgeJointReal`. -/
lemma edgeJointReal_def {N E : Type*} {val : N → Type*} (G : PDGMultigraph N E val)
    (μ : PMF (World val)) (e : E) (x : val (G.src e)) (y : val (G.tgt e)) :
    edgeJointReal G μ e x y = (μ.map (G.edgeProj e) (x, y)).toReal := (rfl)

/-- Pointwise evaluation of `edgeJointReal`. -/
@[simp, grind =]
lemma edgeJointReal_apply {N E : Type*} {val : N → Type*} (G : PDGMultigraph N E val)
    (μ : PMF (World val)) (e : E) (x : val (G.src e)) (y : val (G.tgt e)) :
    edgeJointReal G μ e x y = (μ.map (G.edgeProj e) (x, y)).toReal := (rfl)

/-- Conditional distribution $\mu(Y = \cdot \mid X = x)$ on $\mathcal{V}(Y)$ along edge
$e : X \to Y$ whenever $\mu(X = x) \ne 0$, obtained by pushing forward the fiber-conditioned PMF
`μ.fiberCond (worldCoord val (G.src e)) x hx` along `worldCoord val (G.tgt e)`. -/
def edgeCondPMF {N E : Type*} {val : N → Type*} (G : PDGMultigraph N E val)
    (μ : PMF (World val)) (e : E) (x : val (G.src e))
    (hx : μ.map (worldCoord val (G.src e)) x ≠ 0) : PMF (val (G.tgt e)) :=
  (μ.fiberCond (worldCoord val (G.src e)) x hx).map (worldCoord val (G.tgt e))

/-- Definitional unfolding of `edgeCondPMF`. -/
lemma edgeCondPMF_def {N E : Type*} {val : N → Type*} (G : PDGMultigraph N E val)
    (μ : PMF (World val)) (e : E) (x : val (G.src e))
    (hx : μ.map (worldCoord val (G.src e)) x ≠ 0) :
    edgeCondPMF G μ e x hx =
      (μ.fiberCond (worldCoord val (G.src e)) x hx).map (worldCoord val (G.tgt e)) := (rfl)

/-- A joint distribution `μ` matches the CPD of edge `e` in `U` when for every
$x \in \mathcal{V}(X)$ with $\mu(X = x) > 0$, the conditional marginal $\mu(Y = \cdot \mid X = x)$
equals $\mathbf{p}_e(x)$. -/
def MatchesEdgeCPD {N E : Type*} {val : N → Type*} (U : UnweightedPDG N E val)
    (μ : PMF (World val)) (e : E) : Prop :=
  ∀ (x : val (U.src e)) (hx : μ.map (worldCoord val (U.src e)) x ≠ 0),
    edgeCondPMF U.toPDGMultigraph μ e x hx = U.cpd e x

/-- Definitional unfolding of `MatchesEdgeCPD`. -/
lemma matchesEdgeCPD_def {N E : Type*} {val : N → Type*} (U : UnweightedPDG N E val)
    (μ : PMF (World val)) (e : E) :
    MatchesEdgeCPD U μ e =
      ∀ (x : val (U.src e)) (hx : μ.map (worldCoord val (U.src e)) x ≠ 0),
        edgeCondPMF U.toPDGMultigraph μ e x hx = U.cpd e x := (rfl)

/-- Characterization of `MatchesEdgeCPD`. -/
@[simp, grind =]
lemma matchesEdgeCPD_iff {N E : Type*} {val : N → Type*} {U : UnweightedPDG N E val}
    {μ : PMF (World val)} {e : E} :
    MatchesEdgeCPD U μ e ↔
      ∀ (x : val (U.src e)) (hx : μ.map (worldCoord val (U.src e)) x ≠ 0),
        edgeCondPMF U.toPDGMultigraph μ e x hx = U.cpd e x := Iff.rfl

/-- Definition 3.1: set-of-distributions semantics
$[\![\mathcal{N}]\!]_{\mathrm{sd}}$ of an unweighted PDG $\mathcal{N}$, consisting of all joint
distributions $\mu$ whose conditional marginals match $\mathbf{p}_L$ on every edge
$L \in \mathcal{E}$. -/
def UnweightedPDG.setSemantics {N E : Type*} {val : N → Type*} (U : UnweightedPDG N E val) :
    Set (PMF (World val)) :=
  {μ : PMF (World val) | ∀ e : E, MatchesEdgeCPD U μ e}

/-- Definitional unfolding of `UnweightedPDG.setSemantics`. -/
lemma UnweightedPDG.setSemantics_def {N E : Type*} {val : N → Type*}
    (U : UnweightedPDG N E val) :
    U.setSemantics = {μ : PMF (World val) | ∀ e : E, MatchesEdgeCPD U μ e} := (rfl)

/-- Membership characterization for `UnweightedPDG.setSemantics`. -/
@[simp, grind =]
lemma UnweightedPDG.mem_setSemantics_iff {N E : Type*} {val : N → Type*}
    {U : UnweightedPDG N E val} {μ : PMF (World val)} :
    μ ∈ U.setSemantics ↔ ∀ e : E, MatchesEdgeCPD U μ e := Iff.rfl

/-- Definition 3.1: set-of-distributions semantics
$[\![\mathcal{M}]\!]_{\mathrm{sd}}$ of a `NonnegPDG`. -/
def NonnegPDG.setSemantics {N E : Type*} {val : N → Type*} (M : NonnegPDG N E val) :
    Set (PMF (World val)) :=
  M.toUnweightedPDG.setSemantics

/-- Definitional unfolding of `NonnegPDG.setSemantics`. -/
lemma NonnegPDG.setSemantics_def {N E : Type*} {val : N → Type*} (M : NonnegPDG N E val) :
    M.setSemantics = M.toUnweightedPDG.setSemantics := (rfl)

/-- Membership characterization for `NonnegPDG.setSemantics`. -/
@[simp, grind =]
lemma NonnegPDG.mem_setSemantics_iff {N E : Type*} {val : N → Type*} {M : NonnegPDG N E val}
    {μ : PMF (World val)} :
    μ ∈ M.setSemantics ↔ ∀ e : E, MatchesEdgeCPD M.toUnweightedPDG μ e := Iff.rfl

/-- Definition 3.1: set-of-distributions semantics
$[\![\mathcal{M}]\!]_{\mathrm{sd}}$ of a weighted PDG $\mathcal{M}$. -/
def PDG.setSemantics {N E : Type*} {val : N → Type*} (M : PDG N E val) :
    Set (PMF (World val)) :=
  M.toUnweightedPDG.setSemantics

/-- Definitional unfolding of `PDG.setSemantics`. -/
lemma PDG.setSemantics_def {N E : Type*} {val : N → Type*} (M : PDG N E val) :
    M.setSemantics = M.toUnweightedPDG.setSemantics := (rfl)

/-- Membership characterization for `PDG.setSemantics`. -/
@[simp, grind =]
lemma PDG.mem_setSemantics_iff {N E : Type*} {val : N → Type*} {M : PDG N E val}
    {μ : PMF (World val)} :
    μ ∈ M.setSemantics ↔ ∀ e : E, MatchesEdgeCPD M.toUnweightedPDG μ e := Iff.rfl

/-- $[\![\mathcal{M}]\!]_{\mathrm{sd}}$ is independent of the edge weights $\alpha$ and $\beta$. -/
theorem PDG.setSemantics_eq_unweighted {N E : Type*} {val : N → Type*} (M₁ M₂ : PDG N E val)
    (h : M₁.toUnweightedPDG = M₂.toUnweightedPDG) :
    M₁.setSemantics = M₂.setSemantics := by
  rw [PDG.setSemantics_def, PDG.setSemantics_def, h]

/-- Definition 3.1: a PDG $\mathcal{M}$ is *consistent* if
$[\![\mathcal{M}]\!]_{\mathrm{sd}} \ne \emptyset$. -/
def PDG.IsConsistent {N E : Type*} {val : N → Type*} (M : PDG N E val) : Prop :=
  M.setSemantics.Nonempty

/-- Definitional unfolding of `PDG.IsConsistent`. -/
lemma PDG.isConsistent_def {N E : Type*} {val : N → Type*} (M : PDG N E val) :
    M.IsConsistent = M.setSemantics.Nonempty := (rfl)

/-- Characterization of `PDG.IsConsistent`. -/
@[simp, grind =]
lemma PDG.isConsistent_iff {N E : Type*} {val : N → Type*} {M : PDG N E val} :
    M.IsConsistent ↔ M.setSemantics.Nonempty := Iff.rfl

/-- Definition 3.1: a PDG $\mathcal{M}$ is *inconsistent* if
$[\![\mathcal{M}]\!]_{\mathrm{sd}} = \emptyset$. -/
def PDG.IsInconsistent {N E : Type*} {val : N → Type*} (M : PDG N E val) : Prop :=
  M.setSemantics = ∅

/-- Definitional unfolding of `PDG.IsInconsistent`. -/
lemma PDG.isInconsistent_def {N E : Type*} {val : N → Type*} (M : PDG N E val) :
    M.IsInconsistent = (M.setSemantics = ∅) := (rfl)

/-- Characterization of `PDG.IsInconsistent`. -/
@[simp, grind =]
lemma PDG.isInconsistent_iff {N E : Type*} {val : N → Type*} {M : PDG N E val} :
    M.IsInconsistent ↔ M.setSemantics = ∅ := Iff.rfl

/-- A PDG is consistent if and only if it is not inconsistent. -/
theorem PDG.isConsistent_iff_not_isInconsistent {N E : Type*} {val : N → Type*}
    (M : PDG N E val) : M.IsConsistent ↔ ¬ M.IsInconsistent := by
  rw [PDG.isConsistent_iff, PDG.isInconsistent_iff, nonempty_iff_ne_empty]

end Papers.arxiv_2012_10800

end
