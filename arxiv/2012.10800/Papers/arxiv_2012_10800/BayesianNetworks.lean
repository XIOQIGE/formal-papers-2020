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

public import Papers.arxiv_2012_10800.CondMutualInfo
public import PaperLib.Probability.GraphicalModel.BayesianNetwork

import PaperLib.InformationTheory.Entropy.Conditional
import PaperLib.InformationTheory.Entropy.Shannon
import Papers.arxiv_2012_10800.IncompatibilityProps
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Bayesian Networks as Probabilistic Dependency Graphs

This module formalizes Definition A.3 and Theorem 4.1 of Oliver Richardson and Joseph Y. Halpern,
*Probabilistic Dependency Graphs* (`arXiv:2012.10800v1`), under standard Lean axioms, building on
the discrete conditional mutual information and entropy chain rules formalized in
`Papers.arxiv_2012_10800.CondMutualInfo`.

## Main declarations

- `Papers.arxiv_2012_10800.BNNode`, `Papers.arxiv_2012_10800.BNEdge`,
  `Papers.arxiv_2012_10800.bnVal`, `Papers.arxiv_2012_10800.bnMultigraph`,
  `Papers.arxiv_2012_10800.bnToUnweightedPDG`, `Papers.arxiv_2012_10800.bnToPDG`,
  `Papers.arxiv_2012_10800.bnLiftWorld`, `Papers.arxiv_2012_10800.bnLiftPMF`:
  conversion of a discrete Bayesian network `(D, K)` with positive edge weights `β > 0` and
  default qualitative weights `α = 1` into a weighted PDG, together with the canonical deterministic
  lift of `bayesianJointDist D K` to `World (bnVal D val)`.
- `Papers.arxiv_2012_10800.IsBNProjective`,
  `Papers.arxiv_2012_10800.isBNProjective_map_bnLiftWorld`:
  support consistency with the deterministic parent-projection edges $\mathrm{Pa}(X_v)
  \twoheadrightarrow X_w$.
- `Papers.arxiv_2012_10800.bnToPDG_incompatibility_bnLiftPMF_eq_zero`,
  `Papers.arxiv_2012_10800.bnToPDG_infoDeficiency_eq_sum_cmi`,
  `Papers.arxiv_2012_10800.bnToPDG_infoDeficiency_bnLiftPMF_eq_zero`,
  `Papers.arxiv_2012_10800.bnToPDG_infoDeficiency_nonneg`,
  `Papers.arxiv_2012_10800.bnToPDG_optimalDists_eq_singleton`,
  `Papers.arxiv_2012_10800.bnToPDG_limitOptimalDists_eq_singleton`:
  Theorem 4.1 showing that for every `γ > 0` and every `β > 0`, the optimal distribution set and
  small-`γ` limit set of the converted PDG are both `{bnLiftPMF D K hD hK}`.

## Source correspondence

In `pdg-arXiv-stripped.tex` (`arXiv:2012.10800v1`):
- Definition A.3 (, lines 2000–2039): `BNNode`, `BNEdge`, `bnVal`,
  `bnMultigraph`, `bnToUnweightedPDG`, `bnToPDG`, `bnLiftWorld`, `bnLiftPMF`.
- Theorem 4.1 (, lines 1120–1127, 2060–2161):
  `bnToPDG_incompatibility_bnLiftPMF_eq_zero`, `bnToPDG_infoDeficiency_eq_sum_cmi`,
  `bnToPDG_infoDeficiency_bnLiftPMF_eq_zero`, `bnToPDG_infoDeficiency_nonneg`,
  `bnToPDG_optimalDists_eq_singleton`, `bnToPDG_limitOptimalDists_eq_singleton`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory InformationTheory Filter Set

namespace Papers.arxiv_2012_10800

/-! ### 1. Definition A.3: Conversion of a Bayesian Network to a PDG -/

universe u₁ u₂

/-- Node index type $\mathcal{N} = \{X_v : v \in V\} \oplus \{\mathrm{Pa}(X_v) : v \in V\}$ of the
PDG associated to a Bayesian network on vertex set `V` (Definition A.3, ). -/
abbrev BNNode (V : Type u₁) : Type u₁ := V ⊕ V

/-- Edge index type $\mathcal{E} = \{(\mathrm{Pa}(X_v), X_v)\} \oplus \{(\mathrm{Pa}(X_v), X_w) :
w \in \mathrm{Pa}(X_v)\}$ of the PDG associated to a Bayesian network on digraph `D`
(Definition A.3, ). -/
inductive BNEdge {V : Type u₁} (D : Digraph V) : Type u₁
  /-- CPT edge $\mathrm{Pa}(X_v) \to X_v$ for $v \in V$. -/
  | cptEdge (v : V) : BNEdge D
  /-- Deterministic projection edge $\mathrm{Pa}(X_v) \twoheadrightarrow X_w$ for
  $w \in \mathrm{Pa}(X_v)$. -/
  | projEdge (v : V) (w : D.inNeighborSet v) : BNEdge D

/-- Canonical equivalence splitting `BNEdge D` into CPT edges and parent-projection edges. -/
@[expose] def bnEdgeEquiv {V : Type u₁} (D : Digraph V) :
    BNEdge D ≃ V ⊕ (Σ v : V, D.inNeighborSet v) where
  toFun
    | .cptEdge v => .inl v
    | .projEdge v w => .inr ⟨v, w⟩
  invFun
    | .inl v => .cptEdge v
    | .inr ⟨v, w⟩ => .projEdge v w
  left_inv e := by cases e <;> rfl
  right_inv
    | .inl _ => rfl
    | .inr ⟨_, _⟩ => rfl

/-- Variable state spaces $\mathcal{V}^{\mathrm{PDG}(\mathcal{B})}$ for Definition A.3:
`Sum.inl v` lifts `val v` to `Type (max u₁ u₂)`, while `Sum.inr v` takes values in the parent
product space $\prod_{w \in \mathrm{Pa}(X_v)} \mathcal{V}(X_w)$. -/
@[expose]
def bnVal {V : Type u₁} (D : Digraph V) (val : V → Type u₂) : BNNode V → Type (max u₁ u₂)
  | Sum.inl v => ULift.{u₁} (val v)
  | Sum.inr v => ∀ w : D.inNeighborSet v, val w.1

/-- State space at variable node `Sum.inl v` is `ULift.{u₁} (val v)`. -/
@[simp, grind =]
lemma bnVal_inl {V : Type u₁} (D : Digraph V) (val : V → Type u₂) (v : V) :
    bnVal D val (Sum.inl v) = ULift.{u₁} (val v) := (rfl)

/-- State space at parent-tuple node `Sum.inr v` is `∀ w : D.inNeighborSet v, val w.1`. -/
@[simp, grind =]
lemma bnVal_inr {V : Type u₁} (D : Digraph V) (val : V → Type u₂) (v : V) :
    bnVal D val (Sum.inr v) = (∀ w : D.inNeighborSet v, val w.1) := (rfl)

/-- Decidable membership instance for `D.inNeighborSet v`. -/
local instance instDecidableMemBNInNeighborSet {V : Type u₁} {D : Digraph V}
    [DecidableRel D.Adj] (v : V) : DecidablePred (· ∈ D.inNeighborSet v) :=
  fun w ↦ decidable_of_iff (D.Adj w v) Digraph.mem_inNeighborSet_iff.symm

/-- Local finite instance for `D.inNeighborSet v` on a finite decidable digraph. -/
local instance instFintypeBNInNeighborSet {V : Type u₁} [Fintype V] {D : Digraph V}
    [DecidableRel D.Adj] (v : V) : Fintype (D.inNeighborSet v) :=
  Subtype.fintype fun w ↦ D.Adj w v

/-- Finite instance for `bnVal D val X` on a finite decidable digraph. -/
scoped instance instFintypeBNVal {V : Type u₁} [Fintype V] {val : V → Type u₂}
    [∀ v, Fintype (val v)] {D : Digraph V} [DecidableRel D.Adj] :
    ∀ X : BNNode V, Fintype (bnVal D val X)
  | Sum.inl v => inferInstanceAs (Fintype (ULift.{u₁} (val v)))
  | Sum.inr v => by classical exact Pi.instFintype

/-- Finite instance for `BNEdge D` on a finite decidable digraph. -/
scoped instance instFintypeBNEdge {V : Type u₁} [Fintype V] {D : Digraph V} [DecidableRel D.Adj] :
    Fintype (BNEdge D) :=
  Fintype.ofEquiv (V ⊕ (Σ v : V, D.inNeighborSet v)) (bnEdgeEquiv D).symm

/-- Directed multigraph $\mathcal{G}^{\mathrm{PDG}(\mathcal{B})}$ of Definition A.3 with CPT
edges $\mathrm{Pa}(X_v) \to X_v$ and projection edges $\mathrm{Pa}(X_v) \twoheadrightarrow X_w$. -/
@[expose]
def bnMultigraph {V : Type u₁} (D : Digraph V) (val : V → Type u₂) :
    PDGMultigraph (BNNode V) (BNEdge D) (bnVal D val) where
  src
    | .cptEdge v => Sum.inr v
    | .projEdge v _ => Sum.inr v
  tgt
    | .cptEdge v => Sum.inl v
    | .projEdge _ w => Sum.inl w.1

/-- Source of a CPT edge `.cptEdge v` is `Sum.inr v`. -/
@[simp, grind =]
lemma bnMultigraph_src_cptEdge {V : Type u₁} (D : Digraph V) (val : V → Type u₂) (v : V) :
    (bnMultigraph D val).src (.cptEdge v) = Sum.inr v := (rfl)

/-- Source of a parent-projection edge `.projEdge v w` is `Sum.inr v`. -/
@[simp, grind =]
lemma bnMultigraph_src_projEdge {V : Type u₁} (D : Digraph V) (val : V → Type u₂)
    (v : V) (w : D.inNeighborSet v) :
    (bnMultigraph D val).src (.projEdge v w) = Sum.inr v := (rfl)

/-- Target of a CPT edge `.cptEdge v` is `Sum.inl v`. -/
@[simp, grind =]
lemma bnMultigraph_tgt_cptEdge {V : Type u₁} (D : Digraph V) (val : V → Type u₂) (v : V) :
    (bnMultigraph D val).tgt (.cptEdge v) = Sum.inl v := (rfl)

/-- Target of a parent-projection edge `.projEdge v w` is `Sum.inl w.1`. -/
@[simp, grind =]
lemma bnMultigraph_tgt_projEdge {V : Type u₁} (D : Digraph V) (val : V → Type u₂)
    (v : V) (w : D.inNeighborSet v) :
    (bnMultigraph D val).tgt (.projEdge v w) = Sum.inl w.1 := (rfl)

/-- Definition A.3 (, unweighted): unweighted PDG
$\mathrm{PDG}(\mathcal{B})$ associated to a Bayesian network `(D, K)`, assigning
`((hK v u).toPMF).map ULift.up` to each CPT edge $\mathrm{Pa}(X_v) \to X_v$ and the point mass
`PMF.pure ⟨u w⟩` to each projection edge $\mathrm{Pa}(X_v) \twoheadrightarrow X_w$. -/
@[expose]
def bnToUnweightedPDG {V : Type u₁} {val : V → Type u₂} [∀ v, Fintype (val v)]
    (D : Digraph V) (K : ∀ v : V, (∀ w : D.inNeighborSet v, val w.1) → val v → ℝ)
    (hK : IsCondProbTableFamily D K) :
    UnweightedPDG (BNNode V) (BNEdge D) (bnVal D val) where
  toPDGMultigraph := bnMultigraph D val
  cpd
    | .cptEdge v => fun u ↦ ((hK v u).toPMF).map ULift.up
    | .projEdge _ w => fun u ↦ PMF.pure ⟨u w⟩

/-- Definitional unfolding of `bnToUnweightedPDG`. -/
lemma bnToUnweightedPDG_def {V : Type u₁} {val : V → Type u₂} [∀ v, Fintype (val v)]
    (D : Digraph V) (K : ∀ v : V, (∀ w : D.inNeighborSet v, val w.1) → val v → ℝ)
    (hK : IsCondProbTableFamily D K) :
    bnToUnweightedPDG D K hK =
      { toPDGMultigraph := bnMultigraph D val
        cpd := fun
          | .cptEdge v => fun u ↦ ((hK v u).toPMF).map ULift.up
          | .projEdge _ w => fun u ↦ PMF.pure ⟨u w⟩ } := (rfl)

/-- Underlying multigraph of `bnToUnweightedPDG`. -/
@[simp, grind =]
lemma bnToUnweightedPDG_toPDGMultigraph {V : Type u₁} {val : V → Type u₂} [∀ v, Fintype (val v)]
    (D : Digraph V) (K : ∀ v : V, (∀ w : D.inNeighborSet v, val w.1) → val v → ℝ)
    (hK : IsCondProbTableFamily D K) :
    (bnToUnweightedPDG D K hK).toPDGMultigraph = bnMultigraph D val := (rfl)

/-- CPD along a CPT edge `.cptEdge v` in `bnToUnweightedPDG`. -/
@[simp, grind =]
lemma bnToUnweightedPDG_cpd_cptEdge {V : Type u₁} {val : V → Type u₂} [∀ v, Fintype (val v)]
    (D : Digraph V) (K : ∀ v : V, (∀ w : D.inNeighborSet v, val w.1) → val v → ℝ)
    (hK : IsCondProbTableFamily D K) (v : V) (u : ∀ w : D.inNeighborSet v, val w.1) :
    (bnToUnweightedPDG D K hK).cpd (.cptEdge v) u = ((hK v u).toPMF).map ULift.up := (rfl)

/-- CPD along a parent-projection edge `.projEdge v w` in `bnToUnweightedPDG`. -/
@[simp, grind =]
lemma bnToUnweightedPDG_cpd_projEdge {V : Type u₁} {val : V → Type u₂} [∀ v, Fintype (val v)]
    (D : Digraph V) (K : ∀ v : V, (∀ w : D.inNeighborSet v, val w.1) → val v → ℝ)
    (hK : IsCondProbTableFamily D K) (v : V) (w : D.inNeighborSet v)
    (u : ∀ w' : D.inNeighborSet v, val w'.1) :
    (bnToUnweightedPDG D K hK).cpd (.projEdge v w) u = PMF.pure ⟨u w⟩ := (rfl)

/-- Every parent-projection edge `.projEdge v w` in `bnToUnweightedPDG` is deterministic. -/
theorem isDeterministicEdge_bnToUnweightedPDG_proj {V : Type u₁} {val : V → Type u₂}
    [∀ v, Fintype (val v)] (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, val w.1) → val v → ℝ)
    (hK : IsCondProbTableFamily D K) (v : V) (w : D.inNeighborSet v) :
    (bnToUnweightedPDG D K hK).IsDeterministicEdge (.projEdge v w) :=
  (UnweightedPDG.isDeterministicEdge_iff).2 ⟨fun u ↦ ⟨u w⟩, fun _ ↦ rfl⟩

/-- Definition A.3 (, weighted): weighted PDG
$\mathrm{PDG}(\mathcal{B}, \beta)$ with qualitative weights $\alpha_L = 1$ and positive
reliability weights $\beta_L > 0$. -/
@[expose]
def bnToPDG {V : Type u₁} {val : V → Type u₂} [∀ v, Fintype (val v)]
    (D : Digraph V) (K : ∀ v : V, (∀ w : D.inNeighborSet v, val w.1) → val v → ℝ)
    (hK : IsCondProbTableFamily D K) (beta : BNEdge D → ℝ) (hbeta : ∀ e, 0 < beta e) :
    PDG (BNNode V) (BNEdge D) (bnVal D val) :=
  PDG.ofBeta (bnToUnweightedPDG D K hK) beta hbeta

/-- Definitional unfolding of `bnToPDG`. -/
lemma bnToPDG_def {V : Type u₁} {val : V → Type u₂} [∀ v, Fintype (val v)]
    (D : Digraph V) (K : ∀ v : V, (∀ w : D.inNeighborSet v, val w.1) → val v → ℝ)
    (hK : IsCondProbTableFamily D K) (beta : BNEdge D → ℝ) (hbeta : ∀ e, 0 < beta e) :
    bnToPDG D K hK beta hbeta = PDG.ofBeta (bnToUnweightedPDG D K hK) beta hbeta := (rfl)

/-- Underlying unweighted PDG of `bnToPDG`. -/
@[simp, grind =]
lemma bnToPDG_toUnweightedPDG {V : Type u₁} {val : V → Type u₂} [∀ v, Fintype (val v)]
    (D : Digraph V) (K : ∀ v : V, (∀ w : D.inNeighborSet v, val w.1) → val v → ℝ)
    (hK : IsCondProbTableFamily D K) (beta : BNEdge D → ℝ) (hbeta : ∀ e, 0 < beta e) :
    (bnToPDG D K hK beta hbeta).toUnweightedPDG = bnToUnweightedPDG D K hK := (rfl)

/-- Qualitative edge weights `alpha` of `bnToPDG` are identically `1`. -/
@[simp, grind =]
lemma bnToPDG_alpha {V : Type u₁} {val : V → Type u₂} [∀ v, Fintype (val v)]
    (D : Digraph V) (K : ∀ v : V, (∀ w : D.inNeighborSet v, val w.1) → val v → ℝ)
    (hK : IsCondProbTableFamily D K) (beta : BNEdge D → ℝ) (hbeta : ∀ e, 0 < beta e)
    (e : BNEdge D) :
    (bnToPDG D K hK beta hbeta).alpha e = 1 := (rfl)

/-- Reliability weights `beta` of `bnToPDG`. -/
@[simp, grind =]
lemma bnToPDG_beta {V : Type u₁} {val : V → Type u₂} [∀ v, Fintype (val v)]
    (D : Digraph V) (K : ∀ v : V, (∀ w : D.inNeighborSet v, val w.1) → val v → ℝ)
    (hK : IsCondProbTableFamily D K) (beta : BNEdge D → ℝ) (hbeta : ∀ e, 0 < beta e)
    (e : BNEdge D) :
    (bnToPDG D K hK beta hbeta).beta e = beta e := (rfl)

/-- Deterministic lift of a base configuration `x : World val` to `World (bnVal D val)`, setting
`Sum.inl v ↦ ⟨x v⟩` and `Sum.inr v ↦ fun w ↦ x w.1`. -/
@[expose]
def bnLiftWorld {V : Type u₁} (D : Digraph V) (val : V → Type u₂) (x : World val) :
    World (bnVal D val)
  | Sum.inl v => ⟨x v⟩
  | Sum.inr _ => fun w ↦ x w.1

/-- Definitional unfolding of `bnLiftWorld`. -/
lemma bnLiftWorld_def {V : Type u₁} (D : Digraph V) (val : V → Type u₂) (x : World val) :
    bnLiftWorld D val x = fun
      | Sum.inl v => ⟨x v⟩
      | Sum.inr _ => fun w ↦ x w.1 := (rfl)

/-- Evaluation of `bnLiftWorld` at a variable node `Sum.inl v`. -/
@[simp, grind =]
lemma bnLiftWorld_inl {V : Type u₁} (D : Digraph V) (val : V → Type u₂) (x : World val)
    (v : V) :
    bnLiftWorld D val x (Sum.inl v) = ⟨x v⟩ := (rfl)

/-- Evaluation of `bnLiftWorld` at a parent-tuple node `Sum.inr v`. -/
@[simp, grind =]
lemma bnLiftWorld_inr {V : Type u₁} (D : Digraph V) (val : V → Type u₂) (x : World val)
    (v : V) :
    bnLiftWorld D val x (Sum.inr v) = fun w : D.inNeighborSet v ↦ x w.1 := (rfl)

/-- `bnLiftWorld D val` is injective. -/
theorem bnLiftWorld_injective {V : Type u₁} (D : Digraph V) (val : V → Type u₂) :
    Function.Injective (bnLiftWorld D val) :=
  fun _ _ h ↦ funext fun v ↦ congrArg ULift.down (congr_fun h (Sum.inl v))

/-- Canonical lift $\Pr_{\mathcal{B}}$ of the Bayesian joint distribution
`(isProbDist_bayesianJointDist hD hK).toPMF` to `World (bnVal D val)`. -/
def bnLiftPMF {V : Type u₁} [Fintype V] {val : V → Type u₂} [∀ v, Fintype (val v)]
    [∀ v, Nonempty (val v)] [Fintype (World val)] (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, val w.1) → val v → ℝ)
    (hD : D.IsAcyclic) (hK : IsCondProbTableFamily D K) :
    PMF (World (bnVal D val)) :=
  (isProbDist_bayesianJointDist hD hK).toPMF.map (bnLiftWorld D val)

/-- Definitional unfolding of `bnLiftPMF`. -/
lemma bnLiftPMF_def {V : Type u₁} [Fintype V] {val : V → Type u₂} [∀ v, Fintype (val v)]
    [∀ v, Nonempty (val v)] [Fintype (World val)] (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, val w.1) → val v → ℝ)
    (hD : D.IsAcyclic) (hK : IsCondProbTableFamily D K) :
    bnLiftPMF D K hD hK = (isProbDist_bayesianJointDist hD hK).toPMF.map (bnLiftWorld D val) :=
  (rfl)

/-! ### 2. Theorem 4.1: Optimality and Uniqueness of the Bayesian Network Distribution -/

/-- Consistency of a world distribution `μ : PMF (World (bnVal D val))` with the deterministic
parent-tuple projections $\mathrm{Pa}(X_v) \twoheadrightarrow X_w$ on its support. -/
def IsBNProjective {V : Type u₁} (D : Digraph V) {val : V → Type u₂}
    (μ : PMF (World (bnVal D val))) : Prop :=
  ∀ (v : V) (w : D.inNeighborSet v) (ω : World (bnVal D val)),
    μ ω ≠ 0 →
      (ω (Sum.inr v) : ∀ w' : D.inNeighborSet v, val w'.1) w =
        (ω (Sum.inl w.1) : ULift.{u₁} (val w.1)).down

/-- Definitional unfolding of `IsBNProjective`. -/
lemma isBNProjective_def {V : Type u₁} (D : Digraph V) {val : V → Type u₂}
    (μ : PMF (World (bnVal D val))) :
    IsBNProjective D μ =
      ∀ (v : V) (w : D.inNeighborSet v) (ω : World (bnVal D val)),
        μ ω ≠ 0 →
          (ω (Sum.inr v) : ∀ w' : D.inNeighborSet v, val w'.1) w =
            (ω (Sum.inl w.1) : ULift.{u₁} (val w.1)).down := (rfl)

/-- Pointwise characterization of `IsBNProjective`. -/
@[simp, grind =]
lemma isBNProjective_iff {V : Type u₁} {D : Digraph V} {val : V → Type u₂}
    {μ : PMF (World (bnVal D val))} :
    IsBNProjective D μ ↔
      ∀ (v : V) (w : D.inNeighborSet v) (ω : World (bnVal D val)),
        μ ω ≠ 0 →
          (ω (Sum.inr v) : ∀ w' : D.inNeighborSet v, val w'.1) w =
            (ω (Sum.inl w.1) : ULift.{u₁} (val w.1)).down := Iff.rfl

/-- Every pushforward `ν.map (bnLiftWorld D val)` satisfies `IsBNProjective D`. -/
theorem isBNProjective_map_bnLiftWorld {V : Type u₁} (D : Digraph V) {val : V → Type u₂}
    (ν : PMF (World val)) :
    IsBNProjective D (ν.map (bnLiftWorld D val)) := by
  intro v w ω hω
  obtain ⟨x, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (((ν.map _).mem_support_iff ω).2 hω)
  rfl

private lemma map_bnLiftWorld_eq_self_of_isBNProjective {V : Type u₁} {D : Digraph V}
    {val : V → Type u₂} {μ : PMF (World (bnVal D val))} (hproj : IsBNProjective D μ) :
    (μ.map (fun ω (v : V) ↦ (ω (Sum.inl v) : ULift.{u₁} (val v)).down)).map
      (bnLiftWorld D val) = μ := by
  classical
  ext ω
  rw [PMF.map_apply]
  by_cases hω : ∀ (v : V) (w : D.inNeighborSet v),
      (ω (Sum.inr v) : ∀ w' : D.inNeighborSet v, val w'.1) w =
        (ω (Sum.inl w.1) : ULift.{u₁} (val w.1)).down
  · let x₀ : World val := fun v ↦ (ω (Sum.inl v) : ULift.{u₁} (val v)).down
    have hlift : bnLiftWorld D val x₀ = ω := by
      ext (v | v)
      · rfl
      · exact funext fun w ↦ (hω v w).symm
    rw [tsum_eq_single x₀]
    · simp only [hlift, ↓reduceIte, PMF.map_apply]
      rw [tsum_eq_single ω]
      · simp [x₀]
      · intro ω' hne
        by_cases hμ' : μ ω' = 0
        · simp [hμ']
        · have hx' : x₀ ≠ fun v ↦ (ω' (Sum.inl v) : ULift.{u₁} (val v)).down :=
              fun heq ↦ hne <| by
            have h1 : ∀ v, (ω' (Sum.inl v) : ULift.{u₁} (val v)).down =
                (ω (Sum.inl v) : ULift.{u₁} (val v)).down := fun v ↦ (congr_fun heq v).symm
            ext (v | v)
            · exact ULift.ext (h1 v)
            · exact funext fun w ↦ by rw [hproj v w ω' hμ', h1 w.1, hω v w]
          simp [hx']
    · intro x hne
      have hne' : ω ≠ bnLiftWorld D val x := fun heq ↦
        hne (bnLiftWorld_injective D val (hlift.trans heq).symm)
      simp [hne']
  · push Not at hω
    obtain ⟨v, w, hne⟩ := hω
    have hμ0 : μ ω = 0 := by by_contra hpos; exact hne (hproj v w ω hpos)
    rw [hμ0, tsum_eq_zero_iff]
    intro x
    have hne' : ω ≠ bnLiftWorld D val x := fun heq ↦ hne (by rw [heq]; rfl)
    simp [hne']

private lemma isBNProjective_of_incompatibility_ne_top {V : Type u₁} [Fintype V]
    {val : V → Type u₂} [∀ v, Fintype (val v)] {D : Digraph V} [DecidableRel D.Adj]
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, val w.1) → val v → ℝ}
    (hK : IsCondProbTableFamily D K) {beta : BNEdge D → ℝ} (hbeta : ∀ e, 0 < beta e)
    {μ : PMF (World (bnVal D val))}
    (hne_top : (bnToPDG D K hK beta hbeta).incompatibility μ ≠ ⊤) :
    IsBNProjective D μ := by
  classical
  intro v w ω hω
  by_contra hne
  let M := bnToPDG D K hK beta hbeta
  let U := bnToUnweightedPDG D K hK
  let e : BNEdge D := .projEdge v w
  let u : bnVal D val (U.src e) := ω (Sum.inr v)
  have hu : μ.map (worldCoord (bnVal D val) (U.src e)) u ≠ 0 := by
    rw [PMF.map_apply]
    intro h0
    have hle :=
      le_tsum (fun a : World (bnVal D val) ↦
        if u = worldCoord (bnVal D val) (U.src e) a then μ a else 0) ω
    have hterm : (if u = worldCoord (bnVal D val) (U.src e) ω then μ ω else 0) = 0 :=
      le_antisymm (hle.trans_eq h0) zero_le
    change (if worldCoord (bnVal D val) (Sum.inr v) ω =
        worldCoord (bnVal D val) (Sum.inr v) ω then μ ω else 0) = 0 at hterm
    split_ifs at hterm with h_eq
    · exact hω hterm
    · exact h_eq rfl
  have hcond_pos : edgeCondPMF U.toPDGMultigraph μ e u hu (ω (U.tgt e)) ≠ 0 := by
    rw [edgeCondPMF_def, PMF.map_apply]
    intro h0
    have hle :=
      le_tsum (fun a : World (bnVal D val) ↦
        if ω (U.tgt e) = worldCoord (bnVal D val) (U.tgt e) a then
          μ.fiberCond (worldCoord (bnVal D val) (U.src e)) u hu a else 0) ω
    have hterm : (if ω (U.tgt e) = worldCoord (bnVal D val) (U.tgt e) ω then
        μ.fiberCond (worldCoord (bnVal D val) (U.src e)) u hu ω else 0) = 0 :=
      le_antisymm (hle.trans_eq h0) zero_le
    have hterm' : μ.fiberCond (worldCoord (bnVal D val) (U.src e)) u hu ω = 0 := by
      simpa using hterm
    rw [PMF.fiberCond_apply, Set.indicator_of_mem rfl, mul_eq_zero,
      ENNReal.inv_eq_zero] at hterm'
    rcases hterm' with h1 | htop
    · exact hω h1
    · exact (μ.map _).apply_ne_top u htop
  have hcpd_zero : U.cpd e u (ω (U.tgt e)) = 0 := by
    let hu' : ∀ w' : D.inNeighborSet v, val w'.1 := u
    let y : ULift.{u₁} (val w.1) := ω (Sum.inl w.1)
    have h0 : U.cpd e u (ω (U.tgt e)) = PMF.pure (⟨hu' w⟩ : ULift.{u₁} (val w.1)) y := by
      dsimp only [U, e]; rfl
    rw [h0]
    have hne' : y ≠ ⟨hu' w⟩ := fun h ↦ hne (congrArg ULift.down h).symm
    simp [PMF.pure_apply, hne']
  have hnot_ac : ¬ (@PMF.toMeasure (bnVal D val (U.tgt e)) ⊤
      (edgeCondPMF U.toPDGMultigraph μ e u hu)) ≪
      (@PMF.toMeasure (bnVal D val (U.tgt e)) ⊤ (U.cpd e u)) := by
    let _ : MeasurableSpace (bnVal D val (U.tgt e)) := ⊤
    let _ : MeasurableSingletonClass (bnVal D val (U.tgt e)) := ⟨fun _ ↦ trivial⟩
    intro hac
    have hq0 : (@PMF.toMeasure (bnVal D val (U.tgt e)) ⊤ (U.cpd e u)) {ω (U.tgt e)} = 0 := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hcpd_zero]
    have hp0 := hac hq0
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at hp0
    exact hcond_pos hp0
  have hkl_top : pmfRelEntropy (edgeCondPMF U.toPDGMultigraph μ e u hu) (U.cpd e u) = ⊤ := by
    rw [pmfRelEntropy_def]; exact klDiv_of_not_ac hnot_ac
  have hedge_top : edgeIncompatibility U μ e = ⊤ := by
    rw [edgeIncompatibility_def, ENNReal.sum_eq_top]
    refine ⟨u, Finset.mem_univ u, ?_⟩
    split_ifs with hx
    · rw [hkl_top]; exact ENNReal.mul_top hu
    · exact absurd hu hx
  have hinc_top : M.incompatibility μ = ⊤ := by
    rw [PDG.incompatibility_apply, EReal.coe_ennreal_eq_top_iff, ENNReal.sum_eq_top]
    refine ⟨e, Finset.mem_univ e, ?_⟩
    change ENNReal.ofReal (beta e) * edgeIncompatibility U μ e = ⊤
    have hb : ENNReal.ofReal (beta e) ≠ 0 := by
      have := hbeta e; positivity
    rw [hedge_top, ENNReal.mul_top hb]
  exact hne_top hinc_top

private lemma bnToPDG_incompatibility_eq_zero_iff {V : Type u₁} [Fintype V] {val : V → Type u₂}
    [∀ v, Fintype (val v)] {D : Digraph V} [DecidableRel D.Adj]
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, val w.1) → val v → ℝ}
    (hK : IsCondProbTableFamily D K) {beta : BNEdge D → ℝ} (hbeta : ∀ e, 0 < beta e)
    (μ : PMF (World (bnVal D val))) :
    (bnToPDG D K hK beta hbeta).incompatibility μ = 0 ↔
      μ ∈ (bnToPDG D K hK beta hbeta).setSemantics :=
  PDG.incompatibility_eq_zero_iff (bnToPDG D K hK beta hbeta) μ

private lemma cylinderMarginal_toProbDist_eq_map_toReal {V : Type u₁} [Fintype V]
    {val : V → Type u₂} [∀ v, Fintype (val v)] (ν : PMF (World val))
    (S : Set V) (x0 : World val) :
    cylinderMarginal ν.toProbDist S x0 =
      (ν.map (fun y (s : S) ↦ y s.1) (fun s : S ↦ x0 s.1)).toReal := by
  classical
  let _ := Pi.instFintype (α := V) (β := val)
  rw [cylinderMarginal_eq_sum, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun y _ ↦ by
    split_ifs
    · exact ν.apply_ne_top y
    · exact ENNReal.zero_ne_top]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have heq : (∀ v ∈ S, y v = x0 v) ↔ (fun s : S ↦ x0 s.1) = (fun s : S ↦ y s.1) :=
    ⟨fun h ↦ funext fun s ↦ (h s.1 s.2).symm, fun h v hv ↦ (congr_fun h ⟨v, hv⟩).symm⟩
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd (heq.mp h1) h2
  · exact absurd (heq.mpr h3) h1
  · rfl

private lemma condIndepPMF_orderedPrefix_iff_configCondIndep {V : Type u₁} [Fintype V]
    {val : V → Type u₂} [Fintype (World val)] (ν : PMF (World val))
    {D : Digraph V} (hD : D.IsAcyclic) {σ : Fin (Fintype.card V) ≃ V}
    (i : Fin (Fintype.card V)) :
    CondIndepPMF ν (fun x ↦ x (σ i))
      (fun x (j : {j : Fin i.val // σ ⟨j.val, j.isLt.trans i.isLt⟩ ∉
        D.inNeighborSet (σ i)}) ↦ x (σ ⟨j.1.val, j.1.isLt.trans i.isLt⟩))
      (fun x (w : D.inNeighborSet (σ i)) ↦ x w.1) ↔
      configCondIndep ν.isProbDist_toProbDist {σ i}
        ({σ j | j < i} \ D.inNeighborSet (σ i)) (D.inNeighborSet (σ i)) := by
  classical
  have _ : Finite (World val) := Fintype.finite inferInstance
  have hne : Nonempty (World val) := ν.isProbDist_toProbDist.nonempty
  let _ : ∀ v, Fintype (val v) := fun v ↦
    @Fintype.ofFinite _ (Finite.of_surjective (fun x : World val ↦ x v) fun a ↦
      ⟨fun u ↦ if hu : u = v then hu ▸ a else hne.some u, by simp⟩)
  let P_i := D.inNeighborSet (σ i)
  let R_i := {j : Fin i.val // σ ⟨j.val, j.isLt.trans i.isLt⟩ ∉ P_i}
  let R : Set V := {σ ⟨j.1.val, j.1.isLt.trans i.isLt⟩ | j : R_i}
  have hdisj : Disjoint ({σ i} : Set V) R := by
    rw [Set.disjoint_left]; rintro _ rfl ⟨j, heq⟩
    exact j.1.isLt.ne (Fin.mk.inj (σ.injective heq))
  have hB_eq : R = {σ j | j < i} \ P_i := by
    ext w; simp only [R, R_i, Set.mem_ofPred_eq, Set.mem_sdiff]
    refine ⟨fun ⟨⟨j, hj⟩, heq⟩ ↦ ⟨⟨⟨j.val, j.isLt.trans i.isLt⟩, j.isLt, heq⟩, heq ▸ hj⟩, ?_⟩
    rintro ⟨⟨j, hj, heq⟩, hwP⟩
    exact ⟨⟨⟨j.val, hj⟩, heq ▸ hwP⟩, heq⟩
  have hv_not_P : σ i ∉ P_i :=
    fun hm ↦ hD.isLoopless.not_adj_self (σ i) (Digraph.mem_inNeighborSet_iff.mp hm)
  have hv_not_R : σ i ∉ R := Set.disjoint_left.mp hdisj rfl
  have hRP_disj : Disjoint R P_i := by
    rw [hB_eq]; exact Set.disjoint_sdiff_left
  let eR : R_i ≃ R :=
    { toFun := fun j ↦ ⟨σ ⟨j.1.val, j.1.isLt.trans i.isLt⟩, ⟨j, rfl⟩⟩
      invFun := fun r ↦ r.2.choose
      left_inv := fun j ↦ Subtype.ext (Fin.ext (Fin.mk.inj (σ.injective
        ((⟨j, rfl⟩ : ∃ j' : R_i, σ ⟨j'.1.val, j'.1.isLt.trans i.isLt⟩ =
          σ ⟨j.1.val, j.1.isLt.trans i.isLt⟩).choose_spec))))
      right_inv := fun r ↦ Subtype.ext r.2.choose_spec }
  rw [← hB_eq, condIndepPMF_iff, configCondIndep_iff_cylinderMarginal_of_disjoint
    ν.isProbDist_toProbDist hdisj]
  have hmap3 : ∀ (x0 : World val),
      cylinderMarginal ν.toProbDist ({σ i} ∪ R ∪ P_i) x0 =
      (ν.map (fun y ↦ (y (σ i), (fun j : R_i ↦ y (σ ⟨j.1.val, j.1.isLt.trans i.isLt⟩)),
        (fun w : P_i ↦ y w.1)))
        (x0 (σ i), (fun j : R_i ↦ x0 (σ ⟨j.1.val, j.1.isLt.trans i.isLt⟩)),
          (fun w : P_i ↦ x0 w.1))).toReal := fun x0 ↦ by
    rw [cylinderMarginal_toProbDist_eq_map_toReal]
    congr 1; rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun y ↦ ?_
    have heq : ((fun s : ({σ i} ∪ R ∪ P_i : Set V) ↦ x0 s.1) =
          fun s : ({σ i} ∪ R ∪ P_i : Set V) ↦ y s.1) ↔
        ((x0 (σ i), (fun j : R_i ↦ x0 (σ ⟨j.1.val, j.1.isLt.trans i.isLt⟩)),
          (fun w : P_i ↦ x0 w.1)) =
          (y (σ i), (fun j : R_i ↦ y (σ ⟨j.1.val, j.1.isLt.trans i.isLt⟩)),
            (fun w : P_i ↦ y w.1))) := by
      simp only [funext_iff, Subtype.forall, Set.mem_union, Set.mem_singleton_iff,
        Prod.mk.injEq]
      refine ⟨fun h ↦ ⟨h (σ i) (.inl (.inl rfl)), fun j ↦ h _ (.inl (.inr (eR j).2)),
          fun w hw ↦ h w (.inr hw)⟩, fun ⟨hv', hr', hp'⟩ u hu ↦ ?_⟩
      rcases hu with (rfl | huR) | huP
      · exact hv'
      · have hj := hr' (eR.symm ⟨u, huR⟩)
        have hval :
            σ ⟨(eR.symm ⟨u, huR⟩).1.val, (eR.symm ⟨u, huR⟩).1.isLt.trans i.isLt⟩ = u :=
          congrArg Subtype.val (eR.apply_symm_apply ⟨u, huR⟩)
        rwa [hval] at hj
      · exact hp' u huP
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd (heq.mp h1) h2
    · exact absurd (heq.mpr h3) h1
    · rfl
  have hmapAC : ∀ (x0 : World val),
      cylinderMarginal ν.toProbDist ({σ i} ∪ P_i) x0 =
      (ν.map (fun y ↦ (y (σ i), fun w : P_i ↦ y w.1)) (x0 (σ i), fun w : P_i ↦ x0 w.1)).toReal :=
    fun x0 ↦ by
      rw [cylinderMarginal_toProbDist_eq_map_toReal]
      congr 1; rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun y ↦ ?_
      have heq' : ((fun s : ({σ i} ∪ P_i : Set V) ↦ x0 s.1) =
            fun s : ({σ i} ∪ P_i : Set V) ↦ y s.1) ↔
          ((x0 (σ i), fun w : P_i ↦ x0 w.1) = (y (σ i), fun w : P_i ↦ y w.1)) := by
        simp only [funext_iff, Subtype.forall, Set.mem_union, Set.mem_singleton_iff,
          Prod.mk.injEq]
        refine ⟨fun h ↦ ⟨h (σ i) (.inl rfl), fun w hw ↦ h w (.inr hw)⟩,
          fun ⟨hv', hp'⟩ u hu ↦ ?_⟩
        rcases hu with rfl | huP
        · exact hv'
        · exact hp' u huP
      split_ifs with h1 h2 h3
      · rfl
      · exact absurd (heq'.mp h1) h2
      · exact absurd (heq'.mpr h3) h1
      · rfl
  have hmapBC : ∀ (x0 : World val),
      cylinderMarginal ν.toProbDist (R ∪ P_i) x0 =
      (ν.map (fun y ↦ ((fun j : R_i ↦ y (σ ⟨j.1.val, j.1.isLt.trans i.isLt⟩)),
        fun w : P_i ↦ y w.1))
        ((fun j : R_i ↦ x0 (σ ⟨j.1.val, j.1.isLt.trans i.isLt⟩)),
          fun w : P_i ↦ x0 w.1)).toReal := fun x0 ↦ by
    rw [cylinderMarginal_toProbDist_eq_map_toReal]
    congr 1; rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun y ↦ ?_
    have heq : ((fun s : (R ∪ P_i : Set V) ↦ x0 s.1) =
          fun s : (R ∪ P_i : Set V) ↦ y s.1) ↔
        (((fun j : R_i ↦ x0 (σ ⟨j.1.val, j.1.isLt.trans i.isLt⟩)), fun w : P_i ↦ x0 w.1) =
          ((fun j : R_i ↦ y (σ ⟨j.1.val, j.1.isLt.trans i.isLt⟩)), fun w : P_i ↦ y w.1)) := by
      simp only [funext_iff, Subtype.forall, Set.mem_union, Prod.mk.injEq]
      refine ⟨fun h ↦ ⟨fun j ↦ h _ (.inl (eR j).2), fun w hw ↦ h w (.inr hw)⟩,
        fun ⟨hr', hp'⟩ u hu ↦ ?_⟩
      rcases hu with huR | huP
      · have hj := hr' (eR.symm ⟨u, huR⟩)
        have hval :
            σ ⟨(eR.symm ⟨u, huR⟩).1.val, (eR.symm ⟨u, huR⟩).1.isLt.trans i.isLt⟩ = u :=
          congrArg Subtype.val (eR.apply_symm_apply ⟨u, huR⟩)
        rwa [hval] at hj
      · exact hp' u huP
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd (heq.mp h1) h2
    · exact absurd (heq.mpr h3) h1
    · rfl
  refine ⟨fun hci x0 ↦ ?_, fun hcfg a r p ↦ ?_⟩
  · rw [hmap3, cylinderMarginal_toProbDist_eq_map_toReal, hmapAC, hmapBC]
    exact hci (x0 (σ i)) (fun j : R_i ↦ x0 (σ ⟨j.1.val, j.1.isLt.trans i.isLt⟩))
      (fun w : P_i ↦ x0 w.1)
  · let x0 : World val := fun u ↦
      if hu : u = σ i then hu ▸ a
      else if huP : u ∈ P_i then p ⟨u, huP⟩
      else if huR : u ∈ R then
        cast (congrArg val huR.choose_spec) (r (eR.symm ⟨u, huR⟩))
      else hne.some u
    have hx0_v : x0 (σ i) = a := by simp [x0]
    have hx0_p : (fun w : P_i ↦ x0 w.1) = p := funext fun w ↦ by
      have hne_v : w.1 ≠ σ i := fun h ↦ hv_not_P (h ▸ w.2)
      simp [x0, hne_v, w.2]; rfl
    have hx0_r : (fun j : R_i ↦ x0 (σ ⟨j.1.val, j.1.isLt.trans i.isLt⟩)) = r := funext fun j ↦ by
      have hne_v : σ ⟨j.1.val, j.1.isLt.trans i.isLt⟩ ≠ σ i :=
        fun h ↦ hv_not_R (h ▸ (eR j).2)
      have hnot_p : σ ⟨j.1.val, j.1.isLt.trans i.isLt⟩ ∉ P_i := j.2
      have hmR : σ ⟨j.1.val, j.1.isLt.trans i.isLt⟩ ∈ R := (eR j).2
      dsimp only [x0]
      simp only [hne_v, hnot_p, hmR, dite_false, dite_true]
      have hsymm : eR.symm ⟨σ ⟨j.1.val, j.1.isLt.trans i.isLt⟩, hmR⟩ = j := eR.symm_apply_apply j
      have hcast :
          ∀ (pf1 : (eR.symm ⟨σ ⟨j.1.val, j.1.isLt.trans i.isLt⟩, hmR⟩).1.val < Fintype.card V)
            (pf2 : val (σ ⟨(eR.symm ⟨σ ⟨j.1.val, j.1.isLt.trans i.isLt⟩, hmR⟩).1.val, pf1⟩) =
              val (σ ⟨j.1.val, j.1.isLt.trans i.isLt⟩)),
            cast pf2 (r (eR.symm ⟨σ ⟨j.1.val, j.1.isLt.trans i.isLt⟩, hmR⟩)) = r j := by
        rw [hsymm]; intro _ _; rfl
      exact hcast _ _
    have hspec := hcfg x0
    rw [hmap3, cylinderMarginal_toProbDist_eq_map_toReal, hmapAC, hmapBC,
      hx0_v, hx0_p, hx0_r] at hspec
    exact hspec

private lemma cylinderMarginal_bayesianJointDist_parent_step {V : Type u₁} [Fintype V]
    {val : V → Type u₂} [∀ v, Fintype (val v)] {D : Digraph V} (hD : D.IsAcyclic)
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, val w.1) → val v → ℝ}
    (hK : IsCondProbTableFamily D K) (v : V) (x : World val) :
    cylinderMarginal (bayesianJointDist D K) (insert v (D.inNeighborSet v)) x =
      K v (fun w ↦ x w.1) (x v) *
        cylinderMarginal (bayesianJointDist D K) (D.inNeighborSet v) x := by
  classical
  obtain ⟨σ, hσ⟩ := hD.exists_isTopologicalOrdering
  let k : Fin (Fintype.card V) := σ.symm v
  have hσk : σ k = v := σ.apply_symm_apply v
  let U : Finset V := Finset.univ.filter fun w ↦ σ.symm w < k
  have hU_set : (U : Set V) = {σ i | i < k} := by
    ext w; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, U, k]
    exact ⟨fun h ↦ ⟨σ.symm w, h, σ.apply_symm_apply w⟩,
      fun ⟨i, hi, heq⟩ ↦ by simpa [← heq] using hi⟩
  have hU_anc : D.IsAncestral (U : Set V) := hU_set ▸ hσ.isAncestral_prefix k
  have hPa_sub : D.inNeighborSet v ⊆ (U : Set V) := by
    rw [hU_set, ← hσk]; exact hσ.inNeighborSet_subset_prefix hD.isLoopless k
  have hv_not_U : v ∉ U := by
    simp only [U, k, Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false,
      not_false_eq_true]
  have hU1_anc : D.IsAncestral ((insert v U : Finset V) : Set V) := by
    rw [Finset.coe_insert, Digraph.isAncestral_iff]
    intro a b hab hb
    rcases Set.mem_insert_iff.mp hb with rfl | hbU
    · exact Or.inr (hPa_sub (Digraph.mem_inNeighborSet_iff.mpr hab))
    · exact Or.inr (hU_anc hab hbU)
  let R : Finset V := U.filter fun w ↦ w ∉ D.inNeighborSet v
  have hsum_split : ∀ (S : Set V) (hS_disj : Disjoint S (R : Set V)),
      cylinderMarginal (bayesianJointDist D K) S x =
        ∑ r : ∀ w : R, val w.1,
          cylinderMarginal (bayesianJointDist D K) (S ∪ (R : Set V))
            (fun w ↦ if hw : w ∈ R then r ⟨w, hw⟩ else x w) := by
    intro S hS_disj
    rw [cylinderMarginal_eq_sum]; simp_rw [cylinderMarginal_eq_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs with hyS
    · rw [Finset.sum_eq_single (fun w : R ↦ y w.1)]
      · split_ifs with hall
        · rfl
        · exfalso; apply hall; intro w hw
          rcases hw with hwS | hwR
          · have hw_not_R : w ∉ R := Set.disjoint_left.mp hS_disj hwS
            simp [hw_not_R, hyS w hwS]
          · have hwR' : w ∈ R := Finset.mem_coe.mp hwR
            simp only [hwR', dite_true]
      · intro r _ hrne
        split_ifs with hall
        · exfalso; apply hrne; ext ⟨w, hwR⟩
          have h := hall w (Set.mem_union_right S (Finset.mem_coe.mp hwR))
          simp only [hwR, dite_true] at h
          exact h.symm
        · rfl
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · refine (Finset.sum_eq_zero fun r _ ↦ ?_).symm
      split_ifs with hall
      · exfalso; apply hyS; intro w hwS
        have h := hall w (Set.mem_union_left _ hwS)
        have hw_not_R : w ∉ R := Set.disjoint_left.mp hS_disj hwS
        simp only [hw_not_R, dite_false] at h
        exact h
      · rfl
  have hPaR_eq : (D.inNeighborSet v ∪ (R : Set V)) = (U : Set V) := by
    ext w; simp only [Set.mem_union, Finset.mem_coe, Finset.mem_filter, R]
    exact ⟨fun h ↦ h.elim (fun hw ↦ hPa_sub hw) (fun hw ↦ hw.1),
      fun hwU ↦ by by_cases hwPa : w ∈ D.inNeighborSet v <;> simp [hwU, hwPa]⟩
  have hInsR_eq : ((insert v (D.inNeighborSet v)) ∪ (R : Set V)) =
      ((insert v U : Finset V) : Set V) := by
    rw [Set.insert_union, hPaR_eq, Finset.coe_insert]
  have hdisj1 : Disjoint (D.inNeighborSet v) (R : Set V) := by
    rw [Set.disjoint_left]; intro w hwPa hwR
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hwR)).2 hwPa
  have hdisj2 : Disjoint (insert v (D.inNeighborSet v)) (R : Set V) := by
    rw [Set.disjoint_insert_left]
    refine ⟨fun hvR ↦ hv_not_U (Finset.mem_filter.mp (Finset.mem_coe.mp hvR)).1, hdisj1⟩
  rw [hsum_split (insert v (D.inNeighborSet v)) hdisj2,
    hsum_split (D.inNeighborSet v) hdisj1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  let xr : World val := fun w ↦ if hw : w ∈ R then r ⟨w, hw⟩ else x w
  rw [hInsR_eq, hPaR_eq, cylinderMarginal_bayesianJointDist_finset_of_isAncestral hD hK hU1_anc xr,
    cylinderMarginal_bayesianJointDist_finset_of_isAncestral hD hK hU_anc xr,
    Finset.prod_insert hv_not_U]
  have hxr_v : xr v = x v := by
    dsimp only [xr]
    split_ifs with hvR
    · exact absurd (Finset.mem_filter.mp hvR).1 hv_not_U
    · rfl
  have hxr_pa : (fun w : D.inNeighborSet v ↦ xr w.1) = fun w : D.inNeighborSet v ↦ x w.1 := by
    funext (w : D.inNeighborSet v); dsimp only [xr]
    split_ifs with hwR
    · exact absurd w.2 (Finset.mem_filter.mp hwR).2
    · rfl
  rw [hxr_v, hxr_pa]

private lemma pmf_map_ulift_up_apply {α : Type u₂} (p : PMF α) (a : α) :
    (p.map ULift.up : PMF (ULift.{u₁} α)) ⟨a⟩ = p a := by
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro b hne
    simp [show (⟨a⟩ : ULift.{u₁} α) ≠ ⟨b⟩ from fun h ↦ hne (ULift.up.inj h).symm]

private lemma tsum_ite_mul_const {α : Type*} (p : α → Prop) [DecidablePred p]
    (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
    (∑' x : α, if p x then f x * c else 0) = (∑' x : α, if p x then f x else 0) * c := by
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun x ↦ ?_
  split_ifs <;> first | rfl | exact (zero_mul c).symm

private lemma edgeCondPMF_map_bnLiftWorld_cptEdge_apply {V : Type u₁}
    {val : V → Type u₂} [∀ v, Fintype (val v)] {D : Digraph V}
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, val w.1) → val v → ℝ}
    (hK : IsCondProbTableFamily D K) (ν : PMF (World val))
    (v : V) (u : ∀ w : D.inNeighborSet v, val w.1)
    (hu : (ν.map (bnLiftWorld D val)).map
      (worldCoord (bnVal D val) (Sum.inr v)) u ≠ 0) (a : val v) :
    edgeCondPMF (bnToUnweightedPDG D K hK).toPDGMultigraph
        (ν.map (bnLiftWorld D val)) (.cptEdge v) u hu ⟨a⟩ =
      ν.map (fun y ↦ (fun w : D.inNeighborSet v ↦ y w.1, y v)) (u, a) *
        (ν.map (fun y (w : D.inNeighborSet v) ↦ y w.1) u)⁻¹ := by
  classical
  let μ := ν.map (bnLiftWorld D val)
  let u' : bnVal D val (Sum.inr v) := u
  let a' : bnVal D val (Sum.inl v) := ⟨a⟩
  have hsrc : μ.map (worldCoord (bnVal D val) (Sum.inr v)) u' =
      ν.map (fun y (w : D.inNeighborSet v) ↦ y w.1) u := by
    dsimp only [μ, u']; rw [PMF.map_comp]; rfl
  have hjoint : μ.map (fun ω ↦ (ω (Sum.inr v), ω (Sum.inl v))) (u', a') =
      ν.map (fun y ↦ (fun w : D.inNeighborSet v ↦ y w.1, y v)) (u, a) := by
    dsimp only [μ]; rw [PMF.map_comp, PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun y ↦ ?_
    have heq : ((u', a') =
          (bnLiftWorld D val y (Sum.inr v), bnLiftWorld D val y (Sum.inl v))) ↔
        ((u, a) = (fun w : D.inNeighborSet v ↦ y w.1, y v)) :=
      ⟨fun h ↦ Prod.ext (Prod.mk.inj h).1 (ULift.up.inj (Prod.mk.inj h).2),
        fun h ↦ Prod.ext (Prod.mk.inj h).1 (congrArg ULift.up (Prod.mk.inj h).2)⟩
    dsimp only [Function.comp_apply]
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd (heq.mp h1) h2
    · exact absurd (heq.mpr h3) h1
    · rfl
  have hu' : μ.map (worldCoord (bnVal D val) (Sum.inr v)) u' ≠ 0 := hu
  have h1 : edgeCondPMF (bnToUnweightedPDG D K hK).toPDGMultigraph μ (.cptEdge v) u hu ⟨a⟩ =
      ((μ.fiberCond (worldCoord (bnVal D val) (Sum.inr v)) u' hu').map
        (worldCoord (bnVal D val) (Sum.inl v))) a' :=
    DFunLike.congr_fun
      (edgeCondPMF_def (bnToUnweightedPDG D K hK).toPDGMultigraph μ (.cptEdge v) u hu) ⟨a⟩
  refine h1.trans ?_
  rw [PMF.map_apply]
  simp_rw [PMF.fiberCond_apply, Set.indicator_apply, Set.mem_preimage,
    Set.mem_singleton_iff, worldCoord_apply]
  rw [tsum_ite_mul_const, ← hjoint, ← hsrc]
  rw [PMF.map_apply (fun ω : World (bnVal D val) ↦ (ω (Sum.inr v), ω (Sum.inl v))) μ (u', a')]
  congr 1
  refine tsum_congr fun ω ↦ ?_
  by_cases h1 : a' = ω (Sum.inl v) <;> by_cases h2 : ω (Sum.inr v) = u' <;>
    by_cases h3 : (u', a') = (ω (Sum.inr v), ω (Sum.inl v))
  all_goals first
    | exact absurd (Prod.ext h2.symm h1) h3
    | exact absurd (Prod.mk.inj h3).1.symm h2
    | exact absurd (Prod.mk.inj h3).2 h1
    | (split_ifs <;> first | contradiction | rfl)

private lemma cylinderMarginal_step_of_matchesEdgeCPD_cptEdge {V : Type u₁} [Fintype V]
    {val : V → Type u₂} [∀ v, Fintype (val v)] {D : Digraph V}
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, val w.1) → val v → ℝ}
    (hK : IsCondProbTableFamily D K) (ν : PMF (World val))
    (hmatch : ∀ v : V, MatchesEdgeCPD (bnToUnweightedPDG D K hK)
      (ν.map (bnLiftWorld D val)) (.cptEdge v))
    (v : V) (x0 : World val) :
    cylinderMarginal ν.toProbDist (insert v (D.inNeighborSet v)) x0 =
      K v (fun w ↦ x0 w.1) (x0 v) *
        cylinderMarginal ν.toProbDist (D.inNeighborSet v) x0 := by
  classical
  let _ := Pi.instFintype (α := V) (β := val)
  let μ := ν.map (bnLiftWorld D val)
  let u : ∀ w : D.inNeighborSet v, val w.1 := fun w ↦ x0 w.1
  by_cases hu : μ.map (worldCoord (bnVal D val) (Sum.inr v)) u = 0
  · have hpa0 : cylinderMarginal ν.toProbDist (D.inNeighborSet v) x0 = 0 := by
      rw [cylinderMarginal_toProbDist_eq_map_toReal]
      have hsrc : μ.map (worldCoord (bnVal D val) (Sum.inr v)) u =
          ν.map (fun y (w : D.inNeighborSet v) ↦ y w.1) u := by
        dsimp only [μ]; rw [PMF.map_comp]; rfl
      have hmap0 : ν.map (fun y (w : D.inNeighborSet v) ↦ y w.1) u = 0 := hsrc ▸ hu
      change (ν.map (fun y (w : D.inNeighborSet v) ↦ y w.1) u).toReal = 0
      rw [hmap0, ENNReal.toReal_zero]
    have hins0 : cylinderMarginal ν.toProbDist (insert v (D.inNeighborSet v)) x0 = 0 :=
      le_antisymm ((cylinderMarginal_mono_subset ν.isProbDist_toProbDist.nonneg
        (Set.subset_insert _ _) x0).trans_eq hpa0)
        (cylinderMarginal_nonneg ν.isProbDist_toProbDist.nonneg _ _)
    rw [hpa0, hins0, mul_zero]
  · have hm := DFunLike.congr_fun (matchesEdgeCPD_iff.mp (hmatch v) u hu) ⟨x0 v⟩
    rw [edgeCondPMF_map_bnLiftWorld_cptEdge_apply hK ν v u hu (x0 v),
      bnToUnweightedPDG_cpd_cptEdge] at hm
    change _ = (PMF.map ULift.up (hK v u).toPMF) ⟨x0 v⟩ at hm
    rw [pmf_map_ulift_up_apply, IsProbDist.toPMF_apply] at hm
    have hsrc : μ.map (worldCoord (bnVal D val) (Sum.inr v)) u =
        ν.map (fun y (w : D.inNeighborSet v) ↦ y w.1) u := by
      dsimp only [μ]; rw [PMF.map_comp]; rfl
    have hsrc' : ν.map (fun y (w : D.inNeighborSet v) ↦ y w.1) u ≠ 0 := hsrc ▸ hu
    have hsrc_ne_top : ν.map (fun y (w : D.inNeighborSet v) ↦ y w.1) u ≠ ⊤ :=
      (ν.map _).apply_ne_top u
    have hjoint_eq := congr_arg (· * ν.map (fun y (w : D.inNeighborSet v) ↦ y w.1) u) hm
    rw [mul_assoc, ENNReal.inv_mul_cancel hsrc' hsrc_ne_top, mul_one] at hjoint_eq
    have hreal := congr_arg ENNReal.toReal hjoint_eq
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hK.nonneg v u (x0 v))] at hreal
    have hpa_real : (ν.map (fun y (w : D.inNeighborSet v) ↦ y w.1) u).toReal =
        cylinderMarginal ν.toProbDist (D.inNeighborSet v) x0 := by
      rw [cylinderMarginal_toProbDist_eq_map_toReal]
    have hjoint_real :
        (ν.map (fun y ↦ (fun w : D.inNeighborSet v ↦ y w.1, y v)) (u, x0 v)).toReal =
        cylinderMarginal ν.toProbDist (insert v (D.inNeighborSet v)) x0 := by
      rw [cylinderMarginal_toProbDist_eq_map_toReal]
      congr 1; rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun y ↦ ?_
      have heq : ((u, x0 v) = (fun w : D.inNeighborSet v ↦ y w.1, y v)) ↔
          ((fun s : (insert v (D.inNeighborSet v) : Set V) ↦ x0 s.1) =
            fun s : (insert v (D.inNeighborSet v) : Set V) ↦ y s.1) := by
        simp only [Prod.mk.injEq, funext_iff, Subtype.forall, Set.mem_insert_iff,
          forall_eq_or_imp, u]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, fun z hz ↦ h1 z hz⟩,
          fun ⟨h1, h2⟩ ↦ ⟨fun z hz ↦ h2 z hz, h1⟩⟩
      by_cases h : (u, x0 v) = (fun w : D.inNeighborSet v ↦ y w.1, y v)
      · simp [h, heq.mp h]
      · simp [h, mt heq.mpr h]
    rwa [hjoint_real, hpa_real] at hreal

/-- First part of Theorem 4.1: the lifted Bayesian network
distribution `bnLiftPMF D K hD hK` has zero incompatibility in `bnToPDG D K hK beta hbeta`. -/
theorem bnToPDG_incompatibility_bnLiftPMF_eq_zero {V : Type u₁} [Fintype V] {val : V → Type u₂}
    [∀ v, Fintype (val v)] [∀ v, Nonempty (val v)] [Fintype (World val)]
    {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsAcyclic) {K : ∀ v : V, (∀ w : D.inNeighborSet v, val w.1) → val v → ℝ}
    (hK : IsCondProbTableFamily D K) (beta : BNEdge D → ℝ) (hbeta : ∀ e, 0 < beta e) :
    (bnToPDG D K hK beta hbeta).incompatibility (bnLiftPMF D K hD hK) = 0 := by
  classical
  rw [bnToPDG_incompatibility_eq_zero_iff, PDG.mem_setSemantics_iff]
  simp_rw [matchesEdgeCPD_iff]
  let ν := (isProbDist_bayesianJointDist hD hK).toPMF
  let μ := bnLiftPMF D K hD hK
  rintro (v | ⟨v, w⟩)
  · change ∀ (x : ∀ w : D.inNeighborSet v, val w.1)
        (hx : (PMF.map (worldCoord (bnVal D val) (Sum.inr v))
          (ν.map (bnLiftWorld D val))) x ≠ 0),
        edgeCondPMF (bnToUnweightedPDG D K hK).toPDGMultigraph
          (ν.map (bnLiftWorld D val)) (.cptEdge v) x hx =
          (bnToUnweightedPDG D K hK).cpd (.cptEdge v) x
    intro x hx
    ext ⟨a⟩
    have hsrc : (ν.map (bnLiftWorld D val)).map (worldCoord (bnVal D val) (Sum.inr v)) x =
        ν.map (fun y (w : D.inNeighborSet v) ↦ y w.1) x := by
      rw [PMF.map_comp]; rfl
    have hprob : IsProbDist (K v x) := hK v x
    have hrhs : (bnToUnweightedPDG D K hK).cpd (.cptEdge v) x ⟨a⟩ = ENNReal.ofReal (K v x a) :=
      calc (bnToUnweightedPDG D K hK).cpd (.cptEdge v) x ⟨a⟩
          = (hprob.toPMF.map ULift.up) ⟨a⟩ := rfl
        _ = hprob.toPMF a := pmf_map_ulift_up_apply hprob.toPMF a
        _ = ENNReal.ofReal (K v x a) := hprob.toPMF_apply a
    rw [edgeCondPMF_map_bnLiftWorld_cptEdge_apply hK ν v x hx a]
    refine Eq.trans ?_ hrhs.symm
    let x0 : World val := fun z ↦
      if hz : z = v then hz ▸ a
      else if hpa : z ∈ D.inNeighborSet v then x ⟨z, hpa⟩
      else (inferInstance : Nonempty (val z)).some
    have hx0_v : x0 v = a := by simp [x0]
    have hx0_pa : (fun w : D.inNeighborSet v ↦ x0 w.1) = x := funext fun w ↦ by
      have hne : w.1 ≠ v := hD.isLoopless.ne_of_adj (Digraph.mem_inNeighborSet_iff.mp w.2)
      dsimp only [x0]
      split_ifs with h1 h2
      · exact absurd h1 hne
      · rfl
      · exact absurd w.2 h2
    have hpa_real : (ν.map (fun y (w : D.inNeighborSet v) ↦ y w.1) x).toReal =
        cylinderMarginal (bayesianJointDist D K) (D.inNeighborSet v) x0 := by
      rw [← IsProbDist.toProbDist_toPMF (isProbDist_bayesianJointDist hD hK),
        cylinderMarginal_toProbDist_eq_map_toReal]
      dsimp only [ν]
      rw [hx0_pa]
    have hjoint_real :
        (ν.map (fun y ↦ (fun w : D.inNeighborSet v ↦ y w.1, y v)) (x, a)).toReal =
        cylinderMarginal (bayesianJointDist D K) (insert v (D.inNeighborSet v)) x0 := by
      rw [← IsProbDist.toProbDist_toPMF (isProbDist_bayesianJointDist hD hK),
        cylinderMarginal_toProbDist_eq_map_toReal]
      congr 1; rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun y ↦ ?_
      have heq : ((x, a) = (fun w : D.inNeighborSet v ↦ y w.1, y v)) ↔
          ((fun s : (insert v (D.inNeighborSet v) : Set V) ↦ x0 s.1) =
            fun s : (insert v (D.inNeighborSet v) : Set V) ↦ y s.1) := by
        simp only [Prod.mk.injEq, funext_iff, Subtype.forall, Set.mem_insert_iff,
          forall_eq_or_imp, hx0_v]
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, fun z hz ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨fun z hz ↦ ?_, h1⟩⟩
        · have hzx : x0 z = x ⟨z, hz⟩ := congr_fun hx0_pa ⟨z, hz⟩
          rw [hzx]; exact h1 z hz
        · have hzx : x0 z = x ⟨z, hz⟩ := congr_fun hx0_pa ⟨z, hz⟩
          rw [← hzx]; exact h2 z hz
      by_cases h : (x, a) = (fun w : D.inNeighborSet v ↦ y w.1, y v)
      · simp [ν, h, heq.mp h]
      · simp [h, mt heq.mpr h]
    have hstep := cylinderMarginal_bayesianJointDist_parent_step hD hK v x0
    rw [hx0_v, hx0_pa, ← hpa_real] at hstep
    have hsrc' : ν.map (fun y (w : D.inNeighborSet v) ↦ y w.1) x ≠ 0 := by rwa [← hsrc]
    have hsrc_ne_top : ν.map (fun y (w : D.inNeighborSet v) ↦ y w.1) x ≠ ⊤ :=
      (ν.map _).apply_ne_top x
    have hjoint_eq : ν.map (fun y ↦ (fun w : D.inNeighborSet v ↦ y w.1, y v)) (x, a) =
        ENNReal.ofReal (K v x a) * ν.map (fun y (w : D.inNeighborSet v) ↦ y w.1) x := by
      rw [← ENNReal.ofReal_toReal ((ν.map _).apply_ne_top (x, a)), hjoint_real, hstep,
        ENNReal.ofReal_mul (hK.nonneg v x a), ENNReal.ofReal_toReal hsrc_ne_top]
    rw [hjoint_eq, mul_assoc, ENNReal.mul_inv_cancel hsrc' hsrc_ne_top, mul_one]
  · change ∀ (x : ∀ w' : D.inNeighborSet v, val w'.1)
        (hx : (PMF.map (worldCoord (bnVal D val) (Sum.inr v)) μ) x ≠ 0),
        edgeCondPMF (bnToUnweightedPDG D K hK).toPDGMultigraph μ (.projEdge v w) x hx =
          (bnToUnweightedPDG D K hK).cpd (.projEdge v w) x
    intro x hx
    ext ⟨a⟩
    have hrhs : (bnToUnweightedPDG D K hK).cpd (.projEdge v w) x ⟨a⟩ =
        (PMF.pure (⟨x w⟩ : ULift.{u₁} (val w.1))) ⟨a⟩ := rfl
    let x' : bnVal D val (Sum.inr v) := x
    let a' : bnVal D val (Sum.inl w.1) := ⟨a⟩
    let xw' : bnVal D val (Sum.inl w.1) := ⟨x w⟩
    have hx' : μ.map (worldCoord (bnVal D val) (Sum.inr v)) x' ≠ 0 := hx
    have h1 :
        edgeCondPMF (bnToUnweightedPDG D K hK).toPDGMultigraph μ (.projEdge v w) x hx ⟨a⟩ =
          ((μ.fiberCond (worldCoord (bnVal D val) (Sum.inr v)) x' hx').map
            (worldCoord (bnVal D val) (Sum.inl w.1))) a' :=
      DFunLike.congr_fun
        (edgeCondPMF_def (bnToUnweightedPDG D K hK).toPDGMultigraph μ (.projEdge v w) x hx) ⟨a⟩
    refine h1.trans (Eq.trans ?_ hrhs.symm)
    rw [PMF.map_apply]
    simp_rw [PMF.fiberCond_apply, Set.indicator_apply, Set.mem_preimage,
      Set.mem_singleton_iff, worldCoord_apply]
    rw [tsum_ite_mul_const]
    have hsum : (∑' ω : World (bnVal D val),
        if a' = ω (Sum.inl w.1) then (if ω (Sum.inr v) = x' then μ ω else 0) else 0) =
        if a' = xw' then μ.map (worldCoord (bnVal D val) (Sum.inr v)) x' else 0 := by
      rw [PMF.map_apply]
      rw [show (if a' = xw' then ∑' ω : World (bnVal D val),
          if x' = worldCoord (bnVal D val) (Sum.inr v) ω then μ ω else 0 else 0) =
        ∑' ω : World (bnVal D val),
          if a' = xw' then (if x' = ω (Sum.inr v) then μ ω else 0) else 0 by
        by_cases ha : a' = xw' <;> simp [ha, worldCoord_apply]]
      refine tsum_congr fun ω ↦ ?_
      by_cases hμ0 : μ ω = 0
      · simp [hμ0]
      · have hproj := isBNProjective_map_bnLiftWorld D ν v w ω hμ0
        by_cases h2 : ω (Sum.inr v) = x'
        · have h2' : (ω (Sum.inr v) : ∀ w' : D.inNeighborSet v, val w'.1) = x := h2
          rw [h2'] at hproj
          have hup : ω (Sum.inl w.1) = xw' := ULift.ext hproj.symm
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h2 hn),
            ite_eq_left_iff.mpr (fun hn ↦ absurd h2.symm hn), hup]
        · have hl : (if ω (Sum.inr v) = x' then μ ω else 0) = 0 :=
            ite_eq_right_iff.mpr (fun hp ↦ absurd hp h2)
          have hr : (if x' = ω (Sum.inr v) then μ ω else 0) = 0 :=
            ite_eq_right_iff.mpr (fun hp ↦ absurd hp.symm h2)
          rw [hl, hr, ite_self, ite_self]
    rw [hsum]
    by_cases ha : a' = xw'
    · have ha' : a = x w := ULift.up.inj ha
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ha hn),
        ENNReal.mul_inv_cancel hx' ((μ.map _).apply_ne_top x')]
      simp [PMF.pure_apply, ha']
    · have ha' : a ≠ x w := fun h ↦ ha (congrArg ULift.up h)
      rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp ha), zero_mul]
      simp [PMF.pure_apply, ha']

private lemma condEntropyPMF_comp_equiv_left {Ω α α' β : Type*} [Fintype α] [Fintype α']
    [Fintype β] (e : α ≃ α') (μ : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    condEntropyPMF μ (e ∘ X) Y = condEntropyPMF μ X Y := by
  let _ : MeasurableSpace Ω := ⊤
  let _ : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace α := ⊤
  let _ : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace α' := ⊤
  let _ : MeasurableSingletonClass α' := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace β := ⊤
  let _ : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  let me : α ≃ᵐ α' := ⟨e, Measurable.of_discrete, Measurable.of_discrete⟩
  rw [condEntropyPMF_def, condEntropyPMF_def]
  exact condEntropyRVReal_comp_equiv_left me
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable

private lemma condEntropyPMF_comp_equiv_right {Ω α β β' : Type*} [Fintype α] [Fintype β]
    [Fintype β'] (e : β ≃ β') (μ : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    condEntropyPMF μ X (e ∘ Y) = condEntropyPMF μ X Y := by
  let _ : MeasurableSpace Ω := ⊤
  let _ : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace β := ⊤
  let _ : DiscreteMeasurableSpace β := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace β' := ⊤
  let _ : MeasurableSingletonClass β' := ⟨fun _ ↦ trivial⟩
  let me : β ≃ᵐ β' := ⟨e, Measurable.of_discrete, Measurable.of_discrete⟩
  rw [condEntropyPMF_def, condEntropyPMF_def]
  exact condEntropyRVReal_comp_equiv_right me
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable

private lemma condEntropyPMF_map {Ω Ω' α β : Type*} [Fintype α] [Fintype β]
    (f : Ω → Ω') (μ : PMF Ω) (X : Ω' → α) (Y : Ω' → β) :
    condEntropyPMF (μ.map f) X Y = condEntropyPMF μ (X ∘ f) (Y ∘ f) := by
  let _ : MeasurableSpace Ω := ⊤
  let _ : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace Ω' := ⊤
  let _ : DiscreteMeasurableSpace Ω' := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  rw [condEntropyPMF_def, condEntropyPMF_def, condEntropyRVReal_def, condEntropyRVReal_def,
    ← PMF.toMeasure_map (f := f) μ Measurable.of_discrete,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  rfl

private lemma condEntropyPMF_congr_fintype {Ω α β : Type*} {hα₁ hα₂ : Fintype α}
    {hβ₁ hβ₂ : Fintype β} (μ : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    @condEntropyPMF Ω α β hα₁ hβ₁ μ X Y = @condEntropyPMF Ω α β hα₂ hβ₂ μ X Y := by
  obtain rfl : hα₁ = hα₂ := Subsingleton.elim _ _
  obtain rfl : hβ₁ = hβ₂ := Subsingleton.elim _ _
  rfl

/-- Exact conditional mutual information decomposition of
`(bnToPDG D K hK beta hbeta).infoDeficiency` on any lifted distribution
`ν.map (bnLiftWorld D val)` along a topological ordering `σ` of `D`. -/
theorem bnToPDG_infoDeficiency_eq_sum_cmi {V : Type u₁} [Fintype V] [DecidableEq V]
    {val : V → Type u₂} [∀ v, Fintype (val v)] {D : Digraph V} [DecidableRel D.Adj]
    [Fintype (World (bnVal D val))] (hD : D.IsAcyclic)
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, val w.1) → val v → ℝ}
    (hK : IsCondProbTableFamily D K) (beta : BNEdge D → ℝ) (hbeta : ∀ e, 0 < beta e)
    {σ : Fin (Fintype.card V) ≃ V} (hσ : D.IsTopologicalOrdering σ) (ν : PMF (World val)) :
    (bnToPDG D K hK beta hbeta).infoDeficiency (ν.map (bnLiftWorld D val)) =
      ∑ i : Fin (Fintype.card V),
        condMutualInfoPMF ν (fun x ↦ x (σ i))
          (fun x (j : {j : Fin i.val // σ ⟨j.val, j.isLt.trans i.isLt⟩ ∉
            D.inNeighborSet (σ i)}) ↦ x (σ ⟨j.1.val, j.1.isLt.trans i.isLt⟩))
          (fun x (w : D.inNeighborSet (σ i)) ↦ x w.1) := by
  classical
  let _ := Pi.instFintype (α := V) (β := val)
  let M := bnToPDG D K hK beta hbeta
  let μ := ν.map (bnLiftWorld D val)
  have hworld : worldEntropy μ = pmfShannonEntropyReal ν := by
    rw [worldEntropy_apply]
    exact pmfShannonEntropyReal_map_of_injective ν (bnLiftWorld_injective D val)
  have hedge_cptEdge : ∀ v : V,
      edgeCondEntropy (bnToUnweightedPDG D K hK).toPDGMultigraph μ (.cptEdge v) =
        condEntropyPMF ν (fun x ↦ x v) (fun x (w : D.inNeighborSet v) ↦ x w.1) := fun v ↦ by
    change edgeCondEntropy (bnMultigraph D val) μ (.cptEdge v) = _
    rw [edgeCondEntropy_eq_condEntropyPMF]
    change condEntropyPMF μ (worldCoord (bnVal D val) (Sum.inl v))
        (worldCoord (bnVal D val) (Sum.inr v)) = _
    dsimp only [μ]
    rw [condEntropyPMF_map]
    let eUp : val v ≃ bnVal D val (Sum.inl v) := Equiv.ulift.symm
    have h1 : (worldCoord (bnVal D val) (Sum.inl v) ∘ bnLiftWorld D val) =
        eUp ∘ fun x ↦ x v := rfl
    have h2 : (worldCoord (bnVal D val) (Sum.inr v) ∘ bnLiftWorld D val) =
        fun x (w : D.inNeighborSet v) ↦ x w.1 := rfl
    rw [h1, h2]
    exact (condEntropyPMF_congr_fintype ν _ _).trans
      (condEntropyPMF_comp_equiv_left eUp ν (fun x ↦ x v)
        (fun x (w : D.inNeighborSet v) ↦ x w.1))
  have hedge_projEdge : ∀ (v : V) (w : D.inNeighborSet v),
      edgeCondEntropy (bnToUnweightedPDG D K hK).toPDGMultigraph μ (.projEdge v w) = 0 :=
    fun v w ↦ by
    change edgeCondEntropy (bnMultigraph D val) μ (.projEdge v w) = 0
    rw [edgeCondEntropy_eq_condEntropyPMF]
    change condEntropyPMF μ (worldCoord (bnVal D val) (Sum.inl w.1))
        (worldCoord (bnVal D val) (Sum.inr v)) = 0
    dsimp only [μ]
    rw [condEntropyPMF_map]
    let g : (∀ w' : D.inNeighborSet v, val w'.1) → bnVal D val (Sum.inl w.1) := fun u ↦ ⟨u w⟩
    have h1 : (worldCoord (bnVal D val) (Sum.inl w.1) ∘ bnLiftWorld D val) =
        g ∘ fun x (w' : D.inNeighborSet v) ↦ x w'.1 := rfl
    have h2 : (worldCoord (bnVal D val) (Sum.inr v) ∘ bnLiftWorld D val) =
        fun x (w' : D.inNeighborSet v) ↦ x w'.1 := rfl
    rw [h1, h2]
    exact (condEntropyPMF_congr_fintype ν _ _).trans
      (condEntropyPMF_comp_self ν g (fun x (w' : D.inNeighborSet v) ↦ x w'.1))
  let eσ : World val ≃ ∀ i : Fin (Fintype.card V), val (σ i) :=
    { toFun := fun x i ↦ x (σ i)
      invFun := fun y v ↦ cast (congrArg val (σ.apply_symm_apply v)) (y (σ.symm v))
      left_inv := fun x ↦ funext fun v ↦ eq_of_heq <|
        (cast_heq _ _).trans (congr_arg_heq x (σ.apply_symm_apply v))
      right_inv := fun y ↦ funext fun i ↦ eq_of_heq <|
        (cast_heq _ _).trans (congr_arg_heq y (σ.symm_apply_apply i)) }
  have hchain : pmfShannonEntropyReal ν = ∑ i : Fin (Fintype.card V),
      condEntropyPMF ν (fun x ↦ x (σ i))
        (fun x (j : Fin i.val) ↦ x (σ ⟨j.val, j.isLt.trans i.isLt⟩)) := by
    rw [← pmfShannonEntropyReal_map_of_injective ν eσ.injective, entropy_chain_rule_fin]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [condEntropyPMF_map]; rfl
  rw [PDG.infoDeficiency_of_alpha_eq_one M (bnToPDG_alpha D K hK beta hbeta),
    PDGMultigraph.infoDeficiency_apply,
    Fintype.sum_equiv (bnEdgeEquiv D) _ (fun x ↦ match x with
      | .inl v => edgeCondEntropy (bnToUnweightedPDG D K hK).toPDGMultigraph μ (.cptEdge v)
      | .inr ⟨v, w⟩ =>
          edgeCondEntropy (bnToUnweightedPDG D K hK).toPDGMultigraph μ (.projEdge v w))
      (fun e ↦ by cases e <;> rfl),
    Fintype.sum_sum_type, Fintype.sum_sigma]
  change ((∑ v : V, edgeCondEntropy (bnToUnweightedPDG D K hK).toPDGMultigraph μ (.cptEdge v)) +
      ∑ v : V, ∑ w : D.inNeighborSet v,
        edgeCondEntropy (bnToUnweightedPDG D K hK).toPDGMultigraph μ (.projEdge v w)) -
      worldEntropy μ = _
  simp only [hedge_cptEdge, hedge_projEdge, Finset.sum_const_zero, add_zero]
  rw [hworld, hchain, ← Equiv.sum_comp σ, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [condMutualInfoPMF_eq_cond_sub]
  congr 1
  let P_i := D.inNeighborSet (σ i)
  let R_i := {j : Fin i.val // σ ⟨j.val, j.isLt.trans i.isLt⟩ ∉ P_i}
  have hpa_lt : ∀ w : P_i, (σ.symm w.1).val < i.val := fun w ↦ by
    obtain ⟨j, hj, heq⟩ := hσ.inNeighborSet_subset_prefix hD.isLoopless i w.2
    have hidx : σ.symm w.1 = j := σ.symm_apply_eq.mpr heq.symm
    rw [hidx]; exact hj
  let e_split : (∀ j : Fin i.val, val (σ ⟨j.val, j.isLt.trans i.isLt⟩)) ≃
      (∀ j : R_i, val (σ ⟨j.1.val, j.1.isLt.trans i.isLt⟩)) × (∀ w : P_i, val w.1) :=
    { toFun := fun f ↦
        (fun j ↦ f j.1, fun w ↦ cast (by simp) (f ⟨(σ.symm w.1).val, hpa_lt w⟩))
      invFun := fun p j ↦
        if hj : σ ⟨j.val, j.isLt.trans i.isLt⟩ ∈ P_i then
          p.2 ⟨σ ⟨j.val, j.isLt.trans i.isLt⟩, hj⟩
        else p.1 ⟨j, hj⟩
      left_inv := fun f ↦ funext fun j ↦ by
        dsimp only; split_ifs with hj
        · have hidx : (⟨(σ.symm (σ ⟨j.val, j.isLt.trans i.isLt⟩)).val,
              hpa_lt ⟨σ ⟨j.val, j.isLt.trans i.isLt⟩, hj⟩⟩ : Fin i.val) = j := by ext; simp
          exact eq_of_heq ((cast_heq _ _).trans (congr_arg_heq f hidx))
        · rfl
      right_inv := fun ⟨g, h⟩ ↦ Prod.ext
        (funext fun ⟨j, hj⟩ ↦ by
          dsimp only; split_ifs with h'
          · exact absurd h' hj
          · rfl)
        (funext fun w ↦ by
          have hw : σ ⟨(σ.symm w.1).val, (hpa_lt w).trans i.isLt⟩ = w.1 :=
            σ.apply_symm_apply w.1
          dsimp only; split_ifs with hj
          · exact eq_of_heq ((cast_heq _ _).trans (congr_arg_heq h (Subtype.ext hw)))
          · exact absurd (hw.symm ▸ w.2) hj) }
  have hcomp :
      (e_split ∘ fun (x : World val) (j : Fin i.val) ↦ x (σ ⟨j.val, j.isLt.trans i.isLt⟩)) =
      fun x ↦ (fun j : R_i ↦ x (σ ⟨j.1.val, j.1.isLt.trans i.isLt⟩),
        fun w : P_i ↦ x w.1) := by
    funext (x : World val); refine Prod.ext rfl (funext fun w ↦ ?_)
    have hw : σ ⟨(σ.symm w.1).val, (hpa_lt w).trans i.isLt⟩ = w.1 := σ.apply_symm_apply w.1
    dsimp only [Function.comp_apply, e_split]
    exact eq_of_heq ((cast_heq _ _).trans (congr_arg_heq x hw))
  rw [← hcomp, condEntropyPMF_comp_equiv_right e_split]

/-- Second part of Theorem 4.1: `bnLiftPMF D K hD hK` has zero
information deficiency in `bnToPDG D K hK beta hbeta`. -/
theorem bnToPDG_infoDeficiency_bnLiftPMF_eq_zero {V : Type u₁} [Fintype V] {val : V → Type u₂}
    [∀ v, Fintype (val v)] [∀ v, Nonempty (val v)] [Fintype (World val)]
    {D : Digraph V} [DecidableRel D.Adj] [Fintype (World (bnVal D val))]
    (hD : D.IsAcyclic) {K : ∀ v : V, (∀ w : D.inNeighborSet v, val w.1) → val v → ℝ}
    (hK : IsCondProbTableFamily D K) (beta : BNEdge D → ℝ) (hbeta : ∀ e, 0 < beta e) :
    (bnToPDG D K hK beta hbeta).infoDeficiency (bnLiftPMF D K hD hK) = 0 := by
  classical
  obtain ⟨σ, hσ⟩ := hD.exists_isTopologicalOrdering
  let ν := (isProbDist_bayesianJointDist hD hK).toPMF
  rw [bnLiftPMF_def, bnToPDG_infoDeficiency_eq_sum_cmi hD hK beta hbeta hσ ν]
  have hGM :
      IsDirectedGlobalMarkov D (configCondIndep (isProbDist_bayesianJointDist hD hK)) :=
    HasBayesianFactorization.isDirectedGlobalMarkov
      (isProbDist_bayesianJointDist hD hK) hD ⟨K, hK, rfl⟩
  have hOM : IsOrderedMarkov D σ (configCondIndep (isProbDist_bayesianJointDist hD hK)) :=
    (hGM.isDirectedLocalMarkov hD).isOrderedMarkov hσ
      (isSemiGraphoid_configCondIndep (isProbDist_bayesianJointDist hD hK))
  have hdist_eq : ν.toProbDist = bayesianJointDist D K :=
    IsProbDist.toProbDist_toPMF (isProbDist_bayesianJointDist hD hK)
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [condMutualInfoPMF_eq_zero_iff,
    condIndepPMF_orderedPrefix_iff_configCondIndep ν hD i]
  simp only [hdist_eq]
  exact hOM i

/-- Third part of Theorem 4.1: for every distribution
`μ : PMF (World (bnVal D val))` compatible with the deterministic parent projections
(`IsBNProjective D μ`), `(bnToPDG D K hK beta hbeta).infoDeficiency μ ≥ 0`. -/
theorem bnToPDG_infoDeficiency_nonneg {V : Type u₁} [Fintype V] {val : V → Type u₂}
    [∀ v, Fintype (val v)] {D : Digraph V} [DecidableRel D.Adj]
    [Fintype (World (bnVal D val))] (hD : D.IsAcyclic)
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, val w.1) → val v → ℝ}
    (hK : IsCondProbTableFamily D K) (beta : BNEdge D → ℝ) (hbeta : ∀ e, 0 < beta e)
    (μ : PMF (World (bnVal D val))) (hproj : IsBNProjective D μ) :
    0 ≤ (bnToPDG D K hK beta hbeta).infoDeficiency μ := by
  classical
  obtain ⟨σ, hσ⟩ := hD.exists_isTopologicalOrdering
  let ν := μ.map (fun ω (v : V) ↦ (ω (Sum.inl v) : ULift.{u₁} (val v)).down)
  rw [← map_bnLiftWorld_eq_self_of_isBNProjective hproj,
    bnToPDG_infoDeficiency_eq_sum_cmi hD hK beta hbeta hσ ν]
  exact Finset.sum_nonneg fun i _ ↦ condMutualInfoPMF_nonneg ν _ _ _

/-- Fourth part of Theorem 4.1: for all `γ > 0` and all positive
reliability vectors `β > 0`, the optimal distribution set
$[\![\mathrm{PDG}(\mathcal{B}, \beta)]\!]_\gamma^*$ is the singleton `{bnLiftPMF D K hD hK}`. -/
theorem bnToPDG_optimalDists_eq_singleton {V : Type u₁} [Fintype V] {val : V → Type u₂}
    [∀ v, Fintype (val v)] [∀ v, Nonempty (val v)] [Fintype (World val)]
    {D : Digraph V} [DecidableRel D.Adj] [Fintype (World (bnVal D val))]
    (hD : D.IsAcyclic) {K : ∀ v : V, (∀ w : D.inNeighborSet v, val w.1) → val v → ℝ}
    (hK : IsCondProbTableFamily D K) (beta : BNEdge D → ℝ) (hbeta : ∀ e, 0 < beta e)
    {γ : ℝ} (hγ : 0 < γ) :
    (bnToPDG D K hK beta hbeta).optimalDists γ = {bnLiftPMF D K hD hK} := by
  classical
  let M := bnToPDG D K hK beta hbeta
  let μStar := bnLiftPMF D K hD hK
  have hscore_star : M.score γ μStar = 0 := by
    rw [PDG.score_apply, bnToPDG_incompatibility_bnLiftPMF_eq_zero,
      bnToPDG_infoDeficiency_bnLiftPMF_eq_zero]; simp
  have hscore_nonneg : ∀ μ : PMF (World (bnVal D val)), 0 ≤ M.score γ μ := by
    intro μ
    by_cases htop : M.incompatibility μ = ⊤
    · rw [PDG.score_apply, htop, EReal.top_add_coe]; exact le_top
    · have hproj := isBNProjective_of_incompatibility_ne_top hK hbeta htop
      have hidef := bnToPDG_infoDeficiency_nonneg hD hK beta hbeta μ hproj
      rw [PDG.score_apply]
      have hinc_nn : (0 : EReal) ≤ M.incompatibility μ := by
        rw [PDG.incompatibility_apply]; exact EReal.coe_ennreal_nonneg _
      have hγ_nn : (0 : EReal) ≤ ((γ * M.infoDeficiency μ : ℝ) : EReal) :=
        EReal.coe_nonneg.mpr (mul_nonneg hγ.le hidef)
      simpa using add_le_add hinc_nn hγ_nn
  refine Set.ext fun μ ↦ ?_
  simp only [PDG.mem_optimalDists_iff, Set.mem_singleton_iff]
  refine ⟨fun hopt ↦ ?_, fun h_eq ↦ by rw [h_eq, hscore_star]; exact hscore_nonneg⟩
  have hle0 : M.score γ μ ≤ 0 := hscore_star ▸ hopt μStar
  have hne_top : M.incompatibility μ ≠ ⊤ := fun htop ↦ by
    rw [PDG.score_apply, htop, EReal.top_add_coe] at hle0; simp at hle0
  have hproj := isBNProjective_of_incompatibility_ne_top hK hbeta hne_top
  have hidef_nn := bnToPDG_infoDeficiency_nonneg hD hK beta hbeta μ hproj
  have hinc_nn : (0 : EReal) ≤ M.incompatibility μ := by
    rw [PDG.incompatibility_apply]; exact EReal.coe_ennreal_nonneg _
  have hγ_nn : (0 : EReal) ≤ ((γ * M.infoDeficiency μ : ℝ) : EReal) :=
    EReal.coe_nonneg.mpr (mul_nonneg hγ.le hidef_nn)
  rw [PDG.score_apply] at hle0
  have hinc_zero : M.incompatibility μ = 0 :=
    le_antisymm (le_trans (le_add_of_nonneg_right hγ_nn) hle0) hinc_nn
  have hγ_zero : ((γ * M.infoDeficiency μ : ℝ) : EReal) = 0 :=
    le_antisymm (le_trans (le_add_of_nonneg_left hinc_nn) hle0) hγ_nn
  have hidef_zero : M.infoDeficiency μ = 0 := by
    have hmul0 : γ * M.infoDeficiency μ = 0 := by exact_mod_cast hγ_zero
    exact (mul_eq_zero.mp hmul0).resolve_left hγ.ne'
  let ν := μ.map (fun ω (v : V) ↦ (ω (Sum.inl v) : ULift.{u₁} (val v)).down)
  have hμ_eq : μ = ν.map (bnLiftWorld D val) :=
    (map_bnLiftWorld_eq_self_of_isBNProjective hproj).symm
  obtain ⟨σ, hσ⟩ := hD.exists_isTopologicalOrdering
  rw [hμ_eq, bnToPDG_infoDeficiency_eq_sum_cmi hD hK beta hbeta hσ ν,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ condMutualInfoPMF_nonneg _ _ _ _)] at hidef_zero
  have hOM : IsOrderedMarkov D σ (configCondIndep ν.isProbDist_toProbDist) := fun i ↦
    (condIndepPMF_orderedPrefix_iff_configCondIndep ν hD i).mp
      ((condMutualInfoPMF_eq_zero_iff _ _ _ _).mp (hidef_zero i (Finset.mem_univ i)))
  have hsem := (bnToPDG_incompatibility_eq_zero_iff hK hbeta μ).mp hinc_zero
  rw [PDG.mem_setSemantics_iff, hμ_eq] at hsem
  have hcpt_step :=
    cylinderMarginal_step_of_matchesEdgeCPD_cptEdge hK ν fun v ↦ hsem (.cptEdge v)
  let S : ℕ → Set V := fun m ↦ {w : V | ∃ i : Fin (Fintype.card V), (i : ℕ) < m ∧ σ i = w}
  have hpref : ∀ m ≤ Fintype.card V, ∀ x0 : World val,
      cylinderMarginal ν.toProbDist (S m) x0 =
        cylinderMarginal (bayesianJointDist D K) (S m) x0 := by
    intro m hm
    induction m with
    | zero =>
      intro x0
      have hS0 : S 0 = ∅ := by ext w; simp [S]
      rw [hS0, cylinderMarginal_empty, cylinderMarginal_empty,
        ν.isProbDist_toProbDist.sum_eq_one, (isProbDist_bayesianJointDist hD hK).sum_eq_one]
    | succ m ih =>
      intro x0
      let k : Fin (Fintype.card V) := ⟨m, hm⟩
      let v : V := σ k
      let Q : Set V := D.inNeighborSet v
      have hSm_eq : S m = {σ i | i < k} := by ext w; simp [S, k, Fin.lt_def]
      have hQ_sub : Q ⊆ S m := hSm_eq ▸ hσ.inNeighborSet_subset_prefix hD.isLoopless k
      have hS_succ : S (m + 1) = insert v (S m) := by
        ext w; simp only [S, Set.mem_ofPred_eq, Set.mem_insert_iff, v, k]
        refine ⟨fun ⟨i, hi, hw⟩ ↦ ?_, ?_⟩
        · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with heq | hlt
          exacts [Or.inl (hw.symm.trans (congrArg σ (Fin.ext heq))), Or.inr ⟨i, hlt, hw⟩]
        · rintro (rfl | ⟨i, hi, rfl⟩)
          exacts [⟨⟨m, hm⟩, Nat.lt_succ_self m, rfl⟩, ⟨i, Nat.lt_succ_of_lt hi, rfl⟩]
      by_cases hQ0 : cylinderMarginal ν.toProbDist Q x0 = 0
      · have hSm_zero : cylinderMarginal ν.toProbDist (S m) x0 = 0 :=
          le_antisymm
            ((cylinderMarginal_mono_subset ν.isProbDist_toProbDist.nonneg hQ_sub x0).trans_eq hQ0)
            (cylinderMarginal_nonneg ν.isProbDist_toProbDist.nonneg _ _)
        have hSm1_zero : cylinderMarginal ν.toProbDist (S (m + 1)) x0 = 0 :=
          le_antisymm ((cylinderMarginal_mono_subset ν.isProbDist_toProbDist.nonneg
            (hS_succ ▸ hQ_sub.trans (Set.subset_insert v (S m))) x0).trans_eq hQ0)
            (cylinderMarginal_nonneg ν.isProbDist_toProbDist.nonneg _ _)
        have hBay_Sm0 : cylinderMarginal (bayesianJointDist D K) (S m) x0 = 0 :=
          (ih (Nat.le_of_lt hm) x0).symm.trans hSm_zero
        have hBay_Sm10 : cylinderMarginal (bayesianJointDist D K) (S (m + 1)) x0 = 0 :=
          le_antisymm ((cylinderMarginal_mono_subset (isProbDist_bayesianJointDist hD hK).nonneg
            (hS_succ ▸ Set.subset_insert v (S m)) x0).trans_eq hBay_Sm0)
            (cylinderMarginal_nonneg (isProbDist_bayesianJointDist hD hK).nonneg _ _)
        rw [hSm1_zero, hBay_Sm10]
      · have hv_not_Sm : v ∉ S m := by
          rw [hSm_eq]; rintro ⟨i, hik, heq⟩; exact hik.ne (σ.injective heq)
        have hdisj : Disjoint ({v} : Set V) (S m \ Q) :=
          Set.disjoint_singleton_left.mpr fun hm_sdiff ↦ hv_not_Sm hm_sdiff.1
        have hCI := hOM k; rw [← hSm_eq] at hCI
        have hmarg := (configCondIndep_iff_cylinderMarginal_of_disjoint
          ν.isProbDist_toProbDist hdisj).mp hCI x0
        have hunion_BQ : (S m \ Q) ∪ Q = S m := Set.sdiff_union_of_subset hQ_sub
        have hunion_ABQ : ({v} : Set V) ∪ (S m \ Q) ∪ Q = S (m + 1) := by
          rw [Set.union_assoc, hunion_BQ, Set.singleton_union, hS_succ]
        rw [hunion_ABQ, Set.singleton_union, hunion_BQ] at hmarg
        have hkv := hcpt_step v x0
        have hmul : (cylinderMarginal ν.toProbDist (S (m + 1)) x0 -
            K v (fun w ↦ x0 w.1) (x0 v) * cylinderMarginal ν.toProbDist (S m) x0) *
            cylinderMarginal ν.toProbDist Q x0 = 0 := by
          calc (cylinderMarginal ν.toProbDist (S (m + 1)) x0 -
                K v (fun w ↦ x0 w.1) (x0 v) * cylinderMarginal ν.toProbDist (S m) x0) *
                cylinderMarginal ν.toProbDist Q x0
              = cylinderMarginal ν.toProbDist (S (m + 1)) x0 * cylinderMarginal ν.toProbDist Q x0 -
                (K v (fun w ↦ x0 w.1) (x0 v) * cylinderMarginal ν.toProbDist Q x0) *
                  cylinderMarginal ν.toProbDist (S m) x0 := by ring
            _ = 0 := by rw [hmarg, hkv]; ring
        have hν_step : cylinderMarginal ν.toProbDist (S (m + 1)) x0 =
            K v (fun w ↦ x0 w.1) (x0 v) * cylinderMarginal ν.toProbDist (S m) x0 :=
          sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hQ0)
        have hU_anc : D.IsAncestral (S m) := hSm_eq ▸ hσ.isAncestral_prefix k
        have hU1_anc : D.IsAncestral (S (m + 1)) := by
          rw [hS_succ, Digraph.isAncestral_iff]
          intro a b hab hb
          rcases Set.mem_insert_iff.mp hb with rfl | hbU
          · exact Or.inr (hQ_sub (Digraph.mem_inNeighborSet_iff.mpr hab))
          · exact Or.inr (hU_anc hab hbU)
        have hBay_step : cylinderMarginal (bayesianJointDist D K) (S (m + 1)) x0 =
            K v (fun w ↦ x0 w.1) (x0 v) * cylinderMarginal (bayesianJointDist D K) (S m) x0 := by
          rw [cylinderMarginal_bayesianJointDist_of_isAncestral hD hK hU1_anc x0,
            cylinderMarginal_bayesianJointDist_of_isAncestral hD hK hU_anc x0]
          let e_ins : (S (m + 1) : Type _) ≃ Option (S m : Type _) :=
            { toFun := fun z ↦
                if hz : z.1 = v then none
                else some ⟨z.1, (Set.mem_insert_iff.mp (hS_succ ▸ z.2)).resolve_left hz⟩
              invFun := fun
                | none => ⟨v, hS_succ ▸ Set.mem_insert v (S m)⟩
                | some z => ⟨z.1, hS_succ ▸ Set.mem_insert_of_mem v z.2⟩
              left_inv := fun z ↦ by
                dsimp only
                split_ifs with hz
                · exact Subtype.ext hz.symm
                · rfl
              right_inv := fun
                | none => by simp
                | some z => by
                  have hz : z.1 ≠ v := fun h ↦ hv_not_Sm (h ▸ z.2)
                  simp [hz] }
          rw [← Equiv.prod_comp e_ins.symm, Fintype.prod_option]; rfl
        rw [hν_step, hBay_step, ih (Nat.le_of_lt hm) x0]
  have hSn : S (Fintype.card V) = Set.univ := by
    ext w; simp only [S, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨σ.symm w, (σ.symm w).isLt, σ.apply_symm_apply w⟩
  have hν_eq : ν = (isProbDist_bayesianJointDist hD hK).toPMF := by
    rw [← ν.toPMF_toProbDist]
    congr 1; funext x0
    have htop := hpref (Fintype.card V) le_rfl x0
    rwa [hSn, cylinderMarginal_univ, cylinderMarginal_univ] at htop
  rw [hμ_eq, hν_eq, bnLiftPMF_def]

/-- Fifth part of Theorem 4.1: the small-`γ` limit set
$\lim_{\gamma \to 0^+} [\![\mathrm{PDG}(\mathcal{B}, \beta)]\!]_\gamma^*$ is also the singleton
`{bnLiftPMF D K hD hK}` for every positive reliability vector `β > 0`. -/
theorem bnToPDG_limitOptimalDists_eq_singleton {V : Type u₁} [Fintype V] {val : V → Type u₂}
    [∀ v, Fintype (val v)] [∀ v, Nonempty (val v)] [Fintype (World val)]
    {D : Digraph V} [DecidableRel D.Adj] [Fintype (World (bnVal D val))]
    (hD : D.IsAcyclic) {K : ∀ v : V, (∀ w : D.inNeighborSet v, val w.1) → val v → ℝ}
    (hK : IsCondProbTableFamily D K) (beta : BNEdge D → ℝ) (hbeta : ∀ e, 0 < beta e) :
    (bnToPDG D K hK beta hbeta).limitOptimalDists = {bnLiftPMF D K hD hK} := by
  classical
  let μStar := bnLiftPMF D K hD hK
  refine Set.ext fun μ ↦ ?_
  simp only [PDG.mem_limitOptimalDists_iff, mem_seqZeroLimit_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨γs, μs, hγs, _, hopt, htend⟩
    have hconst : ∀ i : ℕ, μs i = μStar := fun i ↦ by
      have hi := hopt i
      rw [bnToPDG_optimalDists_eq_singleton hD hK beta hbeta (hγs i).1,
        Set.mem_singleton_iff] at hi
      exact hi
    ext ω
    have h1 := tendstoPMF_iff.mp htend ω
    simp_rw [hconst] at h1
    have heq_real : (μStar ω).toReal = (μ ω).toReal :=
      tendsto_nhds_unique tendsto_const_nhds h1
    exact ((ENNReal.toReal_eq_toReal_iff' (μ.apply_ne_top ω) (μStar.apply_ne_top ω)).1
      heq_real.symm)
  · rintro rfl
    refine ⟨fun i : ℕ ↦ 1 / ((i : ℝ) + 1), fun _ ↦ μStar, fun i ↦ ⟨by positivity, ?_⟩,
      tendsto_one_div_add_atTop_nhds_zero_nat, fun i ↦ ?_,
      tendstoPMF_iff.mpr fun _ ↦ tendsto_const_nhds⟩
    · rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) i]
    · rw [bnToPDG_optimalDists_eq_singleton hD hK beta hbeta (by positivity)]
      exact Set.mem_singleton μStar

end Papers.arxiv_2012_10800

end
