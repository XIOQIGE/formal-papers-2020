module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Kučera, Ondřej Suchý, "Minimum
   Eccentricity Shortest Path Problem with Respect to Structural Parameters", arXiv:2008.07898,
   https://arxiv.org/abs/2008.07898, DOI: https://doi.org/10.1007/978-3-030-79987-8_31. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Papers.arxiv_2008_07898.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelComp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelIterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Multi-Tape Complexity Infrastructure for MESP (arXiv:2008.07898)

This module defines the machine-encodable MESP decision problem (`MESPInstance`, `encMESPInstance`,
`MESP`) on `Cslib.Complexity.Graph`, together with certified polynomial-time graph primitives
(BFS layers, exact distances, connectivity, shortest-path and eccentricity checking) and a general
iterative-deepening FPT witness-search combinator (`computableInFPTTime_firstWitness`) built on
`Turing.MultiTapeTM.computesTidily_iterateWhile`.
-/

public section

namespace Papers.arxiv_2008_07898

open SimpleGraph Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Encodable MESP Decision Problem -/

/-- A machine-encodable instance of the Minimum Eccentricity Shortest Path (MESP) problem: an
undirected graph `graph` and target eccentricity bound `target` (`main.tex:118–124`). -/
@[ext]
structure MESPInstance where
  /-- The input graph `G`. -/
  graph : Cslib.Complexity.Graph
  /-- The desired eccentricity upper bound `k`. -/
  target : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `MESPInstance`. -/
enc_structure encMESPInstance : MESPInstance where
  graph : encGraph,
  target : encNat

attribute [local fun_prop] encMESPInstance_graph_polyTime encMESPInstance_target_polyTime
  encMESPInstance_mk_polyTime

/-- The **MESP** decision problem (`main.tex:118–124`): connected graphs `G` admitting a shortest
path of eccentricity at most `k`. -/
def MESP : Set MESPInstance :=
  {x | x.graph.induced.Connected ∧ HasMESP x.graph.induced x.target}

/-- Unfolding `MESP` membership. -/
theorem mem_MESP_iff {x : MESPInstance} :
    x ∈ MESP ↔ x.graph.induced.Connected ∧ HasMESP x.graph.induced x.target := by
  rfl

/-! ### 2. Polynomial-Time BFS, Distance, and Connectivity -/

/-- One BFS layer expansion on declared vertices `vs` of `G`. -/
def bfsStep (G : Cslib.Complexity.Graph) (vs S : List ℕ) : List ℕ :=
  vs.filter fun v => decide (v ∈ S) || S.any fun u => G.adjBool u v

/-- Vertices of `G` reachable from `s` within `r` steps. -/
def bfsLayer (G : Cslib.Complexity.Graph) (s r : ℕ) : List ℕ :=
  (bfsStep G G.distinctVertices)^[r] [s]

private lemma bfsStep_sublist (G : Cslib.Complexity.Graph) (vs S : List ℕ) :
    (bfsStep G vs S).Sublist vs :=
  List.filter_sublist

/-- Exact distance characterization of `bfsLayer`: for declared vertices `s, v ∈ G.vertices`,
`v ∈ bfsLayer G s r` iff `G.induced.edist ⟨s, hs⟩ ⟨v, hv⟩ ≤ r`. -/
theorem mem_bfsLayer_iff {G : Cslib.Complexity.Graph} {s v : ℕ}
    (hs : s ∈ G.vertices) (hv : v ∈ G.vertices) (r : ℕ) :
    v ∈ bfsLayer G s r ↔ G.induced.edist ⟨s, hs⟩ ⟨v, hv⟩ ≤ (r : ℕ∞) := by
  induction r generalizing v with
  | zero =>
    simp only [bfsLayer, Function.iterate_zero, id_eq, List.mem_singleton, Nat.cast_zero,
      nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff, Subtype.mk.injEq]
    exact eq_comm
  | succ r ih =>
    rw [bfsLayer, Function.iterate_succ_apply', ← bfsLayer, bfsStep, List.mem_filter,
      Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
    have hv_mem : v ∈ G.distinctVertices := Graph.mem_distinctVertices.mpr hv
    simp only [hv_mem, true_and, Graph.adjBool_eq_true_iff]
    constructor
    · rintro (hmem | ⟨u, hu, huv⟩)
      · exact ((ih hv).mp hmem).trans (by exact_mod_cast Nat.le_succ r)
      · have huV : u ∈ G.vertices := by
          cases r with
          | zero =>
            simp only [bfsLayer, Function.iterate_zero, id_eq, List.mem_singleton] at hu
            exact hu ▸ hs
          | succ r' =>
            rw [bfsLayer, Function.iterate_succ_apply', bfsStep, List.mem_filter] at hu
            exact Graph.mem_distinctVertices.mp hu.1
        have hdu : G.induced.edist ⟨s, hs⟩ ⟨u, huV⟩ ≤ (r : ℕ∞) := (ih huV).mp hu
        have htri : G.induced.edist ⟨s, hs⟩ ⟨v, hv⟩ ≤
            G.induced.edist ⟨s, hs⟩ ⟨u, huV⟩ + G.induced.edist ⟨u, huV⟩ ⟨v, hv⟩ :=
          SimpleGraph.edist_triangle
        have hadj : G.induced.edist ⟨u, huV⟩ ⟨v, hv⟩ ≤ 1 := by
          rw [SimpleGraph.edist_le_one_iff_adj_or_eq]; exact Or.inl huv
        calc G.induced.edist ⟨s, hs⟩ ⟨v, hv⟩
            ≤ (r : ℕ∞) + 1 := htri.trans (add_le_add hdu hadj)
          _ = ((r + 1 : ℕ) : ℕ∞) := by push_cast; rfl
    · intro hle
      by_cases hr : G.induced.edist ⟨s, hs⟩ ⟨v, hv⟩ ≤ (r : ℕ∞)
      · exact Or.inl ((ih hv).mpr hr)
      · right
        have heq : G.induced.edist ⟨s, hs⟩ ⟨v, hv⟩ = ((r + 1 : ℕ) : ℕ∞) := by
          apply le_antisymm hle
          by_contra hlt; push Not at hlt
          have h1 : G.induced.edist ⟨s, hs⟩ ⟨v, hv⟩ ≤ (r : ℕ∞) := by
            cases hval : G.induced.edist ⟨s, hs⟩ ⟨v, hv⟩ with
            | top => rw [hval] at hle; simp at hle
            | coe m =>
              rw [hval] at hlt
              exact_mod_cast Nat.le_of_lt_succ (Nat.cast_lt.mp hlt)
          exact hr h1
        have hreach : G.induced.Reachable ⟨s, hs⟩ ⟨v, hv⟩ :=
          SimpleGraph.reachable_of_edist_ne_top (by rw [heq]; simp)
        obtain ⟨p, hp⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist hreach
        have hplen : p.length = r + 1 := by
          have := (SimpleGraph.Reachable.coe_dist_eq_edist hreach).symm
          rw [heq] at this
          have hcast := Nat.cast_injective (R := ℕ∞) this
          omega
        let q := p.reverse
        have hqlen : q.length = r + 1 := by simp [q, hplen]
        cases hq : q with
        | nil => simp [hq] at hqlen
        | @cons _ u _ hvu q' =>
          have hq'len : q'.length = r := by
            have := congrArg Walk.length hq; rw [hqlen] at this; simp at this; omega
          refine ⟨u.1, (ih u.2).mpr ?_, hvu.symm⟩
          rw [SimpleGraph.edist_comm]
          calc G.induced.edist u ⟨s, hs⟩ ≤ q'.length := SimpleGraph.edist_le q'
            _ = (r : ℕ∞) := by rw [hq'len]

private lemma mem_bfsLayer_mono {G : Cslib.Complexity.Graph} {s v : ℕ}
    (hs : s ∈ G.vertices) (hv : v ∈ G.vertices) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂)
    (hm : v ∈ bfsLayer G s r₁) : v ∈ bfsLayer G s r₂ := by
  rw [mem_bfsLayer_iff hs hv] at hm ⊢
  exact hm.trans (by exact_mod_cast h)

/-- Executable BFS distance from `s` to `v` in `G` (equals `G.induced.dist` when reachable and
`G.distinctVertices.length` when unreachable). -/
def distNat (G : Cslib.Complexity.Graph) (s v : ℕ) : ℕ :=
  (List.range G.distinctVertices.length).countP fun r => !decide (v ∈ bfsLayer G s r)

/-- Exact distance equality when `s` and `v` are reachable in `G.induced`. -/
theorem distNat_eq_dist {G : Cslib.Complexity.Graph} {s v : ℕ}
    (hs : s ∈ G.vertices) (hv : v ∈ G.vertices)
    (hreach : G.induced.Reachable ⟨s, hs⟩ ⟨v, hv⟩) :
    distNat G s v = G.induced.dist ⟨s, hs⟩ ⟨v, hv⟩ := by
  set n := G.distinctVertices.length
  set d := G.induced.dist ⟨s, hs⟩ ⟨v, hv⟩
  have hlt : d < n := by
    obtain ⟨p, hp⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist hreach
    have hp_path : p.IsPath := (isShortestPath_iff.mpr hp).isPath
    have hcard := hp_path.length_lt
    rw [Graph.card_vertexSubtype, ← Graph.length_distinctVertices] at hcard
    omega
  have hiff : ∀ r, (!decide (v ∈ bfsLayer G s r)) = true ↔ r < d := fun r => by
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, mem_bfsLayer_iff hs hv,
      ← SimpleGraph.Reachable.coe_dist_eq_edist hreach, Nat.cast_le]
    exact not_le
  have haux : ∀ m ≤ n, ((List.range m).filter fun r => !decide (v ∈ bfsLayer G s r)) =
      List.range (min m d) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.filter_append, ih (Nat.le_of_succ_le hm), List.filter_cons,
        List.filter_nil]
      by_cases hmd : m < d
      · have htr : (!decide (v ∈ bfsLayer G s m)) = true := (hiff m).mpr hmd
        rw [htr, ite_eq_left rfl, show min (m + 1) d = m + 1 by omega,
          show min m d = m by omega, List.range_succ]
      · have hfl : (!decide (v ∈ bfsLayer G s m)) = false :=
          Bool.eq_false_iff.mpr (fun h => hmd ((hiff m).mp h))
        rw [hfl, show min (m + 1) d = min m d by omega]; simp
  have hfilt : ((List.range n).filter fun r => !decide (v ∈ bfsLayer G s r)) = List.range d := by
    simpa [min_eq_right hlt.le] using haux n le_rfl
  rw [distNat, List.countP_eq_length_filter, hfilt, List.length_range]

/-- When `s` and `v` are unreachable in `G.induced`, `distNat G s v = G.distinctVertices.length`. -/
theorem distNat_eq_length_of_not_reachable {G : Cslib.Complexity.Graph} {s v : ℕ}
    (hs : s ∈ G.vertices) (hv : v ∈ G.vertices)
    (hnr : ¬G.induced.Reachable ⟨s, hs⟩ ⟨v, hv⟩) :
    distNat G s v = G.distinctVertices.length := by
  have hed : G.induced.edist ⟨s, hs⟩ ⟨v, hv⟩ = ⊤ :=
    SimpleGraph.edist_eq_top_of_not_reachable hnr
  rw [distNat, List.countP_eq_length_filter, List.filter_eq_self.mpr, List.length_range]
  intro r _
  simp [mem_bfsLayer_iff hs hv, hed]

/-- Executable connectivity test for `G.induced`. -/
def connectedBool (G : Cslib.Complexity.Graph) : Bool :=
  !G.distinctVertices.isEmpty &&
    G.distinctVertices.all fun v =>
      decide (v ∈ bfsLayer G (G.distinctVertices.headD 0) G.distinctVertices.length)

/-- Correctness of `connectedBool`. -/
theorem connectedBool_eq_true_iff (G : Cslib.Complexity.Graph) :
    connectedBool G = true ↔ G.induced.Connected := by
  unfold connectedBool
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hne, hall⟩
    have hhead : G.distinctVertices.headD 0 ∈ G.vertices := by
      cases h : G.distinctVertices with
      | nil => exact (hne h).elim
      | cons a l =>
        simp only [List.headD_cons]
        exact Graph.mem_distinctVertices.mp (h ▸ List.mem_cons_self)
    have : Nonempty {v // v ∈ G.vertices} := ⟨⟨_, hhead⟩⟩
    refine ⟨fun x y => ?_⟩
    have hrx : G.induced.Reachable ⟨_, hhead⟩ x :=
      SimpleGraph.reachable_of_edist_ne_top (by
        have hle := (mem_bfsLayer_iff hhead x.2 G.distinctVertices.length).mp
          (hall x.1 (Graph.mem_distinctVertices.mpr x.2))
        intro htop; rw [htop] at hle; simp at hle)
    have hry : G.induced.Reachable ⟨_, hhead⟩ y :=
      SimpleGraph.reachable_of_edist_ne_top (by
        have hle := (mem_bfsLayer_iff hhead y.2 G.distinctVertices.length).mp
          (hall y.1 (Graph.mem_distinctVertices.mpr y.2))
        intro htop; rw [htop] at hle; simp at hle)
    exact hrx.symm.trans hry
  · intro hConn
    obtain ⟨⟨v₀, hv₀⟩⟩ := hConn.nonempty
    have hne : G.distinctVertices ≠ [] := fun he => by
      have hm := Graph.mem_distinctVertices.mpr hv₀
      rw [he] at hm; exact List.not_mem_nil hm
    refine ⟨hne, fun v hv => ?_⟩
    have hhead : G.distinctVertices.headD 0 ∈ G.vertices := by
      cases h : G.distinctVertices with
      | nil => exact (hne h).elim
      | cons a l =>
        simp only [List.headD_cons]
        exact Graph.mem_distinctVertices.mp (h ▸ List.mem_cons_self)
    have hvV : v ∈ G.vertices := Graph.mem_distinctVertices.mp hv
    rw [mem_bfsLayer_iff hhead hvV,
      ← SimpleGraph.Reachable.coe_dist_eq_edist (hConn ⟨_, hhead⟩ ⟨v, hvV⟩)]
    have hd : G.induced.dist ⟨_, hhead⟩ ⟨v, hvV⟩ < G.distinctVertices.length := by
      obtain ⟨p, hp⟩ := SimpleGraph.Reachable.exists_walk_length_eq_dist (hConn ⟨_, hhead⟩ ⟨v, hvV⟩)
      have hp_path := (isShortestPath_iff.mpr hp).isPath
      have hcard := hp_path.length_lt
      rw [Graph.card_vertexSubtype, ← Graph.length_distinctVertices] at hcard
      omega
    exact_mod_cast hd.le

private lemma computableInPolyTime_bfsStep :
    ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List ℕ) × List ℕ => bfsStep q.1.1 q.1.2 q.2)
      (encPair (encPair encGraph (encList encNat)) (encList encNat)) (encList encNat) := by
  unfold bfsStep
  refine ComputableInPolyTime.filterWithInput (by fun_prop) ?_
  have h1 : ComputableInPolyTime
      (fun r : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ => decide (r.2 ∈ r.1.2))
      (encPair (encPair (encPair encGraph (encList encNat)) (encList encNat)) encNat) encBool :=
    ComputableInPolyTime.decide_mem (by fun_prop) (by fun_prop)
  have h2 : ComputableInPolyTime
      (fun r : ((Cslib.Complexity.Graph × List ℕ) × List ℕ) × ℕ =>
        r.1.2.any fun u => r.1.1.1.adjBool u r.2)
      (encPair (encPair (encPair encGraph (encList encNat)) (encList encNat)) encNat) encBool := by
    refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
    fun_prop
  exact ComputableInPolyTime.bool_or' h1 h2

/-- `bfsLayer` is computable in polynomial time (with `r` in unary). -/
@[fun_prop]
theorem computableInPolyTime_bfsLayer :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => bfsLayer p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encNat) encUnary) (encList encNat) := by
  unfold bfsLayer
  have hpar : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => (p.1.1, p.1.1.distinctVertices))
      (encPair (encPair encGraph encNat) encUnary) (encPair encGraph (encList encNat)) :=
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
      (Graph.computableInPolyTime_distinctVertices.comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have hinit : ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => [p.1.2])
      (encPair (encPair encGraph encNat) encUnary) (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp
      (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.const []))
  have hdv : ComputableInPolyTime
      (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => p.1.1.distinctVertices)
      (encPair (encPair encGraph encNat) encUnary) (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  refine ComputableInPolyTime.iterateWith (encPar := encPair encGraph (encList encNat))
    (encState := encList encNat) (step := fun par S => bfsStep par.1 par.2 S)
    hpar (ComputableInPolyTime.snd _ _) hinit computableInPolyTime_bfsStep
    (bound := fun p => (encPair (encPair encGraph encNat) encUnary p).length * 2 +
      (encList encNat p.1.1.distinctVertices).length + 2)
    (((PolyBounded.self.mul (.const 2)).add hdv.polyBounded_length).add (.const 2)) ?_
  intro p i _
  cases i with
  | zero =>
    simp only [Function.iterate_zero, id_eq, encList_cons, encList_nil, List.append_nil,
      length_frame]
    have h1 : (encNat p.1.2).length ≤ (encPair encGraph encNat p.1).length := by
      rw [length_encPair (p := p.1)]; omega
    have h2 : (encPair encGraph encNat p.1).length ≤
        (encPair (encPair encGraph encNat) encUnary p).length := by
      rw [length_encPair (p := p)]; omega
    omega
  | succ i =>
    rw [Function.iterate_succ_apply']
    dsimp only
    have hsub := length_encList_sublist encNat
      (bfsStep_sublist p.1.1 p.1.1.distinctVertices
        ((fun S => bfsStep p.1.1 p.1.1.distinctVertices S)^[i] [p.1.2]))
    omega

/-- `bfsLayer` composition rule for `fun_prop`. -/
@[fun_prop]
theorem computableInPolyTime_bfsLayer_comp {γ : Type} {enc : γ ↪ List Bool}
    {G : γ → Cslib.Complexity.Graph} {s r : γ → ℕ}
    (hG : ComputableInPolyTime G enc encGraph)
    (hs : ComputableInPolyTime s enc encNat)
    (hr : ComputableInPolyTime r enc encUnary) :
    ComputableInPolyTime (fun x => bfsLayer (G x) (s x) (r x)) enc (encList encNat) :=
  computableInPolyTime_bfsLayer.comp ((hG.prod hs).prod hr)

/-- `distNat` is computable in polynomial time (output in unary). -/
@[fun_prop]
theorem computableInPolyTime_distNat :
    ComputableInPolyTime (fun p : (Cslib.Complexity.Graph × ℕ) × ℕ => distNat p.1.1 p.1.2 p.2)
      (encPair (encPair encGraph encNat) encNat) encUnary := by
  unfold distNat
  refine ComputableInPolyTime.countPWithInput (by fun_prop) ?_
  have hmem : ComputableInPolyTime
      (fun q : ((Cslib.Complexity.Graph × ℕ) × ℕ) × ℕ =>
        decide (q.1.2 ∈ bfsLayer q.1.1.1 q.1.1.2 q.2))
      (encPair (encPair (encPair encGraph encNat) encNat) encUnary) encBool :=
    ComputableInPolyTime.decide_mem (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.bool_not.comp hmem

/-- `distNat` composition rule for `fun_prop`. -/
@[fun_prop]
theorem computableInPolyTime_distNat_comp {γ : Type} {enc : γ ↪ List Bool}
    {G : γ → Cslib.Complexity.Graph} {s v : γ → ℕ}
    (hG : ComputableInPolyTime G enc encGraph)
    (hs : ComputableInPolyTime s enc encNat)
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x => distNat (G x) (s x) (v x)) enc encUnary :=
  computableInPolyTime_distNat.comp ((hG.prod hs).prod hv)

/-- `connectedBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_connectedBool :
    ComputableInPolyTime connectedBool encGraph encBool := by
  unfold connectedBool
  have hne : ComputableInPolyTime (fun G : Cslib.Complexity.Graph => !G.distinctVertices.isEmpty)
      encGraph encBool := by fun_prop
  have hall : ComputableInPolyTime
      (fun G : Cslib.Complexity.Graph =>
        G.distinctVertices.all fun v =>
          decide (v ∈ bfsLayer G (G.distinctVertices.headD 0) G.distinctVertices.length))
      encGraph encBool := by
    refine ComputableInPolyTime.allWith (encP := encGraph) (encA := encNat)
      (test := fun p => decide (p.2 ∈ bfsLayer p.1 (p.1.distinctVertices.headD 0)
        p.1.distinctVertices.length)) ?_ ComputableInPolyTime.id' (by fun_prop)
    refine ComputableInPolyTime.decide_mem ?_ (by fun_prop)
    exact computableInPolyTime_bfsLayer_comp (by fun_prop)
      (ComputableInPolyTime.listHeadDWithInput (by fun_prop) (ComputableInPolyTime.const 0))
      (by fun_prop)
  exact ComputableInPolyTime.bool_and' hne hall

/-! ### 3. Polynomial-Time Shortest-Path and Eccentricity Verification -/

/-- Executable check that consecutive vertices of `p` are adjacent in `G`. -/
def isChainAdjBool (G : Cslib.Complexity.Graph) (p : List ℕ) : Bool :=
  (List.range (p.length - 1)).all fun i => G.adjBool (p.getD i 0) (p.getD (i + 1) 0)

/-- Correctness of `isChainAdjBool`. -/
theorem isChainAdjBool_eq_true_iff (G : Cslib.Complexity.Graph) (p : List ℕ) :
    isChainAdjBool G p = true ↔ p.IsChain G.toSimpleGraph.Adj := by
  unfold isChainAdjBool
  rw [List.all_eq_true, List.isChain_iff_getElem]
  constructor
  · intro h i hi
    have hlt : i < p.length - 1 := by omega
    have hi0 : i < p.length := by omega
    have hi1 : i + 1 < p.length := hi
    have hb := h i (List.mem_range.mpr hlt)
    rw [Graph.adjBool_eq_true_iff, List.getD_eq_getElem _ _ hi0,
      List.getD_eq_getElem _ _ hi1] at hb
    exact hb
  · intro h i hi
    rw [List.mem_range] at hi
    have hi0 : i < p.length := by omega
    have hi1 : i + 1 < p.length := by omega
    rw [Graph.adjBool_eq_true_iff, List.getD_eq_getElem _ _ hi0, List.getD_eq_getElem _ _ hi1]
    exact h i hi1

/-- Executable check that `p : List ℕ` is the support of a shortest path in `G.induced`. -/
def isShortestPathBool (G : Cslib.Complexity.Graph) (p : List ℕ) : Bool :=
  !p.isEmpty &&
    p.all (fun v => decide (v ∈ G.distinctVertices)) &&
    isChainAdjBool G p &&
    decide (p.length - 1 = distNat G (p.headD 0) (p.reverse.headD 0))

/-- Executable check that vertex list `p` has eccentricity at most `k` in `G.induced`. -/
def hasEccLeBool (G : Cslib.Complexity.Graph) (p : List ℕ) (k : ℕ) : Bool :=
  G.distinctVertices.all fun u => p.any fun v => decide (distNat G u v ≤ k)

/-- Combined executable check: `G.induced` is connected and `p` is a shortest path with
eccentricity at most `k`. -/
def isMESPPathBool (G : Cslib.Complexity.Graph) (k : ℕ) (p : List ℕ) : Bool :=
  connectedBool G && isShortestPathBool G p && hasEccLeBool G p k

/-- Correctness of `isShortestPathBool`. -/
theorem isShortestPathBool_eq_true_iff {G : Cslib.Complexity.Graph} {p : List ℕ}
    (hConn : G.induced.Connected) :
    isShortestPathBool G p = true ↔
      ∃ (u v : {x // x ∈ G.vertices}) (w : G.induced.Walk u v),
        IsShortestPath G.induced w ∧ w.support.map Subtype.val = p := by
  unfold isShortestPathBool
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, decide_eq_true_eq, isChainAdjBool_eq_true_iff]
  constructor
  · rintro ⟨⟨⟨hne, hmem⟩, hch⟩, hlen⟩
    have hV : ∀ x ∈ p, x ∈ G.vertices := fun x hx => Graph.mem_distinctVertices.mp (hmem x hx)
    have hLne : p.pmap (fun a ha => (⟨a, ha⟩ : {x // x ∈ G.vertices})) hV ≠ [] := by
      intro he; exact hne (List.pmap_eq_nil_iff.mp he)
    have hLch := List.isChain_pmap_of_isChain (S := G.induced.Adj)
      (f := fun a ha => (⟨a, ha⟩ : {x // x ∈ G.vertices})) (fun _ _ _ _ hab => hab) hch hV
    let w := Walk.ofSupport _ hLne hLch
    have hsup_map : w.support.map Subtype.val = p := by
      rw [Walk.support_ofSupport]
      suffices ∀ (l : List ℕ) (hl : ∀ x ∈ l, x ∈ G.vertices),
          (l.pmap (fun a ha => (⟨a, ha⟩ : {x // x ∈ G.vertices})) hl).map Subtype.val = l from
        this p hV
      intro l; induction l with
      | nil => intro _; rfl
      | cons a tl ih =>
        intro hl; simp only [List.pmap_cons, List.map_cons]
        exact congrArg (List.cons a) (ih fun x hx => hl x (List.mem_cons_of_mem a hx))
    have hw_len : w.length = p.length - 1 := by
      have hls := Walk.length_support w
      have hlm := congrArg List.length hsup_map
      rw [List.length_map] at hlm; omega
    have hu₀ : ((p.pmap (fun a ha => (⟨a, ha⟩ : {x // x ∈ G.vertices})) hV).head hLne).1 =
        p.headD 0 := by
      have h1 := congrArg (fun l => l.headD 0) hsup_map
      rw [walk_support_eq_cons w, List.map_cons, List.headD_cons] at h1
      exact h1
    have hv₀ : ((p.pmap (fun a ha => (⟨a, ha⟩ : {x // x ∈ G.vertices})) hV).getLast hLne).1 =
        p.reverse.headD 0 := by
      have hrev : w.support.reverse.map Subtype.val = p.reverse := by
        rw [List.map_reverse, hsup_map]
      have hne_rev : w.support.reverse ≠ [] := by simp [Walk.support_ne_nil]
      have hcons : w.support.reverse =
          w.support.reverse.head hne_rev :: w.support.reverse.tail :=
        (List.cons_head_tail hne_rev).symm
      have h1 := congrArg (fun l => l.headD 0) hrev
      rw [hcons, List.map_cons, List.headD_cons, List.head_reverse hne_rev,
        Walk.getLast_support w] at h1
      exact h1
    have hp_headV : p.headD 0 ∈ G.vertices := hu₀ ▸ ((p.pmap _ hV).head hLne).2
    have hp_lastV : p.reverse.headD 0 ∈ G.vertices := hv₀ ▸ ((p.pmap _ hV).getLast hLne).2
    refine ⟨_, _, w, ?_, hsup_map⟩
    rw [isShortestPath_iff, hw_len, hlen, distNat_eq_dist hp_headV hp_lastV (hConn _ _)]
    congr 1
    · exact Subtype.ext hu₀.symm
    · exact Subtype.ext hv₀.symm
  · rintro ⟨u, v, w, hw, rfl⟩
    refine ⟨⟨⟨?_, fun x hx => ?_⟩, ?_⟩, ?_⟩
    · intro he; exact Walk.support_ne_nil w (List.map_eq_nil_iff.mp he)
    · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      exact Graph.mem_distinctVertices.mpr y.2
    · exact List.isChain_map_of_isChain (S := G.toSimpleGraph.Adj) Subtype.val
        (fun _ _ hab => hab) w.isChain_adj_support
    · have hu : (w.support.map Subtype.val).headD 0 = u.1 := by
        rw [walk_support_eq_cons w, List.map_cons, List.headD_cons]
      have hv : (w.support.map Subtype.val).reverse.headD 0 = v.1 := by
        rw [← List.map_reverse]
        have hne : w.support.reverse ≠ [] := by simp [Walk.support_ne_nil]
        have hcons : w.support.reverse = w.support.reverse.head hne :: w.support.reverse.tail :=
          (List.cons_head_tail hne).symm
        rw [hcons, List.map_cons, List.headD_cons, List.head_reverse hne,
          Walk.getLast_support w]
      rw [List.length_map, Walk.length_support, hu, hv,
        distNat_eq_dist u.2 v.2 (hConn u v)]
      exact isShortestPath_iff.mp hw

/-- Correctness of `hasEccLeBool` on connected graphs. -/
theorem hasEccLeBool_eq_true_iff {G : Cslib.Complexity.Graph} {p : List ℕ} {k : ℕ}
    (hConn : G.induced.Connected) (hp : ∀ v ∈ p, v ∈ G.vertices) :
    hasEccLeBool G p k = true ↔
      HasEccentricityLe G.induced {x : {v // v ∈ G.vertices} | x.1 ∈ p} k := by
  rw [hasEccentricityLe_iff]; unfold hasEccLeBool
  simp only [List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  constructor
  · intro h u
    obtain ⟨v, hv, hle⟩ := h u.1 (Graph.mem_distinctVertices.mpr u.2)
    have hvV : v ∈ G.vertices := hp v hv
    refine ⟨⟨v, hvV⟩, hv, ?_⟩
    rw [← SimpleGraph.Reachable.coe_dist_eq_edist (hConn u ⟨v, hvV⟩)]
    rw [distNat_eq_dist u.2 hvV (hConn u ⟨v, hvV⟩)] at hle
    exact_mod_cast hle
  · intro h u hu
    have huV : u ∈ G.vertices := Graph.mem_distinctVertices.mp hu
    obtain ⟨v, hv, hle⟩ := h ⟨u, huV⟩
    refine ⟨v.1, hv, ?_⟩
    rw [distNat_eq_dist huV v.2 (hConn ⟨u, huV⟩ v)]
    rw [← SimpleGraph.Reachable.coe_dist_eq_edist (hConn ⟨u, huV⟩ v)] at hle
    exact_mod_cast hle

/-- Correctness of `isMESPPathBool`. -/
theorem isMESPPathBool_eq_true_iff {G : Cslib.Complexity.Graph} {k : ℕ} {p : List ℕ} :
    isMESPPathBool G k p = true ↔
      G.induced.Connected ∧
      ∃ (u v : {x // x ∈ G.vertices}) (w : G.induced.Walk u v),
        IsShortestPath G.induced w ∧ w.support.map Subtype.val = p ∧
        HasEccentricityLe G.induced {x | x ∈ w.support} k := by
  unfold isMESPPathBool
  simp only [Bool.and_eq_true, connectedBool_eq_true_iff]
  constructor
  · rintro ⟨⟨hConn, hsp⟩, hecc⟩
    obtain ⟨u, v, w, hw, hsup⟩ := (isShortestPathBool_eq_true_iff hConn).mp hsp
    have hp : ∀ x ∈ p, x ∈ G.vertices := fun x hx => by
      rw [← hsup] at hx; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact y.2
    have hecc' := (hasEccLeBool_eq_true_iff hConn hp).mp hecc
    have hset : {x : {y // y ∈ G.vertices} | x.1 ∈ p} = {x | x ∈ w.support} := by
      ext x; simp only [Set.mem_ofPred_eq, ← hsup, List.mem_map]
      exact ⟨fun ⟨y, hy, he⟩ => Subtype.ext he ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
    exact ⟨hConn, u, v, w, hw, hsup, hset ▸ hecc'⟩
  · rintro ⟨hConn, u, v, w, hw, hsup, hecc⟩
    have hsp := (isShortestPathBool_eq_true_iff hConn).mpr ⟨u, v, w, hw, hsup⟩
    have hp : ∀ x ∈ p, x ∈ G.vertices := fun x hx => by
      rw [← hsup] at hx; obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact y.2
    have hset : {x : {y // y ∈ G.vertices} | x.1 ∈ p} = {x | x ∈ w.support} := by
      ext x; simp only [Set.mem_ofPred_eq, ← hsup, List.mem_map]
      exact ⟨fun ⟨y, hy, he⟩ => Subtype.ext he ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
    exact ⟨⟨hConn, hsp⟩, (hasEccLeBool_eq_true_iff hConn hp).mpr (hset.symm ▸ hecc)⟩

/-- `isChainAdjBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isChainAdjBool :
    ComputableInPolyTime (fun q : Cslib.Complexity.Graph × List ℕ => isChainAdjBool q.1 q.2)
      (encPair encGraph (encList encNat)) encBool := by
  unfold isChainAdjBool
  refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
  have h0 : ComputableInPolyTime
      (fun r : (Cslib.Complexity.Graph × List ℕ) × ℕ => r.1.2.getD r.2 0)
      (encPair (encPair encGraph (encList encNat)) encUnary) encNat :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0
  have h1 : ComputableInPolyTime
      (fun r : (Cslib.Complexity.Graph × List ℕ) × ℕ => r.1.2.getD (r.2 + 1) 0)
      (encPair (encPair encGraph (encList encNat)) encUnary) encNat :=
    ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) 0
  exact Graph.computableInPolyTime_adjBool_comp (by fun_prop) h0 h1

/-- `isShortestPathBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isShortestPathBool :
    ComputableInPolyTime (fun q : Cslib.Complexity.Graph × List ℕ => isShortestPathBool q.1 q.2)
      (encPair encGraph (encList encNat)) encBool := by
  unfold isShortestPathBool
  have hne : ComputableInPolyTime (fun q : Cslib.Complexity.Graph × List ℕ => !q.2.isEmpty)
      (encPair encGraph (encList encNat)) encBool := by fun_prop
  have hall : ComputableInPolyTime
      (fun q : Cslib.Complexity.Graph × List ℕ =>
        q.2.all fun v => decide (v ∈ q.1.distinctVertices))
      (encPair encGraph (encList encNat)) encBool := by
    refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
    exact ComputableInPolyTime.decide_mem (by fun_prop) (by fun_prop)
  have hch : ComputableInPolyTime
      (fun q : Cslib.Complexity.Graph × List ℕ => isChainAdjBool q.1 q.2)
      (encPair encGraph (encList encNat)) encBool := computableInPolyTime_isChainAdjBool
  have hlen : ComputableInPolyTime
      (fun q : Cslib.Complexity.Graph × List ℕ =>
        decide (q.2.length - 1 = distNat q.1 (q.2.headD 0) (q.2.reverse.headD 0)))
      (encPair encGraph (encList encNat)) encBool := by
    have hhead : ComputableInPolyTime
        (fun q : Cslib.Complexity.Graph × List ℕ => q.2.headD 0)
        (encPair encGraph (encList encNat)) encNat :=
      ComputableInPolyTime.listHeadDWithInput (by fun_prop) (ComputableInPolyTime.const 0)
    have hlast : ComputableInPolyTime
        (fun q : Cslib.Complexity.Graph × List ℕ => q.2.reverse.headD 0)
        (encPair encGraph (encList encNat)) encNat :=
      ComputableInPolyTime.listHeadDWithInput (by fun_prop) (ComputableInPolyTime.const 0)
    have hdist : ComputableInPolyTime
        (fun q : Cslib.Complexity.Graph × List ℕ => distNat q.1 (q.2.headD 0) (q.2.reverse.headD 0))
        (encPair encGraph (encList encNat)) encUnary :=
      computableInPolyTime_distNat_comp (by fun_prop) hhead hlast
    have hl : ComputableInPolyTime
        (fun q : Cslib.Complexity.Graph × List ℕ => q.2.length - 1)
        (encPair encGraph (encList encNat)) encUnary := by fun_prop
    exact (ComputableInPolyTime.unary_beq hl hdist).of_enc_eq fun _ => by simp [beq_eq_decide]
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hne hall) hch) hlen

/-- `hasEccLeBool` is computable in polynomial time (with `k` in binary). -/
@[fun_prop]
theorem computableInPolyTime_hasEccLeBool :
    ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × List ℕ) × ℕ => hasEccLeBool q.1.1 q.1.2 q.2)
      (encPair (encPair encGraph (encList encNat)) encNat) encBool := by
  unfold hasEccLeBool
  refine ComputableInPolyTime.allWithInput (by fun_prop) ?_
  refine ComputableInPolyTime.anyWithInput (by fun_prop) ?_
  have hd : ComputableInPolyTime
      (fun r : (((Cslib.Complexity.Graph × List ℕ) × ℕ) × ℕ) × ℕ =>
        distNat r.1.1.1.1 r.1.2 r.2)
      (encPair (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encNat)
      encUnary :=
    computableInPolyTime_distNat_comp (by fun_prop) (by fun_prop) (by fun_prop)
  exact ComputableInPolyTime.binary_le' (ComputableInPolyTime.unary_to_binary.comp hd)
    (by fun_prop)

/-- `isMESPPathBool` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isMESPPathBool :
    ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × List ℕ => isMESPPathBool q.1.1 q.1.2 q.2)
      (encPair (encPair encGraph encNat) (encList encNat)) encBool := by
  unfold isMESPPathBool
  have h1 : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × List ℕ => connectedBool q.1.1)
      (encPair (encPair encGraph encNat) (encList encNat)) encBool :=
    computableInPolyTime_connectedBool.comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have h2 : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × List ℕ => isShortestPathBool q.1.1 q.2)
      (encPair (encPair encGraph encNat) (encList encNat)) encBool :=
    computableInPolyTime_isShortestPathBool.comp
      (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))
  have h3 : ComputableInPolyTime
      (fun q : (Cslib.Complexity.Graph × ℕ) × List ℕ => hasEccLeBool q.1.1 q.2 q.1.2)
      (encPair (encPair encGraph encNat) (encList encNat)) encBool :=
    computableInPolyTime_hasEccLeBool.comp
      ((((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _)).prod
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3

/-! ### 4. General Iterative-Deepening FPT Witness Search (`iterateWhile`) -/

section IncrementalFPT

/-- **Iterative-deepening FPT witness search** via `Turing.MultiTapeTM.computesTidily_iterateWhile`:
given a polynomial-time probe `probe : α × ℕ → Option β` and a parameter `κ : α → ℕ` such that every
input `a` admits a witness at some binary counter value `r ≤ R (κ a)`, the function returning the
first witness `(probe (a, r₀)).get` is computable in FPT time (`ComputableInFPTTime`) with
respect to `κ`. -/
theorem computableInFPTTime_firstWitness {α β : Type} [Inhabited α] [Inhabited β]
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {κ : α → ℕ}
    {probe : α × ℕ → Option β} {R : ℕ → ℕ}
    (hprobe : ComputableInPolyTime probe (encPair encA encNat) (encOption encB))
    (hex : ∀ a, ∃ r ≤ R (κ a), (probe (a, r)).isSome) :
    ∃ f : α → β,
      ComputableInFPTTime f encA encB κ ∧
      ∀ a, ∃ r ≤ R (κ a), probe (a, r) = some (f a) ∧ ∀ r' < r, probe (a, r') = none := by
  classical
  have hex' : ∀ a, ∃ r, (probe (a, r)).isSome := fun a =>
    let ⟨r, _, hr⟩ := hex a; ⟨r, hr⟩
  let r0 : α → ℕ := fun a => Nat.find (hex' a)
  have hr0_le (a : α) : r0 a ≤ R (κ a) := by
    obtain ⟨r, hrR, hr⟩ := hex a
    exact (Nat.find_min' (hex' a) hr).trans hrR
  have hr0_some (a : α) : (probe (a, r0 a)).isSome = true := Nat.find_spec (hex' a)
  have hr0_min (a : α) {r' : ℕ} (h : r' < r0 a) : probe (a, r') = none :=
    Option.not_isSome_iff_eq_none.mp (by simpa using Nat.find_min (hex' a) h)
  let f : α → β := fun a => (probe (a, r0 a)).get (hr0_some a)
  let State := (α × ℕ) × Option β
  let encS : State ↪ List Bool := encPair (encPair encA encNat) (encOption encB)
  let encO : Option State ↪ List Bool := encOption encS
  let step : Option State → Option State := fun o =>
    match o with
    | none => none
    | some ((a, r), some _) => none
    | some ((a, r), none) => some ((a, r + 1), probe (a, r))
  have hstep_poly : ComputableInPolyTime step encO encO := by
    let s0 : State := ((default, 0), none)
    have hget : ComputableInPolyTime (fun o : Option State => o.getD s0) encO encS :=
      ComputableInPolyTime.optionGetDWithInput
        (ComputableInPolyTime.id' (encIn := encO)) (ComputableInPolyTime.const s0)
    have hcond : ComputableInPolyTime
        (fun o : Option State => o.isSome && !(o.getD s0).2.isSome) encO encBool := by
      refine ComputableInPolyTime.bool_and'
        (ComputableInPolyTime.optionIsSome (ComputableInPolyTime.id' (encIn := encO)))
        (ComputableInPolyTime.bool_not.comp
          (ComputableInPolyTime.optionIsSome ((ComputableInPolyTime.snd _ _).comp hget)))
    have hbody : ComputableInPolyTime
        (fun o : Option State =>
          some (((o.getD s0).1.1, (o.getD s0).1.2 + 1), probe (o.getD s0).1))
        encO encO := by
      have ha : ComputableInPolyTime (fun o : Option State => (o.getD s0).1.1) encO encA :=
        (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hget)
      have hr : ComputableInPolyTime (fun o : Option State => (o.getD s0).1.2 + 1) encO encNat :=
        ComputableInPolyTime.binary_add'
          ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hget))
          (ComputableInPolyTime.const 1)
      have hp : ComputableInPolyTime (fun o : Option State => probe (o.getD s0).1)
          encO (encOption encB) :=
        hprobe.comp ((ComputableInPolyTime.fst _ _).comp hget)
      exact (ComputableInPolyTime.optionSome encS).comp ((ha.prod hr).prod hp)
    have hite := hcond.ite' hbody (ComputableInPolyTime.const none)
    refine hite.of_enc_eq fun o => ?_
    cases o with
    | none => simp [step]
    | some st =>
      rcases st with ⟨⟨a, r⟩, ob⟩
      cases ob <;> simp [step]
  have hinit_poly : ComputableInPolyTime (fun a : α => some (((a, 0), none) : State)) encA encO :=
    (ComputableInPolyTime.optionSome encS).comp
      ((ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 0)).prod
        (ComputableInPolyTime.const none))
  have hextract_poly : ComputableInPolyTime
      (fun o : Option State => (o.getD (((default, 0), none) : State)).2.getD default)
      encO encB :=
    ComputableInPolyTime.optionGetDWithInput
      ((ComputableInPolyTime.snd _ _).comp
        (ComputableInPolyTime.optionGetDWithInput
          (ComputableInPolyTime.id' (encIn := encO)) (ComputableInPolyTime.const _)))
      (ComputableInPolyTime.const default)
  -- Obtain tidy machines for `step`, `init`, `extract`.
  obtain ⟨cS, dS, hstep_deg⟩ := hstep_poly.exists_degree
  obtain ⟨cs, ⟨ks, Qs, _, tms, hms⟩, _⟩ := Internal.NormalForm.inO hstep_deg.inO
  obtain ⟨ci, di, hinit_deg⟩ := hinit_poly.exists_degree
  obtain ⟨c0, ⟨k0, Q0, _, tm0, hm0⟩, l0⟩ := Internal.NormalForm.inO hinit_deg.inO
  obtain ⟨ce, de, hext_deg⟩ := hextract_poly.exists_degree
  obtain ⟨c2, ⟨k2, Q2, _, tm2, hm2⟩, l2⟩ := Internal.NormalForm.inO hext_deg.inO
  obtain ⟨cp, dp, hprobe_len⟩ := hprobe.polyBounded_length.exists_le
  -- Trajectory of `step`:
  have htraj : ∀ (a : α) (n : ℕ), n ≤ r0 a →
      step^[n] (some ((a, 0), none)) = some ((a, n), none) := by
    intro a n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hn)]
      simp only [step, hr0_min a (r' := n) (by omega)]
  have htraj_last (a : α) :
      step^[r0 a + 1] (some ((a, 0), none)) = some ((a, r0 a + 1), probe (a, r0 a)) := by
    rw [Function.iterate_succ_apply', htraj a (r0 a) le_rfl]
  have htraj_stop (a : α) : step^[r0 a + 2] (some ((a, 0), none)) = none := by
    rw [Function.iterate_succ_apply', htraj_last a]
    cases h : probe (a, r0 a) with
    | none => exact absurd (by simp [h] : (probe (a, r0 a)).isSome = false) (by simp [hr0_some a])
    | some b => rfl
  -- Uniform length bound `L(κ a) * (|encA a| + 1)^(dp + 1)` on `w n` for `n ≤ r0 a + 1`:
  let gK : ℕ → ℕ := fun k => (R k + 1).size + 1
  have hlen_bound : ∀ (a : α) (n : ℕ), n ≤ r0 a + 1 →
      (encO (step^[n] (some ((a, 0), none)))).length ≤
        (6 * gK (κ a) + cp * (4 * gK (κ a)) ^ dp) * ((encA a).length + 1) ^ (dp + 1) := by
    intro a n hn
    have hnat_n : (encNat n).length ≤ gK (κ a) := by
      have hle : n ≤ R (κ a) + 1 := by have := hr0_le a; omega
      rw [encNat_apply, Nat.size_eq_bits_len]
      dsimp only [gK]
      exact (Nat.size_le_size hle).trans (Nat.le_succ _)
    have hpair_len : (encPair encA encNat (a, r0 a)).length + 1 ≤
        4 * gK (κ a) * ((encA a).length + 1) := by
      have hnat_r : (encNat (r0 a)).length ≤ gK (κ a) := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        dsimp only [gK]
        exact (Nat.size_le_size ((hr0_le a).trans (Nat.le_succ _))).trans (Nat.le_succ _)
      rw [length_encPair]
      have hgpos : 1 ≤ gK (κ a) := by dsimp [gK]; omega
      nlinarith
    have hP1 : 1 ≤ ((encA a).length + 1) ^ dp := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hP2 : (encA a).length + 1 ≤ ((encA a).length + 1) ^ (dp + 1) := by
      rw [pow_succ]; nlinarith
    have hP3 : ((encA a).length + 1) ^ dp ≤ ((encA a).length + 1) ^ (dp + 1) := by
      rw [pow_succ]; nlinarith
    have hgpos : 1 ≤ gK (κ a) := by dsimp [gK]; omega
    rcases Nat.lt_or_eq_of_le hn with hlt | rfl
    · rw [htraj a n (Nat.le_of_lt_succ hlt)]
      change (encOption (encPair (encPair encA encNat) (encOption encB))
        (some (((a, n), none) : (α × ℕ) × Option β))).length ≤ _
      rw [encOption_some, List.length_cons, length_encPair, length_encPair,
        encOption_none, List.length_nil]
      dsimp only
      have hlin : 2 * (2 * (encA a).length + 1 + (encNat n).length) + 1 + 0 + 1 ≤
          6 * gK (κ a) * ((encA a).length + 1) := by nlinarith
      have hlin2 : 6 * gK (κ a) * ((encA a).length + 1) ≤
          6 * gK (κ a) * ((encA a).length + 1) ^ (dp + 1) := Nat.mul_le_mul_left _ hP2
      have hnonneg : 0 ≤ cp * (4 * gK (κ a)) ^ dp * ((encA a).length + 1) ^ (dp + 1) :=
        Nat.zero_le _
      rw [add_mul]
      omega
    · rw [htraj_last a]
      change (encOption (encPair (encPair encA encNat) (encOption encB))
        (some (((a, r0 a + 1), probe (a, r0 a)) : (α × ℕ) × Option β))).length ≤ _
      rw [encOption_some, List.length_cons, length_encPair, length_encPair]
      dsimp only
      have hpr := (hprobe_len (a, r0 a)).trans
        (Nat.mul_le_mul_left cp (Nat.pow_le_pow_left hpair_len dp))
      rw [Nat.mul_pow, ← mul_assoc] at hpr
      have hpr' : (encOption encB (probe (a, r0 a))).length ≤
          cp * (4 * gK (κ a)) ^ dp * ((encA a).length + 1) ^ (dp + 1) :=
        hpr.trans (Nat.mul_le_mul_left _ hP3)
      have hlin : 2 * (2 * (encA a).length + 1 + (encNat (r0 a + 1)).length) + 1 + 1 ≤
          6 * gK (κ a) * ((encA a).length + 1) := by nlinarith
      have hlin2 : 6 * gK (κ a) * ((encA a).length + 1) ≤
          6 * gK (κ a) * ((encA a).length + 1) ^ (dp + 1) := Nat.mul_le_mul_left _ hP2
      rw [add_mul]
      omega
  -- Now compose `tm0`, `tms.iterateWhile true`, and `tm2`!
  let L : α → ℕ := fun a =>
    (6 * gK (κ a) + cp * (4 * gK (κ a)) ^ dp) * ((encA a).length + 1) ^ (dp + 1)
  let tRound : α → ℕ := fun a => cs * ((L a + 1) ^ cS + 1)
  let sRound : α → ℕ := fun a => cs * ((L a + 1) ^ cS + 1)
  let tmFull := (tm2.comp ((tms.iterateWhile true).comp tm0 true) true)
  let kComp1 := max k0 (ks + 1 + 2)
  let kComp2 := max (kComp1 + 2) k2
  have hcomp : ∀ a : α, tmFull.ComputesTidilyInTimeAndSpace (encA a) (encB (f a))
      ((c0 * (((encA a).length + 1) ^ ci + 1) +
        ((r0 a + 2) * (tRound a + 10 * L a + 24) + 8 * L a + 17) +
        4 * L a + 9) +
        c2 * ((L a + 1) ^ ce + 1) + 4 * L a + 9)
      ((c0 * (((encA a).length + 1) ^ ci + 1) +
        (2 * (ks + 3) * (sRound a + 10 * L a + 6 * ks + 44) + 5 * L a + 4 * ks + 26) +
        5 * L a + (6 * kComp1 + 20)) +
        c2 * ((L a + 1) ^ ce + 1) + 5 * L a + (6 * kComp2 + 20)) := by
    intro a
    have hit := computesTidily_iterateWhile (tm := tms)
      (w := fun n => encO (step^[n] (some ((a, 0), none))))
      (r := r0 a + 1) (t := tRound a) (s := sRound a) (l := L a)
      (fun n hn => by
        rw [Function.iterate_succ_apply']
        exact (hms _).mono
          (Nat.mul_le_mul_left cs (Nat.add_le_add_right
            (Nat.pow_le_pow_left (Nat.add_le_add_right (hlen_bound a n hn) 1) cS) 1))
          (Nat.mul_le_mul_left cs (Nat.add_le_add_right
            (Nat.pow_le_pow_left (Nat.add_le_add_right (hlen_bound a n hn) 1) cS) 1)))
      (fun n hn => hlen_bound a n hn)
      (fun n hn => by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hlt | rfl
        · rw [htraj a (n + 1) (Nat.succ_le_of_lt hlt)]; simp [encO]
        · rw [htraj_last a]; simp [encO])
      (by rw [htraj_stop a]; rfl)
      true
    have h01 := (hm0 a).comp hit true
    have h012 := h01.comp (hm2 (step^[r0 a + 1] (some ((a, 0), none)))) true
    have hout : encB (f a) =
        encB ((step^[r0 a + 1] (some ((a, 0), none))).getD (((default, 0), none) : State)
          |>.2.getD default) := by
      rw [htraj_last a]
      simp only [Option.getD_some, f]
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hr0_some a)
      simp [hb]
    rw [hout]
    have hlen_init : (encO (some ((a, 0), none))).length ≤ L a := hlen_bound a 0 (Nat.zero_le _)
    have hlen_last : (encO (step^[r0 a + 1] (some ((a, 0), none)))).length ≤ L a :=
      hlen_bound a (r0 a + 1) le_rfl
    refine h012.mono ?_ ?_
    · have h1 := Nat.pow_le_pow_left (Nat.add_le_add_right hlen_last 1) ce
      have h2 := Nat.mul_le_mul_left c2 (Nat.add_le_add_right h1 1)
      have hr : r0 a + 1 + 1 = r0 a + 2 := by omega
      rw [hr]
      omega
    · have h1 := Nat.pow_le_pow_left (Nat.add_le_add_right hlen_last 1) ce
      have h2 := Nat.mul_le_mul_left c2 (Nat.add_le_add_right h1 1)
      omega
  -- Bound the entire expression by `F (κ a) * (|encA a| + 1) ^ E`!
  let E : ℕ := ci + (dp + 1) * (cS + ce + 1) + 2
  let M : ℕ → ℕ := fun k => 6 * gK k + cp * (4 * gK k) ^ dp + 1
  let F : ℕ → ℕ := fun k =>
    c0 * 2 + (R k + 2) * (cs * (M k ^ cS + 1) + 10 * M k + 24) + 8 * M k + 17 +
    4 * M k + 9 + c2 * (M k ^ ce + 1) + 4 * M k + 9 +
    2 * (ks + 3) * (cs * (M k ^ cS + 1) + 10 * M k + 6 * ks + 44) + 5 * M k + 4 * ks + 26 +
    5 * M k + (6 * kComp1 + 20) + 5 * M k + (6 * kComp2 + 20)
  have hF_time : ∀ a : α,
      ((c0 * (((encA a).length + 1) ^ ci + 1) +
        ((r0 a + 2) * (tRound a + 10 * L a + 24) + 8 * L a + 17) +
        4 * L a + 9) +
        c2 * ((L a + 1) ^ ce + 1) + 4 * L a + 9) ≤
        F (κ a) * ((encA a).length + 1) ^ E := by
    intro a
    set P := (encA a).length + 1
    have hPpos : 1 ≤ P := Nat.succ_pos _
    have hPE : ∀ e ≤ E, P ^ e ≤ P ^ E := fun e he => Nat.pow_le_pow_right hPpos he
    have hL_le : L a + 1 ≤ M (κ a) * P ^ (dp + 1) := by
      have hmul : M (κ a) * P ^ (dp + 1) = L a + P ^ (dp + 1) := by dsimp [L, M]; ring
      have h1 : 1 ≤ P ^ (dp + 1) := Nat.one_le_pow _ _ hPpos
      omega
    have hL_pow : ∀ e, (L a + 1) ^ e ≤ M (κ a) ^ e * P ^ ((dp + 1) * e) := fun e => by
      calc (L a + 1) ^ e ≤ (M (κ a) * P ^ (dp + 1)) ^ e := Nat.pow_le_pow_left hL_le e
        _ = M (κ a) ^ e * P ^ ((dp + 1) * e) := by rw [Nat.mul_pow, Nat.pow_mul]
    have h1 : c0 * (P ^ ci + 1) ≤ (c0 * 2) * P ^ E := by
      have := hPE ci (by dsimp [E]; omega)
      have := Nat.one_le_pow E P hPpos
      nlinarith
    have hL1 : L a + 1 ≤ M (κ a) * P ^ E :=
      hL_le.trans (Nat.mul_le_mul_left _ (hPE (dp + 1) (by dsimp [E]; nlinarith)))
    have hL2 : (L a + 1) ^ cS + 1 ≤ (M (κ a) ^ cS + 1) * P ^ E := by
      have := (hL_pow cS).trans
        (Nat.mul_le_mul_left _ (hPE ((dp + 1) * cS) (by dsimp [E]; nlinarith)))
      have := Nat.one_le_pow E P hPpos
      nlinarith
    have hL3 : (L a + 1) ^ ce + 1 ≤ (M (κ a) ^ ce + 1) * P ^ E := by
      have := (hL_pow ce).trans
        (Nat.mul_le_mul_left _ (hPE ((dp + 1) * ce) (by dsimp [E]; nlinarith)))
      have := Nat.one_le_pow E P hPpos
      nlinarith
    have hPE1 : 1 ≤ P ^ E := Nat.one_le_pow E P hPpos
    have hr0_a := hr0_le a
    have htR : tRound a + 10 * L a + 24 ≤
      (cs * (M (κ a) ^ cS + 1) + 10 * M (κ a) + 24) * P ^ E := by
      dsimp only [tRound]
      nlinarith
    have hloop : (r0 a + 2) * (tRound a + 10 * L a + 24) ≤
        ((R (κ a) + 2) * (cs * (M (κ a) ^ cS + 1) + 10 * M (κ a) + 24)) * P ^ E := by
      calc (r0 a + 2) * (tRound a + 10 * L a + 24)
          ≤ (R (κ a) + 2) * ((cs * (M (κ a) ^ cS + 1) + 10 * M (κ a) + 24) * P ^ E) :=
            Nat.mul_le_mul (by omega) htR
        _ = _ := by ring
    have hc2 : c2 * ((L a + 1) ^ ce + 1) ≤ (c2 * (M (κ a) ^ ce + 1)) * P ^ E := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left c2 hL3
    have h8L : 8 * L a ≤ (8 * M (κ a)) * P ^ E := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 8 (by omega)
    have h4L : 4 * L a ≤ (4 * M (κ a)) * P ^ E := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 4 (by omega)
    have h17 : 17 ≤ 17 * P ^ E := Nat.le_mul_of_pos_right _ hPE1
    have h9 : 9 ≤ 9 * P ^ E := Nat.le_mul_of_pos_right _ hPE1
    have hF_split : (c0 * 2 + (R (κ a) + 2) * (cs * (M (κ a) ^ cS + 1) + 10 * M (κ a) + 24) +
        8 * M (κ a) + 17 + 4 * M (κ a) + 9 + c2 * (M (κ a) ^ ce + 1) + 4 * M (κ a) + 9) * P ^ E =
        (c0 * 2) * P ^ E +
        ((R (κ a) + 2) * (cs * (M (κ a) ^ cS + 1) + 10 * M (κ a) + 24)) * P ^ E +
        (8 * M (κ a)) * P ^ E + 17 * P ^ E + (4 * M (κ a)) * P ^ E + 9 * P ^ E +
        (c2 * (M (κ a) ^ ce + 1)) * P ^ E + (4 * M (κ a)) * P ^ E + 9 * P ^ E := by ring
    have hF_le : (c0 * 2 + (R (κ a) + 2) * (cs * (M (κ a) ^ cS + 1) + 10 * M (κ a) + 24) +
        8 * M (κ a) + 17 + 4 * M (κ a) + 9 + c2 * (M (κ a) ^ ce + 1) + 4 * M (κ a) + 9) * P ^ E ≤
        F (κ a) * P ^ E :=
      Nat.mul_le_mul_right (P ^ E) (by dsimp only [F]; omega)
    change _ ≤ F (κ a) * P ^ E
    omega
  have hcomp' : ComputableInTimeAndSpace f encA encB
      (fun a => F (κ a) * ((encA a).length + 1) ^ E)
      (fun a => F (κ a) * ((encA a).length + 1) ^ E) := by
    refine ⟨_, _, inferInstance, tmFull,
      fun a => ((hcomp a).mono (hF_time a) ?_).computesInTimeAndSpace⟩
    set P := (encA a).length + 1
    have hPpos : 1 ≤ P := Nat.succ_pos _
    have hPE : ∀ e ≤ E, P ^ e ≤ P ^ E := fun e he => Nat.pow_le_pow_right hPpos he
    have hL_le : L a + 1 ≤ M (κ a) * P ^ (dp + 1) := by
      have hmul : M (κ a) * P ^ (dp + 1) = L a + P ^ (dp + 1) := by dsimp [L, M]; ring
      have h1 : 1 ≤ P ^ (dp + 1) := Nat.one_le_pow _ _ hPpos
      omega
    have hL_pow : ∀ e, (L a + 1) ^ e ≤ M (κ a) ^ e * P ^ ((dp + 1) * e) := fun e => by
      calc (L a + 1) ^ e ≤ (M (κ a) * P ^ (dp + 1)) ^ e := Nat.pow_le_pow_left hL_le e
        _ = M (κ a) ^ e * P ^ ((dp + 1) * e) := by rw [Nat.mul_pow, Nat.pow_mul]
    have h1 : c0 * (P ^ ci + 1) ≤ (c0 * 2) * P ^ E := by
      have := hPE ci (by dsimp [E]; omega); have := Nat.one_le_pow E P hPpos; nlinarith
    have hL1 : L a + 1 ≤ M (κ a) * P ^ E :=
      hL_le.trans (Nat.mul_le_mul_left _ (hPE (dp + 1) (by dsimp [E]; nlinarith)))
    have hL2 : (L a + 1) ^ cS + 1 ≤ (M (κ a) ^ cS + 1) * P ^ E := by
      have := (hL_pow cS).trans (Nat.mul_le_mul_left _ (hPE ((dp +
        1) * cS) (by dsimp [E]; nlinarith)))
      have := Nat.one_le_pow E P hPpos; nlinarith
    have hL3 : (L a + 1) ^ ce + 1 ≤ (M (κ a) ^ ce + 1) * P ^ E := by
      have := (hL_pow ce).trans (Nat.mul_le_mul_left _ (hPE ((dp +
        1) * ce) (by dsimp [E]; nlinarith)))
      have := Nat.one_le_pow E P hPpos; nlinarith
    have hPE1 : 1 ≤ P ^ E := Nat.one_le_pow E P hPpos
    have hsR : sRound a + 10 * L a + 6 * ks + 44 ≤
        (cs * (M (κ a) ^ cS + 1) + 10 * M (κ a) + 6 * ks + 44) * P ^ E := by
      dsimp only [sRound]; nlinarith
    have hsp : 2 * (ks + 3) * (sRound a + 10 * L a + 6 * ks + 44) ≤
        (2 * (ks + 3) * (cs * (M (κ a) ^ cS + 1) + 10 * M (κ a) + 6 * ks + 44)) * P ^ E :=
      (Nat.mul_le_mul_left (2 * (ks + 3)) hsR).trans_eq (by ring)
    have hc2 : c2 * ((L a + 1) ^ ce + 1) ≤ (c2 * (M (κ a) ^ ce + 1)) * P ^ E := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left c2 hL3
    have h5L : 5 * L a ≤ (5 * M (κ a)) * P ^ E := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 5 (by omega)
    have hks : 4 * ks + 26 ≤ (4 * ks + 26) * P ^ E := Nat.le_mul_of_pos_right _ hPE1
    have hk1 : 6 * kComp1 + 20 ≤ (6 * kComp1 + 20) * P ^ E := Nat.le_mul_of_pos_right _ hPE1
    have hk2 : 6 * kComp2 + 20 ≤ (6 * kComp2 + 20) * P ^ E := Nat.le_mul_of_pos_right _ hPE1
    have hF_split : (c0 * 2 +
        2 * (ks + 3) * (cs * (M (κ a) ^ cS + 1) + 10 * M (κ a) + 6 * ks + 44) +
        5 * M (κ a) + (4 * ks + 26) + 5 * M (κ a) + (6 * kComp1 + 20) +
        c2 * (M (κ a) ^ ce + 1) + 5 * M (κ a) + (6 * kComp2 + 20)) * P ^ E =
        (c0 * 2) * P ^ E +
        (2 * (ks + 3) * (cs * (M (κ a) ^ cS + 1) + 10 * M (κ a) + 6 * ks + 44)) * P ^ E +
        (5 * M (κ a)) * P ^ E + (4 * ks + 26) * P ^ E +
        (5 * M (κ a)) * P ^ E + (6 * kComp1 + 20) * P ^ E +
        (c2 * (M (κ a) ^ ce + 1)) * P ^ E +
        (5 * M (κ a)) * P ^ E + (6 * kComp2 + 20) * P ^ E := by ring
    have hF_le : (c0 * 2 +
        2 * (ks + 3) * (cs * (M (κ a) ^ cS + 1) + 10 * M (κ a) + 6 * ks + 44) +
        5 * M (κ a) + (4 * ks + 26) + 5 * M (κ a) + (6 * kComp1 + 20) +
        c2 * (M (κ a) ^ ce + 1) + 5 * M (κ a) + (6 * kComp2 + 20)) * P ^ E ≤
        F (κ a) * P ^ E :=
      Nat.mul_le_mul_right (P ^ E) (by dsimp only [F]; omega)
    change _ ≤ F (κ a) * P ^ E
    omega
  exact ⟨f, ⟨F, E, hcomp'⟩, fun a => ⟨r0 a, hr0_le a, (Option.some_get (hr0_some a)).symm,
    fun _ h => hr0_min a h⟩⟩

/-- **Iterative-deepening FPT decision procedure**: if `probe (a, r) : Option Bool` is
polynomial-time, always terminates at some `r ≤ R (κ a)`, and its first non-`none` value decides
`a ∈ A`, then `A ∈ FPT encA κ`. -/
theorem mem_FPT_of_incremental_probe {α : Type} [Inhabited α] {encA : α ↪ List Bool}
    {A : Set α} {κ : α → ℕ} {probe : α × ℕ → Option Bool} {R : ℕ → ℕ}
    (hprobe : ComputableInPolyTime probe (encPair encA encNat) (encOption encBool))
    (hex : ∀ a, ∃ r ≤ R (κ a), (probe (a, r)).isSome)
    (hA : ∀ a r b, probe (a, r) = some b → (∀ r' < r, probe (a, r') = none) →
      (a ∈ A ↔ b = true)) :
    A ∈ FPT encA κ := by
  obtain ⟨f, hf, hspec⟩ := computableInFPTTime_firstWitness hprobe hex
  exact mem_FPT_iff_computableInFPTTime.mpr ⟨f, hf, fun a =>
    let ⟨r, _, hr, hmin⟩ := hspec a
    hA a r (f a) hr hmin⟩

end IncrementalFPT

end Papers.arxiv_2008_07898
