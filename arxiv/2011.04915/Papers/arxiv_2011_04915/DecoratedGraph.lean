module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Gamarnik, "Correlation decay and the
   absence of zeros property of partition functions", arXiv:2011.04915,
   https://arxiv.org/abs/2011.04915, DOI: https://doi.org/10.1002/rsa.21083. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.SimpleGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Set Metric Balls, Decorated Graphs, and Partition Functions

Set-level metric balls and boundary spheres on simple graphs, connected-subgraph shell separation,
decorated graphs $(V, E, \mathcal{A})$ with node weights and symmetric edge interaction matrices,
homomorphism weights and partition functions, graph-homomorphism encoding, disjoint unions, and
induced subgraphs.

## Main declarations

* `Papers.arxiv_2011_04915.setMetricBall`, `Papers.arxiv_2011_04915.setMetricSphere`,
  `Papers.arxiv_2011_04915.disjoint_of_connected_induce_le_radius`,
  `Papers.arxiv_2011_04915.disjoint_setMetricBall_one_of_connected_induce`
* `Papers.arxiv_2011_04915.DecoratedGraph`,
  `Papers.arxiv_2011_04915.DecoratedGraph.IsNonneg`,
  `Papers.arxiv_2011_04915.DecoratedGraph.homWeight`,
  `Papers.arxiv_2011_04915.DecoratedGraph.partitionFun`,
  `Papers.arxiv_2011_04915.DecoratedGraph.homCountDecorated`,
  `Papers.arxiv_2011_04915.DecoratedGraph.sum`,
  `Papers.arxiv_2011_04915.DecoratedGraph.sigma`,
  `Papers.arxiv_2011_04915.DecoratedGraph.induce`,
  `Papers.arxiv_2011_04915.DecoratedGraph.partitionFun_sum`,
  `Papers.arxiv_2011_04915.DecoratedGraph.partitionFun_sigma`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2011.04915`):
* Section 1 notational conventions — `setMetricBall`, `setMetricSphere`,
  `disjoint_of_connected_induce_le_radius`, `disjoint_setMetricBall_one_of_connected_induce`
* `eq:partition-function`, `eq:weight-w`, `eq:partition-factorizes` — `DecoratedGraph`,
  `DecoratedGraph.homWeight`, `DecoratedGraph.partitionFun`, `DecoratedGraph.homCountDecorated`,
  `DecoratedGraph.partitionFun_sum`, `DecoratedGraph.partitionFun_sigma`
-/

@[expose] public section

namespace Papers.arxiv_2011_04915

open SimpleGraph

section SetMetric
variable {V : Type*}

/-- Closed combinatorial metric ball $B(S, R) = \bigcup_{u \in S} B(u, R)$ around
$S \subseteq V$. -/
def setMetricBall (G : SimpleGraph V) (S : Set V) (R : ℕ) : Set V := ⋃ u ∈ S, G.metricBall u R

lemma setMetricBall_def (G : SimpleGraph V) (S : Set V) (R : ℕ) :
    setMetricBall G S R = ⋃ u ∈ S, G.metricBall u R := rfl

@[simp, grind =] lemma mem_setMetricBall_iff {G : SimpleGraph V} {S : Set V} {R : ℕ} {v : V} :
    v ∈ setMetricBall G S R ↔ ∃ u ∈ S, G.edist u v ≤ R := by
  simp only [setMetricBall, Set.mem_iUnion, exists_prop, mem_metricBall_iff]

@[simp] lemma setMetricBall_zero (G : SimpleGraph V) (S : Set V) : setMetricBall G S 0 = S := by
  ext v
  simp only [mem_setMetricBall_iff, CharP.cast_eq_zero, nonpos_iff_eq_zero, edist_eq_zero_iff]
  exact ⟨fun ⟨u, hu, huv⟩ ↦ huv ▸ hu, fun hv ↦ ⟨v, hv, rfl⟩⟩

@[simp] lemma setMetricBall_empty (G : SimpleGraph V) (R : ℕ) : setMetricBall G ∅ R = ∅ := by
  ext v; simp

@[simp] lemma setMetricBall_singleton (G : SimpleGraph V) (u : V) (R : ℕ) :
    setMetricBall G {u} R = G.metricBall u R := by ext v; simp

lemma subset_setMetricBall (G : SimpleGraph V) (S : Set V) (R : ℕ) :
    S ⊆ setMetricBall G S R :=
  fun u hu ↦ mem_setMetricBall_iff.mpr ⟨u, hu, mem_metricBall_iff.mp (G.self_mem_metricBall u R)⟩

lemma setMetricBall_mono {G : SimpleGraph V} {S₁ S₂ : Set V} {R₁ R₂ : ℕ}
    (hS : S₁ ⊆ S₂) (hR : R₁ ≤ R₂) : setMetricBall G S₁ R₁ ⊆ setMetricBall G S₂ R₂ :=
  fun _ hv ↦ by
    obtain ⟨u, hu, huv⟩ := mem_setMetricBall_iff.mp hv
    exact mem_setMetricBall_iff.mpr ⟨u, hS hu, huv.trans (Nat.cast_le.mpr hR)⟩

lemma setMetricBall_union (G : SimpleGraph V) (A B : Set V) (R : ℕ) :
    setMetricBall G (A ∪ B) R = setMetricBall G A R ∪ setMetricBall G B R := by
  ext v; simp only [mem_setMetricBall_iff, Set.mem_union]
  exact ⟨fun ⟨u, hu, hd⟩ ↦ hu.elim (fun hA ↦ Or.inl ⟨u, hA, hd⟩) (fun hB ↦ Or.inr ⟨u, hB, hd⟩),
    fun h ↦ h.elim (fun ⟨u, hA, hd⟩ ↦ ⟨u, Or.inl hA, hd⟩) (fun ⟨u, hB, hd⟩ ↦ ⟨u, Or.inr hB, hd⟩)⟩

/-- Combinatorial boundary sphere $\partial B(S, R)$ around $S \subseteq V$. -/
def setMetricSphere (G : SimpleGraph V) (S : Set V) (R : ℕ) : Set V :=
  setMetricBall G S R \ {v : V | ∃ u ∈ S, G.edist u v < R}

lemma setMetricSphere_def (G : SimpleGraph V) (S : Set V) (R : ℕ) :
    setMetricSphere G S R = setMetricBall G S R \ {v : V | ∃ u ∈ S, G.edist u v < R} := rfl

@[simp, grind =] lemma mem_setMetricSphere_iff {G : SimpleGraph V} {S : Set V} {R : ℕ} {v : V} :
    v ∈ setMetricSphere G S R ↔
      (∃ u ∈ S, G.edist u v ≤ R) ∧ ∀ u ∈ S, (R : ℕ∞) ≤ G.edist u v := by
  simp only [setMetricSphere, Set.mem_sdiff, mem_setMetricBall_iff, Set.mem_ofPred_eq, not_exists,
    not_and, not_lt]

@[simp] lemma setMetricSphere_zero (G : SimpleGraph V) (S : Set V) :
    setMetricSphere G S 0 = S := by ext v; simp [setMetricSphere_def]

@[simp] lemma setMetricSphere_empty (G : SimpleGraph V) (R : ℕ) :
    setMetricSphere G ∅ R = ∅ := by ext v; simp

@[simp] lemma setMetricSphere_singleton (G : SimpleGraph V) (u : V) (R : ℕ) :
    setMetricSphere G {u} R = G.metricSphere u R := by
  ext v; simp only [mem_setMetricSphere_iff, Set.mem_singleton_iff, exists_eq_left, forall_eq,
    mem_metricSphere_iff, le_antisymm_iff]

lemma setMetricSphere_subset_setMetricBall (G : SimpleGraph V) (S : Set V) (R : ℕ) :
    setMetricSphere G S R ⊆ setMetricBall G S R := Set.sdiff_subset

/-- For $R \ge 1$, $\partial B(S, R) = B(S, R) \setminus B(S, R - 1)$. -/
lemma setMetricSphere_eq_sdiff {G : SimpleGraph V} {S : Set V} {R : ℕ} (hR : 1 ≤ R) :
    setMetricSphere G S R = setMetricBall G S R \ setMetricBall G S (R - 1) := by
  ext v; simp only [setMetricSphere_def, Set.mem_sdiff, Set.mem_ofPred_eq, mem_setMetricBall_iff]
  refine and_congr_right' (not_congr (exists_congr fun u ↦ and_congr_right fun _ ↦ ?_))
  cases G.edist u v with
  | top => simp
  | coe k => simp only [Nat.cast_lt, Nat.cast_le]; omega

lemma exists_edist_eq_of_mem_setMetricSphere {G : SimpleGraph V} {S : Set V} {R : ℕ} {v : V}
    (hv : v ∈ setMetricSphere G S R) : ∃ u ∈ S, G.edist u v = R := by
  obtain ⟨⟨u, hu, hle⟩, hall⟩ := mem_setMetricSphere_iff.mp hv
  exact ⟨u, hu, le_antisymm hle (hall u hu)⟩

lemma le_edist_of_mem_setMetricSphere {G : SimpleGraph V} {S : Set V} {R : ℕ} {v : V}
    (hv : v ∈ setMetricSphere G S R) : ∀ u ∈ S, (R : ℕ∞) ≤ G.edist u v :=
  (mem_setMetricSphere_iff.mp hv).2

lemma disjoint_setMetricSphere {G : SimpleGraph V} {S : Set V} {R : ℕ} (hR : 1 ≤ R) :
    Disjoint S (setMetricSphere G S R) := Set.disjoint_left.mpr fun u huS huv ↦ by
  have hle := le_edist_of_mem_setMetricSphere huv u huS
  simp only [edist_self, nonpos_iff_eq_zero, Nat.cast_eq_zero] at hle; omega

/-- Every vertex in $\partial B(S, R)$ for $R \ge 1$ is incident to at least one edge of $G$. -/
lemma exists_adj_of_mem_setMetricSphere {G : SimpleGraph V} {S : Set V} {R : ℕ} (hR : 1 ≤ R)
    {v : V} (hv : v ∈ setMetricSphere G S R) : ∃ w : V, G.Adj w v := by
  obtain ⟨u, _, huv⟩ := exists_edist_eq_of_mem_setMetricSphere hv
  have hne : G.edist u v ≠ ⊤ := by simp [huv]
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne
  have hpR : p.length = R := Nat.cast_injective (hp.trans huv)
  exact ⟨p.penultimate, p.adj_penultimate (by rw [← Walk.length_eq_zero_iff]; omega)⟩

/-- Isolated vertices of $G$ inside $S$ do not change $\partial B(S, R)$ for $R \ge 1$. -/
lemma setMetricSphere_nonIsolated {G : SimpleGraph V} {R : ℕ} (hR : 1 ≤ R) (S : Set V) :
    setMetricSphere G S R = setMetricSphere G {u ∈ S | ∃ w, G.Adj u w} R := by
  ext v; refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · obtain ⟨u, huS, huv⟩ := exists_edist_eq_of_mem_setMetricSphere hv
    have hne : G.edist u v ≠ ⊤ := by simp [huv]
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne
    have hpR : p.length = R := Nat.cast_injective (hp.trans huv)
    have hu_adj : ∃ w, G.Adj u w := by
      cases p with | nil => simp at hpR; omega | @cons _ w _ hadj _ => exact ⟨w, hadj⟩
    exact mem_setMetricSphere_iff.mpr
      ⟨⟨u, ⟨huS, hu_adj⟩, huv.le⟩, fun w hw ↦ le_edist_of_mem_setMetricSphere hv w hw.1⟩
  · obtain ⟨⟨u, hu, hle⟩, hall⟩ := mem_setMetricSphere_iff.mp hv
    refine mem_setMetricSphere_iff.mpr ⟨⟨u, hu.1, hle⟩, fun w hwS ↦ ?_⟩
    by_cases hw_adj : ∃ z, G.Adj w z
    · exact hall w ⟨hwS, hw_adj⟩
    · push Not at hw_adj
      obtain ⟨z, hzv⟩ := exists_adj_of_mem_setMetricSphere hR hv
      have hwv : w ≠ v := fun h ↦ hw_adj z (h ▸ hzv.symm)
      have htop : G.edist w v = ⊤ := by
        by_contra hne; obtain ⟨p, _⟩ := exists_walk_of_edist_ne_top hne
        cases p with | nil => exact hwv rfl | @cons _ y _ hadj _ => exact hw_adj y hadj
      simp [htop]

/-- For $R \ge 2$, no vertex of $S$ is adjacent to any vertex of $\partial B(S, R)$. -/
lemma not_adj_of_mem_setMetricSphere {G : SimpleGraph V} {S : Set V} {R : ℕ} (hR : 2 ≤ R)
    {u v : V} (hu : u ∈ S) (hv : v ∈ setMetricSphere G S R) : ¬ G.Adj u v := fun hadj ↦ by
  have hle : (R : ℕ∞) ≤ 1 :=
    (edist_eq_one_iff_adj.mpr hadj) ▸ le_edist_of_mem_setMetricSphere hv u hu
  have hR1 : R ≤ 1 := by exact_mod_cast hle
  omega

private lemma edist_lt_card_of_connected_induce {G : SimpleGraph V} {U : Finset V}
    (hconn : (G.induce (U : Set V)).Connected) {x y : V} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ d : ℕ, G.edist x y ≤ d ∧ d + 1 ≤ U.card := by
  classical
  obtain ⟨q⟩ := hconn ⟨x, hx⟩ ⟨y, hy⟩
  let p := q.toPath
  have h1 : p.1.support.length ≤ Fintype.card (U : Set V) := p.2.support_nodup.length_le_card
  simp only [Walk.length_support, Finset.coe_sort_coe, Fintype.card_coe] at h1
  refine ⟨p.1.length, (p.1.map (Embedding.induce (U : Set V)).toHom).edist_le.trans ?_, h1⟩
  exact_mod_cast (p.1.length_map (Embedding.induce (U : Set V)).toHom).le

/-- A finite connected induced subgraph of cardinality $|U| \le R$ cannot simultaneously meet $S$
and $\partial B(S, R)$. -/
theorem disjoint_of_connected_induce_le_radius {G : SimpleGraph V} {U : Finset V}
    (hconn : (G.induce (U : Set V)).Connected) {S : Set V} {R : ℕ} (hcard : U.card ≤ R) :
    Disjoint (U : Set V) S ∨ Disjoint (U : Set V) (setMetricSphere G S R) := by
  rw [or_iff_not_imp_left]; intro hnotS
  obtain ⟨x, hxU, hxS⟩ := Set.not_disjoint_iff.mp hnotS
  refine Set.disjoint_left.mpr fun y hyU hySph ↦ ?_
  obtain ⟨d, hd_edist, _⟩ :=
    edist_lt_card_of_connected_induce hconn (Finset.mem_coe.mp hxU) (Finset.mem_coe.mp hyU)
  have hRd : R ≤ d := Nat.cast_le.mp ((le_edist_of_mem_setMetricSphere hySph x hxS).trans hd_edist)
  omega

/-- A finite connected induced subgraph with $|U| + 2 \le R$ cannot simultaneously meet $B(S, 1)$
and $B(\partial B(S, R), 1)$. -/
theorem disjoint_setMetricBall_one_of_connected_induce {G : SimpleGraph V} {U : Finset V}
    (hconn : (G.induce (U : Set V)).Connected) {S : Set V} {R : ℕ} (hcard : U.card + 2 ≤ R) :
    Disjoint (U : Set V) (setMetricBall G S 1) ∨
      Disjoint (U : Set V) (setMetricBall G (setMetricSphere G S R) 1) := by
  rw [or_iff_not_imp_left]; intro hnotS
  obtain ⟨x, hxU, hxB⟩ := Set.not_disjoint_iff.mp hnotS
  obtain ⟨u, huS, hux⟩ := mem_setMetricBall_iff.mp hxB
  refine Set.disjoint_left.mpr fun y hyU hyB ↦ ?_
  obtain ⟨z, hzSph, hzy⟩ := mem_setMetricBall_iff.mp hyB
  obtain ⟨d, hd_edist, _⟩ :=
    edist_lt_card_of_connected_induce hconn (Finset.mem_coe.mp hxU) (Finset.mem_coe.mp hyU)
  have huz : G.edist u z ≤ ((d + 2 : ℕ) : ℕ∞) := by
    calc G.edist u z ≤ (G.edist u x + G.edist x y) + G.edist z y := by
            rw [edist_comm (u := z) (v := y)]
            exact G.edist_triangle.trans (add_le_add G.edist_triangle le_rfl)
      _ ≤ (1 : ℕ∞) + (d : ℕ∞) + (1 : ℕ∞) := add_le_add (add_le_add hux hd_edist) hzy
      _ = ((d + 2 : ℕ) : ℕ∞) := by exact_mod_cast (by omega : 1 + d + 1 = d + 2)
  have hRd : R ≤ d + 2 := Nat.cast_le.mp ((le_edist_of_mem_setMetricSphere hzSph u huS).trans huz)
  omega

end SetMetric

/-- A decorated graph $(V, E, \mathcal{A})$ with $K$ colors and weights in $R$. -/
@[ext]
structure DecoratedGraph (V : Type*) (K : ℕ) (R : Type*) where
  /-- The underlying simple undirected graph $(V, E)$. -/
  graph : SimpleGraph V
  /-- Node weight vector $a^u \in R^K$ for each vertex $u \in V$. -/
  nodeWeight : V → Fin K → R
  /-- Edge interaction matrix $A^{(u,v)} \in R^{K \times K}$ for ordered vertex pairs. -/
  edgeWeight : V → V → Fin K → Fin K → R
  /-- Undirected edge-reversal symmetry $A^{(u,v)}_{i,j} = A^{(v,u)}_{j,i}$. -/
  edgeWeight_symm : ∀ u v i j, edgeWeight u v i j = edgeWeight v u j i

namespace DecoratedGraph

section Nonneg
variable {V : Type*} {K : ℕ} {R : Type*} [Zero R] [Preorder R]

/-- Nonnegativity of all node weights and edge interaction entries of a decorated graph. -/
def IsNonneg (G : DecoratedGraph V K R) : Prop :=
  (∀ u i, 0 ≤ G.nodeWeight u i) ∧ ∀ u v i j, 0 ≤ G.edgeWeight u v i j

lemma isNonneg_def (G : DecoratedGraph V K R) :
    G.IsNonneg = ((∀ u i, 0 ≤ G.nodeWeight u i) ∧ ∀ u v i j, 0 ≤ G.edgeWeight u v i j) := rfl

@[simp, grind =] lemma isNonneg_iff {G : DecoratedGraph V K R} :
    G.IsNonneg ↔ (∀ u i, 0 ≤ G.nodeWeight u i) ∧ ∀ u v i j, 0 ≤ G.edgeWeight u v i j := Iff.rfl

end Nonneg

section Partition
variable {V : Type*} {K : ℕ} {R : Type*}

/-- Undirected edge interaction factor $A^{(u,v)}_{\varphi(u),\varphi(v)}$ lifted to `Sym2 V`. -/
def edgeFactor (G : DecoratedGraph V K R) (φ : V → Fin K) : Sym2 V → R :=
  Sym2.lift ⟨fun u v ↦ G.edgeWeight u v (φ u) (φ v), fun u v ↦ G.edgeWeight_symm u v (φ u) (φ v)⟩

lemma edgeFactor_def (G : DecoratedGraph V K R) (φ : V → Fin K) :
    G.edgeFactor φ = Sym2.lift ⟨fun u v ↦ G.edgeWeight u v (φ u) (φ v),
      fun u v ↦ G.edgeWeight_symm u v (φ u) (φ v)⟩ := rfl

@[simp, grind =] lemma edgeFactor_mk (G : DecoratedGraph V K R) (φ : V → Fin K) (u v : V) :
    G.edgeFactor φ s(u, v) = G.edgeWeight u v (φ u) (φ v) := rfl

lemma edgeFactor_nonneg [Zero R] [Preorder R] {G : DecoratedGraph V K R} (hG : G.IsNonneg)
    (φ : V → Fin K) (e : Sym2 V) : 0 ≤ G.edgeFactor φ e := by
  induction e using Sym2.ind with | _ u v => exact hG.2 u v (φ u) (φ v)

section FinitePartition
variable [Fintype V] [CommSemiring R]

/-- Homomorphism weight $w(\varphi) = \prod_{u \in V} a^u_{\varphi(u)}
\prod_{e \in E(G)} A^e_{\varphi}$ of a vertex coloring $\varphi : V \to \mathrm{Fin}\,K$. -/
noncomputable def homWeight (G : DecoratedGraph V K R) (φ : V → Fin K) : R := by
  classical { exact (∏ u : V, G.nodeWeight u (φ u)) * ∏ e ∈ G.graph.edgeFinset, G.edgeFactor φ e }

lemma homWeight_def (G : DecoratedGraph V K R) (φ : V → Fin K) :
    G.homWeight φ =
      (∏ u : V, G.nodeWeight u (φ u)) * ∏ᶠ e ∈ G.graph.edgeSet, G.edgeFactor φ e := by
  classical
  change (∏ u : V, G.nodeWeight u (φ u)) * ∏ e ∈ G.graph.edgeFinset, G.edgeFactor φ e = _
  rw [← G.graph.coe_edgeFinset, finprod_mem_coe_finset]

lemma homWeight_eq_prod_edgeFinset (G : DecoratedGraph V K R) [Fintype G.graph.edgeSet]
    (φ : V → Fin K) :
    G.homWeight φ =
      (∏ u : V, G.nodeWeight u (φ u)) * ∏ e ∈ G.graph.edgeFinset, G.edgeFactor φ e := by
  rw [homWeight_def, ← G.graph.coe_edgeFinset, finprod_mem_coe_finset]

/-- Partition function $Z(G) = \sum_{\varphi : V \to \mathrm{Fin}\,K} w(\varphi)$. -/
noncomputable def partitionFun (G : DecoratedGraph V K R) : R := by
  classical { exact ∑ φ : V → Fin K, G.homWeight φ }

lemma partitionFun_def (G : DecoratedGraph V K R) :
    G.partitionFun = ∑ᶠ φ : V → Fin K, G.homWeight φ := by
  classical
  change (∑ φ : V → Fin K, G.homWeight φ) = _; rw [finsum_eq_sum_of_fintype]

lemma partitionFun_eq_sum (G : DecoratedGraph V K R) [Fintype (V → Fin K)] :
    G.partitionFun = ∑ φ : V → Fin K, G.homWeight φ := by
  rw [partitionFun_def, finsum_eq_sum_of_fintype]

@[simp] lemma partitionFun_isEmpty [IsEmpty V] (G : DecoratedGraph V K R) :
    G.partitionFun = 1 := by
  classical
  rw [G.partitionFun_eq_sum, Fintype.sum_subsingleton _ isEmptyElim, G.homWeight_eq_prod_edgeFinset]
  have hemp : G.graph.edgeFinset = ∅ := by
    ext e; induction e using Sym2.ind with | _ u _ => exact IsEmpty.elim ‹IsEmpty V› u
  simp [hemp]

lemma partitionFun_zero_colors [Nonempty V] (G : DecoratedGraph V 0 R) : G.partitionFun = 0 := by
  classical
  have : IsEmpty (V → Fin 0) := ⟨fun φ ↦ Fin.elim0 (φ (Classical.arbitrary V))⟩
  rw [G.partitionFun_eq_sum]; simp

end FinitePartition

lemma homWeight_nonneg [Fintype V] {G : DecoratedGraph V K ℝ} (hG : G.IsNonneg)
    (φ : V → Fin K) : 0 ≤ G.homWeight φ := by
  classical
  rw [G.homWeight_eq_prod_edgeFinset]
  exact mul_nonneg (Finset.prod_nonneg fun u _ ↦ hG.1 u (φ u))
    (Finset.prod_nonneg fun e _ ↦ G.edgeFactor_nonneg hG φ e)

lemma partitionFun_nonneg [Fintype V] {G : DecoratedGraph V K ℝ} (hG : G.IsNonneg) :
    0 ≤ G.partitionFun := by
  classical
  rw [G.partitionFun_eq_sum]; exact Finset.sum_nonneg fun φ _ ↦ G.homWeight_nonneg hG φ

/-- Decorated graph encoding homomorphisms from $G$ into a symmetric target relation `adjH` on
`Fin K` (allowing loops), with unit node weights and $\{0, 1\}$-valued edge indicator matrix. -/
noncomputable def homCountDecorated (G : SimpleGraph V) (adjH : Fin K → Fin K → Prop)
    (hadjH : Std.Symm adjH) : DecoratedGraph V K ℝ where
  graph := G
  nodeWeight _ _ := 1
  edgeWeight := by classical { exact fun _ _ i j ↦ if adjH i j then 1 else 0 }
  edgeWeight_symm := by
    classical
    intro _ _ i j
    have hij : adjH i j ↔ adjH j i := ⟨fun h ↦ hadjH.symm _ _ h, fun h ↦ hadjH.symm _ _ h⟩
    simp only [hij]

@[simp] lemma homCountDecorated_graph (G : SimpleGraph V) (adjH : Fin K → Fin K → Prop)
    (hadjH : Std.Symm adjH) : (homCountDecorated G adjH hadjH).graph = G := rfl

@[simp] lemma homCountDecorated_nodeWeight (G : SimpleGraph V) (adjH : Fin K → Fin K → Prop)
    (hadjH : Std.Symm adjH) (u : V) (i : Fin K) :
    (homCountDecorated G adjH hadjH).nodeWeight u i = 1 := rfl

lemma homCountDecorated_edgeWeight (G : SimpleGraph V) (adjH : Fin K → Fin K → Prop)
    (hadjH : Std.Symm adjH) (u v : V) (i j : Fin K) :
    (homCountDecorated G adjH hadjH).edgeWeight u v i j = by
      classical { exact if adjH i j then 1 else 0 } := rfl

/-- The partition function of `homCountDecorated G adjH hadjH` counts adjacency-preserving maps
$\varphi : V \to \mathrm{Fin}\,K$. -/
theorem partitionFun_homCountDecorated [Fintype V] (G : SimpleGraph V)
    (adjH : Fin K → Fin K → Prop) (hadjH : Std.Symm adjH) :
    (homCountDecorated G adjH hadjH).partitionFun =
      (Nat.card {φ : V → Fin K // ∀ ⦃u v⦄, G.Adj u v → adjH (φ u) (φ v)} : ℝ) := by
  classical
  rw [(homCountDecorated G adjH hadjH).partitionFun_eq_sum]
  have hterm : ∀ φ : V → Fin K, (homCountDecorated G adjH hadjH).homWeight φ =
      if ∀ ⦃u v⦄, G.Adj u v → adjH (φ u) (φ v) then 1 else 0 := fun φ ↦ by
    rw [(homCountDecorated G adjH hadjH).homWeight_eq_prod_edgeFinset]
    simp only [homCountDecorated_nodeWeight, Finset.prod_const_one, one_mul]
    split_ifs with hφ
    · refine Finset.prod_eq_one fun e he ↦ ?_
      induction e using Sym2.ind with | _ u v =>
        have hadj := G.mem_edgeSet.mp ((homCountDecorated G adjH hadjH).graph.mem_edgeFinset.mp he)
        change (if adjH (φ u) (φ v) then (1 : ℝ) else 0) = 1; simp [hφ hadj]
    · push Not at hφ; obtain ⟨u, v, hadj, hnot⟩ := hφ
      refine Finset.prod_eq_zero
        ((homCountDecorated G adjH hadjH).graph.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hadj)) ?_
      change (if adjH (φ u) (φ v) then (1 : ℝ) else 0) = 0; simp [hnot]
  simp_rw [hterm]; rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Specializing `homCountDecorated` to a loopless target graph $H$ counts homomorphisms
$G \to_g H$. -/
theorem partitionFun_homCountDecorated_simpleGraph [Fintype V] (G : SimpleGraph V)
    (H : SimpleGraph (Fin K)) :
    (homCountDecorated G H.Adj H.symm).partitionFun = (Nat.card (G →g H) : ℝ) := by
  rw [partitionFun_homCountDecorated, G.card_hom_eq_card_adjPreservingMaps H]

end Partition

section SumAndInduce
variable {V₁ V₂ V : Type*} {K : ℕ} {R : Type*}

/-- Disjoint union $G_1 \oplus G_2$ of two decorated graphs on $V_1 \oplus V_2$. -/
def sum [Zero R] (G₁ : DecoratedGraph V₁ K R) (G₂ : DecoratedGraph V₂ K R) :
    DecoratedGraph (V₁ ⊕ V₂) K R where
  graph := G₁.graph ⊕g G₂.graph
  nodeWeight := Sum.elim G₁.nodeWeight G₂.nodeWeight
  edgeWeight
    | .inl u, .inl v => G₁.edgeWeight u v
    | .inr u, .inr v => G₂.edgeWeight u v
    | .inl _, .inr _ => 0
    | .inr _, .inl _ => 0
  edgeWeight_symm
    | .inl u, .inl v, i, j => G₁.edgeWeight_symm u v i j
    | .inr u, .inr v, i, j => G₂.edgeWeight_symm u v i j
    | .inl _, .inr _, _, _ => rfl
    | .inr _, .inl _, _, _ => rfl

@[simp] lemma sum_graph [Zero R] (G₁ : DecoratedGraph V₁ K R) (G₂ : DecoratedGraph V₂ K R) :
    (G₁.sum G₂).graph = G₁.graph ⊕g G₂.graph := rfl

@[simp] lemma sum_nodeWeight_inl [Zero R] (G₁ : DecoratedGraph V₁ K R)
    (G₂ : DecoratedGraph V₂ K R) (u : V₁) : (G₁.sum G₂).nodeWeight (.inl u) = G₁.nodeWeight u := rfl

@[simp] lemma sum_nodeWeight_inr [Zero R] (G₁ : DecoratedGraph V₁ K R)
    (G₂ : DecoratedGraph V₂ K R) (v : V₂) : (G₁.sum G₂).nodeWeight (.inr v) = G₂.nodeWeight v := rfl

@[simp] lemma sum_edgeWeight_inl_inl [Zero R] (G₁ : DecoratedGraph V₁ K R)
    (G₂ : DecoratedGraph V₂ K R) (u v : V₁) :
    (G₁.sum G₂).edgeWeight (.inl u) (.inl v) = G₁.edgeWeight u v := rfl

@[simp] lemma sum_edgeWeight_inr_inr [Zero R] (G₁ : DecoratedGraph V₁ K R)
    (G₂ : DecoratedGraph V₂ K R) (u v : V₂) :
    (G₁.sum G₂).edgeWeight (.inr u) (.inr v) = G₂.edgeWeight u v := rfl

@[simp] lemma sum_edgeWeight_inl_inr [Zero R] (G₁ : DecoratedGraph V₁ K R)
    (G₂ : DecoratedGraph V₂ K R) (u : V₁) (v : V₂) :
    (G₁.sum G₂).edgeWeight (.inl u) (.inr v) = 0 := rfl

@[simp] lemma sum_edgeWeight_inr_inl [Zero R] (G₁ : DecoratedGraph V₁ K R)
    (G₂ : DecoratedGraph V₂ K R) (u : V₂) (v : V₁) :
    (G₁.sum G₂).edgeWeight (.inr u) (.inl v) = 0 := rfl

lemma IsNonneg.sum [Zero R] [Preorder R] {G₁ : DecoratedGraph V₁ K R} {G₂ : DecoratedGraph V₂ K R}
    (h₁ : G₁.IsNonneg) (h₂ : G₂.IsNonneg) : (G₁.sum G₂).IsNonneg :=
  ⟨by rintro (u | v) i; exacts [h₁.1 u i, h₂.1 v i],
    by rintro (u | u) (v | v) i j; exacts [h₁.2 u v i j, le_rfl, le_rfl, h₂.2 u v i j]⟩

private lemma homWeight_sum [Fintype V₁] [Fintype V₂] [CommSemiring R]
    (G₁ : DecoratedGraph V₁ K R) (G₂ : DecoratedGraph V₂ K R) (φ : V₁ ⊕ V₂ → Fin K) :
    (G₁.sum G₂).homWeight φ = G₁.homWeight (φ ∘ Sum.inl) * G₂.homWeight (φ ∘ Sum.inr) := by
  classical
  rw [(G₁.sum G₂).homWeight_eq_prod_edgeFinset, G₁.homWeight_eq_prod_edgeFinset,
    G₂.homWeight_eq_prod_edgeFinset]
  have hnodes : (∏ w : V₁ ⊕ V₂, (G₁.sum G₂).nodeWeight w (φ w)) =
      (∏ u : V₁, G₁.nodeWeight u (φ (.inl u))) * ∏ v : V₂, G₂.nodeWeight v (φ (.inr v)) := by
    rw [Fintype.prod_sum_type]; rfl
  have hedges : (∏ e ∈ (G₁.sum G₂).graph.edgeFinset, (G₁.sum G₂).edgeFactor φ e) =
      (∏ e ∈ G₁.graph.edgeFinset, G₁.edgeFactor (φ ∘ Sum.inl) e) *
        ∏ e ∈ G₂.graph.edgeFinset, G₂.edgeFactor (φ ∘ Sum.inr) e := by
    rw [← Finset.prod_coe_sort (G₁.sum G₂).graph.edgeFinset,
      ← Finset.prod_coe_sort G₁.graph.edgeFinset, ← Finset.prod_coe_sort G₂.graph.edgeFinset]
    let eqv := ((Equiv.subtypeEquivRight fun _ ↦ (G₁.sum G₂).graph.mem_edgeFinset).trans
      SimpleGraph.edgeSetSumEquiv).trans
      (Equiv.sumCongr (Equiv.subtypeEquivRight fun _ ↦ G₁.graph.mem_edgeFinset.symm)
        (Equiv.subtypeEquivRight fun _ ↦ G₂.graph.mem_edgeFinset.symm))
    rw [← Equiv.prod_comp eqv.symm, Fintype.prod_sum_type]; congr 1
    · refine Fintype.prod_congr _ _ fun e ↦ ?_
      have he : ((eqv.symm (.inl e)).1 : Sym2 (V₁ ⊕ V₂)) = Sym2.map Sum.inl e.1 :=
        SimpleGraph.coe_edgeSetSumEquiv_symm_inl ⟨e.1, G₁.graph.mem_edgeFinset.mp e.2⟩
      rw [he]; rcases e with ⟨e, _⟩; induction e using Sym2.ind with | _ _ _ => rfl
    · refine Fintype.prod_congr _ _ fun e ↦ ?_
      have he : ((eqv.symm (.inr e)).1 : Sym2 (V₁ ⊕ V₂)) = Sym2.map Sum.inr e.1 :=
        SimpleGraph.coe_edgeSetSumEquiv_symm_inr ⟨e.1, G₂.graph.mem_edgeFinset.mp e.2⟩
      rw [he]; rcases e with ⟨e, _⟩; induction e using Sym2.ind with | _ _ _ => rfl
  rw [hnodes, hedges, mul_mul_mul_comm]; rfl

/-- Partition functions factorize across binary disjoint unions: $Z(G_1 \oplus G_2) =
Z(G_1) Z(G_2)$. -/
theorem partitionFun_sum [Fintype V₁] [Fintype V₂] [CommSemiring R]
    (G₁ : DecoratedGraph V₁ K R) (G₂ : DecoratedGraph V₂ K R) :
    (G₁.sum G₂).partitionFun = G₁.partitionFun * G₂.partitionFun := by
  classical
  rw [(G₁.sum G₂).partitionFun_eq_sum, G₁.partitionFun_eq_sum, G₂.partitionFun_eq_sum,
    ← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow V₁ V₂ (Fin K)).symm, Fintype.sum_prod_type]
  have hterm : ∀ (φ₁ : V₁ → Fin K) (φ₂ : V₂ → Fin K),
      (G₁.sum G₂).homWeight ((Equiv.sumArrowEquivProdArrow V₁ V₂ (Fin K)).symm (φ₁, φ₂)) =
        G₁.homWeight φ₁ * G₂.homWeight φ₂ := fun _ _ ↦ homWeight_sum G₁ G₂ _
  simp_rw [hterm, ← Finset.sum_mul_sum]

/-- Indexed disjoint union $\bigsqcup_{a : \iota} G_a$ on $\Sigma a, W\,a$. -/
noncomputable def sigma [Zero R] {ι : Type*} {W : ι → Type*}
    (G : ∀ a, DecoratedGraph (W a) K R) : DecoratedGraph (Σ a, W a) K R where
  graph :=
    { Adj := fun x y ↦ ∃ h : x.1 = y.1, (G x.1).graph.Adj x.2 (h ▸ y.2)
      symm := ⟨by
        rintro ⟨a, u⟩ ⟨b, v⟩ ⟨h, hadj⟩; dsimp only at h hadj ⊢; subst h; exact ⟨rfl, hadj.symm⟩⟩
      loopless := ⟨fun ⟨a, u⟩ ⟨_, hadj⟩ ↦ (G a).graph.loopless.irrefl u hadj⟩ }
  nodeWeight x := (G x.1).nodeWeight x.2
  edgeWeight := by
    classical { exact fun x y ↦ if h : x.1 = y.1 then (G x.1).edgeWeight x.2 (h ▸ y.2) else 0 }
  edgeWeight_symm := by
    classical
    rintro ⟨a, u⟩ ⟨b, v⟩ i j
    by_cases h : a = b
    · subst h; simpa using (G a).edgeWeight_symm u v i j
    · simp [h, Ne.symm h]

lemma sigma_adj_iff [Zero R] {ι : Type*} {W : ι → Type*}
    (G : ∀ a, DecoratedGraph (W a) K R) (x y : Σ a, W a) :
    (DecoratedGraph.sigma G).graph.Adj x y ↔ ∃ h : x.1 = y.1, (G x.1).graph.Adj x.2 (h ▸ y.2) :=
  Iff.rfl

@[simp] lemma sigma_nodeWeight [Zero R] {ι : Type*} {W : ι → Type*}
    (G : ∀ a, DecoratedGraph (W a) K R) (x : Σ a, W a) :
    (DecoratedGraph.sigma G).nodeWeight x = (G x.1).nodeWeight x.2 := rfl

lemma sigma_edgeWeight_same [Zero R] {ι : Type*} {W : ι → Type*}
    (G : ∀ a, DecoratedGraph (W a) K R) (a : ι) (u v : W a) :
    (DecoratedGraph.sigma G).edgeWeight ⟨a, u⟩ ⟨a, v⟩ = (G a).edgeWeight u v := by
  classical
  change (if h : a = a then (G a).edgeWeight u (h ▸ v) else 0) = _
  simp

/-- Partition functions factorize across finite indexed disjoint unions:
$Z(\bigsqcup_{a : \iota} G_a) = \prod_{a : \iota} Z(G_a)$. -/
theorem partitionFun_sigma {ι : Type*} [Fintype ι] {W : ι → Type*} [∀ a, Fintype (W a)]
    [CommSemiring R] (G : ∀ a, DecoratedGraph (W a) K R) :
    (DecoratedGraph.sigma G).partitionFun = ∏ a : ι, (G a).partitionFun := by
  classical
  have hhom : ∀ φ : (Σ a, W a) → Fin K, (DecoratedGraph.sigma G).homWeight φ =
      ∏ a : ι, (G a).homWeight (fun u ↦ φ ⟨a, u⟩) := fun φ ↦ by
    rw [(DecoratedGraph.sigma G).homWeight_eq_prod_edgeFinset]
    simp_rw [(G _).homWeight_eq_prod_edgeFinset, Finset.prod_mul_distrib]; congr 1
    · rw [Fintype.prod_sigma]; rfl
    · rw [← Finset.prod_sigma Finset.univ (fun a : ι ↦ (G a).graph.edgeFinset)
        (fun p ↦ (G p.1).edgeFactor (fun u ↦ φ ⟨p.1, u⟩) p.2)]
      refine (Finset.prod_bij (fun (p : Σ a : ι, Sym2 (W a)) _ ↦ Sym2.map (Sigma.mk p.1) p.2)
        ?_ ?_ ?_ ?_).symm
      · rintro ⟨a, e⟩ he
        have he' := (G a).graph.mem_edgeFinset.mp (Finset.mem_sigma.mp he).2
        refine (DecoratedGraph.sigma G).graph.mem_edgeFinset.mpr ?_
        induction e using Sym2.ind with | _ u v => exact ⟨rfl, (G a).graph.mem_edgeSet.mp he'⟩
      · rintro ⟨a₁, e₁⟩ _ ⟨a₂, e₂⟩ _ hmap
        have ha : a₁ = a₂ := by
          induction e₁ using Sym2.ind with
          | _ u₁ v₁ => induction e₂ using Sym2.ind with
            | _ u₂ v₂ =>
              simp only [Sym2.map_mk, Sym2.eq_iff] at hmap
              rcases hmap with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact (Sigma.mk.inj_iff.mp h1).1
        subst ha; exact congrArg (Sigma.mk a₁)
          (Sym2.map.injective (fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2) hmap)
      · intro e he
        have he' := (DecoratedGraph.sigma G).graph.mem_edgeFinset.mp he
        induction e using Sym2.ind with | _ x y =>
          rcases x with ⟨a, u⟩; rcases y with ⟨b, v⟩
          rcases (DecoratedGraph.sigma G).graph.mem_edgeSet.mp he' with ⟨h, hadj⟩
          dsimp only at h hadj; subst h
          exact ⟨⟨a, s(u, v)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ a,
            (G a).graph.mem_edgeFinset.mpr ((G a).graph.mem_edgeSet.mpr hadj)⟩, rfl⟩
      · rintro ⟨a, e⟩ _; induction e using Sym2.ind with | _ u v =>
          change (G a).edgeWeight u v _ _ = (DecoratedGraph.sigma G).edgeWeight ⟨a, u⟩ ⟨a, v⟩ _ _
          simp [DecoratedGraph.sigma]
  rw [(DecoratedGraph.sigma G).partitionFun_eq_sum]; simp_rw [(G _).partitionFun_eq_sum, hhom]
  let cur : (∀ a : ι, W a → Fin K) ≃ ((Σ a, W a) → Fin K) :=
    { toFun := fun ψ p ↦ ψ p.1 p.2, invFun := fun φ a u ↦ φ ⟨a, u⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ funext fun ⟨_, _⟩ ↦ rfl }
  rw [← Equiv.sum_comp cur]
  exact (Fintype.prod_sum (fun a (φa : W a → Fin K) ↦ (G a).homWeight φa)).symm

/-- Induced decorated subgraph on a vertex subset $U \subseteq V$. -/
def induce (G : DecoratedGraph V K R) (U : Set V) : DecoratedGraph U K R where
  graph := G.graph.induce U
  nodeWeight u := G.nodeWeight u.1
  edgeWeight u v := G.edgeWeight u.1 v.1
  edgeWeight_symm u v := G.edgeWeight_symm u.1 v.1

@[simp] lemma induce_graph (G : DecoratedGraph V K R) (U : Set V) :
    (G.induce U).graph = G.graph.induce U := rfl

@[simp] lemma induce_nodeWeight (G : DecoratedGraph V K R) (U : Set V) (u : U) :
    (G.induce U).nodeWeight u = G.nodeWeight u.1 := rfl

@[simp] lemma induce_edgeWeight (G : DecoratedGraph V K R) (U : Set V) (u v : U) :
    (G.induce U).edgeWeight u v = G.edgeWeight u.1 v.1 := rfl

lemma IsNonneg.induce [Zero R] [Preorder R] {G : DecoratedGraph V K R} (hG : G.IsNonneg)
    (U : Set V) : (G.induce U).IsNonneg :=
  ⟨fun u i ↦ hG.1 u.1 i, fun u v i j ↦ hG.2 u.1 v.1 i j⟩

lemma partitionFun_eq_induce_mul_compl [Fintype V] [CommSemiring R]
    (H : DecoratedGraph V K R) {I : Set V} [Fintype I] [Fintype ↥(Iᶜ)]
    (hI : ∀ u ∈ I, ∀ w, ¬ H.graph.Adj u w) :
    H.partitionFun = (H.induce I).partitionFun * (H.induce Iᶜ).partitionFun := by
  classical
  rw [← partitionFun_sum (H.induce I) (H.induce Iᶜ), H.partitionFun_eq_sum,
    ((H.induce I).sum (H.induce Iᶜ)).partitionFun_eq_sum]
  let eV : I ⊕ ↥(Iᶜ) ≃ V := Equiv.Set.sumCompl I
  rw [← Equiv.sum_comp (Equiv.arrowCongr eV (Equiv.refl (Fin K)))]
  refine Fintype.sum_congr _ _ fun ψ ↦ ?_
  set φ : V → Fin K := Equiv.arrowCongr eV (Equiv.refl (Fin K)) ψ
  have hφ : ∀ x : I ⊕ ↥(Iᶜ), φ (eV x) = ψ x := fun x ↦ by change ψ (eV.symm (eV x)) = ψ x; simp
  rw [H.homWeight_eq_prod_edgeFinset, ((H.induce I).sum (H.induce Iᶜ)).homWeight_eq_prod_edgeFinset]
  congr 1
  · rw [← Equiv.prod_comp eV]; refine Fintype.prod_congr _ _ fun x ↦ ?_
    rcases x with u | u <;> [exact congrArg _ (hφ (.inl u)); exact congrArg _ (hφ (.inr u))]
  · have hsub : ∀ {x y : I ⊕ ↥(Iᶜ)}, ((H.induce I).sum (H.induce Iᶜ)).graph.Adj x y →
        H.graph.Adj (eV x) (eV y) ∧ ((H.induce I).sum (H.induce Iᶜ)).edgeWeight x y (ψ x) (ψ y) =
          H.edgeWeight (eV x) (eV y) (φ (eV x)) (φ (eV y)) := by
      rintro (u | u) (v | v) hadj
      · exact ⟨hadj, by dsimp only [sum_edgeWeight_inl_inl, induce_edgeWeight]; rw [hφ, hφ]; rfl⟩
      · exact False.elim (SimpleGraph.not_adj_sum_inl_inr u v hadj)
      · exact False.elim (SimpleGraph.not_adj_sum_inl_inr v u hadj.symm)
      · exact ⟨hadj, by dsimp only [sum_edgeWeight_inr_inr, induce_edgeWeight]; rw [hφ, hφ]; rfl⟩
    refine (Finset.prod_bij (fun (e : Sym2 (I ⊕ ↥(Iᶜ))) _ ↦ Sym2.map eV e) ?_
      (fun _ _ _ _ h ↦ Sym2.map.injective eV.injective h) ?_ ?_).symm
    · intro e he; have he' := ((H.induce I).sum (H.induce Iᶜ)).graph.mem_edgeFinset.mp he
      induction e using Sym2.ind with | _ x y => exact H.graph.mem_edgeFinset.mpr (hsub he').1
    · intro e he; have he' := H.graph.mem_edgeFinset.mp he
      induction e using Sym2.ind with | _ u v =>
        exact ⟨s(.inr ⟨u, fun h ↦ hI u h v he'⟩, .inr ⟨v, fun h ↦ hI v h u he'.symm⟩),
          ((H.induce I).sum (H.induce Iᶜ)).graph.mem_edgeFinset.mpr he', rfl⟩
    · intro e he; have he' := ((H.induce I).sum (H.induce Iᶜ)).graph.mem_edgeFinset.mp he
      induction e using Sym2.ind with | _ x y => exact (hsub he').2

end SumAndInduce

end DecoratedGraph

end Papers.arxiv_2011_04915
