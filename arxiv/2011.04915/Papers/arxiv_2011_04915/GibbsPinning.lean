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

public import Papers.arxiv_2011_04915.DecoratedGraph

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Gibbs Distributions, Marginal Conditioning, and Graph Pinning

Gibbs weights, unconditional and conditional marginal probabilities on decorated graphs,
vertex-consistency (`ColoringsAgree`) and union of partial colorings, self-reducibility under
node-pinning (`nodePin`) and edge-pinning (`edgePin`), factorization of isolated pinned vertices,
and a counterexample showing that edge-pinning fails self-reducibility on isolated vertices.

## Main declarations

* `Papers.arxiv_2011_04915.ColoringsAgree`, `Papers.arxiv_2011_04915.unionColoring`,
  `Papers.arxiv_2011_04915.forall_eq_unionColoring_iff`
* `Papers.arxiv_2011_04915.DecoratedGraph.gibbsWeight`,
  `Papers.arxiv_2011_04915.DecoratedGraph.marginalProb`,
  `Papers.arxiv_2011_04915.DecoratedGraph.condMarginalProb`,
  `Papers.arxiv_2011_04915.DecoratedGraph.sum_marginalProb_eq_one`,
  `Papers.arxiv_2011_04915.DecoratedGraph.condMarginalProb_eq_div_marginalProb`,
  `Papers.arxiv_2011_04915.DecoratedGraph.finsum_condMarginalProb_eq_one`
* `Papers.arxiv_2011_04915.DecoratedGraph.edgePin`,
  `Papers.arxiv_2011_04915.DecoratedGraph.nodePin`,
  `Papers.arxiv_2011_04915.DecoratedGraph.marginalProb_eq_div_nodePin`,
  `Papers.arxiv_2011_04915.DecoratedGraph.condMarginalProb_eq_div_nodePin`,
  `Papers.arxiv_2011_04915.DecoratedGraph.marginalProb_eq_div_edgePin`,
  `Papers.arxiv_2011_04915.DecoratedGraph.condMarginalProb_eq_div_edgePin`,
  `Papers.arxiv_2011_04915.DecoratedGraph.edgePin_partitionFun_div_ne_marginalProb`,
  `Papers.arxiv_2011_04915.DecoratedGraph.condMarginalProb_eq_marginalProb_mul_nonIsolated`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2011.04915`):
* `eq:marginal`, Section 2 conditional marginals, `eq:ASsigma`, `eq:marginal-ratio-part-f`,
  `eq:marginal-ratio-part-f-conditional` — `DecoratedGraph.gibbsWeight`,
  `DecoratedGraph.marginalProb`, `DecoratedGraph.condMarginalProb`, `DecoratedGraph.edgePin`,
  `DecoratedGraph.nodePin`, `DecoratedGraph.marginalProb_eq_div_nodePin`,
  `DecoratedGraph.marginalProb_eq_div_edgePin`, `DecoratedGraph.condMarginalProb_eq_div_edgePin`
-/

@[expose] public section

namespace Papers.arxiv_2011_04915

open SimpleGraph

namespace DecoratedGraph

section GibbsAndPinning
variable {V : Type*} {K : ℕ}

/-- Consistency of partial colorings $\sigma : S \to \mathrm{Fin}\,K$ and $\tau : T \to
\mathrm{Fin}\,K$ on $S \cap T$. -/
def ColoringsAgree {S T : Set V} (σ : S → Fin K) (τ : T → Fin K) : Prop :=
  ∀ u (hS : u ∈ S) (hT : u ∈ T), σ ⟨u, hS⟩ = τ ⟨u, hT⟩

lemma coloringsAgree_def {S T : Set V} (σ : S → Fin K) (τ : T → Fin K) :
    ColoringsAgree σ τ = ∀ u (hS : u ∈ S) (hT : u ∈ T), σ ⟨u, hS⟩ = τ ⟨u, hT⟩ := rfl

@[simp, grind =] lemma coloringsAgree_iff {S T : Set V} {σ : S → Fin K} {τ : T → Fin K} :
    ColoringsAgree σ τ ↔ ∀ u (hS : u ∈ S) (hT : u ∈ T), σ ⟨u, hS⟩ = τ ⟨u, hT⟩ := Iff.rfl

lemma coloringsAgree_symm {S T : Set V} {σ : S → Fin K} {τ : T → Fin K}
    (h : ColoringsAgree σ τ) : ColoringsAgree τ σ := fun u hT hS ↦ (h u hS hT).symm

lemma coloringsAgree_of_disjoint {S T : Set V} (h : Disjoint S T) (σ : S → Fin K)
    (τ : T → Fin K) : ColoringsAgree σ τ :=
  fun _ hS hT ↦ False.elim (Set.disjoint_left.mp h hS hT)

/-- Combined partial coloring $\sigma \cup \tau : \↥(S \cup T) \to \mathrm{Fin}\,K$. -/
noncomputable def unionColoring {S T : Set V} (σ : S → Fin K) (τ : T → Fin K) :
    ↥(S ∪ T) → Fin K := by
  classical { exact fun u ↦ if hS : u.1 ∈ S then σ ⟨u.1, hS⟩ else τ ⟨u.1, u.2.resolve_left hS⟩ }

@[simp] lemma unionColoring_left {S T : Set V} (σ : S → Fin K) (τ : T → Fin K) (w : ↥(S ∪ T))
    (hS : w.1 ∈ S) : unionColoring σ τ w = σ ⟨w.1, hS⟩ := by
  classical
  change (if h : w.1 ∈ S then σ ⟨w.1, h⟩ else _) = σ ⟨w.1, hS⟩; split_ifs; rfl

lemma unionColoring_right {S T : Set V} {σ : S → Fin K} {τ : T → Fin K}
    (hagree : ColoringsAgree σ τ) (w : ↥(S ∪ T)) (hT : w.1 ∈ T) :
    unionColoring σ τ w = τ ⟨w.1, hT⟩ := by
  classical
  change (if h : w.1 ∈ S then σ ⟨w.1, h⟩ else _) = τ ⟨w.1, hT⟩
  split_ifs with hS <;> [exact hagree w.1 hS hT; rfl]

private lemma forall_mem_union_eq_unionColoring_iff {S T : Set V} {σ : S → Fin K} {τ : T → Fin K}
    (hagree : ColoringsAgree σ τ) (u : V) (i : Fin K) :
    (∀ huST : u ∈ S ∪ T, i = unionColoring σ τ ⟨u, huST⟩) ↔
      (∀ huS : u ∈ S, i = σ ⟨u, huS⟩) ∧ ∀ huT : u ∈ T, i = τ ⟨u, huT⟩ :=
  ⟨fun h ↦
    ⟨fun huS ↦ by
      have h1 := h (Set.mem_union_left T huS); rwa [unionColoring_left σ τ _ huS] at h1,
     fun huT ↦ by
      have h1 := h (Set.mem_union_right S huT); rwa [unionColoring_right hagree _ huT] at h1⟩,
   fun ⟨hS, hT⟩ huST ↦ huST.elim (fun huS ↦ by rw [unionColoring_left σ τ _ huS]; exact hS huS)
    (fun huT ↦ by rw [unionColoring_right hagree _ huT]; exact hT huT)⟩

lemma forall_eq_unionColoring_iff {S T : Set V} {σ : S → Fin K} {τ : T → Fin K}
    (hagree : ColoringsAgree σ τ) (φ : V → Fin K) :
    (∀ w : ↥(S ∪ T), φ w.1 = unionColoring σ τ w) ↔
      (∀ u : S, φ u.1 = σ u) ∧ ∀ v : T, φ v.1 = τ v := by
  simp only [Subtype.forall, forall_mem_union_eq_unionColoring_iff hagree, forall_and]

section Gibbs
variable [Fintype V]

private lemma sum_div_eq {α : Type*} (s : Finset α) (f : α → ℝ) (c : ℝ) :
    (∑ x ∈ s, f x / c) = (∑ x ∈ s, f x) / c := by simp only [div_eq_mul_inv, ← Finset.sum_mul]

/-- Gibbs probability weight $\mu(\varphi) = w(\varphi) / Z(G)$ of a full coloring. -/
noncomputable def gibbsWeight (G : DecoratedGraph V K ℝ) (φ : V → Fin K) : ℝ :=
  G.homWeight φ / G.partitionFun

lemma gibbsWeight_def (G : DecoratedGraph V K ℝ) (φ : V → Fin K) :
    G.gibbsWeight φ = G.homWeight φ / G.partitionFun := rfl

lemma gibbsWeight_nonneg {G : DecoratedGraph V K ℝ} (hG : G.IsNonneg) (φ : V → Fin K) :
    0 ≤ G.gibbsWeight φ := div_nonneg (G.homWeight_nonneg hG φ) (G.partitionFun_nonneg hG)

/-- Whenever $Z(G) \neq 0$, the Gibbs weights sum to $1$ over all colorings. -/
theorem sum_gibbsWeight_eq_one {G : DecoratedGraph V K ℝ} (hZ : G.partitionFun ≠ 0) :
    (∑ᶠ φ : V → Fin K, G.gibbsWeight φ) = 1 := by
  classical
  rw [finsum_eq_sum_of_fintype]; simp_rw [gibbsWeight_def]
  rw [sum_div_eq, ← G.partitionFun_eq_sum, div_self hZ]

/-- Marginal Gibbs probability $\mu(G, S, \sigma)$ that a coloring restricts to $\sigma$ on $S$. -/
noncomputable def marginalProb (G : DecoratedGraph V K ℝ) (S : Set V) (σ : S → Fin K) : ℝ := by
  classical
  exact (∑ φ ∈ Finset.univ.filter (fun φ : V → Fin K ↦ ∀ u : S, φ u.1 = σ u), G.homWeight φ) /
    G.partitionFun

lemma marginalProb_def (G : DecoratedGraph V K ℝ) (S : Set V) (σ : S → Fin K) :
    G.marginalProb S σ =
      (∑ᶠ φ : {φ : V → Fin K // ∀ u : S, φ u.1 = σ u}, G.homWeight φ.1) / G.partitionFun := by
  classical
  change (∑ φ ∈ Finset.univ.filter (fun φ : V → Fin K ↦ ∀ u : S, φ u.1 = σ u), G.homWeight φ) /
    G.partitionFun = _
  congr 1; rw [finsum_eq_sum_of_fintype, ← Finset.sum_subtype _ (fun _ ↦ Finset.mem_filter_univ _)]

lemma marginalProb_nonneg {G : DecoratedGraph V K ℝ} (hG : G.IsNonneg) (S : Set V)
    (σ : S → Fin K) : 0 ≤ G.marginalProb S σ := by
  classical
  exact div_nonneg (Finset.sum_nonneg fun φ _ ↦ G.homWeight_nonneg hG φ) (G.partitionFun_nonneg hG)

lemma marginalProb_le_one {G : DecoratedGraph V K ℝ} (hG : G.IsNonneg) (S : Set V)
    (σ : S → Fin K) : G.marginalProb S σ ≤ 1 := by
  classical
  change (∑ φ ∈ _, G.homWeight φ) / G.partitionFun ≤ 1
  by_cases hZ : G.partitionFun = 0
  · simp [hZ]
  · rw [div_le_one (lt_of_le_of_ne (G.partitionFun_nonneg hG) (Ne.symm hZ)), G.partitionFun_eq_sum]
    exact Finset.sum_le_univ_sum_of_nonneg fun φ ↦ G.homWeight_nonneg hG φ

/-- Law of total probability for marginal distributions whenever $Z(G) \neq 0$. -/
theorem sum_marginalProb_eq_one {G : DecoratedGraph V K ℝ} (hZ : G.partitionFun ≠ 0)
    (S : Set V) : (∑ᶠ σ : S → Fin K, G.marginalProb S σ) = 1 := by
  classical
  rw [finsum_eq_sum_of_fintype]
  have hsum : (∑ σ : S → Fin K, G.marginalProb S σ) =
      (∑ σ : S → Fin K, ∑ φ ∈ Finset.univ.filter (fun φ : V → Fin K ↦ (fun u : S ↦ φ u.1) = σ),
        G.homWeight φ) / G.partitionFun := by
    rw [← sum_div_eq]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    change (∑ φ ∈ Finset.univ.filter (fun φ : V → Fin K ↦ ∀ u : S, φ u.1 = σ u), _) / _ = _
    simp only [funext_iff]
  rw [hsum, Finset.sum_fiberwise Finset.univ (fun (φ : V → Fin K) (u : S) ↦ φ u.1) G.homWeight,
    ← G.partitionFun_eq_sum, div_self hZ]

/-- Conditional marginal Gibbs probability $\mu(G, S, \sigma \mid T, \tau)$. -/
noncomputable def condMarginalProb (G : DecoratedGraph V K ℝ) (S : Set V) (σ : S → Fin K)
    (T : Set V) (τ : T → Fin K) : ℝ := by
  classical
  exact (∑ φ ∈ Finset.univ.filter (fun φ : V → Fin K ↦
      (∀ u : S, φ u.1 = σ u) ∧ ∀ v : T, φ v.1 = τ v), G.homWeight φ) /
    (∑ φ ∈ Finset.univ.filter (fun φ : V → Fin K ↦ ∀ v : T, φ v.1 = τ v), G.homWeight φ)

/-- Ratio of marginals identity $\mu(G, S, \sigma \mid T, \tau) = \mu(G, S \cup T, \sigma \cup \tau)
/ \mu(G, T, \tau)$ when $Z(G) \neq 0$ and $\sigma, \tau$ agree on $S \cap T$. -/
theorem condMarginalProb_eq_div_marginalProb {G : DecoratedGraph V K ℝ} (hZ : G.partitionFun ≠ 0)
    {S T : Set V} {σ : S → Fin K} {τ : T → Fin K} (hagree : ColoringsAgree σ τ) :
    G.condMarginalProb S σ T τ =
      G.marginalProb (S ∪ T) (unionColoring σ τ) / G.marginalProb T τ := by
  classical
  change (∑ φ ∈ _, G.homWeight φ) / (∑ φ ∈ _, G.homWeight φ) =
    ((∑ φ ∈ _, G.homWeight φ) / G.partitionFun) / ((∑ φ ∈ _, G.homWeight φ) / G.partitionFun)
  rw [div_div_div_cancel_right₀ hZ]; congr 2; ext φ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, forall_eq_unionColoring_iff hagree]

lemma condMarginalProb_eq_zero_of_not_agree (G : DecoratedGraph V K ℝ) {S T : Set V}
    {σ : S → Fin K} {τ : T → Fin K} (h : ¬ ColoringsAgree σ τ) :
    G.condMarginalProb S σ T τ = 0 := by
  classical
  change (∑ φ ∈ Finset.univ.filter _, G.homWeight φ) / _ = 0
  rw [ColoringsAgree] at h; push Not at h; obtain ⟨u, hS, hT, hne⟩ := h
  rw [Finset.sum_eq_zero (fun φ hφ ↦ by
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hφ).2
    exact False.elim (hne ((h1 ⟨u, hS⟩).symm.trans (h2 ⟨u, hT⟩)))), zero_div]

lemma condMarginalProb_nonneg {G : DecoratedGraph V K ℝ} (hG : G.IsNonneg) (S : Set V)
    (σ : S → Fin K) (T : Set V) (τ : T → Fin K) : 0 ≤ G.condMarginalProb S σ T τ := by
  classical
  exact div_nonneg (Finset.sum_nonneg fun φ _ ↦ G.homWeight_nonneg hG φ)
    (Finset.sum_nonneg fun φ _ ↦ G.homWeight_nonneg hG φ)

lemma condMarginalProb_le_one {G : DecoratedGraph V K ℝ} (hG : G.IsNonneg) (S : Set V)
    (σ : S → Fin K) (T : Set V) (τ : T → Fin K) : G.condMarginalProb S σ T τ ≤ 1 := by
  classical
  change (∑ φ ∈ _, G.homWeight φ) / (∑ φ ∈ _, G.homWeight φ) ≤ 1
  set den := ∑ φ ∈ Finset.univ.filter (fun φ : V → Fin K ↦ ∀ v : T, φ v.1 = τ v), G.homWeight φ
  by_cases hden : den = 0
  · simp [hden]
  · rw [div_le_one (lt_of_le_of_ne (Finset.sum_nonneg fun φ _ ↦ G.homWeight_nonneg hG φ)
      (Ne.symm hden))]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun φ hφ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ φ, (Finset.mem_filter.mp hφ).2.2⟩)
      (fun φ _ _ ↦ G.homWeight_nonneg hG φ)

/-- Whenever $\mu(G, T, \tau) \neq 0$, the conditional marginal probabilities sum to $1$. -/
theorem finsum_condMarginalProb_eq_one {G : DecoratedGraph V K ℝ} {T : Set V} {τ : T → Fin K}
    (hT : G.marginalProb T τ ≠ 0) (S : Set V) :
    (∑ᶠ σ : S → Fin K, G.condMarginalProb S σ T τ) = 1 := by
  classical
  rw [finsum_eq_sum_of_fintype]
  set sT := Finset.univ.filter (fun φ : V → Fin K ↦ ∀ v : T, φ v.1 = τ v)
  have hden : (∑ φ ∈ sT, G.homWeight φ) ≠ 0 := fun h0 ↦
    hT (by change (∑ φ ∈ sT, G.homWeight φ) / G.partitionFun = 0; simp [h0])
  have hsum : (∑ σ : S → Fin K, G.condMarginalProb S σ T τ) =
      (∑ σ : S → Fin K, ∑ φ ∈ sT.filter (fun φ : V → Fin K ↦ (fun u : S ↦ φ u.1) = σ),
        G.homWeight φ) / (∑ φ ∈ sT, G.homWeight φ) := by
    rw [← sum_div_eq]; refine Finset.sum_congr rfl fun σ _ ↦ ?_
    change (∑ φ ∈ Finset.univ.filter _, G.homWeight φ) / (∑ φ ∈ sT, G.homWeight φ) = _
    congr 2; ext φ
    simp only [sT, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, and_comm]
  rw [hsum, Finset.sum_fiberwise sT (fun (φ : V → Fin K) (u : S) ↦ φ u.1) G.homWeight,
    div_self hden]

end Gibbs

section Pinning
variable {R : Type*}

/-- Edge-pinned decorated graph $G_{S,\sigma}$ modifying edge matrices on endpoints in $S$. -/
noncomputable def edgePin [Zero R] (G : DecoratedGraph V K R) (S : Set V) (σ : S → Fin K) :
    DecoratedGraph V K R where
  graph := G.graph
  nodeWeight := G.nodeWeight
  edgeWeight := by
    classical
    exact fun u v i j ↦
      if (∀ hu : u ∈ S, i = σ ⟨u, hu⟩) ∧ (∀ hv : v ∈ S, j = σ ⟨v, hv⟩) then
        G.edgeWeight u v i j else 0
  edgeWeight_symm := by
    classical
    intro u v i j; split_ifs with h1 h2 h3
    · exact G.edgeWeight_symm u v i j
    · exact False.elim (h2 ⟨h1.2, h1.1⟩)
    · exact False.elim (h1 ⟨h3.2, h3.1⟩)
    · rfl

@[simp] lemma edgePin_graph [Zero R] (G : DecoratedGraph V K R) (S : Set V) (σ : S → Fin K) :
    (G.edgePin S σ).graph = G.graph := rfl

@[simp] lemma edgePin_nodeWeight [Zero R] (G : DecoratedGraph V K R) (S : Set V) (σ : S → Fin K) :
    (G.edgePin S σ).nodeWeight = G.nodeWeight := rfl

lemma edgePin_edgeWeight [Zero R] (G : DecoratedGraph V K R) (S : Set V) (σ : S → Fin K)
    (u v : V) (i j : Fin K) :
    (G.edgePin S σ).edgeWeight u v i j = by
      classical
      exact if (∀ hu : u ∈ S, i = σ ⟨u, hu⟩) ∧ (∀ hv : v ∈ S, j = σ ⟨v, hv⟩) then
        G.edgeWeight u v i j else 0 := rfl

lemma IsNonneg.edgePin [Zero R] [Preorder R] {G : DecoratedGraph V K R} (hG : G.IsNonneg)
    (S : Set V) (σ : S → Fin K) : (G.edgePin S σ).IsNonneg := by
  classical
  refine ⟨hG.1, fun u v i j ↦ ?_⟩; rw [edgePin_edgeWeight]
  split_ifs <;> [exact hG.2 u v i j; exact le_rfl]

@[simp] lemma edgePin_empty [Zero R] (G : DecoratedGraph V K R) (σ : (∅ : Set V) → Fin K) :
    G.edgePin ∅ σ = G := by
  refine DecoratedGraph.ext rfl rfl ?_; funext u v i j; rw [edgePin_edgeWeight]; simp

lemma edgePin_edgePin_of_agree [Zero R] (G : DecoratedGraph V K R) {S T : Set V}
    {σ : S → Fin K} {τ : T → Fin K} (hagree : ColoringsAgree σ τ) :
    (G.edgePin S σ).edgePin T τ = G.edgePin (S ∪ T) (unionColoring σ τ) := by
  classical
  refine DecoratedGraph.ext rfl rfl ?_; funext u v i j; simp only [edgePin_edgeWeight]
  have hu := forall_mem_union_eq_unionColoring_iff hagree u i
  have hv := forall_mem_union_eq_unionColoring_iff hagree v j
  split_ifs <;> first | rfl | tauto

/-- Node-pinned decorated graph multiplying $a^u_i$ by $\mathbf{1}(u \in S \Rightarrow i =
\sigma(u))$ while keeping edge interaction matrices unchanged. -/
noncomputable def nodePin [Zero R] (G : DecoratedGraph V K R) (S : Set V) (σ : S → Fin K) :
    DecoratedGraph V K R where
  graph := G.graph
  nodeWeight := by
    classical { exact fun u i ↦ if ∀ hu : u ∈ S, i = σ ⟨u, hu⟩ then G.nodeWeight u i else 0 }
  edgeWeight := G.edgeWeight
  edgeWeight_symm := G.edgeWeight_symm

@[simp] lemma nodePin_graph [Zero R] (G : DecoratedGraph V K R) (S : Set V) (σ : S → Fin K) :
    (G.nodePin S σ).graph = G.graph := rfl

lemma nodePin_nodeWeight [Zero R] (G : DecoratedGraph V K R) (S : Set V) (σ : S → Fin K)
    (u : V) (i : Fin K) :
    (G.nodePin S σ).nodeWeight u i = by
      classical { exact if ∀ hu : u ∈ S, i = σ ⟨u, hu⟩ then G.nodeWeight u i else 0 } := rfl

@[simp] lemma nodePin_edgeWeight [Zero R] (G : DecoratedGraph V K R) (S : Set V) (σ : S → Fin K) :
    (G.nodePin S σ).edgeWeight = G.edgeWeight := rfl

lemma IsNonneg.nodePin [Zero R] [Preorder R] {G : DecoratedGraph V K R} (hG : G.IsNonneg)
    (S : Set V) (σ : S → Fin K) : (G.nodePin S σ).IsNonneg := by
  classical
  refine ⟨fun u i ↦ ?_, hG.2⟩; rw [nodePin_nodeWeight]
  split_ifs <;> [exact hG.1 u i; exact le_rfl]

@[simp] lemma nodePin_empty [Zero R] (G : DecoratedGraph V K R) (σ : (∅ : Set V) → Fin K) :
    G.nodePin ∅ σ = G := by
  refine DecoratedGraph.ext rfl ?_ rfl; funext u i; rw [nodePin_nodeWeight]; simp

lemma nodePin_nodePin_of_agree [Zero R] (G : DecoratedGraph V K R) {S T : Set V}
    {σ : S → Fin K} {τ : T → Fin K} (hagree : ColoringsAgree σ τ) :
    (G.nodePin S σ).nodePin T τ = G.nodePin (S ∪ T) (unionColoring σ τ) := by
  classical
  refine DecoratedGraph.ext rfl ?_ rfl; funext u i; simp only [nodePin_nodeWeight]
  have hu := forall_mem_union_eq_unionColoring_iff hagree u i
  split_ifs <;> first | rfl | tauto

/-- Unconditional coloring weight formula for `nodePin`: $w(\varphi)$ if $\varphi|_S = \sigma$,
and $0$ otherwise. -/
theorem homWeight_nodePin [Fintype V] [CommSemiring R] (G : DecoratedGraph V K R) (S : Set V)
    (σ : S → Fin K) (φ : V → Fin K) :
    (G.nodePin S σ).homWeight φ = by
      classical { exact if ∀ u : S, φ u.1 = σ u then G.homWeight φ else 0 } := by
  classical
  rw [(G.nodePin S σ).homWeight_eq_prod_edgeFinset, G.homWeight_eq_prod_edgeFinset]
  have hef : ∀ e, (G.nodePin S σ).edgeFactor φ e = G.edgeFactor φ e := fun e ↦ by
    induction e using Sym2.ind with | _ _ _ => rfl
  simp_rw [nodePin_graph, hef]; split_ifs with hφ
  · congr 1; refine Finset.prod_congr rfl fun u _ ↦ ?_
    rw [nodePin_nodeWeight]; split_ifs with h <;> [rfl; exact False.elim (h fun hu ↦ hφ ⟨u, hu⟩)]
  · push Not at hφ; obtain ⟨⟨u, huS⟩, hne⟩ := hφ
    have h0 : (G.nodePin S σ).nodeWeight u (φ u) = 0 := by
      rw [nodePin_nodeWeight]; split_ifs with h <;> [exact False.elim (hne (h huS)); rfl]
    rw [Finset.prod_eq_zero (Finset.mem_univ u) h0, zero_mul]

lemma partitionFun_nodePin_eq_sum_filter [Fintype V] [Fintype (V → Fin K)]
    [CommSemiring R] (G : DecoratedGraph V K R) (S : Set V) (σ : S → Fin K)
    [DecidablePred fun φ : V → Fin K ↦ ∀ u : S, φ u.1 = σ u] :
    (G.nodePin S σ).partitionFun =
      ∑ φ ∈ Finset.univ.filter (fun φ : V → Fin K ↦ ∀ u : S, φ u.1 = σ u), G.homWeight φ := by
  rw [(G.nodePin S σ).partitionFun_eq_sum, Finset.sum_filter]
  exact Fintype.sum_congr _ _ fun φ ↦ by rw [G.homWeight_nodePin S σ φ]; split_ifs <;> rfl

/-- Unconditional self-reducibility identity for `nodePin`:
$\mu(G, S, \sigma) = Z(\mathrm{nodePin}(G, S, \sigma)) / Z(G)$. -/
theorem marginalProb_eq_div_nodePin [Fintype V] (G : DecoratedGraph V K ℝ) (S : Set V)
    (σ : S → Fin K) :
    G.marginalProb S σ = (G.nodePin S σ).partitionFun / G.partitionFun := by
  classical
  rw [(G.nodePin S σ).partitionFun_eq_sum]
  simp_rw [G.homWeight_nodePin S σ, ← Finset.sum_filter]; rfl

/-- Unconditional conditional self-reducibility ratio for `nodePin` when $\sigma, \tau$ agree. -/
theorem condMarginalProb_eq_div_nodePin [Fintype V] (G : DecoratedGraph V K ℝ) {S T : Set V}
    {σ : S → Fin K} {τ : T → Fin K} (hagree : ColoringsAgree σ τ) :
    G.condMarginalProb S σ T τ =
      (G.nodePin (S ∪ T) (unionColoring σ τ)).partitionFun / (G.nodePin T τ).partitionFun := by
  classical
  rw [G.partitionFun_nodePin_eq_sum_filter (S ∪ T) (unionColoring σ τ),
    G.partitionFun_nodePin_eq_sum_filter T τ]
  change (∑ φ ∈ _, G.homWeight φ) / (∑ φ ∈ _, G.homWeight φ) = _
  congr 2; ext φ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (forall_eq_unionColoring_iff hagree φ).symm

/-- Conditioning on $(T, \tau)$ equals taking the marginal of $S$ in `G.nodePin T τ`. -/
theorem condMarginalProb_eq_nodePin_marginalProb [Fintype V] (G : DecoratedGraph V K ℝ)
    (S : Set V) (σ : S → Fin K) (T : Set V) (τ : T → Fin K) :
    G.condMarginalProb S σ T τ = (G.nodePin T τ).marginalProb S σ := by
  classical
  have hnum : (∑ φ ∈ Finset.univ.filter (fun φ : V → Fin K ↦ ∀ u : S, φ u.1 = σ u),
      (G.nodePin T τ).homWeight φ) =
      ∑ φ ∈ Finset.univ.filter (fun φ : V → Fin K ↦
        (∀ u : S, φ u.1 = σ u) ∧ ∀ v : T, φ v.1 = τ v), G.homWeight φ := by
    rw [Finset.sum_filter, Finset.sum_filter]
    exact Fintype.sum_congr _ _ fun φ ↦ by rw [G.homWeight_nodePin T τ φ]; split_ifs <;> tauto
  change (∑ φ ∈ _, G.homWeight φ) / (∑ φ ∈ _, G.homWeight φ) =
    (∑ φ ∈ _, (G.nodePin T τ).homWeight φ) / (G.nodePin T τ).partitionFun
  rw [hnum, G.partitionFun_nodePin_eq_sum_filter T τ]

/-- If a double node-pinning has positive partition function, $\eta$ and $\xi$ agree on
$\Lambda \cap U$. -/
theorem coloringsAgree_of_nodePin_nodePin_pos [Fintype V] {G : DecoratedGraph V K ℝ}
    {Λ U : Set V} {η : Λ → Fin K} {ξ : U → Fin K}
    (hpos : 0 < ((G.nodePin Λ η).nodePin U ξ).partitionFun) : ColoringsAgree η ξ := by
  classical
  by_contra hnot; rw [ColoringsAgree] at hnot; push Not at hnot
  obtain ⟨u, hΛ, hU, hne⟩ := hnot
  have hzero : ((G.nodePin Λ η).nodePin U ξ).partitionFun = 0 := by
    rw [((G.nodePin Λ η).nodePin U ξ).partitionFun_eq_sum]
    refine Finset.sum_eq_zero fun φ _ ↦ ?_
    rw [(G.nodePin Λ η).homWeight_nodePin U ξ φ, G.homWeight_nodePin Λ η φ]
    split_ifs with hφU hφΛ
    · exact False.elim (hne ((hφΛ ⟨u, hΛ⟩).symm.trans (hφU ⟨u, hU⟩)))
    · rfl
    · rfl
  linarith

/-- When every vertex of $S$ is non-isolated in $G$, the coloring weight in $G_{S,\sigma}$ equals
$w(\varphi)$ if $\varphi|_S = \sigma$ and $0$ otherwise. -/
theorem homWeight_edgePin [Fintype V] [CommSemiring R] (G : DecoratedGraph V K R) {S : Set V}
    (hiso : ∀ u ∈ S, ∃ v, G.graph.Adj u v) (σ : S → Fin K) (φ : V → Fin K) :
    (G.edgePin S σ).homWeight φ = by
      classical { exact if ∀ u : S, φ u.1 = σ u then G.homWeight φ else 0 } := by
  classical
  rw [(G.edgePin S σ).homWeight_eq_prod_edgeFinset, G.homWeight_eq_prod_edgeFinset]
  change (∏ u : V, G.nodeWeight u (φ u)) *
    (∏ e ∈ G.graph.edgeFinset, (G.edgePin S σ).edgeFactor φ e) = _
  split_ifs with hφ
  · congr 1; refine Finset.prod_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ u v =>
      simp only [edgeFactor_mk, edgePin_edgeWeight]
      split_ifs with h <;> [rfl; exact False.elim (h ⟨fun hu ↦ hφ ⟨u, hu⟩, fun hv ↦ hφ ⟨v, hv⟩⟩)]
  · push Not at hφ; obtain ⟨⟨u, huS⟩, hne⟩ := hφ; obtain ⟨v, hadj⟩ := hiso u huS
    have hzero : (G.edgePin S σ).edgeFactor φ s(u, v) = 0 := by
      simp only [edgeFactor_mk, edgePin_edgeWeight]
      split_ifs with h <;> [exact False.elim (hne (h.1 huS)); rfl]
    rw [Finset.prod_eq_zero (G.graph.mem_edgeFinset.mpr (G.graph.mem_edgeSet.mpr hadj)) hzero,
      mul_zero]

lemma partitionFun_edgePin_eq_nodePin [Fintype V] [CommSemiring R]
    (G : DecoratedGraph V K R) {S : Set V} (hiso : ∀ u ∈ S, ∃ v, G.graph.Adj u v)
    (σ : S → Fin K) : (G.edgePin S σ).partitionFun = (G.nodePin S σ).partitionFun := by
  classical
  rw [(G.edgePin S σ).partitionFun_eq_sum, (G.nodePin S σ).partitionFun_eq_sum]
  exact Finset.sum_congr rfl fun φ _ ↦ by rw [G.homWeight_edgePin hiso σ φ, G.homWeight_nodePin]

/-- Repaired edge-pinned self-reducibility identity under non-isolation of $S$. -/
theorem marginalProb_eq_div_edgePin [Fintype V] (G : DecoratedGraph V K ℝ) {S : Set V}
    (hiso : ∀ u ∈ S, ∃ v, G.graph.Adj u v) (σ : S → Fin K) :
    G.marginalProb S σ = (G.edgePin S σ).partitionFun / G.partitionFun := by
  rw [G.marginalProb_eq_div_nodePin S σ, G.partitionFun_edgePin_eq_nodePin hiso σ]

/-- Repaired conditional self-reducibility ratio under non-isolation of $S$ and $T$. -/
theorem condMarginalProb_eq_div_edgePin [Fintype V] (G : DecoratedGraph V K ℝ) {S T : Set V}
    (hisoS : ∀ u ∈ S, ∃ v, G.graph.Adj u v) (hisoT : ∀ v ∈ T, ∃ w, G.graph.Adj v w)
    {σ : S → Fin K} {τ : T → Fin K} (hagree : ColoringsAgree σ τ) :
    G.condMarginalProb S σ T τ =
      (G.edgePin (S ∪ T) (unionColoring σ τ)).partitionFun / (G.edgePin T τ).partitionFun := by
  have hisoST : ∀ w ∈ S ∪ T, ∃ z, G.graph.Adj w z := fun w hw ↦ hw.elim (hisoS w) (hisoT w)
  rw [G.condMarginalProb_eq_div_nodePin hagree, G.partitionFun_edgePin_eq_nodePin hisoST,
    G.partitionFun_edgePin_eq_nodePin hisoT]

/-- When every vertex of $T$ is non-isolated in $G$, conditioning on $(T, \tau)$ equals taking the
marginal of $S$ in $G_{T,\tau}$. -/
theorem condMarginalProb_eq_edgePin_marginalProb [Fintype V] (G : DecoratedGraph V K ℝ)
    (S : Set V) (σ : S → Fin K) {T : Set V} (hisoT : ∀ v ∈ T, ∃ w, G.graph.Adj v w)
    (τ : T → Fin K) : G.condMarginalProb S σ T τ = (G.edgePin T τ).marginalProb S σ := by
  classical
  rw [G.condMarginalProb_eq_nodePin_marginalProb S σ T τ]
  change (∑ φ ∈ _, (G.nodePin T τ).homWeight φ) / (G.nodePin T τ).partitionFun =
    (∑ φ ∈ _, (G.edgePin T τ).homWeight φ) / (G.edgePin T τ).partitionFun
  rw [G.partitionFun_edgePin_eq_nodePin hisoT τ]; congr 1
  exact Finset.sum_congr rfl fun φ _ ↦
    (G.homWeight_nodePin T τ φ).trans (G.homWeight_edgePin hisoT τ φ).symm

/-- If a double edge-pinning $((G_{\Lambda,\eta})_{U,\xi})$ has positive partition function and
every vertex of $U$ is non-isolated in $G$, then $\eta$ and $\xi$ agree on $\Lambda \cap U$. -/
theorem coloringsAgree_of_edgePin_edgePin_pos [Fintype V] {G : DecoratedGraph V K ℝ}
    {Λ U : Set V} {η : Λ → Fin K} {ξ : U → Fin K} (hisoU : ∀ u ∈ U, ∃ v, G.graph.Adj u v)
    (hpos : 0 < ((G.edgePin Λ η).edgePin U ξ).partitionFun) : ColoringsAgree η ξ := by
  classical
  by_contra hnot; rw [ColoringsAgree] at hnot; push Not at hnot
  obtain ⟨u, hΛ, hU, hne⟩ := hnot; obtain ⟨v, hadj⟩ := hisoU u hU
  have he : s(u, v) ∈ (G.edgePin Λ η).graph.edgeFinset :=
    G.graph.mem_edgeFinset.mpr (G.graph.mem_edgeSet.mpr hadj)
  have hzero : ((G.edgePin Λ η).edgePin U ξ).partitionFun = 0 := by
    rw [((G.edgePin Λ η).edgePin U ξ).partitionFun_eq_sum]
    refine Finset.sum_eq_zero fun φ _ ↦ ?_
    rw [(G.edgePin Λ η).homWeight_edgePin hisoU ξ φ]; split_ifs with hφ
    · rw [(G.edgePin Λ η).homWeight_eq_prod_edgeFinset]
      have hef : (G.edgePin Λ η).edgeFactor φ s(u, v) = 0 := by
        simp only [edgeFactor_mk, edgePin_edgeWeight]
        split_ifs with h <;> [exact False.elim (hne ((h.1 hΛ).symm.trans (hφ ⟨u, hU⟩))); rfl]
      rw [Finset.prod_eq_zero he hef, mul_zero]
    · rfl
  linarith

/-- Disproof of unguarded edge-pinned self-reducibility on the $1$-vertex edgeless graph. -/
theorem edgePin_partitionFun_div_ne_marginalProb :
    let G : DecoratedGraph (Fin 1) 2 ℝ :=
      { graph := ⊥, nodeWeight := fun _ _ ↦ 1, edgeWeight := fun _ _ _ _ ↦ 0,
        edgeWeight_symm := fun _ _ _ _ ↦ rfl }
    0 < G.partitionFun ∧
      (G.edgePin Set.univ (fun _ ↦ 0)).partitionFun / G.partitionFun ≠
        G.marginalProb Set.univ (fun _ ↦ 0) := by
  classical
  intro G
  have hemp : (⊥ : SimpleGraph (Fin 1)).edgeFinset = ∅ := by ext e; simp
  have hhomG : ∀ φ : Fin 1 → Fin 2, G.homWeight φ = 1 := fun φ ↦ by
    rw [G.homWeight_eq_prod_edgeFinset]; simp [G, hemp]
  have hhomPin : ∀ φ : Fin 1 → Fin 2, (G.edgePin Set.univ (fun _ ↦ 0)).homWeight φ = 1 := fun φ ↦ by
    have hempPin : (G.edgePin Set.univ (fun _ ↦ 0)).graph.edgeFinset = ∅ := by
      ext e; rw [(G.edgePin Set.univ (fun _ ↦ 0)).graph.mem_edgeFinset]; simp [G]
    rw [(G.edgePin Set.univ (fun _ ↦ 0)).homWeight_eq_prod_edgeFinset, hempPin]; simp [G]
  have hZG : G.partitionFun = 2 := by rw [G.partitionFun_eq_sum]; simp [hhomG]
  have hZPin : (G.edgePin Set.univ (fun _ ↦ 0)).partitionFun = 2 := by
    rw [(G.edgePin Set.univ (fun _ ↦ 0)).partitionFun_eq_sum]; simp [hhomPin]
  have hZNode : (G.nodePin Set.univ (fun _ ↦ 0)).partitionFun = 1 := by
    let e1 : Fin 2 ≃ (Fin 1 → Fin 2) :=
      { toFun := fun i _ ↦ i, invFun := fun φ ↦ φ 0, left_inv := fun _ ↦ rfl,
        right_inv := fun φ ↦ funext fun x ↦ by fin_cases x; rfl }
    rw [(G.nodePin Set.univ (fun _ ↦ 0)).partitionFun_eq_sum, ← Equiv.sum_comp e1,
      show (Finset.univ : Finset (Fin 2)) = {0, 1} from rfl, Finset.sum_pair (by decide)]
    simp [e1, G.homWeight_nodePin, hhomG]
  refine ⟨by linarith, ?_⟩
  rw [G.marginalProb_eq_div_nodePin Set.univ (fun _ ↦ 0), hZPin, hZG, hZNode]; norm_num

private lemma induce_nodePin_congr [Zero R] (G : DecoratedGraph V K R) {A B U : Set V}
    {α : A → Fin K} {β : B → Fin K}
    (hiff : ∀ (u : U) (i : Fin K), (∀ hu : u.1 ∈ A, i = α ⟨u.1, hu⟩) ↔
      ∀ hu : u.1 ∈ B, i = β ⟨u.1, hu⟩) :
    (G.nodePin A α).induce U = (G.nodePin B β).induce U := by
  refine DecoratedGraph.ext rfl (funext fun u ↦ funext fun i ↦ ?_) rfl
  simp only [induce_nodeWeight, nodePin_nodeWeight]
  have h := hiff u i; split_ifs <;> first | rfl | tauto

private lemma induce_nodePin_of_disjoint [Zero R] (G : DecoratedGraph V K R) {A B : Set V}
    (h : Disjoint B A) (α : A → Fin K) : (G.nodePin A α).induce B = G.induce B := by
  refine DecoratedGraph.ext rfl (funext fun u ↦ funext fun i ↦ ?_) rfl
  simp only [induce_nodeWeight, nodePin_nodeWeight]
  split_ifs with hu <;>
    [rfl; exact False.elim (hu fun huA ↦ False.elim (Set.disjoint_left.mp h u.2 huA))]

/-- Isolated vertices of $G$ inside $S$ that are disjoint from $T$ factor out of the conditional
marginal $\mu(G, S, \sigma \mid T, \tau)$ as an unconditional marginal product. -/
theorem condMarginalProb_eq_marginalProb_mul_nonIsolated [Fintype V] {G : DecoratedGraph V K ℝ}
    (hZ : G.partitionFun ≠ 0) {S T : Set V} (σ : S → Fin K) (τ : T → Fin K)
    (hdisj : Disjoint {u ∈ S | ∀ w, ¬ G.graph.Adj u w} T) :
    G.condMarginalProb S σ T τ =
      G.marginalProb {u ∈ S | ∀ w, ¬ G.graph.Adj u w} (fun u ↦ σ ⟨u.1, u.2.1⟩) *
        G.condMarginalProb {u ∈ S | ∃ w, G.graph.Adj u w} (fun u ↦ σ ⟨u.1, u.2.1⟩) T τ := by
  classical
  set I : Set V := {u ∈ S | ∀ w, ¬ G.graph.Adj u w}
  set N : Set V := {u ∈ S | ∃ w, G.graph.Adj u w}
  let σI : I → Fin K := fun u ↦ σ ⟨u.1, u.2.1⟩
  let σN : N → Fin K := fun u ↦ σ ⟨u.1, u.2.1⟩
  by_cases hagreeN : ColoringsAgree σN τ
  · have hagreeS : ColoringsAgree σ τ := fun u huS huT ↦ by
      by_cases hadj : ∃ w, G.graph.Adj u w
      · exact hagreeN u ⟨huS, hadj⟩ huT
      · push Not at hadj; exact False.elim (Set.disjoint_left.mp hdisj ⟨huS, hadj⟩ huT)
    have hI : ∀ u ∈ I, ∀ w, ¬ G.graph.Adj u w := fun _ hu ↦ hu.2
    have hZG := partitionFun_eq_induce_mul_compl G hI
    have hZI : (G.induce I).partitionFun ≠ 0 := left_ne_zero_of_mul (hZG ▸ hZ)
    have hZIc : (G.induce Iᶜ).partitionFun ≠ 0 := right_ne_zero_of_mul (hZG ▸ hZ)
    have hmI : G.marginalProb I σI =
        ((G.nodePin I σI).induce I).partitionFun / (G.induce I).partitionFun := by
      rw [G.marginalProb_eq_div_nodePin I σI, partitionFun_eq_induce_mul_compl (G.nodePin I σI) hI,
        G.induce_nodePin_of_disjoint disjoint_compl_left σI, hZG, mul_div_mul_right _ _ hZIc]
    have hdisjNT : Disjoint I (N ∪ T) := Set.disjoint_union_right.mpr
      ⟨Set.disjoint_left.mpr fun _ huI huN ↦ by obtain ⟨w, hw⟩ := huN.2; exact huI.2 w hw, hdisj⟩
    have hindI : (G.nodePin (S ∪ T) (unionColoring σ τ)).induce I =
        (G.nodePin I σI).induce I := G.induce_nodePin_congr fun u i ↦ by
      rw [forall_mem_union_eq_unionColoring_iff hagreeS]
      exact ⟨fun ⟨hS, _⟩ _ ↦ hS u.2.1, fun h ↦
        ⟨fun _ ↦ h u.2, fun huT ↦ False.elim (Set.disjoint_left.mp hdisj u.2 huT)⟩⟩
    have hindIc : (G.nodePin (S ∪ T) (unionColoring σ τ)).induce Iᶜ =
        (G.nodePin (N ∪ T) (unionColoring σN τ)).induce Iᶜ := G.induce_nodePin_congr fun u i ↦ by
      rw [forall_mem_union_eq_unionColoring_iff hagreeS,
        forall_mem_union_eq_unionColoring_iff hagreeN]
      exact and_congr_left' ⟨fun hS huN ↦ hS huN.1, fun hN huS ↦
        hN ⟨huS, Classical.not_forall_not.mp fun hall ↦ u.2 ⟨huS, hall⟩⟩⟩
    rw [G.condMarginalProb_eq_div_nodePin hagreeS, G.condMarginalProb_eq_div_nodePin hagreeN, hmI,
      partitionFun_eq_induce_mul_compl (G.nodePin (S ∪ T) (unionColoring σ τ)) hI,
      partitionFun_eq_induce_mul_compl (G.nodePin (N ∪ T) (unionColoring σN τ)) hI,
      partitionFun_eq_induce_mul_compl (G.nodePin T τ) hI,
      hindI, hindIc, G.induce_nodePin_of_disjoint hdisjNT, G.induce_nodePin_of_disjoint hdisj,
      mul_div_mul_left _ _ hZI, div_mul_div_comm]
  · rw [G.condMarginalProb_eq_zero_of_not_agree (fun h ↦ hagreeN fun u huN huT ↦ h u huN.1 huT),
      G.condMarginalProb_eq_zero_of_not_agree hagreeN, mul_zero]

end Pinning
end GibbsAndPinning

end DecoratedGraph

end Papers.arxiv_2011_04915
