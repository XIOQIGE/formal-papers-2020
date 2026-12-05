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

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Basic
public import Papers.arxiv_2011_04915.TypeIPseudoMarginal

import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spatial Mixing, Clique-Union Counterexample, and Type I Asymptotic Strong Spatial Mixing

Feasible boundary colorings, $R$-range correlation dependence $\rho_R(G, S)$, Spatial Mixing (SM),
Strong Spatial Mixing (SSM), and asymptotic SSM on decorated graph sequences; the disjoint
$(d+1)$-clique union counterexample showing that SSM does not imply zero-freeness on bounded-degree
graphs; quantitative and asymptotic Type I correlation decay from truncated log-Taylor
approximations; and a concrete non-vacuous $1$-dimensional lattice witness on $P_{n+2}$ at fugacity
$\lambda = 1/10$ and radius $R_n = \lfloor (\log(n+2))^3 \rfloor$.

## Main declarations

* `DecoratedGraph.feasibleBoundarySet`, `DecoratedGraph.feasibleBoundarySet_nonempty`,
  `DecoratedGraph.rangeDependence`, `DecoratedGraph.rangeDependence_nonneg`,
  `DecoratedGraph.abs_condMarginalProb_sub_le_rangeDependence`,
  `DecoratedGraph.rangeDependence_le_iff`,
  `DecoratedGraph.rangeDependence_eq_zero_of_setMetricSphere_eq_empty`,
  `DecoratedGraph.condMarginalProb_setMetricSphere_eq_nodePin`,
  `DecoratedGraph.condMarginalProb_setMetricSphere_eq_edgePin`
* `ExhibitsSM`, `ExhibitsSSM`, `ExhibitsEdgeSSM`, `ExhibitsSSM.exhibitsSM`,
  `ExhibitsEdgeSSM.exhibitsSM`, `DecoratedGraph.supNodePinnedRangeDependence`,
  `DecoratedGraph.supEdgePinnedRangeDependence`, `ExhibitsAsymptoticSSM`,
  `ExhibitsEdgeAsymptoticSSM`, `exhibitsAsymptoticSSM_of_eventually_le`,
  `exhibitsEdgeAsymptoticSSM_of_eventually_le`, `exhibitsAsymptoticSSM_iff`,
  `exhibitsEdgeAsymptoticSSM_iff`
* `cliqueUnionGraph`, `cliqueUnionGraph_isRegularOfDegree`,
  `typeIPartitionPoly_cliqueUnionGraph`, `cliqueUnionGraph_not_zeroFree_and_exhibitsSSM`
* `DecoratedGraph.nodePin_nodePin_eq_union`,
  `DecoratedGraph.exp_realTruncLogTaylor_typeIPinnedPoly_div_eq`,
  `DecoratedGraph.rangeDependence_nodePin_hardCoreDecorated_le`,
  `exhibitsAsymptoticSSM_hardCoreDecorated_of_taylorApprox`
* `typeIPartitionPoly_ne_zero_of_card_neighborFinset_le_two`,
  `typeIPinnedPoly_pathGraph_ne_zero`, `exhibitsAsymptoticSSM_pathGraph_hardCore`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2011.04915`):
* `section:Introduction` (`main.tex:373-379`, disjoint union of $(d+1)$-cliques) —
  `cliqueUnionGraph`, `cliqueUnionGraph_isRegularOfDegree`,
  `typeIPartitionPoly_cliqueUnionGraph`, `cliqueUnionGraph_not_zeroFree_and_exhibitsSSM`
* `section:main-result`, `eq:R-range-dependence` — `DecoratedGraph.feasibleBoundarySet`,
  `DecoratedGraph.rangeDependence`, `ExhibitsSM`, `ExhibitsSSM`, `ExhibitsEdgeSSM`,
  `ExhibitsAsymptoticSSM`, `ExhibitsEdgeAsymptoticSSM`
* `coro:Main-corollary`, `T_m-approx-II`, `eq:rho-limit-zero` (Type I) —
  `DecoratedGraph.exp_realTruncLogTaylor_typeIPinnedPoly_div_eq`,
  `DecoratedGraph.rangeDependence_nodePin_hardCoreDecorated_le`,
  `exhibitsAsymptoticSSM_hardCoreDecorated_of_taylorApprox`,
  `exhibitsAsymptoticSSM_pathGraph_hardCore`
-/

@[expose] public section

namespace Papers.arxiv_2011_04915

open SimpleGraph
open scoped Polynomial

namespace DecoratedGraph

section RangeDependence
variable {V : Type*} {K : ℕ}

/-- Feasible boundary assignments $\tau : \partial B(S, R) \to \mathrm{Fin}\,K$ having nonzero
marginal probability $\mu(G, \partial B(S, R), \tau) \neq 0$. -/
def feasibleBoundarySet [Fintype V] (G : DecoratedGraph V K ℝ) (S : Set V) (R : ℕ) :
    Set (setMetricSphere G.graph S R → Fin K) :=
  {τ | G.marginalProb (setMetricSphere G.graph S R) τ ≠ 0}

@[simp, grind =]
lemma mem_feasibleBoundarySet_iff [Fintype V] {G : DecoratedGraph V K ℝ} {S : Set V} {R : ℕ}
    {τ : setMetricSphere G.graph S R → Fin K} :
    τ ∈ G.feasibleBoundarySet S R ↔ G.marginalProb (setMetricSphere G.graph S R) τ ≠ 0 := Iff.rfl

/-- Whenever $Z(G) \neq 0$, at least one boundary assignment on $\partial B(S, R)$ has nonzero
marginal probability. -/
theorem feasibleBoundarySet_nonempty [Fintype V] {G : DecoratedGraph V K ℝ}
    (hZ : G.partitionFun ≠ 0) (S : Set V) (R : ℕ) :
    (G.feasibleBoundarySet S R).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hsum := G.sum_marginalProb_eq_one hZ (setMetricSphere G.graph S R)
  have h0 : (∑ᶠ τ : setMetricSphere G.graph S R → Fin K,
      G.marginalProb (setMetricSphere G.graph S R) τ) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun τ ↦ by
      by_contra hne; exact Set.notMem_empty τ (hemp ▸ hne)
  exact zero_ne_one (h0.symm.trans hsum)

/-- Maximum sensitivity $\rho_R(G, S)$ of the conditional marginal distribution on $S$ across
feasible boundary assignments $\tau_1, \tau_2 \in \mathrm{feasibleBoundarySet}(G, S, R)$. -/
noncomputable def rangeDependence [Fintype V] (G : DecoratedGraph V K ℝ) (S : Set V)
    (R : ℕ) : ℝ := by
  classical
  let feas := Finset.univ.filter fun τ : setMetricSphere G.graph S R → Fin K ↦
    G.marginalProb (setMetricSphere G.graph S R) τ ≠ 0
  exact (Finset.univ ×ˢ (feas ×ˢ feas)).fold max (0 : ℝ) fun p ↦
    |G.condMarginalProb S p.1 (setMetricSphere G.graph S R) p.2.1 -
      G.condMarginalProb S p.1 (setMetricSphere G.graph S R) p.2.2|

/-- Characterization of upper bounds $B \ge 0$ on `G.rangeDependence S R` across colorings
$\sigma : S \to \mathrm{Fin}\,K$ and feasible boundary pairs $\tau_1, \tau_2$. -/
theorem rangeDependence_le_iff [Fintype V] (G : DecoratedGraph V K ℝ) (S : Set V) (R : ℕ)
    {B : ℝ} (hB : 0 ≤ B) :
    G.rangeDependence S R ≤ B ↔
      ∀ (σ : S → Fin K) (τ₁ : setMetricSphere G.graph S R → Fin K),
        τ₁ ∈ G.feasibleBoundarySet S R →
        ∀ (τ₂ : setMetricSphere G.graph S R → Fin K),
          τ₂ ∈ G.feasibleBoundarySet S R →
          |G.condMarginalProb S σ (setMetricSphere G.graph S R) τ₁ -
            G.condMarginalProb S σ (setMetricSphere G.graph S R) τ₂| ≤ B := by
  classical
  unfold rangeDependence; dsimp only; rw [Finset.fold_max_le]
  simp only [hB, true_and, Prod.forall, Finset.mem_product, Finset.mem_univ, Finset.mem_filter,
    mem_feasibleBoundarySet_iff]
  exact ⟨fun h σ τ₁ h₁ τ₂ h₂ ↦ h σ τ₁ τ₂ ⟨h₁, h₂⟩, fun h σ τ₁ τ₂ ⟨h₁, h₂⟩ ↦ h σ τ₁ h₁ τ₂ h₂⟩

/-- The $R$-range dependence $\rho_R(G, S)$ is always nonnegative. -/
theorem rangeDependence_nonneg [Fintype V] (G : DecoratedGraph V K ℝ) (S : Set V) (R : ℕ) :
    0 ≤ G.rangeDependence S R := by
  classical
  unfold rangeDependence; exact Finset.le_fold_max (0 : ℝ) |>.mpr (.inl le_rfl)

/-- Pointwise bound on conditional marginal differences by `G.rangeDependence S R`. -/
theorem abs_condMarginalProb_sub_le_rangeDependence [Fintype V] (G : DecoratedGraph V K ℝ)
    (S : Set V) (R : ℕ) (σ : S → Fin K) {τ₁ τ₂ : setMetricSphere G.graph S R → Fin K}
    (hτ₁ : τ₁ ∈ G.feasibleBoundarySet S R) (hτ₂ : τ₂ ∈ G.feasibleBoundarySet S R) :
    |G.condMarginalProb S σ (setMetricSphere G.graph S R) τ₁ -
      G.condMarginalProb S σ (setMetricSphere G.graph S R) τ₂| ≤ G.rangeDependence S R :=
  (G.rangeDependence_le_iff S R (G.rangeDependence_nonneg S R)).mp le_rfl σ τ₁ hτ₁ τ₂ hτ₂

private lemma rangeDependence_le_one_of_isNonneg [Fintype V] {G : DecoratedGraph V K ℝ}
    (hG : G.IsNonneg) (S : Set V) (R : ℕ) : G.rangeDependence S R ≤ 1 :=
  (G.rangeDependence_le_iff S R zero_le_one).mpr fun σ τ₁ _ τ₂ _ ↦ abs_le.mpr
    ⟨by linarith [G.condMarginalProb_nonneg hG S σ (setMetricSphere G.graph S R) τ₁,
        G.condMarginalProb_le_one hG S σ (setMetricSphere G.graph S R) τ₂],
     by linarith [G.condMarginalProb_le_one hG S σ (setMetricSphere G.graph S R) τ₁,
        G.condMarginalProb_nonneg hG S σ (setMetricSphere G.graph S R) τ₂]⟩

/-- When the metric sphere $\partial B(S, R)$ is empty, `G.rangeDependence S R` vanishes. -/
theorem rangeDependence_eq_zero_of_setMetricSphere_eq_empty [Fintype V] (G : DecoratedGraph V K ℝ)
    {S : Set V} {R : ℕ} (h : setMetricSphere G.graph S R = ∅) :
    G.rangeDependence S R = 0 := by
  refine le_antisymm ((G.rangeDependence_le_iff S R le_rfl).mpr fun σ τ₁ _ τ₂ _ ↦ ?_)
    (G.rangeDependence_nonneg S R)
  have heq : τ₁ = τ₂ := funext fun u ↦ False.elim (Set.notMem_empty u.1 (h ▸ u.2))
  rw [heq, sub_self, abs_zero]

/-- Self-reducibility rewrite of boundary-conditioned marginals on $\partial B(S, R)$ via
`nodePin`. -/
theorem condMarginalProb_setMetricSphere_eq_nodePin [Fintype V] (G : DecoratedGraph V K ℝ)
    (S : Set V) (σ : S → Fin K) (R : ℕ) (τ : setMetricSphere G.graph S R → Fin K) :
    G.condMarginalProb S σ (setMetricSphere G.graph S R) τ =
      (G.nodePin (setMetricSphere G.graph S R) τ).marginalProb S σ :=
  G.condMarginalProb_eq_nodePin_marginalProb S σ (setMetricSphere G.graph S R) τ

/-- Self-reducibility rewrite of boundary-conditioned marginals on $\partial B(S, R)$ via `edgePin`
whenever $R \ge 1$. -/
theorem condMarginalProb_setMetricSphere_eq_edgePin [Fintype V] (G : DecoratedGraph V K ℝ)
    (S : Set V) (σ : S → Fin K) {R : ℕ} (hR : 1 ≤ R)
    (τ : setMetricSphere G.graph S R → Fin K) :
    G.condMarginalProb S σ (setMetricSphere G.graph S R) τ =
      (G.edgePin (setMetricSphere G.graph S R) τ).marginalProb S σ :=
  G.condMarginalProb_eq_edgePin_marginalProb S σ
    (fun _ hv ↦ (exists_adj_of_mem_setMetricSphere hR hv).imp fun _ h ↦ h.symm) τ

end RangeDependence
end DecoratedGraph

/-! ### Spatial Mixing, Strong Spatial Mixing, and asymptotic SSM -/

/-- Uniform Spatial Mixing (SM) for an indexed family of finite decorated graphs. -/
def ExhibitsSM {ι : Type*} {V : ι → Type*} [∀ i, Fintype (V i)] {K : ℕ}
    (G : ∀ i, DecoratedGraph (V i) K ℝ) : Prop :=
  ∃ ρStar : ℕ → ℝ, Filter.Tendsto ρStar Filter.atTop (nhds 0) ∧
    ∀ ⦃R : ℕ⦄, 1 ≤ R → ∀ (i : ι) (S : Set (V i)), (G i).rangeDependence S R ≤ ρStar R

/-- Uniform Strong Spatial Mixing (SSM) under node-pinning across all feasible pinnings. -/
def ExhibitsSSM {ι : Type*} {V : ι → Type*} [∀ i, Fintype (V i)] {K : ℕ}
    (G : ∀ i, DecoratedGraph (V i) K ℝ) : Prop :=
  ∃ ρStar : ℕ → ℝ, Filter.Tendsto ρStar Filter.atTop (nhds 0) ∧
    ∀ ⦃R : ℕ⦄, 1 ≤ R → ∀ (i : ι) (S Λ : Set (V i)) (η : Λ → Fin K),
      ((G i).nodePin Λ η).partitionFun ≠ 0 →
        ((G i).nodePin Λ η).rangeDependence S R ≤ ρStar R

/-- Uniform Strong Spatial Mixing under edge-pinning (`edgePin`) across all feasible pinnings. -/
def ExhibitsEdgeSSM {ι : Type*} {V : ι → Type*} [∀ i, Fintype (V i)] {K : ℕ}
    (G : ∀ i, DecoratedGraph (V i) K ℝ) : Prop :=
  ∃ ρStar : ℕ → ℝ, Filter.Tendsto ρStar Filter.atTop (nhds 0) ∧
    ∀ ⦃R : ℕ⦄, 1 ≤ R → ∀ (i : ι) (S Λ : Set (V i)) (η : Λ → Fin K),
      ((G i).edgePin Λ η).partitionFun ≠ 0 →
        ((G i).edgePin Λ η).rangeDependence S R ≤ ρStar R

/-- Node-pinned Strong Spatial Mixing implies Spatial Mixing when all partition functions are
nonzero. -/
theorem ExhibitsSSM.exhibitsSM {ι : Type*} {V : ι → Type*} [∀ i, Fintype (V i)] {K : ℕ}
    {G : ∀ i, DecoratedGraph (V i) K ℝ} (hSSM : ExhibitsSSM G)
    (hZ : ∀ i, (G i).partitionFun ≠ 0) : ExhibitsSM G := by
  obtain ⟨ρStar, hlim, hbound⟩ := hSSM
  refine ⟨ρStar, hlim, fun R hR i S ↦ ?_⟩
  let η₀ : (∅ : Set (V i)) → Fin K := fun x ↦ False.elim x.2
  simpa using hbound hR i S ∅ η₀ (by simpa using hZ i)

/-- Edge-pinned Strong Spatial Mixing implies Spatial Mixing when all partition functions are
nonzero. -/
theorem ExhibitsEdgeSSM.exhibitsSM {ι : Type*} {V : ι → Type*} [∀ i, Fintype (V i)] {K : ℕ}
    {G : ∀ i, DecoratedGraph (V i) K ℝ} (hSSM : ExhibitsEdgeSSM G)
    (hZ : ∀ i, (G i).partitionFun ≠ 0) : ExhibitsSM G := by
  obtain ⟨ρStar, hlim, hbound⟩ := hSSM
  refine ⟨ρStar, hlim, fun R hR i S ↦ ?_⟩
  let η₀ : (∅ : Set (V i)) → Fin K := fun x ↦ False.elim x.2
  simpa using hbound hR i S ∅ η₀ (by simpa using hZ i)

namespace DecoratedGraph
section SupPinned
variable {W : Type*} {K : ℕ}

private lemma nodePin_coe_toFinset (H : DecoratedGraph W K ℝ) (Λ : Set W)
    (η : Λ → Fin K) [Fintype Λ] :
    H.nodePin (Λ.toFinset : Set W) (fun u ↦ η ⟨u.1, Set.mem_toFinset.mp u.2⟩) =
      H.nodePin Λ η := by
  classical
  refine DecoratedGraph.ext rfl (funext fun u ↦ funext fun i ↦ ?_) rfl
  rw [nodePin_nodeWeight, nodePin_nodeWeight]
  have hiff : (∀ hu : u ∈ (Λ.toFinset : Set W), i = η ⟨u, Set.mem_toFinset.mp hu⟩) ↔
      ∀ hu : u ∈ Λ, i = η ⟨u, hu⟩ :=
    ⟨fun h hu ↦ h (Finset.mem_coe.mpr (Set.mem_toFinset.mpr hu)),
     fun h hu ↦ h (Set.mem_toFinset.mp (Finset.mem_coe.mp hu))⟩
  split_ifs <;> first | rfl | tauto

private lemma edgePin_coe_toFinset (H : DecoratedGraph W K ℝ) (Λ : Set W)
    (η : Λ → Fin K) [Fintype Λ] :
    H.edgePin (Λ.toFinset : Set W) (fun u ↦ η ⟨u.1, Set.mem_toFinset.mp u.2⟩) =
      H.edgePin Λ η := by
  classical
  refine DecoratedGraph.ext rfl rfl (funext fun u ↦ funext fun v ↦ funext fun i ↦ funext fun j ↦ ?_)
  rw [edgePin_edgeWeight, edgePin_edgeWeight]
  have hiff : ((∀ hu : u ∈ (Λ.toFinset : Set W), i = η ⟨u, Set.mem_toFinset.mp hu⟩) ∧
      ∀ hv : v ∈ (Λ.toFinset : Set W), j = η ⟨v, Set.mem_toFinset.mp hv⟩) ↔
      (∀ hu : u ∈ Λ, i = η ⟨u, hu⟩) ∧ ∀ hv : v ∈ Λ, j = η ⟨v, hv⟩ :=
    ⟨fun ⟨hu, hv⟩ ↦ ⟨fun h ↦ hu (Finset.mem_coe.mpr (Set.mem_toFinset.mpr h)),
        fun h ↦ hv (Finset.mem_coe.mpr (Set.mem_toFinset.mpr h))⟩,
     fun ⟨hu, hv⟩ ↦ ⟨fun h ↦ hu (Set.mem_toFinset.mp (Finset.mem_coe.mp h)),
        fun h ↦ hv (Set.mem_toFinset.mp (Finset.mem_coe.mp h))⟩⟩
  split_ifs <;> first | rfl | tauto

/-- Finite supremum over all subsets $S, \Lambda \subseteq W$ and feasible node-pinnings
$\eta : \Lambda \to \mathrm{Fin}\,K$ of $\rho_r(\mathrm{nodePin}(H, \Lambda, \eta), S)$. -/
noncomputable def supNodePinnedRangeDependence [Fintype W] (H : DecoratedGraph W K ℝ)
    (r : ℕ) : ℝ := by
  classical
  let dom := (Finset.univ : Finset (Finset W × Σ Λ : Finset W, ↥(Λ : Set W) → Fin K)).filter
    fun p ↦ (H.nodePin (p.2.1 : Set W) p.2.2).partitionFun ≠ 0
  exact dom.fold max (0 : ℝ) fun p ↦
    (H.nodePin (p.2.1 : Set W) p.2.2).rangeDependence (p.1 : Set W) r

lemma supNodePinnedRangeDependence_nonneg [Fintype W] (H : DecoratedGraph W K ℝ) (r : ℕ) :
    0 ≤ H.supNodePinnedRangeDependence r := by
  classical
  unfold supNodePinnedRangeDependence; exact Finset.le_fold_max (0 : ℝ) |>.mpr (.inl le_rfl)

theorem supNodePinnedRangeDependence_le_iff [Fintype W] (H : DecoratedGraph W K ℝ) (r : ℕ)
    {B : ℝ} (hB : 0 ≤ B) :
    H.supNodePinnedRangeDependence r ≤ B ↔
      ∀ (S Λ : Set W) (η : Λ → Fin K), (H.nodePin Λ η).partitionFun ≠ 0 →
        (H.nodePin Λ η).rangeDependence S r ≤ B := by
  classical
  unfold supNodePinnedRangeDependence; dsimp only; rw [Finset.fold_max_le]
  simp only [hB, true_and, Prod.forall, Sigma.forall, Finset.mem_filter, Finset.mem_univ]
  refine ⟨fun h S Λ η hZ ↦ ?_, fun h S Λ η hZ ↦ h (S : Set W) (Λ : Set W) η hZ⟩
  have hpin := H.nodePin_coe_toFinset Λ η
  have h1 := h S.toFinset Λ.toFinset (fun u ↦ η ⟨u.1, Set.mem_toFinset.mp u.2⟩) (hpin.symm ▸ hZ)
  rwa [hpin, Set.coe_toFinset] at h1

/-- Finite supremum over all subsets $S, \Lambda \subseteq W$ and feasible edge-pinnings
$\eta : \Lambda \to \mathrm{Fin}\,K$ of $\rho_r(\mathrm{edgePin}(H, \Lambda, \eta), S)$. -/
noncomputable def supEdgePinnedRangeDependence [Fintype W] (H : DecoratedGraph W K ℝ)
    (r : ℕ) : ℝ := by
  classical
  let dom := (Finset.univ : Finset (Finset W × Σ Λ : Finset W, ↥(Λ : Set W) → Fin K)).filter
    fun p ↦ (H.edgePin (p.2.1 : Set W) p.2.2).partitionFun ≠ 0
  exact dom.fold max (0 : ℝ) fun p ↦
    (H.edgePin (p.2.1 : Set W) p.2.2).rangeDependence (p.1 : Set W) r

lemma supEdgePinnedRangeDependence_nonneg [Fintype W] (H : DecoratedGraph W K ℝ) (r : ℕ) :
    0 ≤ H.supEdgePinnedRangeDependence r := by
  classical
  unfold supEdgePinnedRangeDependence; exact Finset.le_fold_max (0 : ℝ) |>.mpr (.inl le_rfl)

theorem supEdgePinnedRangeDependence_le_iff [Fintype W] (H : DecoratedGraph W K ℝ) (r : ℕ)
    {B : ℝ} (hB : 0 ≤ B) :
    H.supEdgePinnedRangeDependence r ≤ B ↔
      ∀ (S Λ : Set W) (η : Λ → Fin K), (H.edgePin Λ η).partitionFun ≠ 0 →
        (H.edgePin Λ η).rangeDependence S r ≤ B := by
  classical
  unfold supEdgePinnedRangeDependence; dsimp only; rw [Finset.fold_max_le]
  simp only [hB, true_and, Prod.forall, Sigma.forall, Finset.mem_filter, Finset.mem_univ]
  refine ⟨fun h S Λ η hZ ↦ ?_, fun h S Λ η hZ ↦ h (S : Set W) (Λ : Set W) η hZ⟩
  have hpin := H.edgePin_coe_toFinset Λ η
  have h1 := h S.toFinset Λ.toFinset (fun u ↦ η ⟨u.1, Set.mem_toFinset.mp u.2⟩) (hpin.symm ▸ hZ)
  rwa [hpin, Set.coe_toFinset] at h1

end SupPinned
end DecoratedGraph

/-- Asymptotic Strong Spatial Mixing (under `nodePin`) for a sequence of decorated graphs $G_n$ at
radii $R_n \to \infty$. -/
def ExhibitsAsymptoticSSM {V : ℕ → Type*} [∀ n, Fintype (V n)] {K : ℕ}
    (G : ∀ n, DecoratedGraph (V n) K ℝ) (R : ℕ → ℕ) : Prop :=
  Filter.Tendsto R Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun n ↦ (G n).supNodePinnedRangeDependence (R n)) Filter.atTop (nhds 0)

/-- Asymptotic Strong Spatial Mixing (under `edgePin`) for a sequence of decorated graphs $G_n$ at
radii $R_n \to \infty$. -/
def ExhibitsEdgeAsymptoticSSM {V : ℕ → Type*} [∀ n, Fintype (V n)] {K : ℕ}
    (G : ∀ n, DecoratedGraph (V n) K ℝ) (R : ℕ → ℕ) : Prop :=
  Filter.Tendsto R Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun n ↦ (G n).supEdgePinnedRangeDependence (R n)) Filter.atTop (nhds 0)

/-- Pointwise-in-$(S, \Lambda, \eta)$ characterization of `ExhibitsAsymptoticSSM`. -/
theorem exhibitsAsymptoticSSM_iff {V : ℕ → Type*} [∀ n, Fintype (V n)] {K : ℕ}
    (G : ∀ n, DecoratedGraph (V n) K ℝ) (R : ℕ → ℕ) :
    ExhibitsAsymptoticSSM G R ↔
      Filter.Tendsto R Filter.atTop Filter.atTop ∧
        ∀ δ : ℝ, 0 < δ → ∀ᶠ n in Filter.atTop, ∀ (S Λ : Set (V n)) (η : Λ → Fin K),
          ((G n).nodePin Λ η).partitionFun ≠ 0 →
            ((G n).nodePin Λ η).rangeDependence S (R n) ≤ δ := by
  unfold ExhibitsAsymptoticSSM; rw [and_congr_right_iff]; intro _; rw [tendsto_order]
  exact ⟨fun ⟨_, hhi⟩ δ hδ ↦ (hhi δ hδ).mono fun n hn ↦
      ((G n).supNodePinnedRangeDependence_le_iff (R n) hδ.le).mp hn.le,
    fun h ↦ ⟨fun b hb ↦ Filter.Eventually.of_forall fun n ↦
        hb.trans_le ((G n).supNodePinnedRangeDependence_nonneg (R n)),
      fun b hb ↦ (h (b / 2) (half_pos hb)).mono fun n hn ↦
        (((G n).supNodePinnedRangeDependence_le_iff (R n) (half_pos hb).le).mpr hn).trans_lt
          (half_lt_self hb)⟩⟩

/-- Introduction rule for `ExhibitsAsymptoticSSM` from eventual uniform upper bounds. -/
theorem exhibitsAsymptoticSSM_of_eventually_le {V : ℕ → Type*} [∀ n, Fintype (V n)] {K : ℕ}
    {G : ∀ n, DecoratedGraph (V n) K ℝ} {R : ℕ → ℕ}
    (hR : Filter.Tendsto R Filter.atTop Filter.atTop)
    (hbound : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in Filter.atTop, ∀ (S Λ : Set (V n)) (η : Λ → Fin K),
      ((G n).nodePin Λ η).partitionFun ≠ 0 →
        ((G n).nodePin Λ η).rangeDependence S (R n) ≤ δ) :
    ExhibitsAsymptoticSSM G R :=
  (exhibitsAsymptoticSSM_iff G R).mpr ⟨hR, hbound⟩

/-- Pointwise-in-$(S, \Lambda, \eta)$ characterization of `ExhibitsEdgeAsymptoticSSM`. -/
theorem exhibitsEdgeAsymptoticSSM_iff {V : ℕ → Type*} [∀ n, Fintype (V n)] {K : ℕ}
    (G : ∀ n, DecoratedGraph (V n) K ℝ) (R : ℕ → ℕ) :
    ExhibitsEdgeAsymptoticSSM G R ↔
      Filter.Tendsto R Filter.atTop Filter.atTop ∧
        ∀ δ : ℝ, 0 < δ → ∀ᶠ n in Filter.atTop, ∀ (S Λ : Set (V n)) (η : Λ → Fin K),
          ((G n).edgePin Λ η).partitionFun ≠ 0 →
            ((G n).edgePin Λ η).rangeDependence S (R n) ≤ δ := by
  unfold ExhibitsEdgeAsymptoticSSM; rw [and_congr_right_iff]; intro _; rw [tendsto_order]
  exact ⟨fun ⟨_, hhi⟩ δ hδ ↦ (hhi δ hδ).mono fun n hn ↦
      ((G n).supEdgePinnedRangeDependence_le_iff (R n) hδ.le).mp hn.le,
    fun h ↦ ⟨fun b hb ↦ Filter.Eventually.of_forall fun n ↦
        hb.trans_le ((G n).supEdgePinnedRangeDependence_nonneg (R n)),
      fun b hb ↦ (h (b / 2) (half_pos hb)).mono fun n hn ↦
        (((G n).supEdgePinnedRangeDependence_le_iff (R n) (half_pos hb).le).mpr hn).trans_lt
          (half_lt_self hb)⟩⟩

/-- Introduction rule for `ExhibitsEdgeAsymptoticSSM` from eventual uniform upper bounds. -/
theorem exhibitsEdgeAsymptoticSSM_of_eventually_le {V : ℕ → Type*} [∀ n, Fintype (V n)] {K : ℕ}
    {G : ∀ n, DecoratedGraph (V n) K ℝ} {R : ℕ → ℕ}
    (hR : Filter.Tendsto R Filter.atTop Filter.atTop)
    (hbound : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in Filter.atTop, ∀ (S Λ : Set (V n)) (η : Λ → Fin K),
      ((G n).edgePin Λ η).partitionFun ≠ 0 →
        ((G n).edgePin Λ η).rangeDependence S (R n) ≤ δ) :
    ExhibitsEdgeAsymptoticSSM G R :=
  (exhibitsEdgeAsymptoticSSM_iff G R).mpr ⟨hR, hbound⟩

/-! ### Disjoint clique-union counterexample to the converse -/

/-- Disjoint union of $k$ complete graphs $K_{d+1}$ on vertex set $\mathrm{Fin}\,k \times
\mathrm{Fin}\,(d + 1)$. -/
def cliqueUnionGraph (k d : ℕ) : SimpleGraph (Fin k × Fin (d + 1)) where
  Adj p q := p.1 = q.1 ∧ p.2 ≠ q.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

@[simp, grind =]
lemma cliqueUnionGraph_adj {k d : ℕ} {p q : Fin k × Fin (d + 1)} :
    (cliqueUnionGraph k d).Adj p q ↔ p.1 = q.1 ∧ p.2 ≠ q.2 := Iff.rfl

instance instDecidableRelCliqueUnionGraphAdj (k d : ℕ) :
    DecidableRel (cliqueUnionGraph k d).Adj :=
  fun p q ↦ inferInstanceAs (Decidable (p.1 = q.1 ∧ p.2 ≠ q.2))

/-- Every vertex in `cliqueUnionGraph k d` has degree $d$. -/
theorem cliqueUnionGraph_isRegularOfDegree (k d : ℕ) :
    (cliqueUnionGraph k d).IsRegularOfDegree d := by
  intro p
  change ((cliqueUnionGraph k d).neighborFinset p).card = d
  refine ((Finset.card_bij (fun (j : Fin (d + 1)) _ ↦ (p.1, j)) ?_
    (fun _ _ _ _ h ↦ (Prod.mk.inj h).2) ?_).symm).trans
      (by simp : (Finset.univ.erase p.2).card = d)
  · intro j hj
    rw [SimpleGraph.mem_neighborFinset]
    exact ⟨rfl, (Finset.mem_erase.mp hj).1.symm⟩
  · intro q hq
    rw [SimpleGraph.mem_neighborFinset] at hq
    exact ⟨q.2, Finset.mem_erase.mpr ⟨hq.2.symm, Finset.mem_univ _⟩, Prod.ext hq.1 rfl⟩

private lemma partitionFun_hardCoreDecorated_top_fin (d : ℕ) (μ : ℝ) :
    (DecoratedGraph.hardCoreDecorated (⊤ : SimpleGraph (Fin (d + 1))) μ).partitionFun =
      1 + (d + 1 : ℝ) * μ := by
  rw [DecoratedGraph.partitionFun_hardCoreDecorated, Fintype.card_fin]
  have hcount1 : (⊤ : SimpleGraph (Fin (d + 1))).indepSetCount 1 = d + 1 := by
    rw [SimpleGraph.indepSetCount_def]
    refine (Nat.card_congr
      { toFun := fun v : Fin (d + 1) ↦ ⟨({v} : Finset (Fin (d + 1))),
          ⟨fun _ ha _ hb hne _ ↦ hne (by
            simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
            exact ha.trans hb.symm), Finset.card_singleton v⟩⟩
        invFun := fun I ↦ (Finset.card_eq_one.mp I.2.card_eq).choose
        left_inv := fun v ↦ Finset.singleton_injective
          (Finset.card_eq_one.mp (Finset.card_singleton v)).choose_spec.symm
        right_inv := fun I ↦ Subtype.ext
          (Finset.card_eq_one.mp I.2.card_eq).choose_spec.symm }).symm.trans (by simp)
  have hcount_ge2 : ∀ m : ℕ, 2 ≤ m → (⊤ : SimpleGraph (Fin (d + 1))).indepSetCount m = 0 := by
    intro m hm; rw [SimpleGraph.indepSetCount_def, Nat.card_eq_zero]
    refine .inl ⟨fun ⟨I, hI⟩ ↦ ?_⟩
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by rw [hI.card_eq]; omega)
    exact hI.isIndepSet hu hv huv huv
  rw [Finset.sum_range_succ' _ (d + 1), Finset.sum_range_succ' _ d,
    Finset.sum_eq_zero (fun x _ ↦ by rw [hcount_ge2 (x + 2) (by omega), Nat.cast_zero, zero_mul]),
    zero_add, SimpleGraph.indepSetCount_zero, hcount1]
  push_cast; ring

/-- The Type I interpolating independence polynomial of `cliqueUnionGraph k d` at fugacity
$\lambda$ equals $(1 + (d + 1)\lambda X)^k$. -/
theorem typeIPartitionPoly_cliqueUnionGraph (k d : ℕ) (lam : ℝ) :
    DecoratedGraph.typeIPartitionPoly (cliqueUnionGraph k d) lam =
      (1 + Polynomial.C ((d + 1 : ℝ) * lam) * Polynomial.X) ^ k := by
  refine Polynomial.funext fun z ↦ ?_
  rw [DecoratedGraph.eval_typeIPartitionPoly_eq_partitionFun]
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  let fam : Fin k → DecoratedGraph (Fin (d + 1)) 2 ℝ :=
    fun _ ↦ DecoratedGraph.hardCoreDecorated (⊤ : SimpleGraph (Fin (d + 1))) (lam * z)
  let eIso : (DecoratedGraph.sigma fam).Iso
      (DecoratedGraph.hardCoreDecorated (cliqueUnionGraph k d) (lam * z)) :=
    { toIso :=
        { toEquiv := Equiv.sigmaEquivProd (Fin k) (Fin (d + 1))
          map_rel_iff' := by
            rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
            rw [DecoratedGraph.sigma_adj_iff]
            by_cases h : i₁ = i₂
            · subst h; simp [fam]
            · simp [h] }
      mapNodeWeight := fun _ ↦ rfl
      mapEdgeWeight := by
        rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ ⟨h, _⟩
        dsimp only at h; subst h
        change (DecoratedGraph.hardCoreDecorated (cliqueUnionGraph k d) (lam * z)).edgeWeight
          (i₁, j₁) (i₁, j₂) = (DecoratedGraph.sigma fam).edgeWeight ⟨i₁, j₁⟩ ⟨i₁, j₂⟩
        rw [DecoratedGraph.sigma_edgeWeight_same]
        rfl }
  rw [← eIso.partitionFun_eq, DecoratedGraph.partitionFun_sigma]
  simp only [fam, partitionFun_hardCoreDecorated_top_fin, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  ring

private lemma walk_fst_eq_cliqueUnionGraph {n d : ℕ} {p q : Fin n × Fin (d + 1)}
    (w : (cliqueUnionGraph n d).Walk p q) : p.1 = q.1 := by
  induction w with
  | nil => rfl
  | @cons _ _ _ hadj _ ih => exact hadj.1.trans ih

private lemma setMetricSphere_cliqueUnionGraph_eq_empty (n d : ℕ)
    (S : Set (Fin n × Fin (d + 1))) {R : ℕ} (hR : 2 ≤ R) :
    setMetricSphere (cliqueUnionGraph n d) S R = ∅ := by
  ext v; simp only [Set.mem_empty_iff_false, iff_false]; intro hv
  obtain ⟨u, _, huv⟩ := exists_edist_eq_of_mem_setMetricSphere hv
  obtain ⟨w, -⟩ :=
    exists_walk_of_edist_ne_top (by simp [huv] : (cliqueUnionGraph n d).edist u v ≠ ⊤)
  have h1 : u.1 = v.1 := walk_fst_eq_cliqueUnionGraph w
  by_cases h2 : u.2 = v.2
  · rw [Prod.ext h1 h2, edist_self] at huv; exact absurd (Nat.cast_eq_zero.mp huv.symm) (by omega)
  · have hadj : (cliqueUnionGraph n d).Adj u v := ⟨h1, h2⟩
    rw [edist_eq_one_iff_adj.mpr hadj] at huv
    have hR1 : R = 1 := by exact_mod_cast huv.symm
    omega

/-- **Failure of the converse on bounded-degree graphs**: for any $d \ge 3$ and $\lambda >
\lambda_c(d)$, the family of hard-core models on `cliqueUnionGraph (k + 1) d` violates unit-disk
zero-freeness for every $k$ while having zero $R$-range dependence for all $R \ge 2$ and
exhibiting uniform Strong Spatial Mixing. -/
theorem cliqueUnionGraph_not_zeroFree_and_exhibitsSSM {d : ℕ} (hd : 3 ≤ d) {lam : ℝ}
    (hlam : treeThreshold d < lam) :
    (∀ k : ℕ, ∃ z₀ : ℂ, ‖z₀‖ < 1 ∧
      ((DecoratedGraph.typeIPartitionPoly (cliqueUnionGraph (k + 1) d) lam).map
        (algebraMap ℝ ℂ)).eval z₀ = 0) ∧
    (∀ (k R : ℕ), 2 ≤ R → ∀ (S Λ : Set (Fin (k + 1) × Fin (d + 1))) (η : Λ → Fin 2),
      (((DecoratedGraph.hardCoreDecorated (cliqueUnionGraph (k + 1) d) lam).nodePin Λ
        η).rangeDependence S R) = 0) ∧
    ExhibitsSSM (fun k : ℕ ↦
      DecoratedGraph.hardCoreDecorated (cliqueUnionGraph (k + 1) d) lam) := by
  have hd2_pos : (0 : ℝ) < ((d - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - 2)
  have hpow : ((d - 2 : ℕ) : ℝ) ^ (d - 1) ≤ ((d - 1 : ℕ) : ℝ) ^ (d - 1) :=
    pow_le_pow_left₀ hd2_pos.le (by exact_mod_cast (by omega : d - 2 ≤ d - 1)) (d - 1)
  have hpow_d : ((d - 2 : ℕ) : ℝ) ^ d = ((d - 2 : ℕ) : ℝ) ^ (d - 1) * ((d - 2 : ℕ) : ℝ) := by
    rw [← pow_succ, show d - 1 + 1 = d by omega]
  have hthresh_ge : 1 / ((d - 2 : ℕ) : ℝ) ≤ treeThreshold d := by
    rw [treeThreshold_def, hpow_d, div_le_div_iff₀ hd2_pos (mul_pos (pow_pos hd2_pos _) hd2_pos)]
    linarith [mul_le_mul_of_nonneg_right hpow hd2_pos.le]
  have hlam_pos : 0 < lam := (treeThreshold_pos hd).trans hlam
  have hd_lt : ((d - 2 : ℕ) : ℝ) < (d + 1 : ℝ) := by
    have hcast : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    linarith
  have hc_gt1 : 1 < (d + 1 : ℝ) * lam := by
    have h1 := (div_lt_iff₀ hd2_pos).mp (hthresh_ge.trans_lt hlam)
    nlinarith
  have hzero_R2 : ∀ (k R : ℕ), 2 ≤ R → ∀ (S Λ : Set (Fin (k + 1) × Fin (d + 1))) (η : Λ → Fin 2),
      (((DecoratedGraph.hardCoreDecorated (cliqueUnionGraph (k + 1) d) lam).nodePin Λ
        η).rangeDependence S R) = 0 := fun k R hR S _ _ ↦
    DecoratedGraph.rangeDependence_eq_zero_of_setMetricSphere_eq_empty _
      (setMetricSphere_cliqueUnionGraph_eq_empty (k + 1) d S hR)
  refine ⟨fun k ↦ ?_, hzero_R2, ?_⟩
  · let c : ℝ := (d + 1 : ℝ) * lam
    have hc_pos : 0 < c := by linarith
    refine ⟨(-1 : ℂ) / (c : ℂ), ?_, ?_⟩
    · rw [norm_div, norm_neg, norm_one, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      exact (div_lt_one hc_pos).mpr hc_gt1
    · rw [typeIPartitionPoly_cliqueUnionGraph]
      simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_X, Complex.coe_algebraMap, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      change (1 + (c : ℂ) * ((-1 : ℂ) / (c : ℂ))) ^ (k + 1) = 0
      rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hc_pos.ne'), add_neg_cancel,
        zero_pow (Nat.succ_ne_zero k)]
  · refine ⟨fun R ↦ if R ≤ 1 then 1 else 0,
      tendsto_atTop_of_eventually_const (i₀ := 2) (fun R hR ↦ by split_ifs <;> [omega; rfl]),
      fun R _ k S Λ η _ ↦ ?_⟩
    dsimp only; split_ifs with hR1
    · exact DecoratedGraph.rangeDependence_le_one_of_isNonneg
        ((DecoratedGraph.isNonneg_hardCoreDecorated _ hlam_pos.le).nodePin Λ η) S R
    · exact (hzero_R2 k R (by omega) S Λ η).le

/-! ### Pinned Type I pseudo-independence and asymptotic SSM from log-Taylor bounds -/

namespace DecoratedGraph
section TypeICorollary
variable {V : Type*}

/-- Double node-pinning along consistent colorings $\eta$ and $\alpha$ equals node-pinning along
`unionColoring η α` on $\Lambda \cup A$. -/
theorem nodePin_nodePin_eq_union {K : ℕ} {R : Type*} [Zero R] (G : DecoratedGraph V K R)
    {Λ A : Set V} {η : Λ → Fin K} {α : A → Fin K} (hagree : ColoringsAgree η α) :
    (G.nodePin Λ η).nodePin A α = G.nodePin (Λ ∪ A) (unionColoring η α) :=
  G.nodePin_nodePin_of_agree hagree

private lemma forcedInSet_subset' (S : Set V) (σ : S → Fin 2) : forcedInSet S σ ⊆ S :=
  fun _ ⟨hu, _⟩ ↦ hu

private lemma forcedInSet_union_of_agree' {S T : Set V} {σ : S → Fin 2} {τ : T → Fin 2}
    (hagree : ColoringsAgree σ τ) :
    forcedInSet (S ∪ T) (unionColoring σ τ) = forcedInSet S σ ∪ forcedInSet T τ := by
  ext u; change (∃ hu : u ∈ S ∪ T, _) ↔ (∃ hs : u ∈ S, _) ∨ (∃ ht : u ∈ T, _)
  exact ⟨fun ⟨h, hc⟩ ↦ h.elim (fun hs ↦ Or.inl ⟨hs, by rwa [unionColoring_left _ _ _ hs] at hc⟩)
      (fun ht ↦ Or.inr ⟨ht, by rwa [unionColoring_right hagree _ ht] at hc⟩),
    fun h ↦ h.elim (fun ⟨hs, hc⟩ ↦ ⟨Or.inl hs, (unionColoring_left _ _ _ hs).trans hc⟩)
      (fun ⟨ht, hc⟩ ↦ ⟨Or.inr ht, (unionColoring_right hagree _ ht).trans hc⟩)⟩

private lemma hardCoreDeletedSet_union_of_agree' (G : SimpleGraph V) {S T : Set V}
    {σ : S → Fin 2} {τ : T → Fin 2} (hagree : ColoringsAgree σ τ) :
    hardCoreDeletedSet G (S ∪ T) (unionColoring σ τ) =
      hardCoreDeletedSet G S σ ∪ hardCoreDeletedSet G T τ := by
  change (S ∪ T) ∪ setMetricBall G (forcedInSet (S ∪ T) (unionColoring σ τ)) 1 =
    (S ∪ setMetricBall G (forcedInSet S σ) 1) ∪ (T ∪ setMetricBall G (forcedInSet T τ) 1)
  rw [forcedInSet_union_of_agree' hagree, setMetricBall_union]
  ext v; simp only [Set.mem_union]; tauto

private lemma finsum_mem_mul_indCount_hardCoreReducedGraph [Fintype V] (G : SimpleGraph V)
    (A : Set V) (α : A → Fin 2) [Fintype (hardCoreRemainingSet G A α)]
    [DecidablePred fun U : Finset V ↦ Disjoint (U : Set V) (hardCoreDeletedSet G A α)]
    (Q : Set (DecoratedGraphClass 1 PUnit.{1}))
    (Φ : DecoratedGraphClass 1 PUnit.{1} → ℝ) :
    (∑ᶠ c ∈ Q, Φ c * (c.indCount (punitDecorated (hardCoreReducedGraph G A α)) : ℝ)) =
      ∑ U : Finset V,
        if Disjoint (U : Set V) (hardCoreDeletedSet G A α) then
          Q.indicator Φ ((punitDecorated G).induce (U : Set V)).toClass
        else 0 := by
  classical
  let Rem := hardCoreRemainingSet G A α
  rw [DecoratedGraphClass.finsum_mem_mul_indCount_eq_sum
      (punitDecorated (hardCoreReducedGraph G A α)) Q Φ, ← Finset.sum_filter]
  refine Finset.sum_bij (fun (U' : Finset Rem) _ ↦ U'.map (Function.Embedding.subtype _))
    ?_ (fun _ _ _ _ h ↦ Finset.map_injective (Function.Embedding.subtype _) h) ?_ ?_
  · intro U' _; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.coe_map, Function.Embedding.coe_subtype]
    refine Set.disjoint_left.mpr ?_; rintro _ ⟨u, _, rfl⟩ hvDel; exact u.2 hvDel
  · intro U hU
    have hdisj := (Finset.mem_filter.mp hU).2
    refine ⟨Finset.univ.filter fun u : Rem ↦ u.1 ∈ U, Finset.mem_univ _, ?_⟩
    ext v; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype, Subtype.exists]
    exact ⟨fun ⟨_, _, hv, rfl⟩ ↦ hv,
      fun hvU ↦ ⟨v, fun hvDel ↦ Set.disjoint_left.mp hdisj hvU hvDel, hvU, rfl⟩⟩
  · intro U' _
    have himg : ((U'.map (Function.Embedding.subtype _) : Finset V) : Set V) =
        Subtype.val '' (U' : Set Rem) := by rw [Finset.coe_map, Function.Embedding.coe_subtype]
    change Q.indicator Φ ((punitDecorated (G.induce Rem)).induce (U' : Set Rem)).toClass = _
    rw [← punitDecorated_induce G Rem,
      (((punitDecorated G).induceInduceIso Rem (U' : Set Rem)).trans
        ((punitDecorated G).induceEqIso himg.symm)).toClass_eq]

/-- **Pinned Type I boundary pseudo-independence identity**: for any base pinning $(\Lambda, \eta)$,
target coloring $(S, \sigma)$, and boundary coloring $(\partial B(S, R), \tau)$ with $m + 2 \le R$,
whenever $\sigma$ and $\tau$ agree with $\eta$ and both $(\Lambda \cup S, \eta \cup \sigma)$ and
$(\Lambda \cup \partial B(S, R), \eta \cup \tau)$ have independent forced-in sets in $G$, the
combined triple pinning is consistent and independent, and the ratio of exponentiated truncated
log-Taylor approximations at $z = 1$ is independent of $\tau$. -/
theorem exp_realTruncLogTaylor_typeIPinnedPoly_div_eq [Fintype V] (G : SimpleGraph V)
    {lam : ℝ} (hlam : 0 < lam) {S Λ : Set V} {R m : ℕ} (hmR : m + 2 ≤ R)
    {η : Λ → Fin 2} {σ : S → Fin 2} {τ : setMetricSphere G S R → Fin 2}
    (hσ : ColoringsAgree η σ) (hτ : ColoringsAgree η τ)
    (hindS : G.IsIndepSet (forcedInSet (Λ ∪ S) (unionColoring η σ)))
    (hindT : G.IsIndepSet (forcedInSet (Λ ∪ setMetricSphere G S R) (unionColoring η τ))) :
    ColoringsAgree (unionColoring η σ) τ ∧
      G.IsIndepSet (forcedInSet ((Λ ∪ S) ∪ setMetricSphere G S R)
        (unionColoring (unionColoring η σ) τ)) ∧
      Real.exp (realTruncLogTaylor
          (typeIPinnedPoly G lam ((Λ ∪ S) ∪ setMetricSphere G S R)
            (unionColoring (unionColoring η σ) τ)) m 1) /
        Real.exp (realTruncLogTaylor
          (typeIPinnedPoly G lam (Λ ∪ setMetricSphere G S R) (unionColoring η τ)) m 1) =
      Real.exp (realTruncLogTaylor
          (typeIPinnedPoly G lam (Λ ∪ S) (unionColoring η σ)) m 1) /
        Real.exp (realTruncLogTaylor (typeIPinnedPoly G lam Λ η) m 1) := by
  classical
  let T := setMetricSphere G S R
  have hdisjST : Disjoint S T := disjoint_setMetricSphere (by omega)
  have hagree_στ : ColoringsAgree (unionColoring η σ) τ := fun u huLS huT ↦ by
    have huL : u ∈ Λ := huLS.resolve_right fun huS ↦ Set.disjoint_left.mp hdisjST huS huT
    rw [unionColoring_left η σ ⟨u, huLS⟩ huL]; exact hτ u huL huT
  have hF_LS := forcedInSet_union_of_agree' hσ
  have hF_LT := forcedInSet_union_of_agree' hτ
  have hF_LST : forcedInSet ((Λ ∪ S) ∪ T) (unionColoring (unionColoring η σ) τ) =
      (forcedInSet Λ η ∪ forcedInSet S σ) ∪ forcedInSet T τ :=
    (forcedInSet_union_of_agree' hagree_στ).trans (by rw [hF_LS])
  have hindΛ : G.IsIndepSet (forcedInSet Λ η) := hindS.mono (hF_LS ▸ Set.subset_union_left)
  have hindST : G.IsIndepSet (forcedInSet ((Λ ∪ S) ∪ T)
      (unionColoring (unionColoring η σ) τ)) := by
    rw [hF_LST]; intro u hu v hv hne hadj
    rcases hu with (huΛ | huS) | huT <;> rcases hv with (hvΛ | hvS) | hvT
    · exact hindΛ huΛ hvΛ hne hadj
    · exact hindS (hF_LS ▸ Or.inl huΛ) (hF_LS ▸ Or.inr hvS) hne hadj
    · exact hindT (hF_LT ▸ Or.inl huΛ) (hF_LT ▸ Or.inr hvT) hne hadj
    · exact hindS (hF_LS ▸ Or.inr huS) (hF_LS ▸ Or.inl hvΛ) hne hadj
    · exact hindS (hF_LS ▸ Or.inr huS) (hF_LS ▸ Or.inr hvS) hne hadj
    · exact not_adj_of_mem_setMetricSphere (by omega) (forcedInSet_subset' S σ huS)
        (forcedInSet_subset' T τ hvT) hadj
    · exact hindT (hF_LT ▸ Or.inr huT) (hF_LT ▸ Or.inl hvΛ) hne hadj
    · exact not_adj_of_mem_setMetricSphere (by omega) (forcedInSet_subset' S σ hvS)
        (forcedInSet_subset' T τ huT) hadj.symm
    · exact hindT (hF_LT ▸ Or.inr huT) (hF_LT ▸ Or.inr hvT) hne hadj
  refine ⟨hagree_στ, hindST, ?_⟩
  have hexp_pin : ∀ (A : Set V) (α : A → Fin 2) [Fintype (hardCoreRemainingSet G A α)],
      G.IsIndepSet (forcedInSet A α) →
      Real.exp (realTruncLogTaylor (typeIPinnedPoly G lam A α) m 1) =
        lam ^ (forcedInSet A α).ncard *
          Real.exp (realTruncLogTaylor (typeIPartitionPoly (hardCoreReducedGraph G A α) lam)
            m 1) := fun A α _ hA ↦ by
    rw [typeIPinnedPoly_of_isIndepSet lam hA,
      exp_realTruncLogTaylor_C_mul (pow_pos hlam _) (by simp) m 1]
  rw [hexp_pin _ _ hindST, hexp_pin _ _ hindT, hexp_pin _ _ hindS, hexp_pin _ _ hindΛ,
    div_eq_div_iff (mul_ne_zero (pow_pos hlam _).ne' (Real.exp_ne_zero _))
      (mul_ne_zero (pow_pos hlam _).ne' (Real.exp_ne_zero _))]
  have hncard : (forcedInSet ((Λ ∪ S) ∪ T) (unionColoring (unionColoring η σ) τ)).ncard +
      (forcedInSet Λ η).ncard =
      (forcedInSet (Λ ∪ S) (unionColoring η σ)).ncard +
        (forcedInSet (Λ ∪ T) (unionColoring η τ)).ncard := by
    have hdisjF : Disjoint (forcedInSet S σ) (forcedInSet T τ) :=
      hdisjST.mono (forcedInSet_subset' S σ) (forcedInSet_subset' T τ)
    have hcard := Set.ncard_union_add_ncard_inter
      (forcedInSet Λ η ∪ forcedInSet S σ) (forcedInSet Λ η ∪ forcedInSet T τ)
      (Set.toFinite _) (Set.toFinite _)
    have hu_eq : (forcedInSet Λ η ∪ forcedInSet S σ) ∪ (forcedInSet Λ η ∪ forcedInSet T τ) =
        (forcedInSet Λ η ∪ forcedInSet S σ) ∪ forcedInSet T τ := by
      ext; simp only [Set.mem_union]; tauto
    have hi_eq : (forcedInSet Λ η ∪ forcedInSet S σ) ∩ (forcedInSet Λ η ∪ forcedInSet T τ) =
        forcedInSet Λ η := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_union]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim id fun hxS ↦ h2.elim id fun hxT ↦
        False.elim (Set.disjoint_left.mp hdisjF hxS hxT), fun hx ↦ ⟨Or.inl hx, Or.inl hx⟩⟩
    rw [hu_eq, hi_eq] at hcard; rw [hF_LST, hF_LS, hF_LT, hcard]
  have hexp_sum :
      realTruncLogTaylor (typeIPartitionPoly
        (hardCoreReducedGraph G ((Λ ∪ S) ∪ T) (unionColoring (unionColoring η σ) τ)) lam) m 1 +
      realTruncLogTaylor (typeIPartitionPoly (hardCoreReducedGraph G Λ η) lam) m 1 =
      realTruncLogTaylor (typeIPartitionPoly
        (hardCoreReducedGraph G (Λ ∪ S) (unionColoring η σ)) lam) m 1 +
      realTruncLogTaylor (typeIPartitionPoly
        (hardCoreReducedGraph G (Λ ∪ T) (unionColoring η τ)) lam) m 1 := by
    simp only [realTruncLogTaylor_typeIPartitionPoly_eq_sum_finsum_conn, one_pow, mul_one,
      ← neg_add, ← Finset.sum_add_distrib]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun k hk ↦ ?_)
    have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
    rw [← add_div, ← add_div]
    refine congrArg (· / (k : ℝ)) ?_
    set Q := DecoratedGraphClass.leVertConnClassSet 1 PUnit.{1} k
    rw [finsum_mem_mul_indCount_hardCoreReducedGraph, finsum_mem_mul_indCount_hardCoreReducedGraph,
      finsum_mem_mul_indCount_hardCoreReducedGraph, finsum_mem_mul_indCount_hardCoreReducedGraph,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hDel_LS := hardCoreDeletedSet_union_of_agree' G hσ
    have hDel_LT := hardCoreDeletedSet_union_of_agree' G hτ
    have hDel_LST : hardCoreDeletedSet G ((Λ ∪ S) ∪ T) (unionColoring (unionColoring η σ) τ) =
        (hardCoreDeletedSet G Λ η ∪ hardCoreDeletedSet G S σ) ∪ hardCoreDeletedSet G T τ :=
      (hardCoreDeletedSet_union_of_agree' G hagree_στ).trans (by rw [hDel_LS])
    rw [hDel_LST, hDel_LS, hDel_LT]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    set val := Q.indicator (DecoratedGraphClass.typeIRootBeta lam k)
      ((punitDecorated G).induce (U : Set V)).toClass
    by_cases hUQ : ((punitDecorated G).induce (U : Set V)).toClass ∈ Q
    · obtain ⟨hcv, hcc⟩ := DecoratedGraphClass.mem_leVertConnClassSet_iff.mp hUQ
      have hUconn : (G.induce (U : Set V)).Connected := by
        simpa [induce_graph, punitDecorated_graph] using
          DecoratedGraphClass.isConnected_toClass_iff.mp hcc
      have hUcard : U.card + 2 ≤ R := by
        simp only [DecoratedGraphClass.cardVerts_toClass, Finset.coe_sort_coe,
          Fintype.card_coe] at hcv; omega
      rcases disjoint_setMetricBall_one_of_connected_induce hUconn hUcard with hdS | hdT
      · have hdS' := hdS.mono_right (hardCoreDeletedSet_subset_setMetricBall_one G S σ)
        simp only [Set.disjoint_union_right, hdS', and_true]
        exact add_comm _ _
      · have hdT' := hdT.mono_right
          (hardCoreDeletedSet_subset_setMetricBall_one G (setMetricSphere G S R) τ)
        simp only [T, Set.disjoint_union_right, hdT', and_true]
    · have hv0 : val = 0 := Set.indicator_of_notMem hUQ _
      simp only [hv0, ite_self, add_zero]
  calc
    (lam ^ (forcedInSet ((Λ ∪ S) ∪ T) (unionColoring (unionColoring η σ) τ)).ncard *
        Real.exp (realTruncLogTaylor (typeIPartitionPoly
          (hardCoreReducedGraph G ((Λ ∪ S) ∪ T)
            (unionColoring (unionColoring η σ) τ)) lam) m 1)) *
      (lam ^ (forcedInSet Λ η).ncard *
        Real.exp (realTruncLogTaylor (typeIPartitionPoly (hardCoreReducedGraph G Λ η) lam) m 1))
      = lam ^ ((forcedInSet ((Λ ∪ S) ∪ T) (unionColoring (unionColoring η σ) τ)).ncard +
            (forcedInSet Λ η).ncard) *
          Real.exp (realTruncLogTaylor (typeIPartitionPoly
              (hardCoreReducedGraph G ((Λ ∪ S) ∪ T)
                (unionColoring (unionColoring η σ) τ)) lam) m 1 +
            realTruncLogTaylor (typeIPartitionPoly (hardCoreReducedGraph G Λ η) lam) m 1) := by
          rw [pow_add, Real.exp_add]; ring
    _ = (lam ^ (forcedInSet (Λ ∪ S) (unionColoring η σ)).ncard *
          Real.exp (realTruncLogTaylor (typeIPartitionPoly
            (hardCoreReducedGraph G (Λ ∪ S) (unionColoring η σ)) lam) m 1)) *
        (lam ^ (forcedInSet (Λ ∪ T) (unionColoring η τ)).ncard *
          Real.exp (realTruncLogTaylor (typeIPartitionPoly
            (hardCoreReducedGraph G (Λ ∪ T) (unionColoring η τ)) lam) m 1)) := by
          rw [hncard, hexp_sum, pow_add, Real.exp_add]; ring

private lemma forall_mem_union_eq_iff {K : ℕ} {A B : Set V} {α : A → Fin K} {β : B → Fin K}
    (hagree : ColoringsAgree α β) (u : V) (i : Fin K) :
    (∀ hu : u ∈ A ∪ B, i = unionColoring α β ⟨u, hu⟩) ↔
      (∀ hu : u ∈ A, i = α ⟨u, hu⟩) ∧ ∀ hu : u ∈ B, i = β ⟨u, hu⟩ :=
  ⟨fun h ↦ ⟨fun huA ↦ (h (Or.inl huA)).trans (unionColoring_left α β ⟨u, Or.inl huA⟩ huA),
      fun huB ↦ (h (Or.inr huB)).trans (unionColoring_right hagree ⟨u, Or.inr huB⟩ huB)⟩,
   fun ⟨hA, hB⟩ hu ↦ hu.elim (fun huA ↦ (hA huA).trans
      (unionColoring_left α β ⟨u, hu⟩ huA).symm)
    (fun huB ↦ (hB huB).trans (unionColoring_right hagree ⟨u, hu⟩ huB).symm)⟩

private lemma nodePin_union_assoc (G : DecoratedGraph V 2 ℝ) {Λ S T : Set V}
    {η : Λ → Fin 2} {σ : S → Fin 2} {τ : T → Fin 2}
    (hστ : ColoringsAgree σ τ) (hησ : ColoringsAgree η σ) (hητ : ColoringsAgree η τ)
    (hησ_τ : ColoringsAgree (unionColoring η σ) τ) :
    (G.nodePin Λ η).nodePin (S ∪ T) (unionColoring σ τ) =
      G.nodePin ((Λ ∪ S) ∪ T) (unionColoring (unionColoring η σ) τ) := by
  classical
  have hη_στ : ColoringsAgree η (unionColoring σ τ) := fun u huΛ huST ↦
    huST.elim (fun huS ↦ (hησ u huΛ huS).trans (unionColoring_left σ τ ⟨u, huST⟩ huS).symm)
      (fun huT ↦ (hητ u huΛ huT).trans (unionColoring_right hστ ⟨u, huST⟩ huT).symm)
  rw [G.nodePin_nodePin_of_agree hη_στ]
  refine DecoratedGraph.ext rfl (funext fun u ↦ funext fun i ↦ ?_) rfl
  simp only [nodePin_nodeWeight]
  have h1 := forall_mem_union_eq_iff hη_στ u i
  have h2 := forall_mem_union_eq_iff hστ u i
  have h3 := forall_mem_union_eq_iff hησ_τ u i
  have h4 := forall_mem_union_eq_iff hησ u i
  split_ifs <;> first | rfl | tauto

/-- **Quantitative single-graph Type I correlation decay bound**: if every independent pinning
$(A, \alpha)$ of $G$ satisfies the $(1 \pm \varepsilon)$ log-Taylor partition-function bound at
truncation order $m$ with $m + 2 \le R$, then for any base pinning $(\Lambda, \eta)$ and target
set $S \subseteq V$,
$$\rho_R(\mathrm{nodePin}(\mathrm{hardCoreDecorated}(G, \lambda), \Lambda, \eta), S)
  \le \frac{4\varepsilon}{1 - \varepsilon^2}.$$ -/
theorem rangeDependence_nodePin_hardCoreDecorated_le [Fintype V] (G : SimpleGraph V)
    {lam ε : ℝ} (hlam : 0 < lam) (hε0 : 0 < ε) (hε1 : ε < 1) {R m : ℕ} (hmR : m + 2 ≤ R)
    (S : Set V) {Λ : Set V} {η : Λ → Fin 2}
    (hApprox : ∀ (A : Set V) (α : A → Fin 2), G.IsIndepSet (forcedInSet A α) →
      (1 - ε) * ((hardCoreDecorated G lam).nodePin A α).partitionFun ≤
          Real.exp (realTruncLogTaylor (typeIPinnedPoly G lam A α) m 1) ∧
        Real.exp (realTruncLogTaylor (typeIPinnedPoly G lam A α) m 1) ≤
          (1 + ε) * ((hardCoreDecorated G lam).nodePin A α).partitionFun) :
    ((hardCoreDecorated G lam).nodePin Λ η).rangeDependence S R ≤ 4 * ε / (1 - ε ^ 2) := by
  classical
  let H := (hardCoreDecorated G lam).nodePin Λ η
  let T := setMetricSphere G S R
  have hH_nn : H.IsNonneg := (isNonneg_hardCoreDecorated G hlam.le).nodePin Λ η
  have h1m : 0 < 1 - ε := by linarith
  have h1p : 0 < 1 + ε := by linarith
  have h1sq : 0 < 1 - ε ^ 2 := by nlinarith
  have hB_nn : 0 ≤ 4 * ε / (1 - ε ^ 2) := div_nonneg (by positivity) h1sq.le
  rw [H.rangeDependence_le_iff S R hB_nn]
  intro σ τ₁ hτ₁ τ₂ hτ₂
  change |H.condMarginalProb S σ T τ₁ - H.condMarginalProb S σ T τ₂| ≤ 4 * ε / (1 - ε ^ 2)
  have hdisjST : Disjoint S T := disjoint_setMetricSphere (by omega)
  have hfeas : ∀ τ : T → Fin 2, τ ∈ H.feasibleBoundarySet S R →
      ColoringsAgree η τ ∧ G.IsIndepSet (forcedInSet (Λ ∪ T) (unionColoring η τ)) ∧
        0 < ((hardCoreDecorated G lam).nodePin (Λ ∪ T) (unionColoring η τ)).partitionFun := by
    intro τ hτ_mem
    have hτ_ne : H.marginalProb T τ ≠ 0 := hτ_mem
    rw [H.marginalProb_eq_div_nodePin T τ] at hτ_ne
    have hZ_ne : (H.nodePin T τ).partitionFun ≠ 0 := fun h0 ↦ hτ_ne (by rw [h0, zero_div])
    have hZ_pos : 0 < (H.nodePin T τ).partitionFun :=
      lt_of_le_of_ne ((H.nodePin T τ).partitionFun_nonneg (hH_nn.nodePin T τ)) hZ_ne.symm
    have hagree : ColoringsAgree η τ := coloringsAgree_of_nodePin_nodePin_pos hZ_pos
    rw [(hardCoreDecorated G lam).nodePin_nodePin_of_agree hagree] at hZ_pos
    refine ⟨hagree, ?_, hZ_pos⟩
    by_contra hnot
    rw [partitionFun_nodePin_hardCoreDecorated] at hZ_pos
    simp only [hnot, ↓reduceIte, lt_self_iff_false] at hZ_pos
  by_cases hησ : ColoringsAgree η σ
  · by_cases hindS : G.IsIndepSet (forcedInSet (Λ ∪ S) (unionColoring η σ))
    · let ν : ℝ :=
        Real.exp (realTruncLogTaylor (typeIPinnedPoly G lam (Λ ∪ S) (unionColoring η σ)) m 1) /
          Real.exp (realTruncLogTaylor (typeIPinnedPoly G lam Λ η) m 1)
      have hν_pos : 0 < ν := div_pos (Real.exp_pos _) (Real.exp_pos _)
      have hμ_bounds : ∀ τ : T → Fin 2, τ ∈ H.feasibleBoundarySet S R →
          ((1 - ε) / (1 + ε)) * min ν 1 ≤ H.condMarginalProb S σ T τ ∧
            H.condMarginalProb S σ T τ ≤ ((1 + ε) / (1 - ε)) * min ν 1 := by
        intro τ hτ_mem
        obtain ⟨hητ, hindT, hZT_pos⟩ := hfeas τ hτ_mem
        obtain ⟨hησ_τ, hindST, hPseudo⟩ :=
          exp_realTruncLogTaylor_typeIPinnedPoly_div_eq G hlam hmR hησ hητ hindS hindT
        have hστ : ColoringsAgree σ τ := coloringsAgree_of_disjoint hdisjST σ τ
        have hμ_eq : H.condMarginalProb S σ T τ =
            ((hardCoreDecorated G lam).nodePin ((Λ ∪ S) ∪ T)
              (unionColoring (unionColoring η σ) τ)).partitionFun /
            ((hardCoreDecorated G lam).nodePin (Λ ∪ T) (unionColoring η τ)).partitionFun := by
          rw [H.condMarginalProb_eq_div_nodePin hστ,
            nodePin_union_assoc (hardCoreDecorated G lam) hστ hησ hητ hησ_τ,
            (hardCoreDecorated G lam).nodePin_nodePin_of_agree hητ]
        obtain ⟨hEST_lo, hEST_hi⟩ := hApprox _ _ hindST
        obtain ⟨hET_lo, hET_hi⟩ := hApprox _ _ hindT
        have hEST_eq := (div_eq_iff (Real.exp_ne_zero _)).mp hPseudo
        have hμ_le1 := H.condMarginalProb_le_one hH_nn S σ T τ
        refine ⟨?_, ?_⟩
        · have hlo1 : ((1 - ε) / (1 + ε)) * ν ≤ H.condMarginalProb S σ T τ := by
            rw [hμ_eq, div_mul_eq_mul_div, div_le_div_iff₀ h1p hZT_pos]
            linarith [(mul_le_mul_of_nonneg_left hET_lo hν_pos.le).trans (hEST_eq ▸ hEST_hi)]
          exact (mul_le_mul_of_nonneg_left (min_le_left ν 1) (div_nonneg h1m.le h1p.le)).trans hlo1
        · have hhi1 : H.condMarginalProb S σ T τ ≤ ((1 + ε) / (1 - ε)) * ν := by
            rw [hμ_eq, div_mul_eq_mul_div, le_div_iff₀ h1m, div_mul_eq_mul_div, div_le_iff₀ hZT_pos]
            linarith [hEST_lo.trans (hEST_eq ▸ mul_le_mul_of_nonneg_left hET_hi hν_pos.le)]
          have hhi2 : H.condMarginalProb S σ T τ ≤ ((1 + ε) / (1 - ε)) * 1 := by
            have hgt1 : 1 ≤ (1 + ε) / (1 - ε) := by rw [one_le_div h1m]; linarith
            linarith
          rcases le_total ν 1 with hν1 | h1ν
          · rwa [min_eq_left hν1]
          · rwa [min_eq_right h1ν]
      obtain ⟨h1_lo, h1_hi⟩ := hμ_bounds τ₁ hτ₁
      obtain ⟨h2_lo, h2_hi⟩ := hμ_bounds τ₂ hτ₂
      have hdiff : |H.condMarginalProb S σ T τ₁ - H.condMarginalProb S σ T τ₂| ≤
          ((1 + ε) / (1 - ε) - (1 - ε) / (1 + ε)) * min ν 1 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hrat : (1 + ε) / (1 - ε) - (1 - ε) / (1 + ε) = 4 * ε / (1 - ε ^ 2) := by
        rw [show 1 - ε ^ 2 = (1 - ε) * (1 + ε) by ring, div_sub_div _ _ h1m.ne' h1p.ne']
        congr 1; ring
      rw [hrat] at hdiff
      exact hdiff.trans (mul_le_of_le_one_right hB_nn (min_le_right ν 1))
    · have hzero : ∀ τ : T → Fin 2, τ ∈ H.feasibleBoundarySet S R →
          H.condMarginalProb S σ T τ = 0 := by
        intro τ hτ_mem
        obtain ⟨hητ, -, -⟩ := hfeas τ hτ_mem
        have hστ : ColoringsAgree σ τ := coloringsAgree_of_disjoint hdisjST σ τ
        have hησ_τ : ColoringsAgree (unionColoring η σ) τ := fun u huLS huT ↦ by
          have huL : u ∈ Λ := huLS.resolve_right fun huS ↦ Set.disjoint_left.mp hdisjST huS huT
          rw [unionColoring_left _ _ _ huL]; exact hητ u huL huT
        rw [H.condMarginalProb_eq_div_nodePin hστ,
          nodePin_union_assoc (hardCoreDecorated G lam) hστ hησ hητ hησ_τ]
        have hnotST : ¬ G.IsIndepSet (forcedInSet ((Λ ∪ S) ∪ T)
            (unionColoring (unionColoring η σ) τ)) := fun hST ↦
          hindS (hST.mono ((forcedInSet_union_of_agree' hησ_τ) ▸ Set.subset_union_left))
        rw [partitionFun_nodePin_hardCoreDecorated]
        simp only [hnotST, ↓reduceIte, zero_div]
      rw [hzero τ₁ hτ₁, hzero τ₂ hτ₂, sub_self, abs_zero]
      exact hB_nn
  · have hzero : ∀ τ : T → Fin 2, H.condMarginalProb S σ T τ = 0 := by
      intro τ
      rw [coloringsAgree_iff] at hησ; push Not at hησ
      obtain ⟨u, huΛ, huS, hne⟩ := hησ
      rw [H.condMarginalProb_eq_nodePin_marginalProb S σ T τ,
        (H.nodePin T τ).marginalProb_eq_div_nodePin S σ]
      have hZ0 : ((H.nodePin T τ).nodePin S σ).partitionFun = 0 := by
        rw [((H.nodePin T τ).nodePin S σ).partitionFun_eq_sum]
        refine Finset.sum_eq_zero fun φ _ ↦ ?_
        rw [(H.nodePin T τ).homWeight_nodePin S σ φ, H.homWeight_nodePin T τ φ,
          (hardCoreDecorated G lam).homWeight_nodePin Λ η φ]
        split_ifs with hφS _ hφΛ
        · exact False.elim (hne ((hφΛ ⟨u, huΛ⟩).symm.trans (hφS ⟨u, huS⟩)))
        · rfl
        · rfl
        · rfl
      rw [hZ0, zero_div]
    rw [hzero τ₁, hzero τ₂, sub_self, abs_zero]
    exact hB_nn

end TypeICorollary
end DecoratedGraph

/-- **Asymptotic Strong Spatial Mixing from Type I log-Taylor approximation**: if a sequence of
finite simple graphs $G_n$ at fugacity $\lambda > 0$ admits $(1 \pm \varepsilon)$ multiplicative
log-Taylor approximations at order $m \ge c(\varepsilon) \log |V_n|$ uniformly over all independent
pinnings, then the hard-core model on $G_n$ exhibits asymptotic Strong Spatial Mixing at every
super-logarithmic radius sequence $R_n = \omega(\log |V_n|)$. -/
theorem exhibitsAsymptoticSSM_hardCoreDecorated_of_taylorApprox {V : ℕ → Type*}
    [∀ n, Fintype (V n)] (G : ∀ n, SimpleGraph (V n)) {lam : ℝ} (hlam : 0 < lam)
    {R : ℕ → ℕ} (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    (hR_log : ∀ C : ℝ, 0 < C → ∀ᶠ n in Filter.atTop,
      C * Real.log (Fintype.card (V n)) ≤ (R n : ℝ))
    (hApprox : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in Filter.atTop,
      ∀ m : ℕ, c * Real.log (Fintype.card (V n)) ≤ (m : ℝ) →
        ∀ (A : Set (V n)) (α : A → Fin 2),
          (G n).IsIndepSet (DecoratedGraph.forcedInSet A α) →
            (1 - ε) * ((DecoratedGraph.hardCoreDecorated (G n) lam).nodePin A α).partitionFun ≤
                Real.exp (realTruncLogTaylor (DecoratedGraph.typeIPinnedPoly (G n) lam A α) m 1) ∧
              Real.exp (realTruncLogTaylor (DecoratedGraph.typeIPinnedPoly (G n) lam A α) m 1) ≤
                (1 + ε) * ((DecoratedGraph.hardCoreDecorated (G n) lam).nodePin A α).partitionFun) :
    ExhibitsAsymptoticSSM (fun n ↦ DecoratedGraph.hardCoreDecorated (G n) lam) R := by
  classical
  refine exhibitsAsymptoticSSM_of_eventually_le hR_top fun δ hδ ↦ ?_
  let ε : ℝ := min (1 / 2) (δ / 8)
  have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le_δ : ε ≤ δ / 8 := min_le_right _ _
  have hε1 : ε < 1 := by linarith
  have h4ε_le_δ : 4 * ε / (1 - ε ^ 2) ≤ δ := by
    have hden : 1 / 2 ≤ 1 - ε ^ 2 := by nlinarith
    rw [div_le_iff₀ (by linarith : 0 < 1 - ε ^ 2)]; nlinarith
  obtain ⟨c, hc_pos, hEvApprox⟩ := hApprox ε hε0 hε1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_pos : 0 < c + 3 / Real.log 2 := add_pos hc_pos (div_pos (by norm_num) hlog2)
  filter_upwards [hEvApprox, (Filter.tendsto_atTop.mp hR_top) 3,
    hR_log (c + 3 / Real.log 2) hC_pos] with n hnApprox hnR3 hnRlog S Λ η _
  let m : ℕ := Nat.ceil (c * Real.log (Fintype.card (V n)))
  have hm_ge : c * Real.log (Fintype.card (V n)) ≤ (m : ℝ) := Nat.le_ceil _
  have hmR : m + 2 ≤ R n := by
    rcases le_or_gt (Fintype.card (V n)) 1 with hle1 | hgt1
    · have hlog0 : Real.log (Fintype.card (V n)) = 0 := by
        interval_cases Fintype.card (V n) <;> simp
      have hm0 : m = 0 := by simp [m, hlog0]
      omega
    · have hlog_ge : Real.log 2 ≤ Real.log (Fintype.card (V n)) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hgt1)
      have h3_le : 3 ≤ (3 / Real.log 2) * Real.log (Fintype.card (V n)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; linarith
      have hceil_lt : (m : ℝ) < c * Real.log (Fintype.card (V n)) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg hc_pos.le (hlog2.le.trans hlog_ge))
      have hlt_R : ((m + 2 : ℕ) : ℝ) < (R n : ℝ) := by push_cast; linarith
      exact (Nat.cast_lt.mp hlt_R).le
  exact (DecoratedGraph.rangeDependence_nodePin_hardCoreDecorated_le (G n) hlam hε0 hε1 hmR S
    (hnApprox m hm_ge)).trans h4ε_le_δ

/-! ### Concrete $1$-dimensional lattice witness (`pathGraph (n + 2)` at $\lambda = 1/10$) -/

section PathGraphWitness

private lemma typeIPartitionPoly_induce_congr {W : Type*} (H : SimpleGraph W)
    {U₁ U₂ : Set W} [Fintype U₁] [Fintype U₂] (h : U₁ = U₂) (lam : ℝ) :
    DecoratedGraph.typeIPartitionPoly (H.induce U₁) lam =
      DecoratedGraph.typeIPartitionPoly (H.induce U₂) lam :=
  DecoratedGraph.typeIPartitionPoly_iso
    { toEquiv :=
        { toFun := fun x ↦ ⟨x.1, h ▸ x.2⟩
          invFun := fun x ↦ ⟨x.1, h.symm ▸ x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := Iff.rfl } lam

private lemma typeIPartitionPoly_one_vertex_rec {W : Type*} [Fintype W] (H : SimpleGraph W)
    (v : W) {U₁ U₂ : Set W} [Fintype U₁] [Fintype U₂]
    (hU₁ : U₁ = {v}ᶜ) (hU₂ : U₂ = ({v} ∪ H.neighborSet v)ᶜ) :
    DecoratedGraph.typeIPartitionPoly H 1 =
      DecoratedGraph.typeIPartitionPoly (H.induce U₁) 1 +
        Polynomial.X * DecoratedGraph.typeIPartitionPoly (H.induce U₂) 1 := by
  subst hU₁; subst hU₂
  classical
  refine Polynomial.funext fun z ↦ ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    DecoratedGraph.eval_typeIPartitionPoly_eq_partitionFun, one_mul]
  let Gz := DecoratedGraph.hardCoreDecorated H z
  have hsplit : Gz.partitionFun =
      (Gz.nodePin {v} (fun _ ↦ 0)).partitionFun + (Gz.nodePin {v} (fun _ ↦ 1)).partitionFun := by
    rw [Gz.partitionFun_eq_sum, (Gz.nodePin {v} (fun _ ↦ 0)).partitionFun_eq_sum,
      (Gz.nodePin {v} (fun _ ↦ 1)).partitionFun_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [Gz.homWeight_nodePin {v} (fun _ ↦ 0) φ, Gz.homWeight_nodePin {v} (fun _ ↦ 1) φ]
    simp only [Subtype.forall, Set.mem_singleton_iff, forall_eq]
    have hc : φ v = 0 ∨ φ v = 1 := by generalize φ v = x; fin_cases x <;> simp
    rcases hc with hc | hc <;> simp [hc]
  rw [hsplit, DecoratedGraph.partitionFun_nodePin_hardCoreDecorated,
    DecoratedGraph.partitionFun_nodePin_hardCoreDecorated]
  have hF0 : DecoratedGraph.forcedInSet ({v} : Set W) (fun _ ↦ 0) = ∅ := by
    ext x; change (∃ _ : x ∈ ({v} : Set W), (0 : Fin 2) = 1) ↔ False; simp
  have hF1 : DecoratedGraph.forcedInSet ({v} : Set W) (fun _ ↦ 1) = {v} := by
    ext x; change (∃ _ : x ∈ ({v} : Set W), (1 : Fin 2) = 1) ↔ x ∈ ({v} : Set W); simp
  have hind0 : H.IsIndepSet ∅ := fun _ hx ↦ False.elim hx
  have hind1 : H.IsIndepSet {v} := fun _ hx _ hy hne _ ↦ hne (hx.trans hy.symm)
  have hRem0 : DecoratedGraph.hardCoreRemainingSet H {v} (fun _ ↦ 0) = ({v}ᶜ : Set W) := by
    change (({v} : Set W) ∪ setMetricBall H _ 1)ᶜ = _
    rw [hF0, setMetricBall_empty, Set.union_empty]
  have hRem1 : DecoratedGraph.hardCoreRemainingSet H {v} (fun _ ↦ 1) =
      (({v} ∪ H.neighborSet v)ᶜ : Set W) := by
    change (({v} : Set W) ∪ setMetricBall H _ 1)ᶜ = _; rw [hF1]; congr 1; ext x
    simp only [Set.mem_union, Set.mem_singleton_iff, setMetricBall_singleton, mem_metricBall_iff,
      Nat.cast_one, edist_le_one_iff_adj_or_eq, SimpleGraph.mem_neighborSet, eq_comm]; tauto
  have hiso0 := congrArg (Polynomial.eval z) (typeIPartitionPoly_induce_congr H hRem0 1)
  have hiso1 := congrArg (Polynomial.eval z) (typeIPartitionPoly_induce_congr H hRem1 1)
  simp only [DecoratedGraph.eval_typeIPartitionPoly_eq_partitionFun, one_mul] at hiso0 hiso1
  simp only [hF0, hF1, hind0, hind1, ↓reduceIte, Set.ncard_empty, Set.ncard_singleton, pow_zero,
    pow_one, one_mul, DecoratedGraph.hardCoreReducedGraph_def, hiso0, hiso1]

/-- **Zero-freeness of `typeIPartitionPoly` on graphs of maximum degree at most $2$**: for any
finite simple graph $H$ with maximum degree $\le 2$ and any $w \in \mathbb{C}$ with
$\|w\| \le 1/8$, setting $P(H, w) = Z(H(w))$ at $\lambda = 1$, we have $P(H, w) \neq 0$ and
$\frac{1}{2} \|P(H[W \setminus \{v\}], w)\| \le \|P(H, w)\|$ for every $v \in W$. -/
theorem typeIPartitionPoly_ne_zero_of_card_neighborFinset_le_two {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hdeg : ∀ u : W, (H.neighborFinset u).card ≤ 2)
    {w : ℂ} (hw : ‖w‖ ≤ 1 / 8) :
    ((DecoratedGraph.typeIPartitionPoly H 1).map (algebraMap ℝ ℂ)).eval w ≠ 0 ∧
      ∀ (v : W) [Fintype ↥({v}ᶜ : Set W)],
        (1 / 2 : ℝ) *
          ‖((DecoratedGraph.typeIPartitionPoly (H.induce ({v}ᶜ : Set W)) 1).map
            (algebraMap ℝ ℂ)).eval w‖ ≤
          ‖((DecoratedGraph.typeIPartitionPoly H 1).map (algebraMap ℝ ℂ)).eval w‖ := by
  have hncard_deg : ∀ u : W, (H.neighborSet u).ncard ≤ 2 := fun u ↦ by
    rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset]; exact hdeg u
  suffices hmain : ∀ m : ℕ, ∀ {W' : Type _} [Fintype W'] (H' : SimpleGraph W'),
      Fintype.card W' = m → (∀ u : W', (H'.neighborSet u).ncard ≤ 2) →
      ((DecoratedGraph.typeIPartitionPoly H' 1).map (algebraMap ℝ ℂ)).eval w ≠ 0 ∧
        ∀ (v : W') [Fintype ↥({v}ᶜ : Set W')],
          (1 / 2 : ℝ) *
            ‖((DecoratedGraph.typeIPartitionPoly (H'.induce ({v}ᶜ : Set W')) 1).map
              (algebraMap ℝ ℂ)).eval w‖ ≤
            ‖((DecoratedGraph.typeIPartitionPoly H' 1).map (algebraMap ℝ ℂ)).eval w‖ from
    hmain (Fintype.card W) H rfl hncard_deg
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro W' _ H' hcard hdeg'
    classical
    have hdeg_ind : ∀ (U : Set W') (u : U), ((H'.induce U).neighborSet u).ncard ≤ 2 :=
      fun U u ↦ ((Set.ncard_image_of_injective _ Subtype.val_injective).symm.trans_le
        (Set.ncard_le_ncard (by rintro _ ⟨y, hy, rfl⟩; exact hy) (Set.toFinite _))).trans
        (hdeg' u.1)
    have hstep : ∀ (v : W'),
        (1 / 2 : ℝ) *
          ‖((DecoratedGraph.typeIPartitionPoly (H'.induce ({v}ᶜ : Set W')) 1).map
            (algebraMap ℝ ℂ)).eval w‖ ≤
          ‖((DecoratedGraph.typeIPartitionPoly H' 1).map (algebraMap ℝ ℂ)).eval w‖ := by
      intro v
      have himp : ∀ (N : Finset W') (A : Set W'), Fintype.card A < m →
          ‖((DecoratedGraph.typeIPartitionPoly (H'.induce (A \ (N : Set W'))) 1).map
            (algebraMap ℝ ℂ)).eval w‖ ≤
            (2 : ℝ) ^ N.card *
              ‖((DecoratedGraph.typeIPartitionPoly (H'.induce A) 1).map
                (algebraMap ℝ ℂ)).eval w‖ := by
        intro N
        induction N using Finset.induction_on with
        | empty =>
          intro A _
          rw [typeIPartitionPoly_induce_congr H' (by simp : A \ (↑(∅ : Finset W') : Set W') = A) 1]
          simp
        | insert x N hxN ihN =>
          intro A hAlt
          let A' : Set W' := A \ (N : Set W')
          have hA'lt : Fintype.card A' < m :=
            (Fintype.card_le_of_injective (fun u : A' ↦ (⟨u.1, u.2.1⟩ : A))
              fun a b h ↦ Subtype.ext (Subtype.mk.inj h)).trans_lt hAlt
          have hstep_N := ihN A hAlt
          rw [Finset.card_insert_of_notMem hxN, pow_succ']
          by_cases hxA' : x ∈ A'
          · let x_sub : A' := ⟨x, hxA'⟩
            have hih_x := (ih (Fintype.card A') hA'lt (H'.induce A') rfl (hdeg_ind A')).2 x_sub
            have he_x : Nonempty ((H'.induce (A \ (↑(insert x N) : Set W'))) ≃g
                (H'.induce A').induce ({x_sub}ᶜ : Set A')) :=
              ⟨{ toEquiv :=
                  { toFun := fun u ↦ ⟨⟨u.1, ⟨u.2.1, fun hN ↦ u.2.2 (Finset.mem_coe.mpr
                      (Finset.mem_insert_of_mem hN))⟩⟩, fun hxeq ↦ u.2.2 (Finset.mem_coe.mpr
                        ((congrArg Subtype.val hxeq) ▸ Finset.mem_insert_self x N))⟩
                    invFun := fun u ↦ ⟨u.1.1, ⟨u.1.2.1, fun hins ↦
                      (Finset.mem_insert.mp (Finset.mem_coe.mp hins)).elim
                        (fun hyx ↦ u.2 (Subtype.ext hyx)) u.1.2.2⟩⟩
                    left_inv := fun _ ↦ rfl
                    right_inv := fun _ ↦ rfl }
                 map_rel_iff' := Iff.rfl }⟩
            rw [DecoratedGraph.typeIPartitionPoly_iso he_x.some 1]
            linarith [mul_le_mul_of_nonneg_left hstep_N (by norm_num : (0 : ℝ) ≤ 2)]
          · have heq : A \ (↑(insert x N) : Set W') = A' := by
              ext y; simp only [A', Finset.coe_insert, Set.mem_sdiff, Set.mem_insert_iff]
              exact ⟨fun ⟨hyA, hnot⟩ ↦ ⟨hyA, fun hN ↦ hnot (Or.inr hN)⟩,
                fun ⟨hyA, hnotN⟩ ↦ ⟨hyA, fun h ↦
                  h.elim (fun hyx ↦ hxA' (hyx ▸ ⟨hyA, hnotN⟩)) hnotN⟩⟩
            rw [typeIPartitionPoly_induce_congr H' heq 1]
            have hnn := norm_nonneg (((DecoratedGraph.typeIPartitionPoly (H'.induce A') 1).map
              (algebraMap ℝ ℂ)).eval w)
            linarith [mul_le_mul_of_nonneg_left hstep_N (by norm_num : (0 : ℝ) ≤ 2)]
      have hU1_lt : Fintype.card ↥({v}ᶜ : Set W') < m :=
        hcard ▸ Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
          fun hsurj ↦ by obtain ⟨⟨_, hx⟩, hxv⟩ := hsurj v; exact hx hxv
      have hU2_eq : (({v} ∪ H'.neighborSet v)ᶜ : Set W') =
          ({v}ᶜ : Set W') \ ((H'.neighborSet v).toFinset : Set W') := by
        ext y; simp [not_or]
      have hcard_nb : (H'.neighborSet v).toFinset.card ≤ 2 := by
        rw [← Set.ncard_eq_toFinset_card']; exact hdeg' v
      have hU2_bound :
          ‖((DecoratedGraph.typeIPartitionPoly
              (H'.induce (({v} ∪ H'.neighborSet v)ᶜ : Set W')) 1).map
              (algebraMap ℝ ℂ)).eval w‖ ≤
            4 * ‖((DecoratedGraph.typeIPartitionPoly (H'.induce ({v}ᶜ : Set W')) 1).map
              (algebraMap ℝ ℂ)).eval w‖ := by
        rw [typeIPartitionPoly_induce_congr H' hU2_eq 1]
        have hpow_le : (2 : ℝ) ^ (H'.neighborSet v).toFinset.card ≤ 4 :=
          (pow_le_pow_right₀ (by norm_num) hcard_nb).trans_eq (by norm_num)
        convert (himp (H'.neighborSet v).toFinset ({v}ᶜ : Set W') (by convert hU1_lt)).trans
          (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _))
      have hrec : ((DecoratedGraph.typeIPartitionPoly H' 1).map (algebraMap ℝ ℂ)).eval w =
          ((DecoratedGraph.typeIPartitionPoly (H'.induce ({v}ᶜ : Set W')) 1).map
            (algebraMap ℝ ℂ)).eval w +
          w * ((DecoratedGraph.typeIPartitionPoly
            (H'.induce (({v} ∪ H'.neighborSet v)ᶜ : Set W')) 1).map
            (algebraMap ℝ ℂ)).eval w := by
        simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X] using
          congrArg (fun p : ℝ[X] ↦ (p.map (algebraMap ℝ ℂ)).eval w)
            (typeIPartitionPoly_one_vertex_rec H' v rfl rfl)
      set P1 := ((DecoratedGraph.typeIPartitionPoly (H'.induce ({v}ᶜ : Set W')) 1).map
        (algebraMap ℝ ℂ)).eval w
      set P2 := ((DecoratedGraph.typeIPartitionPoly
        (H'.induce (({v} ∪ H'.neighborSet v)ᶜ : Set W')) 1).map (algebraMap ℝ ℂ)).eval w
      have hwP2 : ‖w * P2‖ ≤ (1 / 2 : ℝ) * ‖P1‖ := by
        rw [norm_mul]
        exact (mul_le_mul hw hU2_bound (norm_nonneg _) (by norm_num)).trans_eq (by ring)
      have htri : ‖P1‖ ≤ ‖P1 + w * P2‖ + ‖w * P2‖ := by
        simpa using norm_add_le (P1 + w * P2) (-(w * P2))
      rw [hrec]; linarith
    refine ⟨?_, fun v _ ↦ by convert hstep v⟩
    rcases isEmpty_or_nonempty W' with hemp | hneW
    · have hp1 : DecoratedGraph.typeIPartitionPoly H' 1 = 1 := by
        rw [DecoratedGraph.typeIPartitionPoly_def, Fintype.card_eq_zero, Finset.range_one,
          Finset.sum_singleton, SimpleGraph.indepSetCount_zero]; simp
      simp [hp1]
    · obtain ⟨v₀⟩ := hneW
      have hU0_lt : Fintype.card ↥({v₀}ᶜ : Set W') < m :=
        hcard ▸ Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
          fun hsurj ↦ by obtain ⟨⟨_, hx⟩, hxv⟩ := hsurj v₀; exact hx hxv
      have hne0 := (ih _ hU0_lt (H'.induce ({v₀}ᶜ : Set W')) rfl (hdeg_ind _)).1
      exact norm_pos_iff.mp ((mul_pos (by norm_num) (norm_pos_iff.mpr hne0)).trans_le (hstep v₀))

private lemma eval_map_typeIPartitionPoly_eq_one_mul {W : Type*} [Fintype W] (H : SimpleGraph W)
    (lam : ℝ) (z : ℂ) :
    ((DecoratedGraph.typeIPartitionPoly H lam).map (algebraMap ℝ ℂ)).eval z =
      ((DecoratedGraph.typeIPartitionPoly H 1).map (algebraMap ℝ ℂ)).eval ((lam : ℂ) * z) := by
  rw [DecoratedGraph.typeIPartitionPoly_def, DecoratedGraph.typeIPartitionPoly_def,
    Polynomial.map_sum, Polynomial.map_sum, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Complex.coe_algebraMap, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, mul_one, mul_pow, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast, mul_assoc]

private lemma card_neighborFinset_pathGraph_le_two (m : ℕ) (u : Fin m) :
    ((SimpleGraph.pathGraph m).neighborFinset u).card ≤ 2 := by
  classical
  let s₁ : Finset (Fin m) := Finset.univ.filter fun v : Fin m ↦ u.1 + 1 = v.1
  let s₂ : Finset (Fin m) := Finset.univ.filter fun v : Fin m ↦ v.1 + 1 = u.1
  have hsub : (SimpleGraph.pathGraph m).neighborFinset u ⊆ s₁ ∪ s₂ := fun v hv ↦ by
    rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj] at hv
    exact Finset.mem_union.mpr (hv.imp
      (fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      (fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hs₁ : s₁.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
    Fin.ext (((Finset.mem_filter.mp ha).2).symm.trans (Finset.mem_filter.mp hb).2)
  have hs₂ : s₂.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ Fin.ext (by
    have h1 := (Finset.mem_filter.mp ha).2; have h2 := (Finset.mem_filter.mp hb).2; omega)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le s₁ s₂).trans (by omega))

/-- **Zero-freeness of pinned Type I polynomials on `pathGraph (n + 2)` at $\lambda = 1/10$**: for
every $n \in \mathbb{N}$ and every independent pinning $(A, \alpha)$ of $P_{n+2}$, the complexified
pinned Type I polynomial is zero-free on the closed disk $\|z\| \le 5/4$. -/
theorem typeIPinnedPoly_pathGraph_ne_zero (n : ℕ) {A : Set (Fin (n + 2))} {α : A → Fin 2}
    (hA : (SimpleGraph.pathGraph (n + 2)).IsIndepSet (DecoratedGraph.forcedInSet A α))
    {z : ℂ} (hz : ‖z‖ ≤ 5 / 4) :
    ((DecoratedGraph.typeIPinnedPoly (SimpleGraph.pathGraph (n + 2)) (1 / 10) A α).map
      (algebraMap ℝ ℂ)).eval z ≠ 0 := by
  classical
  rw [DecoratedGraph.typeIPinnedPoly_of_isIndepSet (1 / 10) hA, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C, Complex.coe_algebraMap]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (pow_pos (by norm_num) _).ne') ?_
  rw [eval_map_typeIPartitionPoly_eq_one_mul]
  have hw : ‖(((1 / 10 : ℝ) : ℂ) * z)‖ ≤ 1 / 8 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; linarith
  have hdeg : ∀ u : DecoratedGraph.hardCoreRemainingSet (SimpleGraph.pathGraph (n + 2)) A α,
      ((DecoratedGraph.hardCoreReducedGraph (SimpleGraph.pathGraph (n + 2)) A α).neighborFinset
        u).card ≤ 2 := fun u ↦ by
    refine ((Finset.card_map (Function.Embedding.subtype _)).symm.trans_le
      (Finset.card_le_card fun y hy ↦ ?_)).trans (card_neighborFinset_pathGraph_le_two (n + 2) u.1)
    obtain ⟨z', hz', rfl⟩ := Finset.mem_map.mp hy
    rw [SimpleGraph.mem_neighborFinset] at hz' ⊢
    exact hz'
  exact (typeIPartitionPoly_ne_zero_of_card_neighborFinset_le_two _ hdeg hw).1

/-- **Concrete $1$-dimensional lattice witness**: on the connected paths $P_{n+2}$ at fugacity
$\lambda = 1/10$ and radius $R_n = \lfloor (\log(n + 2))^3 \rfloor$, the boundary sphere
$\partial B(\{0\}, R_n)$ is eventually nonempty and the hard-core model exhibits asymptotic Strong
Spatial Mixing at radii $R_n$. -/
theorem exhibitsAsymptoticSSM_pathGraph_hardCore :
    let R : ℕ → ℕ := fun n ↦ Nat.floor ((Real.log ((n + 2 : ℕ) : ℝ)) ^ 3)
    (∀ n : ℕ, (SimpleGraph.pathGraph (n + 2)).Connected) ∧
      (∀ᶠ n in Filter.atTop,
        (setMetricSphere (SimpleGraph.pathGraph (n + 2)) {(0 : Fin (n + 2))} (R n)).Nonempty) ∧
      ExhibitsAsymptoticSSM
        (fun n ↦ DecoratedGraph.hardCoreDecorated (SimpleGraph.pathGraph (n + 2)) (1 / 10))
        R := by
  classical
  intro R
  have hcast_top : Filter.Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 2)
  have hlog_top : Filter.Tendsto (fun n : ℕ ↦ Real.log ((n + 2 : ℕ) : ℝ))
      Filter.atTop Filter.atTop := Real.tendsto_log_atTop.comp hcast_top
  have hR_top : Filter.Tendsto R Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]; intro B
    filter_upwards [(Filter.tendsto_atTop.mp hlog_top) (max 1 (B : ℝ))] with n hn
    have hL1 : 1 ≤ Real.log ((n + 2 : ℕ) : ℝ) := (le_max_left 1 (B : ℝ)).trans hn
    have hLB : (B : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) := (le_max_right 1 (B : ℝ)).trans hn
    exact Nat.le_floor (by nlinarith [sq_nonneg (Real.log ((n + 2 : ℕ) : ℝ) - 1)])
  have hR_log : ∀ C : ℝ, 0 < C → ∀ᶠ n in Filter.atTop,
      C * Real.log (Fintype.card (Fin (n + 2))) ≤ (R n : ℝ) := by
    intro C hC
    filter_upwards [(Filter.tendsto_atTop.mp hlog_top) (max 2 (C + 1))] with n hn
    rw [Fintype.card_fin]
    set L := Real.log ((n + 2 : ℕ) : ℝ)
    have hL2 : 2 ≤ L := (le_max_left 2 (C + 1)).trans hn
    have hLC : C + 1 ≤ L := (le_max_right 2 (C + 1)).trans hn
    have hsq : C + 1 ≤ L ^ 2 := by nlinarith
    have hcube : C * L + 1 ≤ L ^ 3 := by
      have hmul : (C + 1) * L ≤ L ^ 2 * L := mul_le_mul_of_nonneg_right hsq (by linarith)
      linarith
    linarith [Nat.sub_one_lt_floor (L ^ 3)]
  refine ⟨fun _ ↦ SimpleGraph.connected_pathGraph.mpr (by omega), ?_, ?_⟩
  · filter_upwards [(Filter.tendsto_atTop.mp hlog_top) 256] with n hn
    set u := Real.log ((n + 2 : ℕ) : ℝ)
    have hexp_u : Real.exp u = ((n + 2 : ℕ) : ℝ) :=
      Real.exp_log (by positivity : (0 : ℝ) < ((n + 2 : ℕ) : ℝ))
    have h14 : 1 + u / 4 ≤ Real.exp (u / 4) := by
      simpa [add_comm] using Real.add_one_le_exp (u / 4)
    have hpow4 : (1 + u / 4) ^ 4 ≤ Real.exp u :=
      (pow_le_pow_left₀ (by linarith) h14 4).trans_eq
        ((Real.exp_nat_mul (u / 4) 4).symm.trans (by congr 1; push_cast; ring))
    have hu3_lt : u ^ 3 < (1 + u / 4) ^ 4 := by
      have h0 : 0 ≤ u ^ 3 := by positivity
      exact (by nlinarith : u ^ 3 ≤ (u / 4) ^ 4).trans_lt
        (pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num))
    have hRn_lt : R n < n + 2 := Nat.cast_lt.mp
      ((Nat.floor_le (by positivity)).trans_lt (hu3_lt.trans_le (hpow4.trans_eq hexp_u)))
    refine ⟨⟨R n, hRn_lt⟩, ?_⟩
    rw [setMetricSphere_singleton, mem_metricSphere_iff, SimpleGraph.edist_pathGraph]; simp
  · refine exhibitsAsymptoticSSM_hardCoreDecorated_of_taylorApprox
      (fun n ↦ SimpleGraph.pathGraph (n + 2)) (by norm_num) hR_top hR_log ?_
    intro ε hε0 hε1
    have hlog54 : 0 < Real.log (5 / 4) := Real.log_pos (by norm_num)
    let η_ε : ℝ := min (Real.log (1 + ε)) (-Real.log (1 - ε))
    have hη_pos : 0 < η_ε :=
      lt_min (Real.log_pos (by linarith)) (neg_pos.mpr (Real.log_neg (by linarith) (by linarith)))
    refine ⟨2 / Real.log (5 / 4), div_pos (by norm_num) hlog54, ?_⟩
    filter_upwards [(Filter.tendsto_atTop.mp hcast_top) (4 / η_ε)] with n hn m hm A α hA
    rw [Fintype.card_fin] at hm
    set p := DecoratedGraph.typeIPinnedPoly (SimpleGraph.pathGraph (n + 2)) (1 / 10) A α
    have hp0 : 0 < p.eval 0 := by
      rw [DecoratedGraph.eval_zero_typeIPinnedPoly_of_isIndepSet (1 / 10) hA]; positivity
    have hp1 : 0 < p.eval 1 := by
      rw [DecoratedGraph.eval_one_typeIPinnedPoly,
        DecoratedGraph.partitionFun_nodePin_hardCoreDecorated]
      simp only [hA, ↓reduceIte]
      exact mul_pos (by positivity)
        (DecoratedGraph.partitionFun_hardCoreDecorated_pos _ (by norm_num))
    have hd : p.degree ≤ (n + 2 : ℕ) := by
      rw [← Fintype.card_fin (n + 2)]
      exact DecoratedGraph.degree_typeIPinnedPoly_le (SimpleGraph.pathGraph (n + 2)) (1 / 10) A α
    have hbound_err : ((n + 2 : ℕ) : ℝ) / ((5 / 4 : ℝ) - 1) * ((5 / 4 : ℝ)⁻¹) ^ m ≤ η_ε := by
      have hN_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have hlog_le : 2 * Real.log ((n + 2 : ℕ) : ℝ) ≤ (m : ℝ) * Real.log (5 / 4) := by
        have h1 := mul_le_mul_of_nonneg_right hm hlog54.le
        rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hlog54.ne'] at h1
      have hpow_ge : ((n + 2 : ℕ) : ℝ) ^ 2 ≤ (5 / 4 : ℝ) ^ m := by
        have hexp_lhs : Real.exp (2 * Real.log ((n + 2 : ℕ) : ℝ)) = ((n + 2 : ℕ) : ℝ) ^ 2 := by
          rw [show (2 : ℝ) * Real.log ((n + 2 : ℕ) : ℝ) =
              ((2 : ℕ) : ℝ) * Real.log ((n + 2 : ℕ) : ℝ) by norm_num,
            Real.exp_nat_mul, Real.exp_log hN_pos]
        have hexp_rhs : Real.exp ((m : ℝ) * Real.log (5 / 4)) = (5 / 4 : ℝ) ^ m := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
        exact hexp_lhs ▸ hexp_rhs ▸ Real.exp_le_exp.mpr hlog_le
      have hstep1 : ((n + 2 : ℕ) : ℝ) / ((5 / 4 : ℝ) - 1) * ((5 / 4 : ℝ)⁻¹) ^ m ≤
          4 / ((n + 2 : ℕ) : ℝ) := by
        rw [inv_pow, show ((5 / 4 : ℝ) - 1) = 1 / 4 by norm_num, div_div_eq_mul_div, div_one,
          mul_comm _ (4 : ℝ), ← div_eq_mul_inv,
          div_le_div_iff₀ (by positivity : (0 : ℝ) < (5 / 4 : ℝ) ^ m) hN_pos]
        nlinarith
      have hstep2 : 4 / ((n + 2 : ℕ) : ℝ) ≤ η_ε :=
        (div_le_iff₀ hN_pos).mpr ((div_le_iff₀ hη_pos).mp hn |>.trans_eq (mul_comm _ _))
      exact hstep1.trans hstep2
    have hmain := exp_realTruncLogTaylor_one_bounds hp0 hp1 hd (by norm_num : (1 : ℝ) < 5 / 4)
      (fun z hz ↦ typeIPinnedPoly_pathGraph_ne_zero n hA hz) hε0 hε1 hbound_err
    rwa [DecoratedGraph.eval_one_typeIPinnedPoly] at hmain

end PathGraphWitness

end Papers.arxiv_2011_04915
