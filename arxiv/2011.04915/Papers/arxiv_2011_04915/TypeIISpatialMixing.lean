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

public import Papers.arxiv_2011_04915.SpatialMixing
public import Papers.arxiv_2011_04915.TypeIIPseudoMarginal

import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Type II Correlation Decay, Corollary 3.2 Disproofs, and Disjoint-Edge Witnesses

Quantitative and asymptotic Strong Spatial Mixing for Type II edge-pinned models via truncated
log-Taylor approximations (`coro:Main-corollary`), equivalence between node-pinned and edge-pinned
asymptotic SSM on graphs without isolated vertices, Corollary 3.2 disproofs of unguarded
hypotheses and the factor-$2$ algebraic bound on $P_{R+2}$ and $K_2$, and non-vacuous
intended-domain Type II witnesses on disjoint edges $M_{n+1} =
\mathrm{cliqueUnionGraph}\,(n + 1)\,1$ for proper $2$-coloring (feasible Type II) and
soft-interaction models (unrestricted Type II).

## Main declarations

* `DecoratedGraph.typeIINodeTotal_pos_of_isNonneg_of_partitionFun_ne_zero`,
  `DecoratedGraph.rangeDependence_edgePin_le_of_jointFeasible`,
  `DecoratedGraph.rangeDependence_edgePin_le_of_unrestricted`
* `exhibitsEdgeAsymptoticSSM_of_taylorApprox_feasible`,
  `exhibitsEdgeAsymptoticSSM_of_taylorApprox_unrestricted`,
  `exhibitsAsymptoticSSM_iff_exhibitsEdgeAsymptoticSSM_of_nonIsolated`
* `coro_approx_unrestricted_false_properColoring`, `coro_approx_unrestricted_false_hardCore`,
  `typeII_individual_feasible_not_jointFeasible`,
  `typeII_individual_feasible_not_jointFeasible_pathGraph_three`, `coro_ratio_diff_gt_two_mul`
* `DecoratedGraph.typeIIPartitionPoly_sigma`, `DecoratedGraph.softMatchDecorated`,
  `exhibitsEdgeAsymptoticSSM_cliqueUnion_properColoring`,
  `exhibitsAsymptoticSSM_cliqueUnion_properColoring`,
  `exhibitsEdgeAsymptoticSSM_cliqueUnion_softInteraction`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2011.04915`):
* `coro:Main-corollary`, `T_m-approx-II`, `eq:rho-limit-zero` (Type II) —
  `DecoratedGraph.rangeDependence_edgePin_le_of_jointFeasible`,
  `DecoratedGraph.rangeDependence_edgePin_le_of_unrestricted`,
  `exhibitsEdgeAsymptoticSSM_of_taylorApprox_feasible`,
  `exhibitsEdgeAsymptoticSSM_of_taylorApprox_unrestricted`,
  `exhibitsEdgeAsymptoticSSM_cliqueUnion_properColoring`,
  `exhibitsEdgeAsymptoticSSM_cliqueUnion_softInteraction`
-/

public section

namespace Papers.arxiv_2011_04915

open SimpleGraph
open scoped Polynomial

namespace DecoratedGraph

/-! ### Quantitative Type II correlation decay (`coro:Main-corollary`) -/

section TypeIICorollary
variable {V : Type*} {K : ℕ}

private lemma rangeDependence_le_one_of_isNonneg' [Fintype V] {G : DecoratedGraph V K ℝ}
    (hG : G.IsNonneg) (S : Set V) (R : ℕ) : G.rangeDependence S R ≤ 1 :=
  (G.rangeDependence_le_iff S R zero_le_one).mpr fun σ τ₁ _ τ₂ _ ↦ abs_le.mpr
    ⟨by linarith [G.condMarginalProb_nonneg hG S σ (setMetricSphere G.graph S R) τ₁,
        G.condMarginalProb_le_one hG S σ (setMetricSphere G.graph S R) τ₂],
     by linarith [G.condMarginalProb_le_one hG S σ (setMetricSphere G.graph S R) τ₁,
        G.condMarginalProb_nonneg hG S σ (setMetricSphere G.graph S R) τ₂]⟩

/-- For any nonnegative finite decorated graph with $Z(G) \neq 0$, the node-weight normalization
satisfies $L(G) > 0$. -/
theorem typeIINodeTotal_pos_of_isNonneg_of_partitionFun_ne_zero [Fintype V]
    {G : DecoratedGraph V K ℝ} (hnn : G.IsNonneg) (hZ : G.partitionFun ≠ 0) :
    0 < G.typeIINodeTotal := by
  have hL_nn : 0 ≤ G.typeIINodeTotal := by
    rw [G.typeIINodeTotal_def]
    exact Finset.prod_nonneg fun u _ ↦ Finset.sum_nonneg fun i _ ↦ hnn.1 u i
  have hL_ne : G.typeIINodeTotal ≠ 0 := by
    intro h0
    have hnot : ∃ u : V, (∑ i : Fin K, G.nodeWeight u i) = 0 := by
      by_contra! hall
      exact (G.typeIINodeTotal_ne_zero_iff.mpr hall) h0
    obtain ⟨u, hu⟩ := hnot
    have hu_zero : ∀ i : Fin K, G.nodeWeight u i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn.1 u j).mp hu i (Finset.mem_univ i)
    have hZ0 : G.partitionFun = 0 := by
      classical
      rw [G.partitionFun_eq_sum]
      refine Finset.sum_eq_zero fun φ _ ↦ ?_
      rw [G.homWeight_eq_prod_edgeFinset, Finset.prod_eq_zero (Finset.mem_univ u) (hu_zero _),
        zero_mul]
    exact hZ hZ0
  exact lt_of_le_of_ne hL_nn hL_ne.symm

private lemma typeIICondPseudoMarginal_eq_of_eq [Fintype V] (H : DecoratedGraph V K ℝ)
    (hH : H.typeIINodeTotal ≠ 0) {m R : ℕ} (hm : 2 * m ≤ R) (N T : Set V)
    (hT : T = setMetricSphere H.graph N R) (σN : N → Fin K) (τ : T → Fin K) (z : ℝ) :
    H.typeIICondPseudoMarginal N σN T τ z m = H.typeIIPseudoMarginal N σN z m := by
  subst hT; exact H.typeIICondPseudoMarginal_eq_typeIIPseudoMarginal hH hm N σN τ z

/-- **Quantitative single-graph Type II correlation decay under joint feasibility**: if $G$ is
nonnegative with $Z(G) \neq 0$, $(\Lambda, \eta)$ is a feasible edge-pinning, $1 \le R$,
$2 m \le R$, joint feasibility `hJoint` holds on non-isolated target vertices and boundary sphere
$\partial B(S, R)$, and every feasible edge-pinning $(A, \alpha)$ satisfies the $(1 \pm
\varepsilon)$ log-Taylor approximation at order $m$, then
$$\rho_R(\mathrm{edgePin}(G, \Lambda, \eta), S) \le \frac{4\varepsilon}{1 - \varepsilon^2}.$$ -/
theorem rangeDependence_edgePin_le_of_jointFeasible [Fintype V] (G : DecoratedGraph V K ℝ)
    (hnn : G.IsNonneg) (hZ : G.partitionFun ≠ 0) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {R m : ℕ} (hR : 1 ≤ R) (hm : 2 * m ≤ R) (S Λ : Set V) (η : Λ → Fin K)
    (hZΛ : (G.edgePin Λ η).partitionFun ≠ 0)
    (hJoint : ∀ (σ : {u ∈ S | ∃ w, G.graph.Adj u w} → Fin K)
        (τ : setMetricSphere G.graph S R → Fin K),
      ((G.edgePin Λ η).edgePin {u ∈ S | ∃ w, G.graph.Adj u w} σ).partitionFun ≠ 0 →
      ((G.edgePin Λ η).edgePin (setMetricSphere G.graph S R) τ).partitionFun ≠ 0 →
      ((G.edgePin Λ η).edgePin ({u ∈ S | ∃ w, G.graph.Adj u w} ∪ setMetricSphere G.graph S R)
        (unionColoring σ τ)).partitionFun ≠ 0)
    (hApprox : ∀ (A : Set V) (α : A → Fin K), (G.edgePin A α).partitionFun ≠ 0 →
      (1 - ε) * (G.edgePin A α).partitionFun ≤
          Real.exp (realTruncLogTaylor (G.edgePin A α).typeIIPartitionPoly m 1) ∧
        Real.exp (realTruncLogTaylor (G.edgePin A α).typeIIPartitionPoly m 1) ≤
          (1 + ε) * (G.edgePin A α).partitionFun) :
    (G.edgePin Λ η).rangeDependence S R ≤ 4 * ε / (1 - ε ^ 2) := by
  classical
  let H := G.edgePin Λ η
  let N : Set V := {u ∈ S | ∃ w, G.graph.Adj u w}
  let I : Set V := {u ∈ S | ∀ w, ¬ G.graph.Adj u w}
  let T : Set V := setMetricSphere G.graph S R
  have hH_nn : H.IsNonneg := hnn.edgePin Λ η
  have hLG : 0 < G.typeIINodeTotal := typeIINodeTotal_pos_of_isNonneg_of_partitionFun_ne_zero hnn hZ
  have hLH : H.typeIINodeTotal ≠ 0 := by simpa [H, typeIINodeTotal_edgePin] using hLG.ne'
  have h1m : 0 < 1 - ε := by linarith
  have h1p : 0 < 1 + ε := by linarith
  have h1sq : 0 < 1 - ε ^ 2 := by nlinarith
  have hB_nn : 0 ≤ 4 * ε / (1 - ε ^ 2) := div_nonneg (by positivity) h1sq.le
  rw [H.rangeDependence_le_iff S R hB_nn]
  intro σ τ₁ hτ₁ τ₂ hτ₂
  have hisoN : ∀ u ∈ N, ∃ w, G.graph.Adj u w := fun _ hu ↦ hu.2
  have hisoT : ∀ v ∈ T, ∃ w, G.graph.Adj v w := fun _ hv ↦
    (exists_adj_of_mem_setMetricSphere hR hv).imp fun _ h ↦ h.symm
  have hisoNT : ∀ w ∈ N ∪ T, ∃ z, G.graph.Adj w z := fun w hw ↦ hw.elim (hisoN w) (hisoT w)
  have hdisjIT : Disjoint I T := Set.disjoint_left.mpr fun u huI huT ↦ by
    obtain ⟨w, hw⟩ := hisoT u huT
    exact huI.2 w hw
  have hdisjNT : Disjoint N T := (disjoint_setMetricSphere hR).mono_left fun _ hu ↦ hu.1
  let σI : I → Fin K := fun u ↦ σ ⟨u.1, u.2.1⟩
  let σN : N → Fin K := fun u ↦ σ ⟨u.1, u.2.1⟩
  have hfac : ∀ τ : T → Fin K,
      H.condMarginalProb S σ T τ = H.marginalProb I σI * H.condMarginalProb N σN T τ := fun τ ↦
    H.condMarginalProb_eq_marginalProb_mul_nonIsolated hZΛ σ τ hdisjIT
  change |H.condMarginalProb S σ T τ₁ - H.condMarginalProb S σ T τ₂| ≤ 4 * ε / (1 - ε ^ 2)
  rw [hfac τ₁, hfac τ₂, ← mul_sub, abs_mul, abs_of_nonneg (H.marginalProb_nonneg hH_nn I σI)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (H.marginalProb_le_one hH_nn I σI)).trans ?_
  have hσNτ : ∀ τ : T → Fin K, ColoringsAgree σN τ := fun τ ↦
    coloringsAgree_of_disjoint hdisjNT σN τ
  have hfeasT : ∀ τ : T → Fin K, τ ∈ H.feasibleBoundarySet S R →
      (H.edgePin T τ).partitionFun ≠ 0 ∧ ColoringsAgree η τ := by
    intro τ hτ_mem
    have hτ_ne : H.marginalProb T τ ≠ 0 := hτ_mem
    rw [H.marginalProb_eq_div_edgePin hisoT τ] at hτ_ne
    have hZT_ne : (H.edgePin T τ).partitionFun ≠ 0 := fun h0 ↦ hτ_ne (by rw [h0, zero_div])
    have hZT_pos : 0 < (H.edgePin T τ).partitionFun :=
      lt_of_le_of_ne ((H.edgePin T τ).partitionFun_nonneg (hH_nn.edgePin T τ)) hZT_ne.symm
    exact ⟨hZT_ne, coloringsAgree_of_edgePin_edgePin_pos hisoT hZT_pos⟩
  by_cases hZN : (H.edgePin N σN).partitionFun = 0
  · have hzero : ∀ τ : T → Fin K, H.condMarginalProb N σN T τ = 0 := fun τ ↦ by
      rw [H.condMarginalProb_eq_div_edgePin hisoN hisoT (hσNτ τ)]
      have hnum0 : (H.edgePin (N ∪ T) (unionColoring σN τ)).partitionFun = 0 := by
        rw [← H.edgePin_edgePin_eq_union (hσNτ τ)]
        have hnn_NT : 0 ≤ ((H.edgePin N σN).edgePin T τ).partitionFun :=
          partitionFun_nonneg ((hH_nn.edgePin N σN).edgePin T τ)
        have hle_N :
            ((H.edgePin N σN).edgePin T τ).partitionFun ≤ (H.edgePin N σN).partitionFun := by
          rw [((H.edgePin N σN).edgePin T τ).partitionFun_eq_sum,
            (H.edgePin N σN).partitionFun_eq_sum]
          refine Finset.sum_le_sum fun φ _ ↦ ?_
          rw [(H.edgePin N σN).homWeight_edgePin hisoT τ φ]
          split_ifs
          · exact le_rfl
          · exact homWeight_nonneg (hH_nn.edgePin N σN) φ
        linarith
      rw [hnum0, zero_div]
    rw [hzero τ₁, hzero τ₂, sub_self, abs_zero]
    exact hB_nn
  · let ν : ℝ := H.typeIIPseudoMarginal N σN 1 m
    have hν_pos : 0 < ν := H.typeIIPseudoMarginal_pos hLH N σN 1 m
    have hT_eq : T = setMetricSphere H.graph N R := setMetricSphere_nonIsolated hR S
    have hμ_bounds : ∀ τ : T → Fin K, τ ∈ H.feasibleBoundarySet S R →
        ((1 - ε) / (1 + ε)) * min ν 1 ≤ H.condMarginalProb N σN T τ ∧
          H.condMarginalProb N σN T τ ≤ ((1 + ε) / (1 - ε)) * min ν 1 := by
      intro τ hτ_mem
      obtain ⟨hZT_ne, hητ⟩ := hfeasT τ hτ_mem
      have hZNT_ne : (H.edgePin (N ∪ T) (unionColoring σN τ)).partitionFun ≠ 0 :=
        hJoint σN τ hZN hZT_ne
      have hZNT_pos : 0 < (H.edgePin (N ∪ T) (unionColoring σN τ)).partitionFun :=
        lt_of_le_of_ne ((H.edgePin (N ∪ T) (unionColoring σN τ)).partitionFun_nonneg
          (hH_nn.edgePin _ _)) hZNT_ne.symm
      have hZT_pos : 0 < (H.edgePin T τ).partitionFun :=
        lt_of_le_of_ne ((H.edgePin T τ).partitionFun_nonneg (hH_nn.edgePin T τ)) hZT_ne.symm
      have hη_στ : ColoringsAgree η (unionColoring σN τ) :=
        coloringsAgree_of_edgePin_edgePin_pos hisoNT hZNT_pos
      have hPin_T : H.edgePin T τ = G.edgePin (Λ ∪ T) (unionColoring η τ) :=
        G.edgePin_edgePin_eq_union hητ
      have hPin_NT : H.edgePin (N ∪ T) (unionColoring σN τ) =
          G.edgePin (Λ ∪ (N ∪ T)) (unionColoring η (unionColoring σN τ)) :=
        G.edgePin_edgePin_eq_union hη_στ
      obtain ⟨hEST_lo, hEST_hi⟩ := hApprox (Λ ∪ (N ∪ T)) (unionColoring η (unionColoring σN τ))
        (by rwa [← hPin_NT])
      obtain ⟨hET_lo, hET_hi⟩ := hApprox (Λ ∪ T) (unionColoring η τ) (by rwa [← hPin_T])
      rw [← hPin_NT] at hEST_lo hEST_hi
      rw [← hPin_T] at hET_lo hET_hi
      have hPseudo : Real.exp (realTruncLogTaylor
            (H.edgePin (N ∪ T) (unionColoring σN τ)).typeIIPartitionPoly m 1) /
          Real.exp (realTruncLogTaylor (H.edgePin T τ).typeIIPartitionPoly m 1) = ν := by
        rw [← H.typeIICondPseudoMarginal_eq_div_exp hLH N σN T τ 1 m]
        exact typeIICondPseudoMarginal_eq_of_eq H hLH hm N T hT_eq σN τ 1
      have hEST_eq := (div_eq_iff (Real.exp_ne_zero _)).mp hPseudo
      have hμ_eq : H.condMarginalProb N σN T τ =
          (H.edgePin (N ∪ T) (unionColoring σN τ)).partitionFun / (H.edgePin T τ).partitionFun :=
        H.condMarginalProb_eq_div_edgePin hisoN hisoT (hσNτ τ)
      have hμ_le1 := H.condMarginalProb_le_one hH_nn N σN T τ
      refine ⟨?_, ?_⟩
      · have hlo1 : ((1 - ε) / (1 + ε)) * ν ≤ H.condMarginalProb N σN T τ := by
          rw [hμ_eq, div_mul_eq_mul_div, div_le_div_iff₀ h1p hZT_pos]
          linarith [(mul_le_mul_of_nonneg_left hET_lo hν_pos.le).trans (hEST_eq ▸ hEST_hi)]
        exact (mul_le_mul_of_nonneg_left (min_le_left ν 1) (div_nonneg h1m.le h1p.le)).trans hlo1
      · have hhi1 : H.condMarginalProb N σN T τ ≤ ((1 + ε) / (1 - ε)) * ν := by
          rw [hμ_eq, div_mul_eq_mul_div, le_div_iff₀ h1m, div_mul_eq_mul_div, div_le_iff₀ hZT_pos]
          linarith [hEST_lo.trans (hEST_eq ▸ mul_le_mul_of_nonneg_left hET_hi hν_pos.le)]
        have hhi2 : H.condMarginalProb N σN T τ ≤ ((1 + ε) / (1 - ε)) * 1 := by
          have hgt1 : 1 ≤ (1 + ε) / (1 - ε) := by rw [one_le_div h1m]; linarith
          linarith
        rcases le_total ν 1 with hν1 | h1ν
        · rwa [min_eq_left hν1]
        · rwa [min_eq_right h1ν]
    obtain ⟨h1_lo, h1_hi⟩ := hμ_bounds τ₁ hτ₁
    obtain ⟨h2_lo, h2_hi⟩ := hμ_bounds τ₂ hτ₂
    have hdiff : |H.condMarginalProb N σN T τ₁ - H.condMarginalProb N σN T τ₂| ≤
        ((1 + ε) / (1 - ε) - (1 - ε) / (1 + ε)) * min ν 1 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hrat : (1 + ε) / (1 - ε) - (1 - ε) / (1 + ε) = 4 * ε / (1 - ε ^ 2) := by
      rw [show 1 - ε ^ 2 = (1 - ε) * (1 + ε) by ring, div_sub_div _ _ h1m.ne' h1p.ne']
      congr 1; ring
    rw [hrat] at hdiff
    exact hdiff.trans (mul_le_of_le_one_right hB_nn (min_le_right ν 1))

/-- **Quantitative single-graph Type II correlation decay under unrestricted approximation**: if $G$
is nonnegative and EVERY edge-pinning $(A, \alpha)$ satisfies the $(1 \pm \varepsilon)$ log-Taylor
approximation at order $m$ with $1 \le R$ and $2 m \le R$, then
$$\rho_R(\mathrm{edgePin}(G, \Lambda, \eta), S) \le \frac{4\varepsilon}{1 - \varepsilon^2}.$$ -/
theorem rangeDependence_edgePin_le_of_unrestricted [Fintype V] (G : DecoratedGraph V K ℝ)
    (hnn : G.IsNonneg) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) {R m : ℕ} (hR : 1 ≤ R)
    (hm : 2 * m ≤ R) (S Λ : Set V) (η : Λ → Fin K)
    (hApprox : ∀ (A : Set V) (α : A → Fin K),
      (1 - ε) * (G.edgePin A α).partitionFun ≤
          Real.exp (realTruncLogTaylor (G.edgePin A α).typeIIPartitionPoly m 1) ∧
        Real.exp (realTruncLogTaylor (G.edgePin A α).typeIIPartitionPoly m 1) ≤
          (1 + ε) * (G.edgePin A α).partitionFun) :
    (G.edgePin Λ η).rangeDependence S R ≤ 4 * ε / (1 - ε ^ 2) := by
  have h1p : 0 < 1 + ε := by linarith
  have hZ_all : ∀ (A : Set V) (α : A → Fin K), (G.edgePin A α).partitionFun ≠ 0 := fun A α h0 ↦ by
    have hle := (hApprox A α).2
    rw [h0, mul_zero] at hle
    exact (Real.exp_pos _).not_ge hle
  have hZ : G.partitionFun ≠ 0 := by
    have h0 := hZ_all ∅ (fun x ↦ False.elim x.2)
    simpa using h0
  have hZΛ : (G.edgePin Λ η).partitionFun ≠ 0 := hZ_all Λ η
  refine G.rangeDependence_edgePin_le_of_jointFeasible hnn hZ hε0 hε1 hR hm S Λ η hZΛ ?_
    (fun A α _ ↦ hApprox A α)
  intro σ τ hZN hZT
  let N : Set V := {u ∈ S | ∃ w, G.graph.Adj u w}
  let T : Set V := setMetricSphere G.graph S R
  have hisoN : ∀ u ∈ N, ∃ w, G.graph.Adj u w := fun _ hu ↦ hu.2
  have hisoT : ∀ v ∈ T, ∃ w, G.graph.Adj v w := fun _ hv ↦
    (exists_adj_of_mem_setMetricSphere hR hv).imp fun _ h ↦ h.symm
  have hdisjNT : Disjoint N T := (disjoint_setMetricSphere hR).mono_left fun _ hu ↦ hu.1
  have hZN_pos : 0 < ((G.edgePin Λ η).edgePin N σ).partitionFun :=
    lt_of_le_of_ne (partitionFun_nonneg ((hnn.edgePin Λ η).edgePin N σ)) hZN.symm
  have hZT_pos : 0 < ((G.edgePin Λ η).edgePin T τ).partitionFun :=
    lt_of_le_of_ne (partitionFun_nonneg ((hnn.edgePin Λ η).edgePin T τ)) hZT.symm
  have hησ : ColoringsAgree η σ := coloringsAgree_of_edgePin_edgePin_pos hisoN hZN_pos
  have hητ : ColoringsAgree η τ := coloringsAgree_of_edgePin_edgePin_pos hisoT hZT_pos
  have hστ : ColoringsAgree σ τ := coloringsAgree_of_disjoint hdisjNT σ τ
  have hη_στ : ColoringsAgree η (unionColoring σ τ) := fun u huΛ huNT ↦
    huNT.elim (fun huN ↦ (hησ u huΛ huN).trans (unionColoring_left σ τ ⟨u, huNT⟩ huN).symm)
      (fun huT ↦ (hητ u huΛ huT).trans (unionColoring_right hστ ⟨u, huNT⟩ huT).symm)
  rw [G.edgePin_edgePin_eq_union hη_στ]
  exact hZ_all _ _

end TypeIICorollary
end DecoratedGraph

/-! ### Asymptotic Type II Strong Spatial Mixing and Node/Edge Equivalence -/

section AsymptoticTypeII

/-- **Asymptotic Type II Strong Spatial Mixing under joint feasibility**: if nonnegative graphs
$G_n$ satisfy $Z(G_n) \neq 0$, eventual joint feasibility `hJoint` across non-isolated targets
and boundary spheres, and $(1 \pm \varepsilon)$ log-Taylor approximations at order $m \ge
c(\varepsilon) \log |V_n|$ over all feasible edge-pinnings, then $G_n$ exhibits
`ExhibitsEdgeAsymptoticSSM` at every super-logarithmic radius sequence $R_n = \omega(\log |V_n|)$.
-/
theorem exhibitsEdgeAsymptoticSSM_of_taylorApprox_feasible {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {K : ℕ} (G : ∀ n, DecoratedGraph (V n) K ℝ) (hnn : ∀ n, (G n).IsNonneg)
    (hZ : ∀ n, (G n).partitionFun ≠ 0) {R : ℕ → ℕ}
    (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    (hR_log : ∀ C : ℝ, 0 < C → ∀ᶠ n in Filter.atTop,
      C * Real.log (Fintype.card (V n)) ≤ (R n : ℝ))
    (hJoint : ∀ᶠ n in Filter.atTop, ∀ (S Λ : Set (V n)) (η : Λ → Fin K)
      (σ : {u ∈ S | ∃ w, (G n).graph.Adj u w} → Fin K)
      (τ : setMetricSphere (G n).graph S (R n) → Fin K),
      (((G n).edgePin Λ η).edgePin {u ∈ S | ∃ w, (G n).graph.Adj u w} σ).partitionFun ≠ 0 →
      (((G n).edgePin Λ η).edgePin (setMetricSphere (G n).graph S (R n)) τ).partitionFun ≠ 0 →
      (((G n).edgePin Λ η).edgePin
        ({u ∈ S | ∃ w, (G n).graph.Adj u w} ∪ setMetricSphere (G n).graph S (R n))
        (DecoratedGraph.unionColoring σ τ)).partitionFun ≠ 0)
    (hApprox : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in Filter.atTop,
      ∀ m : ℕ, c * Real.log (Fintype.card (V n)) ≤ (m : ℝ) →
        ∀ (A : Set (V n)) (α : A → Fin K), ((G n).edgePin A α).partitionFun ≠ 0 →
          (1 - ε) * ((G n).edgePin A α).partitionFun ≤
              Real.exp (realTruncLogTaylor ((G n).edgePin A α).typeIIPartitionPoly m 1) ∧
            Real.exp (realTruncLogTaylor ((G n).edgePin A α).typeIIPartitionPoly m 1) ≤
              (1 + ε) * ((G n).edgePin A α).partitionFun) :
    ExhibitsEdgeAsymptoticSSM G R := by
  classical
  refine exhibitsEdgeAsymptoticSSM_of_eventually_le hR_top fun δ hδ ↦ ?_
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
  have hC_pos : 0 < 2 * c + 2 / Real.log 2 :=
    add_pos (by linarith) (div_pos (by norm_num) hlog2)
  filter_upwards [hEvApprox, (Filter.tendsto_atTop.mp hR_top) 1,
    hR_log (2 * c + 2 / Real.log 2) hC_pos, hJoint] with n hnApprox hnR1 hnRlog hnJoint S Λ η hZΛ
  let m : ℕ := Nat.ceil (c * Real.log (Fintype.card (V n)))
  have hm_ge : c * Real.log (Fintype.card (V n)) ≤ (m : ℝ) := Nat.le_ceil _
  have hm : 2 * m ≤ R n := by
    rcases le_or_gt (Fintype.card (V n)) 1 with hle1 | hgt1
    · have hlog0 : Real.log (Fintype.card (V n)) = 0 := by
        interval_cases Fintype.card (V n) <;> simp
      have hm0 : m = 0 := by simp [m, hlog0]
      omega
    · have hlog_ge : Real.log 2 ≤ Real.log (Fintype.card (V n)) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hgt1)
      have h2_le : 2 ≤ (2 / Real.log 2) * Real.log (Fintype.card (V n)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; linarith
      have hceil_lt : (m : ℝ) < c * Real.log (Fintype.card (V n)) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg hc_pos.le (hlog2.le.trans hlog_ge))
      have hlt_R : ((2 * m : ℕ) : ℝ) < (R n : ℝ) := by push_cast; linarith
      exact (Nat.cast_lt.mp hlt_R).le
  exact ((G n).rangeDependence_edgePin_le_of_jointFeasible (hnn n) (hZ n) hε0 hε1 hnR1 hm S Λ η
    hZΛ (hnJoint S Λ η) (hnApprox m hm_ge)).trans h4ε_le_δ

/-- **Asymptotic Type II Strong Spatial Mixing under unrestricted approximation**: if nonnegative
graphs $G_n$ admit $(1 \pm \varepsilon)$ log-Taylor approximations at order $m \ge c(\varepsilon)
\log |V_n|$ across all edge-pinnings, then $G_n$ exhibits `ExhibitsEdgeAsymptoticSSM` at every
super-logarithmic radius sequence $R_n = \omega(\log |V_n|)$. -/
theorem exhibitsEdgeAsymptoticSSM_of_taylorApprox_unrestricted {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {K : ℕ} (G : ∀ n, DecoratedGraph (V n) K ℝ) (hnn : ∀ n, (G n).IsNonneg) {R : ℕ → ℕ}
    (hR_top : Filter.Tendsto R Filter.atTop Filter.atTop)
    (hR_log : ∀ C : ℝ, 0 < C → ∀ᶠ n in Filter.atTop,
      C * Real.log (Fintype.card (V n)) ≤ (R n : ℝ))
    (hApprox : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in Filter.atTop,
      ∀ m : ℕ, c * Real.log (Fintype.card (V n)) ≤ (m : ℝ) →
        ∀ (A : Set (V n)) (α : A → Fin K),
          (1 - ε) * ((G n).edgePin A α).partitionFun ≤
              Real.exp (realTruncLogTaylor ((G n).edgePin A α).typeIIPartitionPoly m 1) ∧
            Real.exp (realTruncLogTaylor ((G n).edgePin A α).typeIIPartitionPoly m 1) ≤
              (1 + ε) * ((G n).edgePin A α).partitionFun) :
    ExhibitsEdgeAsymptoticSSM G R := by
  classical
  refine exhibitsEdgeAsymptoticSSM_of_eventually_le hR_top fun δ hδ ↦ ?_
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
  have hC_pos : 0 < 2 * c + 2 / Real.log 2 :=
    add_pos (by linarith) (div_pos (by norm_num) hlog2)
  filter_upwards [hEvApprox, (Filter.tendsto_atTop.mp hR_top) 1,
    hR_log (2 * c + 2 / Real.log 2) hC_pos] with n hnApprox hnR1 hnRlog S Λ η _
  let m : ℕ := Nat.ceil (c * Real.log (Fintype.card (V n)))
  have hm_ge : c * Real.log (Fintype.card (V n)) ≤ (m : ℝ) := Nat.le_ceil _
  have hm : 2 * m ≤ R n := by
    rcases le_or_gt (Fintype.card (V n)) 1 with hle1 | hgt1
    · have hlog0 : Real.log (Fintype.card (V n)) = 0 := by
        interval_cases Fintype.card (V n) <;> simp
      have hm0 : m = 0 := by simp [m, hlog0]
      omega
    · have hlog_ge : Real.log 2 ≤ Real.log (Fintype.card (V n)) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hgt1)
      have h2_le : 2 ≤ (2 / Real.log 2) * Real.log (Fintype.card (V n)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]; linarith
      have hceil_lt : (m : ℝ) < c * Real.log (Fintype.card (V n)) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg hc_pos.le (hlog2.le.trans hlog_ge))
      have hlt_R : ((2 * m : ℕ) : ℝ) < (R n : ℝ) := by push_cast; linarith
      exact (Nat.cast_lt.mp hlt_R).le
  exact ((G n).rangeDependence_edgePin_le_of_unrestricted (hnn n) hε0 hε1 hnR1 hm S Λ η
    (hnApprox m hm_ge)).trans h4ε_le_δ

private lemma rangeDependence_edgePin_eq_nodePin_of_nonIsolated {W : Type*} [Fintype W] {K : ℕ}
    (H : DecoratedGraph W K ℝ) (hiso : ∀ u : W, ∃ w, H.graph.Adj u w) (S Λ : Set W)
    (η : Λ → Fin K) (r : ℕ) (hZ : (H.nodePin Λ η).partitionFun ≠ 0) :
    (H.edgePin Λ η).rangeDependence S r = (H.nodePin Λ η).rangeDependence S r := by
  have hZ_eq : (H.edgePin Λ η).partitionFun = (H.nodePin Λ η).partitionFun :=
    H.partitionFun_edgePin_eq_nodePin (fun u _ ↦ hiso u) η
  have hZ_edge : (H.edgePin Λ η).partitionFun ≠ 0 := hZ_eq ▸ hZ
  have hhom : ∀ φ : W → Fin K, (H.edgePin Λ η).homWeight φ = (H.nodePin Λ η).homWeight φ :=
    fun φ ↦ (H.homWeight_edgePin (fun u _ ↦ hiso u) η φ).trans (H.homWeight_nodePin Λ η φ).symm
  have hmarg : ∀ (U : Set W) (α : U → Fin K),
      (H.edgePin Λ η).marginalProb U α = (H.nodePin Λ η).marginalProb U α := fun U α ↦ by
    rw [DecoratedGraph.marginalProb_def, DecoratedGraph.marginalProb_def, hZ_eq]
    congr 1
    exact finsum_congr fun φ ↦ hhom φ.1
  have hcond : ∀ (U : Set W) (α : U → Fin K) (T : Set W) (τ : T → Fin K),
      (H.edgePin Λ η).condMarginalProb U α T τ = (H.nodePin Λ η).condMarginalProb U α T τ := by
    intro U α T τ
    by_cases hagree : DecoratedGraph.ColoringsAgree α τ
    · rw [(H.edgePin Λ η).condMarginalProb_eq_div_marginalProb hZ_edge hagree,
        (H.nodePin Λ η).condMarginalProb_eq_div_marginalProb hZ hagree, hmarg, hmarg]
    · rw [(H.edgePin Λ η).condMarginalProb_eq_zero_of_not_agree hagree,
        (H.nodePin Λ η).condMarginalProb_eq_zero_of_not_agree hagree]
  refine le_antisymm ?_ ?_
  · rw [(H.edgePin Λ η).rangeDependence_le_iff S r ((H.nodePin Λ η).rangeDependence_nonneg S r)]
    intro σ τ₁ hτ₁ τ₂ hτ₂
    let τ₁' : setMetricSphere (H.nodePin Λ η).graph S r → Fin K := τ₁
    let τ₂' : setMetricSphere (H.nodePin Λ η).graph S r → Fin K := τ₂
    have hτ₁' : τ₁' ∈ (H.nodePin Λ η).feasibleBoundarySet S r := by
      have h := hmarg (setMetricSphere (H.edgePin Λ η).graph S r) τ₁
      change (H.edgePin Λ η).marginalProb (setMetricSphere (H.edgePin Λ η).graph S r) τ₁ =
        (H.nodePin Λ η).marginalProb (setMetricSphere (H.nodePin Λ η).graph S r) τ₁' at h
      exact (DecoratedGraph.mem_feasibleBoundarySet_iff (G := H.nodePin Λ η)).mpr
        (h ▸ (DecoratedGraph.mem_feasibleBoundarySet_iff (G := H.edgePin Λ η)).mp hτ₁)
    have hτ₂' : τ₂' ∈ (H.nodePin Λ η).feasibleBoundarySet S r := by
      have h := hmarg (setMetricSphere (H.edgePin Λ η).graph S r) τ₂
      change (H.edgePin Λ η).marginalProb (setMetricSphere (H.edgePin Λ η).graph S r) τ₂ =
        (H.nodePin Λ η).marginalProb (setMetricSphere (H.nodePin Λ η).graph S r) τ₂' at h
      exact (DecoratedGraph.mem_feasibleBoundarySet_iff (G := H.nodePin Λ η)).mpr
        (h ▸ (DecoratedGraph.mem_feasibleBoundarySet_iff (G := H.edgePin Λ η)).mp hτ₂)
    have hc₁ :
        (H.edgePin Λ η).condMarginalProb S σ (setMetricSphere (H.edgePin Λ η).graph S r) τ₁ =
          (H.nodePin Λ η).condMarginalProb S σ (setMetricSphere (H.nodePin Λ η).graph S r) τ₁' :=
      hcond S σ _ τ₁
    have hc₂ :
        (H.edgePin Λ η).condMarginalProb S σ (setMetricSphere (H.edgePin Λ η).graph S r) τ₂ =
          (H.nodePin Λ η).condMarginalProb S σ (setMetricSphere (H.nodePin Λ η).graph S r) τ₂' :=
      hcond S σ _ τ₂
    rw [hc₁, hc₂]
    exact (H.nodePin Λ η).abs_condMarginalProb_sub_le_rangeDependence S r σ hτ₁' hτ₂'
  · rw [(H.nodePin Λ η).rangeDependence_le_iff S r ((H.edgePin Λ η).rangeDependence_nonneg S r)]
    intro σ τ₁ hτ₁ τ₂ hτ₂
    let τ₁' : setMetricSphere (H.edgePin Λ η).graph S r → Fin K := τ₁
    let τ₂' : setMetricSphere (H.edgePin Λ η).graph S r → Fin K := τ₂
    have hτ₁' : τ₁' ∈ (H.edgePin Λ η).feasibleBoundarySet S r := by
      have h := hmarg (setMetricSphere (H.nodePin Λ η).graph S r) τ₁
      change (H.edgePin Λ η).marginalProb (setMetricSphere (H.edgePin Λ η).graph S r) τ₁' =
        (H.nodePin Λ η).marginalProb (setMetricSphere (H.nodePin Λ η).graph S r) τ₁ at h
      exact (DecoratedGraph.mem_feasibleBoundarySet_iff (G := H.edgePin Λ η)).mpr
        (h.symm ▸ (DecoratedGraph.mem_feasibleBoundarySet_iff (G := H.nodePin Λ η)).mp hτ₁)
    have hτ₂' : τ₂' ∈ (H.edgePin Λ η).feasibleBoundarySet S r := by
      have h := hmarg (setMetricSphere (H.nodePin Λ η).graph S r) τ₂
      change (H.edgePin Λ η).marginalProb (setMetricSphere (H.edgePin Λ η).graph S r) τ₂' =
        (H.nodePin Λ η).marginalProb (setMetricSphere (H.nodePin Λ η).graph S r) τ₂ at h
      exact (DecoratedGraph.mem_feasibleBoundarySet_iff (G := H.edgePin Λ η)).mpr
        (h.symm ▸ (DecoratedGraph.mem_feasibleBoundarySet_iff (G := H.nodePin Λ η)).mp hτ₂)
    have hc₁ :
        (H.nodePin Λ η).condMarginalProb S σ (setMetricSphere (H.nodePin Λ η).graph S r) τ₁ =
          (H.edgePin Λ η).condMarginalProb S σ (setMetricSphere (H.edgePin Λ η).graph S r) τ₁' :=
      (hcond S σ _ τ₁').symm
    have hc₂ :
        (H.nodePin Λ η).condMarginalProb S σ (setMetricSphere (H.nodePin Λ η).graph S r) τ₂ =
          (H.edgePin Λ η).condMarginalProb S σ (setMetricSphere (H.edgePin Λ η).graph S r) τ₂' :=
      (hcond S σ _ τ₂').symm
    rw [hc₁, hc₂]
    exact (H.edgePin Λ η).abs_condMarginalProb_sub_le_rangeDependence S r σ hτ₁' hτ₂'

/-- On any sequence of graphs with no isolated vertices, node-pinned asymptotic SSM and
edge-pinned asymptotic SSM are equivalent. -/
theorem exhibitsAsymptoticSSM_iff_exhibitsEdgeAsymptoticSSM_of_nonIsolated {V : ℕ → Type*}
    [∀ n, Fintype (V n)] {K : ℕ} {G : ∀ n, DecoratedGraph (V n) K ℝ}
    (hiso : ∀ n (u : V n), ∃ w, (G n).graph.Adj u w) (R : ℕ → ℕ) :
    ExhibitsAsymptoticSSM G R ↔ ExhibitsEdgeAsymptoticSSM G R := by
  rw [exhibitsAsymptoticSSM_iff, exhibitsEdgeAsymptoticSSM_iff]
  refine and_congr_right fun _ ↦ ?_
  have hZeq : ∀ n (Λ : Set (V n)) (η : Λ → Fin K),
      ((G n).edgePin Λ η).partitionFun = ((G n).nodePin Λ η).partitionFun := fun n Λ η ↦
    (G n).partitionFun_edgePin_eq_nodePin (fun u _ ↦ hiso n u) η
  refine ⟨fun h δ hδ ↦ (h δ hδ).mono fun n hn S Λ η hZ ↦ ?_,
    fun h δ hδ ↦ (h δ hδ).mono fun n hn S Λ η hZ ↦ ?_⟩
  · have hZn : ((G n).nodePin Λ η).partitionFun ≠ 0 := (hZeq n Λ η) ▸ hZ
    rw [rangeDependence_edgePin_eq_nodePin_of_nonIsolated (G n) (hiso n) S Λ η (R n) hZn]
    exact hn S Λ η hZn
  · have hZe : ((G n).edgePin Λ η).partitionFun ≠ 0 := (hZeq n Λ η).symm ▸ hZ
    rw [← rangeDependence_edgePin_eq_nodePin_of_nonIsolated (G n) (hiso n) S Λ η (R n) hZ]
    exact hn S Λ η hZe

end AsymptoticTypeII

/-! ### Erratum 3 Disproofs (`coro:Main-corollary`, `main.tex:873-889, 928-969`) -/

section Erratum3

/-- **Erratum 3a (Proper $2$-coloring on $K_2$)**: $Z(K_2) > 0$, yet the monochromatic pinning
$\alpha \equiv 0$ on $V(K_2)$ satisfies $Z(K_{2, V, \alpha}) = 0$ while $\exp(T_m(K_{2, V, \alpha},
1)) > 0$, falsifying the unguarded `(1 ± ε)` approximation for every $m \in \mathbb{N}$ and
$\varepsilon > 0$. -/
theorem coro_approx_unrestricted_false_properColoring :
    let G := DecoratedGraph.properColoringDecorated (SimpleGraph.completeGraph (Fin 2)) 2
    let A : Set (Fin 2) := Set.univ
    let α : A → Fin 2 := fun _ ↦ 0
    0 < G.partitionFun ∧ 0 < (G.edgePin A α).typeIINodeTotal ∧
      (G.edgePin A α).partitionFun = 0 ∧
      ∀ (m : ℕ) (ε : ℝ), 0 < ε →
        ¬ ((1 - ε) * (G.edgePin A α).partitionFun ≤
              Real.exp (realTruncLogTaylor (G.edgePin A α).typeIIPartitionPoly m 1) ∧
            Real.exp (realTruncLogTaylor (G.edgePin A α).typeIIPartitionPoly m 1) ≤
              (1 + ε) * (G.edgePin A α).partitionFun) := by
  classical
  intro G A α
  have hZpos : 0 < G.partitionFun := by
    rw [DecoratedGraph.partitionFun_properColoringDecorated]
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr
      ⟨SimpleGraph.Coloring.mk id fun hadj ↦ hadj.ne⟩)
  have hLpos : 0 < (G.edgePin A α).typeIINodeTotal := by
    rw [DecoratedGraph.typeIINodeTotal_edgePin, DecoratedGraph.typeIINodeTotal_def,
      Fin.prod_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    change (0 : ℝ) < (1 + 1) * (1 + 1); norm_num
  have hZpin0 : (G.edgePin A α).partitionFun = 0 := by
    rw [(G.edgePin A α).partitionFun_eq_sum]
    refine Finset.sum_eq_zero fun φ _ ↦ ?_
    rw [(G.edgePin A α).homWeight_eq_prod_edgeFinset]
    have he : s((0 : Fin 2), (1 : Fin 2)) ∈ (G.edgePin A α).graph.edgeFinset := by
      rw [(G.edgePin A α).graph.mem_edgeFinset, (G.edgePin A α).graph.mem_edgeSet,
        DecoratedGraph.edgePin_graph]
      exact show (0 : Fin 2) ≠ 1 by decide
    have hef0 : (G.edgePin A α).edgeFactor φ s(0, 1) = 0 := by
      rw [DecoratedGraph.edgeFactor_mk, DecoratedGraph.edgePin_edgeWeight]
      split_ifs with h1
      · change (if φ 0 = φ 1 then (0 : ℝ) else 1) = 0
        rw [ite_eq_left_iff]
        intro hne
        exact False.elim (hne ((h1.1 (Set.mem_univ _)).trans (h1.2 (Set.mem_univ _)).symm))
      · rfl
    rw [Finset.prod_eq_zero he hef0, mul_zero]
  refine ⟨hZpos, hLpos, hZpin0, fun m ε _ ⟨_, hhi⟩ ↦ ?_⟩
  rw [hZpin0, mul_zero] at hhi
  exact (Real.exp_pos _).not_ge hhi

/-- **Erratum 3a (Hard-core model on $K_2$ at $\lambda = 1$)**: $Z(K_2) > 0$, yet pinning both
endpoints to $1$ yields $Z(K_{2, V, \alpha}) = 0$ while $\exp(T_m(K_{2, V, \alpha}, 1)) > 0$,
falsifying the unguarded `(1 ± ε)` approximation for every $m \in \mathbb{N}$ and $\varepsilon > 0$.
-/
theorem coro_approx_unrestricted_false_hardCore :
    let H := DecoratedGraph.hardCoreDecorated (SimpleGraph.completeGraph (Fin 2)) 1
    let A : Set (Fin 2) := Set.univ
    let α : A → Fin 2 := fun _ ↦ 1
    0 < H.partitionFun ∧ 0 < (H.edgePin A α).typeIINodeTotal ∧
      (H.edgePin A α).partitionFun = 0 ∧
      ∀ (m : ℕ) (ε : ℝ), 0 < ε →
        ¬ ((1 - ε) * (H.edgePin A α).partitionFun ≤
              Real.exp (realTruncLogTaylor (H.edgePin A α).typeIIPartitionPoly m 1) ∧
            Real.exp (realTruncLogTaylor (H.edgePin A α).typeIIPartitionPoly m 1) ≤
              (1 + ε) * (H.edgePin A α).partitionFun) := by
  classical
  intro H A α
  have hZpos : 0 < H.partitionFun :=
    DecoratedGraph.partitionFun_hardCoreDecorated_pos _ zero_le_one
  have hLpos : 0 < (H.edgePin A α).typeIINodeTotal := by
    rw [DecoratedGraph.typeIINodeTotal_edgePin, DecoratedGraph.typeIINodeTotal_def,
      Fin.prod_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    change (0 : ℝ) < (1 + 1) * (1 + 1); norm_num
  have hZpin0 : (H.edgePin A α).partitionFun = 0 := by
    rw [(H.edgePin A α).partitionFun_eq_sum]
    refine Finset.sum_eq_zero fun φ _ ↦ ?_
    rw [(H.edgePin A α).homWeight_eq_prod_edgeFinset]
    have he : s((0 : Fin 2), (1 : Fin 2)) ∈ (H.edgePin A α).graph.edgeFinset := by
      rw [(H.edgePin A α).graph.mem_edgeFinset, (H.edgePin A α).graph.mem_edgeSet,
        DecoratedGraph.edgePin_graph]
      exact show (0 : Fin 2) ≠ 1 by decide
    have hef0 : (H.edgePin A α).edgeFactor φ s(0, 1) = 0 := by
      rw [DecoratedGraph.edgeFactor_mk, DecoratedGraph.edgePin_edgeWeight]
      split_ifs with h1
      · change (if φ 0 = 1 ∧ φ 1 = 1 then (0 : ℝ) else 1) = 0
        rw [ite_eq_left_iff]
        intro hne
        exact False.elim (hne ⟨h1.1 (Set.mem_univ _), h1.2 (Set.mem_univ _)⟩)
      · rfl
    rw [Finset.prod_eq_zero he hef0, mul_zero]
  refine ⟨hZpos, hLpos, hZpin0, fun m ε _ ⟨_, hhi⟩ ↦ ?_⟩
  rw [hZpin0, mul_zero] at hhi
  exact (Real.exp_pos _).not_ge hhi

private lemma pathGraph_nonIsolated {n : ℕ} (hn : 2 ≤ n) (u : Fin n) :
    ∃ w : Fin n, (SimpleGraph.pathGraph n).Adj u w := by
  rcases eq_or_ne u.1 0 with h0 | hpos
  · refine ⟨⟨1, by omega⟩, SimpleGraph.pathGraph_adj.mpr (Or.inl ?_)⟩; dsimp; omega
  · refine ⟨⟨u.1 - 1, by omega⟩, SimpleGraph.pathGraph_adj.mpr (Or.inr ?_)⟩; dsimp; omega

private lemma setMetricSphere_pathGraph_zero {n R : ℕ} [NeZero n] (hRn : R < n) :
    setMetricSphere (SimpleGraph.pathGraph n) {(0 : Fin n)} R = {(⟨R, hRn⟩ : Fin n)} := by
  ext v
  simp only [mem_setMetricSphere_iff, Set.mem_singleton_iff, exists_eq_left, forall_eq,
    SimpleGraph.edist_pathGraph]
  change (Int.natAbs ((0 : ℤ) - (v.1 : ℤ)) : ℕ∞) ≤ R ∧
      (R : ℕ∞) ≤ (Int.natAbs ((0 : ℤ) - (v.1 : ℤ)) : ℕ∞) ↔ v = ⟨R, hRn⟩
  simp only [Nat.cast_le, zero_sub, Int.natAbs_neg, Int.natAbs_natCast, Fin.ext_iff]
  omega

private lemma properColoring_pathGraph_homWeight_eq_one_iff {n : ℕ} [NeZero n] (φ : Fin n → Fin 2) :
    (DecoratedGraph.properColoringDecorated (SimpleGraph.pathGraph n) 2).homWeight φ =
      if ∀ i : Fin n, φ i = ⟨(φ 0 + i.1) % 2, Nat.mod_lt _ (by decide)⟩ then 1 else 0 := by
  classical
  let G := DecoratedGraph.properColoringDecorated (SimpleGraph.pathGraph n) 2
  have hval : ∀ i : Fin n,
      (∀ u v : Fin n, (SimpleGraph.pathGraph n).Adj u v → φ u ≠ φ v) →
      φ i = ⟨(φ 0 + i.1) % 2, Nat.mod_lt _ (by decide)⟩ := by
    rintro ⟨k, hk⟩ hprop
    induction k with
    | zero => ext; exact (Nat.mod_eq_of_lt (φ 0).isLt).symm
    | succ k ih =>
      have hk_lt : k < n := by omega
      have hadj : (SimpleGraph.pathGraph n).Adj ⟨k, hk_lt⟩ ⟨k + 1, hk⟩ :=
        SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
      have hne := hprop ⟨k, hk_lt⟩ ⟨k + 1, hk⟩ hadj
      have hprev := ih hk_lt
      have h0 : (φ ⟨k, hk_lt⟩).1 = (φ 0 + k) % 2 := congrArg Fin.val hprev
      ext; dsimp only [Fin.val_mk]
      have ha : (φ ⟨k, hk_lt⟩).1 < 2 := (φ ⟨k, hk_lt⟩).isLt
      have hb : (φ ⟨k + 1, hk⟩).1 < 2 := (φ ⟨k + 1, hk⟩).isLt
      have hc : (φ ⟨k, hk_lt⟩).1 ≠ (φ ⟨k + 1, hk⟩).1 := fun heq ↦ hne (Fin.ext heq)
      omega
  rw [G.homWeight_eq_prod_edgeFinset]
  have hnodes : (∏ u : Fin n, G.nodeWeight u (φ u)) = 1 := Finset.prod_eq_one fun _ _ ↦ rfl
  rw [hnodes, one_mul]
  split_ifs with hform
  · refine Finset.prod_eq_one fun e he ↦ ?_
    induction e using Sym2.ind with | _ u v =>
      have hadj : (SimpleGraph.pathGraph n).Adj u v := G.graph.mem_edgeFinset.mp he
      have hstep := SimpleGraph.pathGraph_adj.mp hadj
      have hne : φ u ≠ φ v := by
        rw [hform u, hform v]; intro heq
        have hv := congrArg Fin.val heq; dsimp at hv; omega
      change (if φ u = φ v then (0 : ℝ) else 1) = 1; simp [hne]
  · have hnot : ∃ u v : Fin n, (SimpleGraph.pathGraph n).Adj u v ∧ φ u = φ v := by
      by_contra! hall; exact hform fun i ↦ hval i hall
    obtain ⟨u, v, hadj, heq⟩ := hnot
    have he : s(u, v) ∈ G.graph.edgeFinset := G.graph.mem_edgeFinset.mpr hadj
    refine Finset.prod_eq_zero he ?_
    change (if φ u = φ v then (0 : ℝ) else 1) = 0; simp [heq]

private lemma pathGraph_individual_not_joint_aux {n R : ℕ} [NeZero n] (hn : 2 ≤ n) (hR : 1 ≤ R)
    (hRn : R < n) :
    let G := DecoratedGraph.properColoringDecorated (SimpleGraph.pathGraph n) 2
    let S : Set (Fin n) := {0}
    let σ : S → Fin 2 := fun _ ↦ 0
    let T := setMetricSphere G.graph S R
    let τ : T → Fin 2 := fun _ ↦ if Even R then 1 else 0
    G.partitionFun = 2 ∧
      0 < (G.edgePin S σ).partitionFun ∧
      0 < (G.edgePin T τ).partitionFun ∧
      τ ∈ G.feasibleBoundarySet S R ∧
      (G.edgePin (S ∪ T) (DecoratedGraph.unionColoring σ τ)).partitionFun = 0 ∧
      G.rangeDependence S R = 1 := by
  classical
  intro G S σ T τ
  have hT : T = {(⟨R, hRn⟩ : Fin n)} := setMetricSphere_pathGraph_zero hRn
  have hiso : ∀ u : Fin n, ∃ w, G.graph.Adj u w := pathGraph_nonIsolated hn
  have hGnn : G.IsNonneg := ⟨fun _ _ ↦ by change (0 : ℝ) ≤ 1; norm_num, fun _ _ i j ↦ by
    change 0 ≤ if i = j then (0 : ℝ) else 1; split_ifs <;> norm_num⟩
  let φ₀ : Fin n → Fin 2 := fun i ↦ ⟨i.1 % 2, Nat.mod_lt _ (by decide)⟩
  let φ₁ : Fin n → Fin 2 := fun i ↦ ⟨(1 + i.1) % 2, Nat.mod_lt _ (by decide)⟩
  have hφ₀_w : G.homWeight φ₀ = 1 := by
    rw [properColoring_pathGraph_homWeight_eq_one_iff]
    split_ifs with hform
    · rfl
    · exfalso; apply hform; intro i; ext; simp [φ₀]
  have hφ₁_w : G.homWeight φ₁ = 1 := by
    rw [properColoring_pathGraph_homWeight_eq_one_iff]
    split_ifs with hform
    · rfl
    · exfalso; apply hform; intro i; ext; simp [φ₁]
  have hZG : G.partitionFun = 2 := by
    rw [G.partitionFun_eq_sum]
    have hsub : ({φ₀, φ₁} : Finset (Fin n → Fin 2)) ⊆ Finset.univ := Finset.subset_univ _
    have hneq : φ₀ ≠ φ₁ := fun h ↦ by
      have hv := congrArg (fun f ↦ (f 0).1) h; norm_num [φ₀, φ₁] at hv
    have hvan : ∀ φ ∈ Finset.univ, φ ∉ ({φ₀, φ₁} : Finset (Fin n → Fin 2)) →
        G.homWeight φ = 0 := by
      intro φ _ hnot
      rw [properColoring_pathGraph_homWeight_eq_one_iff]
      split_ifs with hform
      · exfalso; apply hnot
        have h0 : φ 0 = 0 ∨ φ 0 = 1 := by generalize φ 0 = x; fin_cases x <;> simp
        rcases h0 with h0 | h0
        · have heq : φ = φ₀ := funext fun i ↦ by rw [hform i, h0]; ext; simp [φ₀]
          exact Finset.mem_insert.mpr (.inl heq)
        · have heq : φ = φ₁ := funext fun i ↦ by rw [hform i, h0]; ext; simp [φ₁]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr heq)
      · rfl
    rw [← Finset.sum_subset hsub hvan, Finset.sum_pair hneq, hφ₀_w, hφ₁_w]; norm_num
  have hφ₀_S : ∀ u : S, φ₀ u.1 = σ u := fun ⟨u, hu⟩ ↦ by
    obtain rfl : u = 0 := hu; ext; simp [φ₀, σ]
  have hφ₁_T : ∀ v : T, φ₁ v.1 = τ v := fun ⟨v, hv⟩ ↦ by
    have hvR : v = ⟨R, hRn⟩ := Set.mem_singleton_iff.mp (hT ▸ hv)
    subst hvR; ext; dsimp [φ₁, τ]
    by_cases hEv : Even R
    · have hR2 : R % 2 = 0 := Nat.even_iff.mp hEv
      simp only [hEv, ↓reduceIte, Fin.val_one]; omega
    · have hR2 : R % 2 ≠ 0 := fun h ↦ hEv (Nat.even_iff.mpr h)
      simp only [hEv, ↓reduceIte, Fin.val_zero]; omega
  have hZS_pos : 0 < (G.edgePin S σ).partitionFun := by
    rw [(G.edgePin S σ).partitionFun_eq_sum]
    have h1 : (G.edgePin S σ).homWeight φ₀ = 1 := by
      rw [G.homWeight_edgePin (fun u _ ↦ hiso u) σ φ₀]; simp [hφ₀_S, hφ₀_w]
    exact h1 ▸ Finset.single_le_sum
      (fun φ _ ↦ DecoratedGraph.homWeight_nonneg (hGnn.edgePin S σ) φ) (Finset.mem_univ φ₀)
      |> lt_of_lt_of_le zero_lt_one
  have hZT_pos : 0 < (G.edgePin T τ).partitionFun := by
    rw [(G.edgePin T τ).partitionFun_eq_sum]
    have h1 : (G.edgePin T τ).homWeight φ₁ = 1 := by
      rw [G.homWeight_edgePin (fun u _ ↦ hiso u) τ φ₁]; simp [hφ₁_T, hφ₁_w]
    exact h1 ▸ Finset.single_le_sum
      (fun φ _ ↦ DecoratedGraph.homWeight_nonneg (hGnn.edgePin T τ) φ) (Finset.mem_univ φ₁)
      |> lt_of_lt_of_le zero_lt_one
  have hτ_feas : τ ∈ G.feasibleBoundarySet S R := by
    rw [DecoratedGraph.mem_feasibleBoundarySet_iff,
      G.marginalProb_eq_div_edgePin (fun u _ ↦ hiso u) τ, hZG]
    exact div_ne_zero hZT_pos.ne' (by norm_num)
  have hR_mem_T : (⟨R, hRn⟩ : Fin n) ∈ T := by rw [hT]; rfl
  have h0_mem_S : (0 : Fin n) ∈ S := rfl
  have hZST_zero : (G.edgePin (S ∪ T) (DecoratedGraph.unionColoring σ τ)).partitionFun = 0 := by
    rw [(G.edgePin (S ∪ T) (DecoratedGraph.unionColoring σ τ)).partitionFun_eq_sum]
    refine Finset.sum_eq_zero fun φ _ ↦ ?_
    rw [G.homWeight_edgePin (fun u _ ↦ hiso u) (DecoratedGraph.unionColoring σ τ) φ]
    split_ifs with hφ
    · rw [properColoring_pathGraph_homWeight_eq_one_iff]
      split_ifs with hform
      · exfalso
        have hdisjST : Disjoint S T := disjoint_setMetricSphere hR
        have h0 : φ 0 = 0 := by
          have h1 := hφ ⟨0, Set.mem_union_left T h0_mem_S⟩
          rwa [DecoratedGraph.unionColoring_left _ _ _ h0_mem_S] at h1
        have hR_eq : φ ⟨R, hRn⟩ = τ ⟨⟨R, hRn⟩, hR_mem_T⟩ := by
          have h1 := hφ ⟨⟨R, hRn⟩, Set.mem_union_right S hR_mem_T⟩
          rwa [DecoratedGraph.unionColoring_right
            (DecoratedGraph.coloringsAgree_of_disjoint hdisjST σ τ) _ hR_mem_T] at h1
        have hR_val := congrArg Fin.val ((hform ⟨R, hRn⟩).symm.trans hR_eq)
        rw [h0] at hR_val
        by_cases hEv : Even R
        · have hR2 : R % 2 = 0 := Nat.even_iff.mp hEv
          simp only [τ, hEv, ↓reduceIte, Fin.val_one, Fin.val_zero] at hR_val; omega
        · have hR2 : R % 2 ≠ 0 := fun h ↦ hEv (Nat.even_iff.mpr h)
          simp only [τ, hEv, ↓reduceIte, Fin.val_zero] at hR_val; omega
      · rfl
    · rfl
  let τ₀ : T → Fin 2 := fun _ ↦ if Even R then 0 else 1
  have hφ₀_T : ∀ v : T, φ₀ v.1 = τ₀ v := fun ⟨v, hv⟩ ↦ by
    have hvR : v = ⟨R, hRn⟩ := Set.mem_singleton_iff.mp (hT ▸ hv)
    subst hvR; ext; dsimp [φ₀, τ₀]
    by_cases hEv : Even R
    · have hR2 : R % 2 = 0 := Nat.even_iff.mp hEv
      simp only [hEv, ↓reduceIte, Fin.val_zero]; omega
    · have hR2 : R % 2 ≠ 0 := fun h ↦ hEv (Nat.even_iff.mpr h)
      simp only [hEv, ↓reduceIte, Fin.val_one]; omega
  have hZT0_pos : 0 < (G.edgePin T τ₀).partitionFun := by
    rw [(G.edgePin T τ₀).partitionFun_eq_sum]
    have h1 : (G.edgePin T τ₀).homWeight φ₀ = 1 := by
      rw [G.homWeight_edgePin (fun u _ ↦ hiso u) τ₀ φ₀]; simp [hφ₀_T, hφ₀_w]
    exact h1 ▸ Finset.single_le_sum
      (fun φ _ ↦ DecoratedGraph.homWeight_nonneg (hGnn.edgePin T τ₀) φ) (Finset.mem_univ φ₀)
      |> lt_of_lt_of_le zero_lt_one
  have hτ₀_feas : τ₀ ∈ G.feasibleBoundarySet S R := by
    rw [DecoratedGraph.mem_feasibleBoundarySet_iff,
      G.marginalProb_eq_div_edgePin (fun u _ ↦ hiso u) τ₀, hZG]
    exact div_ne_zero hZT0_pos.ne' (by norm_num)
  have hdisjST : Disjoint S T := disjoint_setMetricSphere hR
  have hcond_τ : G.condMarginalProb S σ T τ = 0 := by
    rw [G.condMarginalProb_eq_div_edgePin (fun u _ ↦ hiso u) (fun u _ ↦ hiso u)
      (DecoratedGraph.coloringsAgree_of_disjoint hdisjST σ τ), hZST_zero, zero_div]
  have hcond_τ₀ : G.condMarginalProb S σ T τ₀ = 1 := by
    rw [G.condMarginalProb_eq_div_edgePin (fun u _ ↦ hiso u) (fun u _ ↦ hiso u)
      (DecoratedGraph.coloringsAgree_of_disjoint hdisjST σ τ₀)]
    have hnum_eq : (G.edgePin (S ∪ T) (DecoratedGraph.unionColoring σ τ₀)).partitionFun =
        (G.edgePin T τ₀).partitionFun := by
      rw [(G.edgePin (S ∪ T) (DecoratedGraph.unionColoring σ τ₀)).partitionFun_eq_sum,
        (G.edgePin T τ₀).partitionFun_eq_sum]
      refine Finset.sum_congr rfl fun φ _ ↦ ?_
      rw [G.homWeight_edgePin (fun u _ ↦ hiso u) (DecoratedGraph.unionColoring σ τ₀) φ,
        G.homWeight_edgePin (fun u _ ↦ hiso u) τ₀ φ]
      split_ifs with hST hT' hT''
      · rfl
      · exfalso; exact hT' fun v ↦ by
          have h1 := hST ⟨v.1, Set.mem_union_right S v.2⟩
          rwa [DecoratedGraph.unionColoring_right
            (DecoratedGraph.coloringsAgree_of_disjoint hdisjST σ τ₀) _ v.2] at h1
      · rw [properColoring_pathGraph_homWeight_eq_one_iff]; split_ifs with hform
        · exfalso; apply hST
          rw [DecoratedGraph.forall_eq_unionColoring_iff
            (DecoratedGraph.coloringsAgree_of_disjoint hdisjST σ τ₀)]
          refine ⟨fun ⟨u, hu⟩ ↦ ?_, hT''⟩
          obtain rfl : u = 0 := hu
          have hR_eq := (hform ⟨R, hRn⟩).symm.trans (hT'' ⟨⟨R, hRn⟩, hR_mem_T⟩)
          have hR_val := congrArg Fin.val hR_eq
          have h0_lt : (φ 0).1 < 2 := (φ 0).isLt
          by_cases hEv : Even R
          · have hR2 : R % 2 = 0 := Nat.even_iff.mp hEv
            simp only [τ₀, hEv, ↓reduceIte, Fin.val_zero] at hR_val
            ext; dsimp [σ]; omega
          · have hR2 : R % 2 ≠ 0 := fun h ↦ hEv (Nat.even_iff.mpr h)
            simp only [τ₀, hEv, ↓reduceIte, Fin.val_one] at hR_val
            ext; dsimp [σ]; omega
        · rfl
      · rfl
    rw [hnum_eq, div_self hZT0_pos.ne']
  have hrange_ge : 1 ≤ G.rangeDependence S R := by
    have hdiff := G.abs_condMarginalProb_sub_le_rangeDependence S R σ hτ₀_feas hτ_feas
    change |G.condMarginalProb S σ T τ₀ - G.condMarginalProb S σ T τ| ≤ G.rangeDependence S R
      at hdiff
    rw [hcond_τ₀, hcond_τ, sub_zero, abs_one] at hdiff
    exact hdiff
  exact ⟨hZG, hZS_pos, hZT_pos, hτ_feas, hZST_zero,
    le_antisymm (DecoratedGraph.rangeDependence_le_one_of_isNonneg' hGnn S R) hrange_ge⟩

/-- **Erratum 3b (General $R \ge 1$ on $P_{R+2}$)**: on proper $2$-coloring of $P_{R+2}$ with
$S = \{0\}$ and $\sigma \equiv 0$, choosing $\tau \equiv (R + 1) \bmod 2$ on $\partial B(S, R) =
\{R\}$ makes $\sigma$ and $\tau$ individually feasible ($Z(G_{S,\sigma}) > 0$, $Z(G_{T,\tau}) > 0$,
$\tau \in \mathrm{feasibleBoundarySet}(G, S, R)$) while
$Z(G_{S \cup T, \sigma \cup \tau}) = 0$, falsifying the log-Taylor approximation on
$(S \cup T, \sigma \cup \tau)$ for all $m, \varepsilon > 0$ and forcing
$\rho_R(G, \{0\}) = 1$. -/
theorem typeII_individual_feasible_not_jointFeasible {R : ℕ} (hR : 1 ≤ R) :
    let G := DecoratedGraph.properColoringDecorated (SimpleGraph.pathGraph (R + 2)) 2
    let S : Set (Fin (R + 2)) := {0}
    let σ : S → Fin 2 := fun _ ↦ 0
    let T := setMetricSphere G.graph S R
    let τ : T → Fin 2 := fun _ ↦ if Even R then 1 else 0
    G.partitionFun = 2 ∧
      0 < (G.edgePin S σ).partitionFun ∧
      0 < (G.edgePin T τ).partitionFun ∧
      τ ∈ G.feasibleBoundarySet S R ∧
      (G.edgePin (S ∪ T) (DecoratedGraph.unionColoring σ τ)).partitionFun = 0 ∧
      (∀ (m : ℕ) (ε : ℝ), 0 < ε →
        ¬ ((1 - ε) *
              (G.edgePin (S ∪ T) (DecoratedGraph.unionColoring σ τ)).partitionFun ≤
              Real.exp (realTruncLogTaylor
                (G.edgePin (S ∪ T) (DecoratedGraph.unionColoring σ τ)).typeIIPartitionPoly m 1) ∧
            Real.exp (realTruncLogTaylor
                (G.edgePin (S ∪ T) (DecoratedGraph.unionColoring σ τ)).typeIIPartitionPoly m 1) ≤
              (1 + ε) *
                (G.edgePin (S ∪ T) (DecoratedGraph.unionColoring σ τ)).partitionFun)) ∧
      G.rangeDependence S R = 1 := by
  obtain ⟨hZG, hZS, hZT, hτ, hZST, hρ⟩ :=
    pathGraph_individual_not_joint_aux (n := R + 2) (R := R) (by omega) hR (by omega)
  refine ⟨hZG, hZS, hZT, hτ, hZST, fun m ε _ ⟨_, hhi⟩ ↦ ?_, hρ⟩
  rw [hZST, mul_zero] at hhi
  exact (Real.exp_pos _).not_ge hhi

/-- **Erratum 3b (Concrete $P_3$ witness at $R = 2$)**: specialization to proper $2$-coloring on
$P_3$ with $S = \{0\}$, $\sigma \equiv 0$, $T = \partial B(S, 2) = \{2\}$, and $\tau \equiv 1$. -/
theorem typeII_individual_feasible_not_jointFeasible_pathGraph_three :
    let G := DecoratedGraph.properColoringDecorated (SimpleGraph.pathGraph 3) 2
    let S : Set (Fin 3) := {0}
    let σ : S → Fin 2 := fun _ ↦ 0
    let T := setMetricSphere G.graph S 2
    let τ : T → Fin 2 := fun _ ↦ 1
    G.partitionFun = 2 ∧
      0 < (G.edgePin S σ).partitionFun ∧
      0 < (G.edgePin T τ).partitionFun ∧
      τ ∈ G.feasibleBoundarySet S 2 ∧
      (G.edgePin (S ∪ T) (DecoratedGraph.unionColoring σ τ)).partitionFun = 0 ∧
      (∀ (m : ℕ) (ε : ℝ), 0 < ε →
        ¬ ((1 - ε) *
              (G.edgePin (S ∪ T) (DecoratedGraph.unionColoring σ τ)).partitionFun ≤
              Real.exp (realTruncLogTaylor
                (G.edgePin (S ∪ T) (DecoratedGraph.unionColoring σ τ)).typeIIPartitionPoly m 1) ∧
            Real.exp (realTruncLogTaylor
                (G.edgePin (S ∪ T) (DecoratedGraph.unionColoring σ τ)).typeIIPartitionPoly m 1) ≤
              (1 + ε) *
                (G.edgePin (S ∪ T) (DecoratedGraph.unionColoring σ τ)).partitionFun)) ∧
      G.rangeDependence S 2 = 1 := by
  obtain ⟨hZG, hZS, hZT, hτ, hZST, hρ⟩ :=
    pathGraph_individual_not_joint_aux (n := 3) (R := 2) (by omega) (by omega) (by omega)
  have hτ_eq : (if Even 2 then (1 : Fin 2) else 0) = 1 := by simp [show Even 2 by decide]
  simp only [hτ_eq] at hZT hτ hZST
  refine ⟨hZG, hZS, hZT, hτ, hZST, fun m ε _ ⟨_, hhi⟩ ↦ ?_, hρ⟩
  rw [hZST, mul_zero] at hhi
  exact (Real.exp_pos _).not_ge hhi

/-- **Erratum 3c (Factor-$2$ algebraic typo in Corollary 3.2 proof)**: for every $\varepsilon \in
(0, 1)$,
$$\frac{1 + \varepsilon}{1 - \varepsilon} - \frac{1 - \varepsilon}{1 + \varepsilon}
  = \frac{4\varepsilon}{1 - \varepsilon^2}
  > \frac{2\varepsilon}{1 - \varepsilon^2},$$
with concrete discrepancy $8 / 3 > 4 / 3$ at $\varepsilon = 1 / 2$. -/
theorem coro_ratio_diff_gt_two_mul :
    (∀ {ε : ℝ}, 0 < ε → ε < 1 →
      (1 + ε) / (1 - ε) - (1 - ε) / (1 + ε) = 4 * ε / (1 - ε ^ 2) ∧
        2 * ε / (1 - ε ^ 2) < (1 + ε) / (1 - ε) - (1 - ε) / (1 + ε)) ∧
      (1 + (1 / 2 : ℝ)) / (1 - 1 / 2) - (1 - 1 / 2) / (1 + 1 / 2) = 8 / 3 ∧
      2 * (1 / 2 : ℝ) / (1 - (1 / 2) ^ 2) = 4 / 3 := by
  refine ⟨fun {ε} hε0 hε1 ↦ ?_, by norm_num, by norm_num⟩
  have h1m : (1 - ε) ≠ 0 := by linarith
  have h1p : (1 + ε) ≠ 0 := by linarith
  have hsq : 0 < 1 - ε ^ 2 := by nlinarith
  have heq : (1 + ε) / (1 - ε) - (1 - ε) / (1 + ε) = 4 * ε / (1 - ε ^ 2) := by
    rw [show 1 - ε ^ 2 = (1 - ε) * (1 + ε) by ring, div_sub_div _ _ h1m h1p]
    congr 1; ring
  refine ⟨heq, ?_⟩
  rw [heq, div_lt_div_iff_of_pos_right hsq]
  linarith

end Erratum3

/-! ### Non-vacuous intended-domain Type II witnesses on disjoint edges $M_{n+1}$ -/

namespace DecoratedGraph
section SigmaAndSoftMatch
variable {V : Type*} {K : ℕ}

private def typeIIInterp' (G : DecoratedGraph V K ℝ) (z : ℝ) : DecoratedGraph V K ℝ where
  graph := G.graph; nodeWeight := G.nodeWeight
  edgeWeight u v i j := 1 + z * (G.edgeWeight u v i j - 1)
  edgeWeight_symm u v i j := by rw [G.edgeWeight_symm]

private lemma eval_typeIIPartitionPoly_eq_partitionFun' [Fintype V] (G : DecoratedGraph V K ℝ)
    (z : ℝ) : G.typeIIPartitionPoly.eval z = (G.typeIIInterp' z).partitionFun := by
  classical
  rw [G.typeIIPartitionPoly_eq_sum, (G.typeIIInterp' z).partitionFun_eq_sum,
    Polynomial.eval_finsetSum]
  refine Fintype.sum_congr _ _ fun φ ↦ ?_
  rw [(G.typeIIInterp' z).homWeight_eq_prod_edgeFinset]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X, typeIIInterp']
  congr 1; refine Finset.prod_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v => simp only [edgeFactor_mk]; ring

/-- Multiplicativity of `typeIIPartitionPoly` across finite indexed disjoint unions. -/
theorem typeIIPartitionPoly_sigma {ι : Type*} [Fintype ι] {W : ι → Type*} [∀ a, Fintype (W a)]
    (G : ∀ a, DecoratedGraph (W a) K ℝ) :
    (DecoratedGraph.sigma G).typeIIPartitionPoly = ∏ a : ι, (G a).typeIIPartitionPoly := by
  refine Polynomial.funext fun z ↦ ?_
  have hprod_eval : (∏ a : ι, (G a).typeIIPartitionPoly.eval z) =
      ∏ a : ι, ((G a).typeIIInterp' z).partitionFun :=
    Finset.prod_congr rfl fun a _ ↦ eval_typeIIPartitionPoly_eq_partitionFun' (G a) z
  rw [Polynomial.eval_prod, eval_typeIIPartitionPoly_eq_partitionFun', hprod_eval,
    ← partitionFun_sigma]
  let eSum : ((DecoratedGraph.sigma G).typeIIInterp' z).Iso
      (DecoratedGraph.sigma fun a ↦ (G a).typeIIInterp' z) :=
    { toIso :=
        { toEquiv := Equiv.refl _
          map_rel_iff' := by rintro ⟨a₁, u₁⟩ ⟨a₂, u₂⟩; simp [sigma_adj_iff, typeIIInterp'] }
      mapNodeWeight := fun _ ↦ rfl
      mapEdgeWeight := by
        rintro ⟨a₁, u₁⟩ ⟨a₂, u₂⟩ ⟨h, _⟩
        dsimp only at h; subst h; funext i j
        have hlhs := DecoratedGraph.sigma_edgeWeight_same (fun a ↦ (G a).typeIIInterp' z) a₁ u₁ u₂
        change (DecoratedGraph.sigma fun a ↦ (G a).typeIIInterp' z).edgeWeight
            ⟨a₁, u₁⟩ ⟨a₁, u₂⟩ i j =
          ((DecoratedGraph.sigma G).typeIIInterp' z).edgeWeight ⟨a₁, u₁⟩ ⟨a₁, u₂⟩ i j
        rw [congrFun (congrFun hlhs i) j]
        change 1 + z * ((G a₁).edgeWeight u₁ u₂ i j - 1) =
          1 + z * ((DecoratedGraph.sigma G).edgeWeight ⟨a₁, u₁⟩ ⟨a₁, u₂⟩ i j - 1)
        rw [sigma_edgeWeight_same] }
  exact eSum.partitionFun_eq

/-- Two-color soft-interaction decorated graph on `cliqueUnionGraph k 1` ($k$ disjoint edges),
with unit node weights and edge matrix $\begin{pmatrix} 1/2 & 1 \\ 1 & 1/2 \end{pmatrix}$. -/
@[expose] noncomputable def softMatchDecorated (k : ℕ) :
    DecoratedGraph (Fin k × Fin 2) 2 ℝ where
  graph := cliqueUnionGraph k 1
  nodeWeight _ _ := 1
  edgeWeight _ _ i j := if i = j then 1 / 2 else 1
  edgeWeight_symm _ _ i j := by simp only [eq_comm]

@[simp] lemma softMatchDecorated_graph (k : ℕ) :
    (softMatchDecorated k).graph = cliqueUnionGraph k 1 := rfl

@[simp] lemma softMatchDecorated_nodeWeight (k : ℕ) (u : Fin k × Fin 2) (i : Fin 2) :
    (softMatchDecorated k).nodeWeight u i = 1 := rfl

lemma softMatchDecorated_edgeWeight (k : ℕ) (u v : Fin k × Fin 2) (i j : Fin 2) :
    (softMatchDecorated k).edgeWeight u v i j = if i = j then 1 / 2 else 1 := rfl

lemma isNonneg_softMatchDecorated (k : ℕ) : (softMatchDecorated k).IsNonneg :=
  ⟨fun _ _ ↦ by norm_num, fun _ _ i j ↦ by
    rw [softMatchDecorated_edgeWeight]; split_ifs <;> norm_num⟩

end SigmaAndSoftMatch
end DecoratedGraph

section CliqueUnionWitnesses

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
  · rw [Prod.ext h1 h2, edist_self] at huv
    exact absurd (Nat.cast_eq_zero.mp huv.symm) (by omega)
  · have hadj : (cliqueUnionGraph n d).Adj u v := ⟨h1, h2⟩
    rw [edist_eq_one_iff_adj.mpr hadj] at huv
    have hR1 : R = 1 := by exact_mod_cast huv.symm
    omega

private def cliqueEdgePiece {k : ℕ} (H : DecoratedGraph (Fin k × Fin 2) 2 ℝ) (a : Fin k) :
    DecoratedGraph (Fin 2) 2 ℝ where
  graph := SimpleGraph.completeGraph (Fin 2)
  nodeWeight _ _ := 1
  edgeWeight u v i j := H.edgeWeight (a, u) (a, v) i j
  edgeWeight_symm u v i j := H.edgeWeight_symm (a, u) (a, v) i j

private def sigmaCliqueEdgePieceIso {k : ℕ} (H : DecoratedGraph (Fin k × Fin 2) 2 ℝ)
    (hgr : H.graph = cliqueUnionGraph k 1) (hnw : ∀ u i, H.nodeWeight u i = 1) :
    (DecoratedGraph.sigma (cliqueEdgePiece H)).Iso H where
  toIso :=
    { toEquiv := Equiv.sigmaEquivProd (Fin k) (Fin 2)
      map_rel_iff' := by
        rintro ⟨a₁, j₁⟩ ⟨a₂, j₂⟩
        rw [DecoratedGraph.sigma_adj_iff, hgr, cliqueUnionGraph_adj]
        by_cases h : a₁ = a₂
        · subst h; simp [cliqueEdgePiece]
        · simp [h] }
  mapNodeWeight := fun p ↦ funext fun i ↦ hnw (p.1, p.2) i
  mapEdgeWeight := by
    rintro ⟨a₁, j₁⟩ ⟨a₂, j₂⟩ ⟨h, _⟩
    dsimp only at h; subst h
    change H.edgeWeight (a₁, j₁) (a₁, j₂) =
      (DecoratedGraph.sigma (cliqueEdgePiece H)).edgeWeight ⟨a₁, j₁⟩ ⟨a₁, j₂⟩
    rw [DecoratedGraph.sigma_edgeWeight_same]
    rfl

private def fin2FunEquiv' : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) where
  toFun p i := if i = 0 then p.1 else p.2; invFun φ := (φ 0, φ 1)
  left_inv := fun ⟨_, _⟩ ↦ rfl; right_inv φ := funext fun i ↦ by fin_cases i <;> rfl

private lemma cliqueEdgePiece_typeIIPartitionPoly {k : ℕ} (H : DecoratedGraph (Fin k × Fin 2) 2 ℝ)
    (a : Fin k) :
    (cliqueEdgePiece H a).typeIIPartitionPoly =
      Polynomial.C 4 * (1 + Polynomial.C ((H.edgeWeight (a, 0) (a, 1) 0 0 +
        H.edgeWeight (a, 0) (a, 1) 0 1 + H.edgeWeight (a, 0) (a, 1) 1 0 +
        H.edgeWeight (a, 0) (a, 1) 1 1) / 4 - 1) * Polynomial.X) := by
  classical
  have hE : (cliqueEdgePiece H a).graph.edgeFinset = {s((0 : Fin 2), 1)} := by
    ext e; induction e using Sym2.ind with | _ u v =>
      rw [(cliqueEdgePiece H a).graph.mem_edgeFinset, (cliqueEdgePiece H a).graph.mem_edgeSet]
      change (SimpleGraph.completeGraph (Fin 2)).Adj u v ↔ _
      fin_cases u <;> fin_cases v <;> decide
  rw [(cliqueEdgePiece H a).typeIIPartitionPoly_eq_sum]
  simp_rw [hE, Finset.prod_singleton,
    show ∀ φ : Fin 2 → Fin 2, (∏ u : Fin 2, (cliqueEdgePiece H a).nodeWeight u (φ u)) = 1 from
      fun φ ↦ Finset.prod_eq_one fun _ _ ↦ rfl, Polynomial.C_1, one_mul]
  rw [← Equiv.sum_comp fin2FunEquiv', Fintype.sum_prod_type]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Fin.sum_univ_two, fin2FunEquiv', Equiv.coe_fn_mk, ↓reduceIte, h10,
    DecoratedGraph.edgeFactor_mk]
  refine Polynomial.funext fun x ↦ ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_X]
  change (1 + (H.edgeWeight (a, 0) (a, 1) 0 0 - 1) * x) +
      (1 + (H.edgeWeight (a, 0) (a, 1) 0 1 - 1) * x) +
      ((1 + (H.edgeWeight (a, 0) (a, 1) 1 0 - 1) * x) +
      (1 + (H.edgeWeight (a, 0) (a, 1) 1 1 - 1) * x)) = _
  ring

private lemma cliqueEdgePiece_partitionFun {k : ℕ} (H : DecoratedGraph (Fin k × Fin 2) 2 ℝ)
    (a : Fin k) :
    (cliqueEdgePiece H a).partitionFun = H.edgeWeight (a, 0) (a, 1) 0 0 +
      H.edgeWeight (a, 0) (a, 1) 0 1 + H.edgeWeight (a, 0) (a, 1) 1 0 +
      H.edgeWeight (a, 0) (a, 1) 1 1 := by
  rw [← DecoratedGraph.eval_one_typeIIPartitionPoly, cliqueEdgePiece_typeIIPartitionPoly]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_X]
  ring

private lemma cliqueUnion_poly_properties {k : ℕ} (H : DecoratedGraph (Fin k × Fin 2) 2 ℝ)
    (hgr : H.graph = cliqueUnionGraph k 1) (hnw : ∀ u i, H.nodeWeight u i = 1)
    {B R₀ : ℝ} (hBR : B * R₀ < 1)
    (hsum : ∀ a : Fin k, 0 < H.edgeWeight (a, 0) (a, 1) 0 0 + H.edgeWeight (a, 0) (a, 1) 0 1 +
        H.edgeWeight (a, 0) (a, 1) 1 0 + H.edgeWeight (a, 0) (a, 1) 1 1 ∧
      |(H.edgeWeight (a, 0) (a, 1) 0 0 + H.edgeWeight (a, 0) (a, 1) 0 1 +
          H.edgeWeight (a, 0) (a, 1) 1 0 + H.edgeWeight (a, 0) (a, 1) 1 1) / 4 - 1| ≤ B) :
    0 < H.typeIIPartitionPoly.eval 0 ∧ 0 < H.typeIIPartitionPoly.eval 1 ∧
      H.typeIIPartitionPoly.degree ≤ (2 * k : ℕ) ∧
      ∀ z : ℂ, ‖z‖ ≤ R₀ → (H.typeIIPartitionPoly.map (algebraMap ℝ ℂ)).eval z ≠ 0 := by
  have hpoly : H.typeIIPartitionPoly = ∏ a : Fin k, (cliqueEdgePiece H a).typeIIPartitionPoly :=
    (DecoratedGraph.typeIIPartitionPoly_iso (sigmaCliqueEdgePieceIso H hgr hnw)).symm.trans
      (DecoratedGraph.typeIIPartitionPoly_sigma (cliqueEdgePiece H))
  have hp0 : 0 < H.typeIIPartitionPoly.eval 0 := by
    rw [DecoratedGraph.eval_zero_typeIIPartitionPoly, DecoratedGraph.typeIINodeTotal_def]
    exact Finset.prod_pos fun u _ ↦ by
      rw [Fin.sum_univ_two, hnw u 0, hnw u 1]; norm_num
  have hp1 : 0 < H.typeIIPartitionPoly.eval 1 := by
    rw [hpoly, Polynomial.eval_prod]
    exact Finset.prod_pos fun a _ ↦ by
      rw [DecoratedGraph.eval_one_typeIIPartitionPoly, cliqueEdgePiece_partitionFun]
      exact (hsum a).1
  have hdeg : H.typeIIPartitionPoly.degree ≤ (2 * k : ℕ) := by
    rw [hpoly]
    refine (Polynomial.degree_prod_le Finset.univ _).trans ?_
    have h1 : ∀ a : Fin k, (cliqueEdgePiece H a).typeIIPartitionPoly.degree ≤ (1 : WithBot ℕ) :=
      fun a ↦ by
        rw [cliqueEdgePiece_typeIIPartitionPoly]
        refine (Polynomial.degree_mul_le _ _).trans ?_
        calc (Polynomial.C (4 : ℝ)).degree + _
            ≤ 0 + max (1 : ℝ[X]).degree _ := add_le_add Polynomial.degree_C_le
              (Polynomial.degree_add_le _ _)
          _ ≤ 0 + max 0 1 := add_le_add le_rfl (max_le (Polynomial.degree_one_le.trans (by simp))
              (Polynomial.degree_C_mul_X_le _))
          _ = 1 := by simp
    exact (Finset.sum_le_sum fun a _ ↦ h1 a).trans (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact_mod_cast (by omega : k ≤ 2 * k))
  refine ⟨hp0, hp1, hdeg, fun z hz ↦ ?_⟩
  rw [hpoly, Polynomial.map_prod, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro a _
  rw [cliqueEdgePiece_typeIIPartitionPoly]
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_one, Polynomial.map_C,
    Polynomial.map_X, Complex.coe_algebraMap, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]
  refine mul_ne_zero (by norm_num) fun h0 ↦ ?_
  set c : ℝ := (H.edgeWeight (a, 0) (a, 1) 0 0 + H.edgeWeight (a, 0) (a, 1) 0 1 +
    H.edgeWeight (a, 0) (a, 1) 1 0 + H.edgeWeight (a, 0) (a, 1) 1 1) / 4 - 1
  have hc_eq : (c : ℂ) * z = -1 := by linear_combination h0
  have hnorm : (1 : ℝ) = ‖(c : ℂ) * z‖ := by rw [hc_eq, norm_neg, norm_one]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hnorm
  have hle : |c| * ‖z‖ ≤ B * R₀ :=
    mul_le_mul (hsum a).2 hz (norm_nonneg z) (le_trans (abs_nonneg c) (hsum a).2)
  linarith

private lemma exists_log_const_exp_realTruncLogTaylor_bounds (R₀ : ℝ) (hR₀ : 1 < R₀)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ (N : ℕ) in Filter.atTop, ∀ m : ℕ, c * Real.log (N : ℝ) ≤ (m : ℝ) →
      ∀ p : ℝ[X], 0 < p.eval 0 → 0 < p.eval 1 → p.degree ≤ N →
        (∀ z : ℂ, ‖z‖ ≤ R₀ → (p.map (algebraMap ℝ ℂ)).eval z ≠ 0) →
        (1 - ε) * p.eval 1 ≤ Real.exp (realTruncLogTaylor p m 1) ∧
          Real.exp (realTruncLogTaylor p m 1) ≤ (1 + ε) * p.eval 1 := by
  have hlogR : 0 < Real.log R₀ := Real.log_pos hR₀
  let η_ε : ℝ := min (Real.log (1 + ε)) (-Real.log (1 - ε))
  have hη_pos : 0 < η_ε :=
    lt_min (Real.log_pos (by linarith)) (neg_pos.mpr (Real.log_neg (by linarith) (by linarith)))
  refine ⟨2 / Real.log R₀, div_pos (by norm_num) hlogR, ?_⟩
  have hN_top : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  filter_upwards [(Filter.tendsto_atTop.mp hN_top) (max 1 ((R₀ - 1)⁻¹ / η_ε))] with
    N hN m hm p hp0 hp1 hdeg hzero
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := (le_max_left _ _).trans hN
  have hN_bd : (R₀ - 1)⁻¹ / η_ε ≤ (N : ℝ) := (le_max_right _ _).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hlog_le : 2 * Real.log (N : ℝ) ≤ (m : ℝ) * Real.log R₀ := by
    have h1 := mul_le_mul_of_nonneg_right hm hlogR.le
    rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ hlogR.ne'] at h1
  have hpow_ge : (N : ℝ) ^ 2 ≤ R₀ ^ m := by
    have hexp_lhs : Real.exp (2 * Real.log (N : ℝ)) = (N : ℝ) ^ 2 := by
      rw [show (2 : ℝ) * Real.log (N : ℝ) = ((2 : ℕ) : ℝ) * Real.log (N : ℝ) by norm_num,
        Real.exp_nat_mul, Real.exp_log hN_pos]
    have hexp_rhs : Real.exp ((m : ℝ) * Real.log R₀) = R₀ ^ m := by
      rw [Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans hR₀)]
    exact hexp_lhs ▸ hexp_rhs ▸ Real.exp_le_exp.mpr hlog_le
  have hstep1 : (N : ℝ) / (R₀ - 1) * (R₀⁻¹) ^ m ≤ (R₀ - 1)⁻¹ / (N : ℝ) := by
    rw [inv_pow, ← div_eq_mul_inv, div_div, div_le_div_iff₀
      (mul_pos (sub_pos.mpr hR₀) (pow_pos (zero_lt_one.trans hR₀) m)) hN_pos]
    calc (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 := (sq _).symm
      _ ≤ R₀ ^ m := hpow_ge
      _ = (R₀ - 1)⁻¹ * ((R₀ - 1) * R₀ ^ m) := by
          rw [← mul_assoc, inv_mul_cancel₀ (sub_pos.mpr hR₀).ne', one_mul]
  have hstep2 : (R₀ - 1)⁻¹ / (N : ℝ) ≤ η_ε :=
    (div_le_iff₀ hN_pos).mpr ((div_le_iff₀ hη_pos).mp hN_bd |>.trans_eq (mul_comm _ _))
  exact exp_realTruncLogTaylor_one_bounds hp0 hp1 hdeg hR₀ hzero hε0 hε1 (hstep1.trans hstep2)

private lemma cliqueUnion_radius_props :
    let R : ℕ → ℕ := fun n ↦ Nat.floor ((Real.log ((2 * (n + 1) : ℕ) : ℝ)) ^ 3)
    Filter.Tendsto R Filter.atTop Filter.atTop ∧
      ∀ C : ℝ, 0 < C → ∀ᶠ n in Filter.atTop,
        C * Real.log (Fintype.card (Fin (n + 1) × Fin 2)) ≤ (R n : ℝ) := by
  intro R
  have hcast_top : Filter.Tendsto (fun n : ℕ ↦ ((2 * (n + 1) : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp
      (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ h ↦ by omega⟩)
  have hlog_top : Filter.Tendsto (fun n : ℕ ↦ Real.log ((2 * (n + 1) : ℕ) : ℝ))
      Filter.atTop Filter.atTop := Real.tendsto_log_atTop.comp hcast_top
  refine ⟨?_, ?_⟩
  · rw [Filter.tendsto_atTop]; intro B
    filter_upwards [(Filter.tendsto_atTop.mp hlog_top) (max 1 (B : ℝ))] with n hn
    have hL1 : 1 ≤ Real.log ((2 * (n + 1) : ℕ) : ℝ) := (le_max_left 1 (B : ℝ)).trans hn
    have hLB : (B : ℝ) ≤ Real.log ((2 * (n + 1) : ℕ) : ℝ) := (le_max_right 1 (B : ℝ)).trans hn
    exact Nat.le_floor (by nlinarith [sq_nonneg (Real.log ((2 * (n + 1) : ℕ) : ℝ) - 1)])
  · intro C _
    filter_upwards [(Filter.tendsto_atTop.mp hlog_top) (max 2 (C + 1))] with n hn
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, show (n + 1) * 2 = 2 * (n + 1) by
      ring]
    set L := Real.log ((2 * (n + 1) : ℕ) : ℝ)
    have hL2 : 2 ≤ L := (le_max_left 2 (C + 1)).trans hn
    have hLC : C + 1 ≤ L := (le_max_right 2 (C + 1)).trans hn
    have hsq : C + 1 ≤ L ^ 2 := by nlinarith
    have hcube : C * L + 1 ≤ L ^ 3 := by
      have hmul : (C + 1) * L ≤ L ^ 2 * L := mul_le_mul_of_nonneg_right hsq (by linarith)
      linarith
    linarith [Nat.sub_one_lt_floor (L ^ 3)]

private lemma edgePin_union_empty_eq {V : Type*} {K : ℕ} {R : Type*} [Zero R]
    (H : DecoratedGraph V K R) (N T : Set V) (hT : T = ∅) (σ : N → Fin K) (τ : T → Fin K) :
    H.edgePin (N ∪ T) (DecoratedGraph.unionColoring σ τ) = H.edgePin N σ := by
  subst hT
  refine DecoratedGraph.ext rfl rfl ?_
  funext u v i j; simp only [DecoratedGraph.edgePin_edgeWeight]
  have hiff : ∀ w c, (∀ hw : w ∈ N ∪ (∅ : Set V), c = DecoratedGraph.unionColoring σ τ ⟨w, hw⟩) ↔
      (∀ hw : w ∈ N, c = σ ⟨w, hw⟩) := fun w c ↦
    ⟨fun h hw ↦ by have h1 := h (Or.inl hw); rwa [DecoratedGraph.unionColoring_left _ _ _ hw] at h1,
     fun h hw ↦ by
       have hwN : w ∈ N := hw.elim id fun h0 ↦ False.elim h0
       rw [DecoratedGraph.unionColoring_left _ _ _ hwN]; exact h hwN⟩
  have ha := hiff u i
  have hb := hiff v j
  split_ifs <;> tauto

/-- **Concrete feasible Type II witness on $M_{n+1} = \mathrm{cliqueUnionGraph}\,(n + 1)\,1$**:
the proper $2$-coloring model on $n + 1$ disjoint edges satisfies $Z(G_n) > 0$, eventual joint
feasibility (since $\partial B(S, R_n) = \emptyset$ for $R_n \ge 2$), and $(1 \pm \varepsilon)$
log-Taylor approximations across all feasible edge-pinnings on $\|z\| \le 5 / 4$, hence exhibits
`ExhibitsEdgeAsymptoticSSM` at radii $R_n = \lfloor (\log(2(n + 1)))^3 \rfloor$. -/
theorem exhibitsEdgeAsymptoticSSM_cliqueUnion_properColoring :
    let G : ∀ n, DecoratedGraph (Fin (n + 1) × Fin 2) 2 ℝ :=
      fun n ↦ DecoratedGraph.properColoringDecorated (cliqueUnionGraph (n + 1) 1) 2
    let R : ℕ → ℕ := fun n ↦ Nat.floor ((Real.log ((2 * (n + 1) : ℕ) : ℝ)) ^ 3)
    (∀ n : ℕ, 0 < (G n).partitionFun) ∧ ExhibitsEdgeAsymptoticSSM G R := by
  classical
  intro G R
  obtain ⟨hR_top, hR_log⟩ := cliqueUnion_radius_props
  have hGnn : ∀ n, (G n).IsNonneg := fun _ ↦
    ⟨fun _ _ ↦ by change (0 : ℝ) ≤ 1; norm_num, fun _ _ i j ↦ by
      change 0 ≤ if i = j then (0 : ℝ) else 1; split_ifs <;> norm_num⟩
  have hZG : ∀ n, 0 < (G n).partitionFun := fun n ↦ by
    rw [DecoratedGraph.partitionFun_properColoringDecorated]
    exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr
      ⟨SimpleGraph.Coloring.mk (fun p ↦ p.2) fun hadj ↦ hadj.2⟩)
  refine ⟨hZG, exhibitsEdgeAsymptoticSSM_of_taylorApprox_feasible G hGnn (fun n ↦ (hZG n).ne')
    hR_top hR_log ?_ ?_⟩
  · filter_upwards [(Filter.tendsto_atTop.mp hR_top) 2] with n hnR2 S Λ η σ τ hZN _
    have hT : setMetricSphere (G n).graph S (R n) = ∅ :=
      setMetricSphere_cliqueUnionGraph_eq_empty (n + 1) 1 S hnR2
    rwa [edgePin_union_empty_eq _ _ _ hT]
  · intro ε hε0 hε1
    obtain ⟨c, hc_pos, hEv⟩ := exists_log_const_exp_realTruncLogTaylor_bounds (5 / 4)
      (by norm_num) ε hε0 hε1
    refine ⟨c, hc_pos, ?_⟩
    have hcard_top : Filter.Tendsto (fun n : ℕ ↦ Fintype.card (Fin (n + 1) × Fin 2))
        Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega⟩
    filter_upwards [hcard_top.eventually hEv] with n hn m hm A α hZA
    let H := (G n).edgePin A α
    have hH_part : H.partitionFun = ∏ a : Fin (n + 1), (cliqueEdgePiece H a).partitionFun :=
      (DecoratedGraph.Iso.partitionFun_eq
        (sigmaCliqueEdgePieceIso H rfl (fun _ _ ↦ rfl))).symm.trans
        (DecoratedGraph.partitionFun_sigma (cliqueEdgePiece H))
    have hpiece_vals : ∀ a : Fin (n + 1),
        0 < H.edgeWeight (a, 0) (a, 1) 0 0 + H.edgeWeight (a, 0) (a, 1) 0 1 +
            H.edgeWeight (a, 0) (a, 1) 1 0 + H.edgeWeight (a, 0) (a, 1) 1 1 ∧
          |(H.edgeWeight (a, 0) (a, 1) 0 0 + H.edgeWeight (a, 0) (a, 1) 0 1 +
              H.edgeWeight (a, 0) (a, 1) 1 0 + H.edgeWeight (a, 0) (a, 1) 1 1) / 4 - 1| ≤
            3 / 4 := by
      intro a
      have h00 : H.edgeWeight (a, 0) (a, 1) 0 0 = 0 := by
        rw [DecoratedGraph.edgePin_edgeWeight]
        split_ifs
        · change (if (0 : Fin 2) = 0 then (0 : ℝ) else 1) = 0; simp
        · rfl
      have h11 : H.edgeWeight (a, 0) (a, 1) 1 1 = 0 := by
        rw [DecoratedGraph.edgePin_edgeWeight]
        split_ifs
        · change (if (1 : Fin 2) = 1 then (0 : ℝ) else 1) = 0; simp
        · rfl
      have h01_bounds : H.edgeWeight (a, 0) (a, 1) 0 1 = 0 ∨
          H.edgeWeight (a, 0) (a, 1) 0 1 = 1 := by
        rw [DecoratedGraph.edgePin_edgeWeight]
        split_ifs
        · right; change (if (0 : Fin 2) = 1 then (0 : ℝ) else 1) = 1; simp
        · left; rfl
      have h10_bounds : H.edgeWeight (a, 0) (a, 1) 1 0 = 0 ∨
          H.edgeWeight (a, 0) (a, 1) 1 0 = 1 := by
        rw [DecoratedGraph.edgePin_edgeWeight]
        split_ifs
        · right; change (if (1 : Fin 2) = 0 then (0 : ℝ) else 1) = 1; simp
        · left; rfl
      have hpos_piece : (cliqueEdgePiece H a).partitionFun ≠ 0 := fun h0 ↦ hZA (by
        rw [hH_part, Finset.prod_eq_zero (Finset.mem_univ a) h0])
      rw [cliqueEdgePiece_partitionFun] at hpos_piece
      rcases h01_bounds with h01 | h01 <;> rcases h10_bounds with h10 | h10
      · exfalso; apply hpos_piece; rw [h00, h01, h10, h11]; norm_num
      · rw [h00, h01, h10, h11]; constructor <;> [norm_num; norm_num]
      · rw [h00, h01, h10, h11]; constructor <;> [norm_num; norm_num]
      · rw [h00, h01, h10, h11]; constructor <;> [norm_num; norm_num]
    obtain ⟨hp0, hp1, hdeg, hzero⟩ := cliqueUnion_poly_properties H rfl (fun _ _ ↦ rfl)
      (by norm_num : (3 / 4 : ℝ) * (5 / 4) < 1) hpiece_vals
    have hdeg' : H.typeIIPartitionPoly.degree ≤ Fintype.card (Fin (n + 1) × Fin 2) := by
      simpa [Fintype.card_prod, Fintype.card_fin, mul_comm] using hdeg
    have hmain := hn m hm H.typeIIPartitionPoly hp0 hp1 hdeg' hzero
    rwa [DecoratedGraph.eval_one_typeIIPartitionPoly] at hmain

/-- Node-pinned asymptotic Strong Spatial Mixing on $M_{n+1}$ for proper $2$-coloring, deduced from
`exhibitsEdgeAsymptoticSSM_cliqueUnion_properColoring` via non-isolation. -/
theorem exhibitsAsymptoticSSM_cliqueUnion_properColoring :
    ExhibitsAsymptoticSSM
      (fun n ↦ DecoratedGraph.properColoringDecorated (cliqueUnionGraph (n + 1) 1) 2)
      (fun n ↦ Nat.floor ((Real.log ((2 * (n + 1) : ℕ) : ℝ)) ^ 3)) := by
  have hiso : ∀ n (u : Fin (n + 1) × Fin 2),
      ∃ w, (DecoratedGraph.properColoringDecorated (cliqueUnionGraph (n + 1) 1) 2).graph.Adj u w :=
    fun n ⟨a, j⟩ ↦ ⟨(a, if j = 0 then 1 else 0), by
      change (cliqueUnionGraph (n + 1) 1).Adj (a, j) (a, if j = 0 then 1 else 0)
      rw [cliqueUnionGraph_adj]
      refine ⟨rfl, ?_⟩
      dsimp; fin_cases j <;> decide⟩
  exact (exhibitsAsymptoticSSM_iff_exhibitsEdgeAsymptoticSSM_of_nonIsolated hiso _).mpr
    exhibitsEdgeAsymptoticSSM_cliqueUnion_properColoring.2

/-- **Concrete unrestricted Type II witness on $M_{n+1}$**: for `softMatchDecorated (n + 1)` with
edge matrix $\begin{pmatrix} 1/2 & 1 \\ 1 & 1/2 \end{pmatrix}$, EVERY edge-pinning $(A, \alpha)$ has
strictly positive partition function and complex roots bounded away from the origin by at least
$8 / 7 > 10 / 9$, yielding unconditional `ExhibitsEdgeAsymptoticSSM` at $R_n = \lfloor
(\log(2(n + 1)))^3 \rfloor$. -/
theorem exhibitsEdgeAsymptoticSSM_cliqueUnion_softInteraction :
    let G : ∀ n, DecoratedGraph (Fin (n + 1) × Fin 2) 2 ℝ :=
      fun n ↦ DecoratedGraph.softMatchDecorated (n + 1)
    let R : ℕ → ℕ := fun n ↦ Nat.floor ((Real.log ((2 * (n + 1) : ℕ) : ℝ)) ^ 3)
    (∀ (n : ℕ) (A : Set (Fin (n + 1) × Fin 2)) (α : A → Fin 2),
        0 < ((G n).edgePin A α).partitionFun) ∧
      ExhibitsEdgeAsymptoticSSM G R := by
  classical
  intro G R
  obtain ⟨hR_top, hR_log⟩ := cliqueUnion_radius_props
  have hpiece : ∀ (n : ℕ) (A : Set (Fin (n + 1) × Fin 2)) (α : A → Fin 2) (a : Fin (n + 1)),
      0 < ((G n).edgePin A α).edgeWeight (a, 0) (a, 1) 0 0 +
          ((G n).edgePin A α).edgeWeight (a, 0) (a, 1) 0 1 +
          ((G n).edgePin A α).edgeWeight (a, 0) (a, 1) 1 0 +
          ((G n).edgePin A α).edgeWeight (a, 0) (a, 1) 1 1 ∧
        |(((G n).edgePin A α).edgeWeight (a, 0) (a, 1) 0 0 +
            ((G n).edgePin A α).edgeWeight (a, 0) (a, 1) 0 1 +
            ((G n).edgePin A α).edgeWeight (a, 0) (a, 1) 1 0 +
            ((G n).edgePin A α).edgeWeight (a, 0) (a, 1) 1 1) / 4 - 1| ≤
          7 / 8 := by
    intro n A α a
    let H := (G n).edgePin A α
    let c₀ : Fin 2 := if h0 : (a, (0 : Fin 2)) ∈ A then α ⟨(a, 0), h0⟩ else 0
    let c₁ : Fin 2 := if h1 : (a, (1 : Fin 2)) ∈ A then α ⟨(a, 1), h1⟩ else 0
    have hnn_ew : ∀ i j : Fin 2, 0 ≤ H.edgeWeight (a, 0) (a, 1) i j := fun i j ↦
      ((DecoratedGraph.isNonneg_softMatchDecorated (n + 1)).edgePin A α).2 _ _ i j
    have hle_ew : ∀ i j : Fin 2, H.edgeWeight (a, 0) (a, 1) i j ≤ if i = j then 1 / 2 else 1 := by
      intro i j
      rw [DecoratedGraph.edgePin_edgeWeight, DecoratedGraph.softMatchDecorated_edgeWeight]
      split_ifs <;> norm_num
    have hhit : 1 / 2 ≤ H.edgeWeight (a, 0) (a, 1) c₀ c₁ := by
      rw [DecoratedGraph.edgePin_edgeWeight, DecoratedGraph.softMatchDecorated_edgeWeight]
      have hc₀ : ∀ h0 : (a, (0 : Fin 2)) ∈ A, c₀ = α ⟨(a, 0), h0⟩ := fun h0 ↦ by simp [c₀, h0]
      have hc₁ : ∀ h1 : (a, (1 : Fin 2)) ∈ A, c₁ = α ⟨(a, 1), h1⟩ := fun h1 ↦ by simp [c₁, h1]
      split_ifs with hcond hEq
      · norm_num
      · norm_num
      · exact False.elim (hcond ⟨hc₀, hc₁⟩)
    have hsum_ge : 1 / 2 ≤ H.edgeWeight (a, 0) (a, 1) 0 0 + H.edgeWeight (a, 0) (a, 1) 0 1 +
        H.edgeWeight (a, 0) (a, 1) 1 0 + H.edgeWeight (a, 0) (a, 1) 1 1 := by
      have h00 := hnn_ew 0 0; have h01 := hnn_ew 0 1
      have h10 := hnn_ew 1 0; have h11 := hnn_ew 1 1
      generalize hc₀_val : c₀ = x₀ at hhit
      generalize hc₁_val : c₁ = x₁ at hhit
      fin_cases x₀ <;> fin_cases x₁ <;> dsimp at hhit <;> linarith
    have hsum_le : H.edgeWeight (a, 0) (a, 1) 0 0 + H.edgeWeight (a, 0) (a, 1) 0 1 +
        H.edgeWeight (a, 0) (a, 1) 1 0 + H.edgeWeight (a, 0) (a, 1) 1 1 ≤ 3 := by
      have h00 := hle_ew 0 0; have h01 := hle_ew 0 1
      have h10 := hle_ew 1 0; have h11 := hle_ew 1 1
      norm_num at h00 h01 h10 h11; linarith
    exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  refine ⟨fun n A α ↦ ?_, exhibitsEdgeAsymptoticSSM_of_taylorApprox_unrestricted G
    (fun n ↦ DecoratedGraph.isNonneg_softMatchDecorated (n + 1)) hR_top hR_log ?_⟩
  · let H := (G n).edgePin A α
    rw [← (DecoratedGraph.Iso.partitionFun_eq (sigmaCliqueEdgePieceIso H rfl (fun _ _ ↦ rfl))),
      DecoratedGraph.partitionFun_sigma]
    exact Finset.prod_pos fun a _ ↦ by
      rw [cliqueEdgePiece_partitionFun]; exact (hpiece n A α a).1
  · intro ε hε0 hε1
    obtain ⟨c, hc_pos, hEv⟩ := exists_log_const_exp_realTruncLogTaylor_bounds (10 / 9)
      (by norm_num) ε hε0 hε1
    refine ⟨c, hc_pos, ?_⟩
    have hcard_top : Filter.Tendsto (fun n : ℕ ↦ Fintype.card (Fin (n + 1) × Fin 2))
        Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega⟩
    filter_upwards [hcard_top.eventually hEv] with n hn m hm A α
    let H := (G n).edgePin A α
    obtain ⟨hp0, hp1, hdeg, hzero⟩ := cliqueUnion_poly_properties H rfl (fun _ _ ↦ rfl)
      (by norm_num : (7 / 8 : ℝ) * (10 / 9) < 1) (hpiece n A α)
    have hdeg' : H.typeIIPartitionPoly.degree ≤ Fintype.card (Fin (n + 1) × Fin 2) := by
      simpa [Fintype.card_prod, Fintype.card_fin, mul_comm] using hdeg
    have hmain := hn m hm H.typeIIPartitionPoly hp0 hp1 hdeg' hzero
    rwa [DecoratedGraph.eval_one_typeIIPartitionPoly] at hmain

end CliqueUnionWitnesses

end Papers.arxiv_2011_04915
