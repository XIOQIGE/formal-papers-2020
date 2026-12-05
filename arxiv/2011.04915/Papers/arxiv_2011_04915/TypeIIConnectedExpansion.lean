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

public import Papers.arxiv_2011_04915.TypeIIPolynomial

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Type II Spanning-Edge Power Series and Connected Subgraph Expansions

Power-series expansion of the renormalized Type II partition polynomial $\bar{Z}(G(z))$ over
spanning-edge decorated graph classes $\mathcal{G}_{i,\mathrm{edge}}$ (together with $K_4$ degree
and $K_2$ double-bar discrepancy witnesses), universal Type II reciprocal root power-sum
coefficients $\beta_{c,k}$, vanishing on disconnected decorated graph classes, and connected-only
expansions of origin log-derivatives and truncated log-Taylor polynomials.

## Main declarations

* `Papers.arxiv_2011_04915.DecoratedGraph.typeIIBarPoly_eq_sum_finsum`,
  `Papers.arxiv_2011_04915.DecoratedGraph.coeff_typeIIBarPoly`,
  `Papers.arxiv_2011_04915.DecoratedGraph.coeff_typeIIBarPoly_completeGraph_four_six_ne_zero`,
  `Papers.arxiv_2011_04915.DecoratedGraph.doubleBarSpanEdgeSum_ne_coeff_typeIIBarPoly`
* `Papers.arxiv_2011_04915.DecoratedGraphClass.typeIIRootBeta`,
  `Papers.arxiv_2011_04915.DecoratedGraphClass.typeIIRootBeta_eq_zero_of_not_allNodes`,
  `Papers.arxiv_2011_04915.DecoratedGraphClass.typeIIRootBeta_eq_zero_of_not_isConnected`
* `DecoratedGraph.realRecipRootSum_typeIIPartitionPoly_eq_finsum`,
  `DecoratedGraph.realRecipRootSum_typeIIPartitionPoly_eq_finsum_conn`,
  `DecoratedGraph.iteratedDeriv_polyAnalyticLog_typeIIPartitionPoly_zero`,
  `DecoratedGraph.realTruncLogTaylor_typeIIPartitionPoly_eq_sum_finsum_conn`,
  `DecoratedGraph.truncLogTaylor_typeIIPartitionPoly_eq_sum_finsum_conn`,
  `DecoratedGraph.realTruncLogTaylor_typeIIBarPoly_eq_sum_finsum_conn`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2011.04915`):
* `lemma:Z-power-series` — `DecoratedGraph.typeIIBarPoly_eq_sum_finsum`,
  `DecoratedGraph.coeff_typeIIBarPoly`
* `eq:Roots-in-beta`, `eq:au-in-H-normalized` — `DecoratedGraphClass.typeIIRootBeta`,
  `DecoratedGraphClass.typeIIRootBeta_eq_zero_of_not_allNodes`,
  `DecoratedGraph.realRecipRootSum_typeIIPartitionPoly_eq_finsum`
* `lemma:Zero-disconnected` — `DecoratedGraphClass.typeIIRootBeta_eq_zero_of_not_isConnected`,
  `DecoratedGraph.realRecipRootSum_typeIIPartitionPoly_eq_finsum_conn`,
  `DecoratedGraph.iteratedDeriv_polyAnalyticLog_typeIIPartitionPoly_zero`,
  `DecoratedGraph.realTruncLogTaylor_typeIIPartitionPoly_eq_sum_finsum_conn`,
  `DecoratedGraph.truncLogTaylor_typeIIPartitionPoly_eq_sum_finsum_conn`
-/

@[expose] public section

namespace Papers.arxiv_2011_04915

open SimpleGraph
open scoped Polynomial

namespace DecoratedGraph

private lemma coeff_finset_sum {ι R : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp | insert a s ha _ => simp [Finset.sum_insert ha]

private def fin2FunEquiv : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) where
  toFun p i := if i = 0 then p.1 else p.2; invFun φ := (φ 0, φ 1)
  left_inv := fun ⟨_, _⟩ ↦ rfl; right_inv φ := funext fun i ↦ by fin_cases i <;> rfl

/-! ### Spanning-edge power series of $\bar{Z}(G(z))$ and discrepancy witnesses -/

section SpanningPowerSeries
variable {V : Type*} {K : ℕ}

private lemma typeIIBarPoly_eq_sum_powerset [Fintype V] [Fintype (V → Fin K)]
    {G : DecoratedGraph V K ℝ} [Fintype G.graph.edgeSet] :
    G.typeIIBarPoly = ∑ E' ∈ G.graph.edgeFinset.powerset, Polynomial.C (∑ φ : V → Fin K,
      (∏ u : V, G.barDecorated.nodeWeight u (φ u)) * ∏ e ∈ E', G.barDecorated.edgeFactor φ e) *
        Polynomial.X ^ E'.card := by
  classical
  rw [typeIIBarPoly_def, G.typeIIPartitionPoly_eq_sum, Finset.mul_sum]
  have hprod : ∀ φ : V → Fin K, (G.typeIINodeTotal)⁻¹ * (∏ u : V, G.nodeWeight u (φ u)) =
      ∏ u : V, G.barDecorated.nodeWeight u (φ u) := fun φ ↦ by
    rw [typeIINodeTotal_def, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun u _ ↦ by rw [barDecorated_nodeWeight, div_eq_inv_mul]
  have hterm : ∀ φ : V → Fin K, Polynomial.C (G.typeIINodeTotal)⁻¹ *
      (Polynomial.C (∏ u : V, G.nodeWeight u (φ u)) *
        ∏ e ∈ G.graph.edgeFinset, (1 + Polynomial.C (G.edgeFactor φ e - 1) * Polynomial.X)) =
      ∑ E' ∈ G.graph.edgeFinset.powerset, Polynomial.C
        ((∏ u : V, G.barDecorated.nodeWeight u (φ u)) * ∏ e ∈ E', G.barDecorated.edgeFactor φ e) *
          Polynomial.X ^ E'.card := fun φ ↦ by
    rw [← mul_assoc, ← Polynomial.C_mul, hprod φ, Finset.prod_one_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun E' _ ↦ ?_
    have hpe : (∏ e ∈ E', Polynomial.C (G.edgeFactor φ e - 1) * Polynomial.X) =
        Polynomial.C (∏ e ∈ E', G.barDecorated.edgeFactor φ e) * Polynomial.X ^ E'.card := by
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const]
      congr 2; exact Finset.prod_congr rfl fun e _ ↦ (G.barDecorated_edgeFactor φ e).symm
    rw [hpe, ← mul_assoc, ← Polynomial.C_mul]
  simp_rw [hterm]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun E' _ ↦ ?_; simp_rw [← Finset.sum_mul, ← map_sum]

private lemma sum_coloring_factor_compl [Fintype V] [Fintype (V → Fin K)]
    {H : DecoratedGraph V K ℝ} (hH : ∀ u : V, (∑ j : Fin K, H.nodeWeight u j) = 1)
    (U : Finset V) [Fintype (U → Fin K)] (E' : Finset (Sym2 U)) :
    (∑ φ : V → Fin K, (∏ u : V, H.nodeWeight u (φ u)) *
        ∏ e ∈ E'.map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩,
          H.edgeFactor φ e) =
      ∑ ψ : U → Fin K, (∏ u : U, (H.induce (U : Set V)).nodeWeight u (ψ u)) *
        ∏ e ∈ E', (H.induce (U : Set V)).edgeFactor ψ e := by
  classical
  let eV := Equiv.Set.sumCompl (U : Set V)
  let eqv : (↥(U : Set V) → Fin K) × (↥((U : Set V)ᶜ) → Fin K) ≃ (V → Fin K) :=
    (Equiv.sumArrowEquivProdArrow _ _ (Fin K)).symm.trans (Equiv.arrowCongr eV (Equiv.refl (Fin K)))
  rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type]
  have hterm : ∀ (ψ : ↥(U : Set V) → Fin K) (χ : ↥((U : Set V)ᶜ) → Fin K),
      (∏ u : V, H.nodeWeight u (eqv (ψ, χ) u)) *
          (∏ e ∈ E'.map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩,
            H.edgeFactor (eqv (ψ, χ)) e) =
        ((∏ u : U, (H.induce (U : Set V)).nodeWeight u (ψ u)) *
            ∏ e ∈ E', (H.induce (U : Set V)).edgeFactor ψ e) *
          (∏ w : ↥((U : Set V)ᶜ), H.nodeWeight w.1 (χ w)) := fun ψ χ ↦ by
    have hpsi : ∀ u : ↥(U : Set V), eqv (ψ, χ) u.1 = ψ u := fun u ↦ by
      have h : eV.symm u.1 = Sum.inl u := eV.symm_apply_eq.mpr rfl
      simp [eqv, Equiv.arrowCongr, h]
    have hchi : ∀ w : ↥((U : Set V)ᶜ), eqv (ψ, χ) w.1 = χ w := fun w ↦ by
      have h : eV.symm w.1 = Sum.inr w := eV.symm_apply_eq.mpr rfl
      simp [eqv, Equiv.arrowCongr, h]
    have hnodes : (∏ u : V, H.nodeWeight u (eqv (ψ, χ) u)) =
        (∏ u : U, (H.induce (U : Set V)).nodeWeight u (ψ u)) *
          (∏ w : ↥((U : Set V)ᶜ), H.nodeWeight w.1 (χ w)) := by
      rw [← Equiv.prod_comp eV, Fintype.prod_sum_type]; congr 1
      · exact Fintype.prod_congr _ _ fun u ↦ by rw [Equiv.Set.sumCompl_apply_inl, hpsi u]; rfl
      · exact Fintype.prod_congr _ _ fun w ↦ by rw [Equiv.Set.sumCompl_apply_inr, hchi w]
    have hedges : (∏ e ∈ E'.map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩,
          H.edgeFactor (eqv (ψ, χ)) e) = ∏ e ∈ E', (H.induce (U : Set V)).edgeFactor ψ e := by
      rw [Finset.prod_map]; refine Finset.prod_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ a b => simp [Function.Embedding.coeFn_mk, hpsi a, hpsi b]
    rw [hnodes, hedges]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum1 : (∑ χ : ↥((U : Set V)ᶜ) → Fin K, ∏ w : ↥((U : Set V)ᶜ), H.nodeWeight w.1 (χ w)) =
      1 := by
    rw [← Fintype.prod_sum (fun (w : ↥((U : Set V)ᶜ)) (j : Fin K) ↦ H.nodeWeight w.1 j)]
    exact Finset.prod_eq_one fun w _ ↦ hH w.1
  simp only [hsum1, mul_one]; congr!

private lemma sum_edgeSubset_barDecorated_eq_spanEdgeSum [Fintype V] [Fintype (V → Fin K)]
    {G : DecoratedGraph V K ℝ} (hG : ∀ u : V, (∑ j : Fin K, G.nodeWeight u j) ≠ 0)
    [Fintype G.graph.edgeSet] (i : ℕ) :
    (∑ E' ∈ G.graph.edgeFinset.powerset.filter (fun E' ↦ E'.card = i),
        ∑ φ : V → Fin K,
          (∏ u : V, G.barDecorated.nodeWeight u (φ u)) *
            ∏ e ∈ E', G.barDecorated.edgeFactor φ e) =
      ∑ U : Finset V, (G.barDecorated.induce (U : Set V)).spanEdgeSum i := by
  classical
  have hnorm : ∀ u : V, (∑ j : Fin K, G.barDecorated.nodeWeight u j) = 1 :=
    sum_barDecorated_nodeWeight_eq_one hG
  let emb (U : Finset V) : Sym2 U ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  let t (U : Finset V) := (G.barDecorated.induce (U : Set V)).graph.edgeFinset.powerset.filter
    fun E'_U ↦ E'_U.card = i ∧ ∀ u : U, ∃ e ∈ E'_U, u ∈ e
  let g (U : Finset V) (E'_U : Finset (Sym2 U)) : ℝ :=
    ∑ ψ : U → Fin K, (∏ u : U, (G.barDecorated.induce (U : Set V)).nodeWeight u (ψ u)) *
      ∏ e ∈ E'_U, (G.barDecorated.induce (U : Set V)).edgeFactor ψ e
  have hrhs : (∑ U : Finset V, (G.barDecorated.induce (U : Set V)).spanEdgeSum i) =
      ∑ p ∈ (Finset.univ : Finset (Finset V)).sigma t, g p.1 p.2 := by
    simp_rw [fun U : Finset V ↦ (G.barDecorated.induce (U : Set V)).spanEdgeSum_eq_sum i]
    exact Finset.sum_sigma' Finset.univ t g
  rw [hrhs]; refine (Finset.sum_bij (fun p _ ↦ p.2.map (emb p.1)) ?_ ?_ ?_ ?_).symm
  · intro p hp; rcases Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2 with ⟨hsub, hcard, _⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun e he ↦ ?_, by simp [hcard]⟩
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
    have hadj := (G.barDecorated.induce (p.1 : Set V)).graph.mem_edgeFinset.mp
      (Finset.mem_powerset.mp hsub he')
    induction e' using Sym2.ind with | _ _ _ => exact G.graph.mem_edgeFinset.mpr hadj
  · intro p₁ hp₁ p₂ hp₂ heq
    have hsp₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2.2
    have hsp₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2.2
    have hmem : ∀ {U₁ U₂ : Finset V} {E₁ : Finset (Sym2 U₁)} {E₂ : Finset (Sym2 U₂)},
        E₁.map (emb U₁) = E₂.map (emb U₂) →
        (∀ u : U₁, ∃ e ∈ E₁, u ∈ e) → ∀ v ∈ U₁, v ∈ U₂ := fun hE hsp v hv ↦ by
      obtain ⟨e', he', hm⟩ := hsp ⟨v, hv⟩
      obtain ⟨e₂', _, h2⟩ := Finset.mem_map.mp (hE ▸ Finset.mem_map.mpr ⟨e', he', rfl⟩)
      have h2' : Sym2.map Subtype.val e₂' = Sym2.map Subtype.val e' := h2
      have hm2 : v ∈ Sym2.map Subtype.val e₂' := h2' ▸ Sym2.mem_map.mpr ⟨⟨v, hv⟩, hm, rfl⟩
      obtain ⟨w, _, hweq⟩ := Sym2.mem_map.mp hm2; exact hweq ▸ w.2
    have hU : p₁.1 = p₂.1 := Finset.Subset.antisymm (hmem heq hsp₁) (hmem heq.symm hsp₂)
    rcases p₁ with ⟨U₁, E₁⟩; rcases p₂ with ⟨U₂, E₂⟩; dsimp only at hU heq ⊢
    subst hU; exact congrArg (Sigma.mk _) (Finset.map_injective (emb _) heq)
  · intro E' hE'; rcases Finset.mem_filter.mp hE' with ⟨hsub, hcard⟩
    let U : Finset V := Finset.univ.filter fun u : V ↦ ∃ e ∈ E', u ∈ e
    let E'_U : Finset (Sym2 U) := Finset.univ.filter fun e' : Sym2 U ↦ emb U e' ∈ E'
    have hmap : E'_U.map (emb U) = E' := by
      ext e; simp only [Finset.mem_map, E'_U, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨_, he', h⟩ ↦ h ▸ he', fun he ↦ ?_⟩
      induction e using Sym2.ind with | _ a b =>
        exact ⟨s(⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, s(a, b), he, by simp⟩⟩,
          ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, s(a, b), he, by simp⟩⟩), he, rfl⟩
    refine ⟨⟨U, E'_U⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ U, Finset.mem_filter.mpr ?_⟩, hmap⟩
    refine ⟨Finset.mem_powerset.mpr fun e' he' ↦ ?_,
      by rw [← Finset.card_map (emb U), hmap, hcard], fun u ↦ ?_⟩
    · have hadj := G.graph.mem_edgeFinset.mp
        (Finset.mem_powerset.mp hsub (Finset.mem_filter.mp he').2)
      induction e' using Sym2.ind with | _ _ _ =>
        exact (G.barDecorated.induce (U : Set V)).graph.mem_edgeFinset.mpr hadj
    · obtain ⟨e, he, hu⟩ := (Finset.mem_filter.mp u.2).2
      obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp (hmap ▸ he)
      obtain ⟨w, hw, hwu⟩ := Sym2.mem_map.mp hu; exact ⟨e', he', (Subtype.ext hwu) ▸ hw⟩
  · intro p _; exact (sum_coloring_factor_compl hnorm p.1 p.2).symm

/-- **Spanning-edge power-series expansion of `typeIIBarPoly`**: when every vertex has nonzero
total node weight,
$\bar{Z}(G(z)) = \sum_{i=0}^{|E(G)|} z^i \sum_{c \in \mathcal{G}_{i,\mathrm{edge}}}
Z_i(c) \mathrm{Ind}(c, \bar{G})$. -/
theorem typeIIBarPoly_eq_sum_finsum [Fintype V] {G : DecoratedGraph V K ℝ}
    (hG : ∀ u : V, (∑ j : Fin K, G.nodeWeight u j) ≠ 0) [Fintype G.graph.edgeSet] :
    G.typeIIBarPoly = ∑ i ∈ Finset.range (G.graph.edgeFinset.card + 1),
      Polynomial.C (∑ᶠ c ∈ DecoratedGraphClass.edgeSpanClassSet K ℝ i,
        c.spanEdgeSum i * (c.indCount G.barDecorated : ℝ)) * Polynomial.X ^ i := by
  classical
  rw [typeIIBarPoly_eq_sum_powerset, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card)
    (t := Finset.range (G.graph.edgeFinset.card + 1)) (fun E' hE' ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hE'))))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_congr rfl (fun E' hE' ↦ by rw [(Finset.mem_filter.mp hE').2]),
    ← Finset.sum_mul, ← map_sum, sum_edgeSubset_barDecorated_eq_spanEdgeSum hG i,
    DecoratedGraphClass.finsum_mem_mul_indCount_eq_sum G.barDecorated
      (DecoratedGraphClass.edgeSpanClassSet K ℝ i) (fun c ↦ c.spanEdgeSum i)]
  congr 2; refine Finset.sum_congr rfl fun U _ ↦ ?_
  by_cases hU : (G.barDecorated.induce (U : Set V)).toClass ∈
      DecoratedGraphClass.edgeSpanClassSet K ℝ i
  · simp [Set.indicator_of_mem hU]
  · simp only [Set.indicator_of_notMem hU]
    rw [DecoratedGraphClass.mem_edgeSpanClassSet_iff,
      DecoratedGraphClass.isSpannedByEdges_toClass_iff, isSpannedByEdges_iff_exists_finset] at hU
    rw [(G.barDecorated.induce (U : Set V)).spanEdgeSum_eq_sum i]
    refine Finset.sum_eq_zero fun E' hE' ↦ ?_; exfalso; apply hU
    obtain ⟨hsub, hcard, hspan⟩ := Finset.mem_filter.mp hE'
    exact ⟨E', Finset.mem_powerset.mp hsub, hcard, hspan⟩

/-- Coefficient formula for `typeIIBarPoly` at every degree $i \in \mathbb{N}$. -/
theorem coeff_typeIIBarPoly [Fintype V] {G : DecoratedGraph V K ℝ}
    (hG : ∀ u : V, (∑ j : Fin K, G.nodeWeight u j) ≠ 0) (i : ℕ) :
    G.typeIIBarPoly.coeff i = ∑ᶠ c ∈ DecoratedGraphClass.edgeSpanClassSet K ℝ i,
      c.spanEdgeSum i * (c.indCount G.barDecorated : ℝ) := by
  classical
  by_cases hi : i ≤ G.graph.edgeFinset.card
  · rw [typeIIBarPoly_eq_sum_finsum hG, coeff_finset_sum]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
      (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))))]; simp
  · push Not at hi
    have hdeg : G.typeIIBarPoly.degree ≤ G.graph.edgeFinset.card := by
      rw [typeIIBarPoly_def]; exact (Polynomial.degree_mul_le _ _).trans
        ((add_le_add Polynomial.degree_C_le G.degree_typeIIPartitionPoly_le).trans (by simp))
    rw [Polynomial.coeff_eq_zero_of_degree_lt (hdeg.trans_lt (WithBot.coe_lt_coe.mpr hi)),
      DecoratedGraphClass.finsum_mem_mul_indCount_eq_sum]
    refine (Finset.sum_eq_zero fun U _ ↦ ?_).symm
    by_cases hU : (G.barDecorated.induce (U : Set V)).toClass ∈
        DecoratedGraphClass.edgeSpanClassSet K ℝ i
    · exfalso; rw [DecoratedGraphClass.mem_edgeSpanClassSet_iff,
        DecoratedGraphClass.isSpannedByEdges_toClass_iff, isSpannedByEdges_iff_exists_finset] at hU
      obtain ⟨E', hsub, hcard, _⟩ := hU
      have hsubV : E'.map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ ⊆
          G.graph.edgeFinset := fun e he ↦ by
        obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
        have hadj := (G.barDecorated.induce (U : Set V)).graph.mem_edgeFinset.mp (hsub he')
        induction e' using Sym2.ind with | _ _ _ => exact G.graph.mem_edgeFinset.mpr hadj
      have hle := Finset.card_le_card hsubV; rw [Finset.card_map, hcard] at hle; omega
    · simp [Set.indicator_of_notMem hU]

private lemma properColoringDecorated_nw (G : SimpleGraph V) (K : ℕ) (u : V) (i : Fin K) :
    (properColoringDecorated G K).nodeWeight u i = 1 := rfl
private lemma properColoringDecorated_ew (G : SimpleGraph V) (K : ℕ) (u v : V) (i j : Fin K) :
    (properColoringDecorated G K).edgeWeight u v i j = if i = j then 0 else 1 := rfl

/-- On $K_4$ with proper $2$-coloring, $\bar{Z}(K_4(z))$ has nonzero coefficient at degree $6$
even though $|V(K_4)| = 4 < 6 = |E(K_4)|$. -/
theorem coeff_typeIIBarPoly_completeGraph_four_six_ne_zero :
    let G := properColoringDecorated (SimpleGraph.completeGraph (Fin 4)) 2
    Fintype.card (Fin 4) < 6 ∧ G.typeIIBarPoly.coeff 6 ≠ 0 := by
  classical
  intro G; refine ⟨by simp, ?_⟩
  have hEcard : G.graph.edgeFinset.card = 6 := by
    have h2 : (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard = 6 := by
      rw [← (⊤ : SimpleGraph (Fin 4)).coe_edgeFinset, Set.ncard_coe_finset,
        SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; rfl
    rw [← Set.ncard_coe_finset, G.graph.coe_edgeFinset,
      show G.graph = ⊤ from SimpleGraph.completeGraph_eq_top _, h2]
  have hL : G.typeIINodeTotal = 16 := by
    rw [typeIINodeTotal_def]
    simp_rw [show ∀ u : Fin 4, ∑ i : Fin 2, G.nodeWeight u i = 2 from fun u ↦ by
      simp_rw [show ∀ i : Fin 2, G.nodeWeight u i = 1 from
        fun i ↦ properColoringDecorated_nw _ _ u i]; simp]; norm_num
  have hprod : ∀ φ : Fin 4 → Fin 2, (Polynomial.C (∏ u : Fin 4, G.nodeWeight u (φ u)) *
        ∏ e ∈ G.graph.edgeFinset, (1 + Polynomial.C (G.edgeFactor φ e - 1) * Polynomial.X)).coeff 6
        = ∏ e ∈ G.graph.edgeFinset, (G.edgeFactor φ e - 1) := fun φ ↦ by
    rw [show (∏ u : Fin 4, G.nodeWeight u (φ u)) = 1 from
        Finset.prod_eq_one fun u _ ↦ properColoringDecorated_nw _ _ u _,
      Polynomial.C_1, one_mul, Finset.prod_one_add, coeff_finset_sum]
    have hterm : ∀ E' ∈ G.graph.edgeFinset.powerset,
        (∏ e ∈ E', (Polynomial.C (G.edgeFactor φ e - 1) * Polynomial.X)).coeff 6 =
          if E' = G.graph.edgeFinset then ∏ e ∈ G.graph.edgeFinset, (G.edgeFactor φ e - 1)
          else 0 := fun E' hE' ↦ by
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      by_cases h1 : E'.card = 6
      · rw [Finset.eq_of_subset_of_card_le (Finset.mem_powerset.mp hE') (by omega), hEcard]; simp
      · have h2 : E' ≠ G.graph.edgeFinset := fun h ↦ h1 (by rw [h, hEcard])
        have h1' : 6 ≠ E'.card := fun h ↦ h1 h.symm; simp [h1', h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp
  have hconst : ∀ φ : Fin 4 → Fin 2, (∀ u : Fin 4, φ u = φ 0) →
      (∏ e ∈ G.graph.edgeFinset, (G.edgeFactor φ e - 1)) = 1 := fun φ hc ↦ by
    have heq : ∀ e ∈ G.graph.edgeFinset, ((G.edgeFactor φ e - 1) : ℝ) = -1 := fun e _ ↦ by
      induction e using Sym2.ind with | _ u v =>
        simp only [edgeFactor_mk, hc u, hc v]
        change (properColoringDecorated _ 2).edgeWeight u v (φ 0) (φ 0) - 1 = -1
        rw [properColoringDecorated_ew]; simp
    rw [Finset.prod_congr rfl heq, Finset.prod_const, hEcard]; norm_num
  have hnonneg : ∀ φ : Fin 4 → Fin 2, 0 ≤ ∏ e ∈ G.graph.edgeFinset, (G.edgeFactor φ e - 1) := by
    intro φ; by_cases hc : ∀ u : Fin 4, φ u = φ 0
    · rw [hconst φ hc]; exact zero_le_one
    · push Not at hc; obtain ⟨u, hu⟩ := hc
      rw [Finset.prod_eq_zero (G.graph.mem_edgeFinset.mpr
        (G.graph.mem_edgeSet.mpr (fun h0 ↦ hu (congrArg φ h0))))]
      change (properColoringDecorated (completeGraph (Fin 4)) 2).edgeWeight u 0 (φ u) (φ 0) - 1 = 0
      rw [properColoringDecorated_ew]; simp [hu]
  have hge1 : 1 ≤ G.typeIIPartitionPoly.coeff 6 := by
    rw [G.typeIIPartitionPoly_eq_sum, coeff_finset_sum]; simp_rw [hprod]
    exact (Finset.single_le_sum (fun φ _ ↦ hnonneg φ)
      (Finset.mem_univ (fun _ : Fin 4 ↦ (0 : Fin 2)))).trans_eq' (hconst _ fun _ ↦ rfl)
  rw [typeIIBarPoly_def, Polynomial.coeff_C_mul, hL]; linarith

private lemma finsum_edgeSpan_one_fin2 (G : DecoratedGraph (Fin 2) 2 ℝ)
    (hAdj : ∀ u v : Fin 2, G.graph.Adj u v ↔ s(u, v) = s(0, 1)) (Φ : DecoratedGraphClass 2 ℝ → ℝ) :
    (∑ᶠ c ∈ DecoratedGraphClass.edgeSpanClassSet 2 ℝ 1, Φ c * (c.indCount G : ℝ)) =
      Φ G.toClass := by
  classical
  rw [DecoratedGraphClass.finsum_mem_mul_indCount_eq_sum]
  have hU : ∀ U : Finset (Fin 2), U ≠ Finset.univ →
      (DecoratedGraphClass.edgeSpanClassSet 2 ℝ 1).indicator Φ
        (G.induce (U : Set (Fin 2))).toClass = 0 := fun U hU ↦ by
    have hcard : U.card < 2 := lt_of_le_of_ne U.card_le_univ fun h ↦
      hU (Finset.eq_univ_of_card U (by simpa using h))
    have hnot : (G.induce (U : Set (Fin 2))).toClass ∉
        DecoratedGraphClass.edgeSpanClassSet 2 ℝ 1 := fun hmem ↦ by
      have h2 := DecoratedGraphClass.two_le_cardVerts_of_isSpannedByEdges le_rfl
        ((DecoratedGraphClass.mem_edgeSpanClassSet_iff).mp hmem)
      simp only [DecoratedGraphClass.cardVerts_toClass, Finset.coe_sort_coe, Fintype.card_coe] at h2
      omega
    simp [Set.indicator_of_notMem hnot]
  rw [Finset.sum_eq_single Finset.univ (fun U _ hne ↦ hU U hne) (by simp)]
  have huniv : (G.induce ((Finset.univ : Finset (Fin 2)) : Set (Fin 2))).toClass ∈
      DecoratedGraphClass.edgeSpanClassSet 2 ℝ 1 := by
    rw [DecoratedGraphClass.mem_edgeSpanClassSet_iff,
      DecoratedGraphClass.isSpannedByEdges_toClass_iff, isSpannedByEdges_iff_exists_finset]
    refine ⟨{s(⟨0, Finset.mem_univ _⟩, ⟨1, Finset.mem_univ _⟩)}, fun e he ↦ ?_,
      Finset.card_singleton _, fun ⟨u, _⟩ ↦ ?_⟩
    · rw [Finset.mem_singleton.mp he, (G.induce _).graph.mem_edgeFinset,
        (G.induce _).graph.mem_edgeSet]; change G.graph.Adj 0 1; rw [hAdj]
    · fin_cases u <;> exact ⟨_, Finset.mem_singleton_self _, by simp⟩
  have hcoe : ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)) = Set.univ := by ext; simp
  rw [Set.indicator_of_mem huniv, (G.induceEqIso hcoe).toClass_eq, (G.induceUnivIso).toClass_eq]

/-- Applying `barDecorated` a second time inside $Z_1(H)$ while simultaneously counting embeddings
into $\bar{G}$ yields $-3/2 \neq -1/2 = \mathrm{coeff}_1(\bar{Z}(K_2(z)))$ on $K_2$ ($K = 2$). -/
theorem doubleBarSpanEdgeSum_ne_coeff_typeIIBarPoly :
    let G := properColoringDecorated (SimpleGraph.completeGraph (Fin 2)) 2
    let doubleBar : DecoratedGraphClass 2 ℝ → ℝ := fun c ↦
      Quotient.liftOn c (fun p ↦ p.2.barDecorated.spanEdgeSum 1)
        fun _ _ ⟨e⟩ ↦ (barDecorated_iso e).spanEdgeSum_eq 1
    (∑ᶠ c ∈ DecoratedGraphClass.edgeSpanClassSet 2 ℝ 1,
        doubleBar c * (c.indCount G.barDecorated : ℝ)) ≠ G.typeIIBarPoly.coeff 1 := by
  classical
  intro G doubleBar
  have hG_sum : ∀ u : Fin 2, (∑ j : Fin 2, G.nodeWeight u j) ≠ 0 := fun u ↦ by
    rw [Fin.sum_univ_two, show G.nodeWeight u 0 = 1 from properColoringDecorated_nw _ _ u 0,
      show G.nodeWeight u 1 = 1 from properColoringDecorated_nw _ _ u 1]; norm_num
  have hAdj : ∀ u v : Fin 2, G.barDecorated.graph.Adj u v ↔ s(u, v) = s(0, 1) := fun u v ↦ by
    change (completeGraph (Fin 2)).Adj u v ↔ s(u, v) = s(0, 1)
    fin_cases u <;> fin_cases v <;> decide
  have hspan_calc : ∀ H : DecoratedGraph (Fin 2) 2 ℝ,
      (∀ u v : Fin 2, H.graph.Adj u v ↔ s(u, v) = s(0, 1)) → H.spanEdgeSum 1 =
        ∑ a : Fin 2, ∑ b : Fin 2, H.nodeWeight 0 a * H.nodeWeight 1 b * H.edgeWeight 0 1 a b :=
    fun H hAH ↦ by
      have hEH : H.graph.edgeFinset = {s(0, 1)} := by
        ext e; induction e using Sym2.ind with | _ u v =>
          rw [H.graph.mem_edgeFinset, H.graph.mem_edgeSet, hAH, Finset.mem_singleton]
      rw [H.spanEdgeSum_eq_sum 1]
      have hflt : (H.graph.edgeFinset.powerset.filter fun E' ↦
          E'.card = 1 ∧ ∀ u : Fin 2, ∃ e ∈ E', u ∈ e) = {{s(0, 1)}} := by
        ext E'; rw [hEH, Finset.mem_filter, Finset.mem_singleton, Finset.mem_powerset]
        refine ⟨fun ⟨hsub, hcard, _⟩ ↦ Finset.eq_of_subset_of_card_le hsub (by simp [hcard]), ?_⟩
        rintro rfl; refine ⟨Finset.Subset.refl _, Finset.card_singleton _, fun u ↦ ?_⟩
        fin_cases u <;> exact ⟨s(0, 1), Finset.mem_singleton_self _, by simp⟩
      rw [hflt, Finset.sum_singleton, ← Equiv.sum_comp fin2FunEquiv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Fin.prod_univ_two, Finset.prod_singleton]; simp [fin2FunEquiv, edgeFactor_mk]
  have hnw : ∀ u a : Fin 2, G.barDecorated.nodeWeight u a = 1 / 2 := fun u a ↦ by
    rw [barDecorated_nodeWeight, Fin.sum_univ_two]
    simp_rw [show ∀ j : Fin 2, G.nodeWeight u j = 1 from
      fun j ↦ properColoringDecorated_nw _ _ u j]; norm_num
  have hnw2 : ∀ u a : Fin 2, G.barDecorated.barDecorated.nodeWeight u a = 1 / 2 := fun u a ↦ by
    rw [barDecorated_nodeWeight, Fin.sum_univ_two, hnw u 0, hnw u 1, hnw u a]; norm_num
  have hew : ∀ a b : Fin 2, G.barDecorated.edgeWeight 0 1 a b = if a = b then -1 else 0 :=
    fun a b ↦ by
      rw [barDecorated_edgeWeight]
      change (properColoringDecorated (completeGraph (Fin 2)) 2).edgeWeight 0 1 a b - 1 = _
      rw [properColoringDecorated_ew]; split_ifs <;> norm_num
  have hew2 : ∀ a b : Fin 2,
      G.barDecorated.barDecorated.edgeWeight 0 1 a b = if a = b then -2 else -1 := fun a b ↦ by
    rw [barDecorated_edgeWeight, hew a b]; split_ifs <;> norm_num
  have hLHS : (∑ᶠ c ∈ DecoratedGraphClass.edgeSpanClassSet 2 ℝ 1,
      doubleBar c * (c.indCount G.barDecorated : ℝ)) = -3 / 2 := by
    rw [finsum_edgeSpan_one_fin2 G.barDecorated hAdj doubleBar]
    change (G.barDecorated.comapEquiv (Fintype.equivFin (Fin 2)).symm).barDecorated.spanEdgeSum 1 =
      -3 / 2
    rw [(barDecorated_iso (G.barDecorated.comapEquivIso
        (Fintype.equivFin (Fin 2)).symm)).spanEdgeSum_eq 1,
      hspan_calc G.barDecorated.barDecorated hAdj]
    simp_rw [hnw2, hew2, Fin.sum_univ_two]; norm_num
  have hRHS : G.typeIIBarPoly.coeff 1 = -1 / 2 := by
    rw [coeff_typeIIBarPoly hG_sum 1, finsum_edgeSpan_one_fin2 G.barDecorated hAdj
        (fun c ↦ c.spanEdgeSum 1), DecoratedGraphClass.spanEdgeSum_toClass,
      hspan_calc G.barDecorated hAdj]; simp_rw [hnw, hew, Fin.sum_univ_two]; norm_num
  rw [hLHS, hRHS]; norm_num
end SpanningPowerSeries
end DecoratedGraph

/-! ### Universal Type II root-sum coefficients $\beta_{c,k}$ and disconnected vanishing -/

namespace DecoratedGraphClass

/-- Universal real coefficient $\beta_{c,k}$ of a $K$-colored decorated graph class $c$ in the
$k$-th reciprocal root power sum of the Type II interpolating partition polynomial. -/
noncomputable def typeIIRootBeta (K k : ℕ) (c : DecoratedGraphClass K ℝ) : ℝ := by
  classical
  exact if k = 0 then 0 else if c ∈ leVertClassSet K ℝ (2 * k) then
    ∑ m ∈ girardWeightSet k, girardCoeff k m * spanningTupleWeight (S := ℝ)
      (fun (ℓ : Fin (Fintype.card (Σ i : Fin k, Fin (m i)))) d ↦
        let idx := (Fintype.equivFin (Σ i : Fin k, Fin (m i))).symm ℓ
        if d ∈ edgeSpanClassSet K ℝ (idx.1.1 + 1) ∧
            d.AllNodes (fun a ↦ ∑ j : Fin K, a j = 1) then
          d.spanEdgeSum (idx.1.1 + 1) else 0) c
  else 0

lemma typeIIRootBeta_def (K k : ℕ) (c : DecoratedGraphClass K ℝ) :
    typeIIRootBeta K k c = by
      classical
      exact if k = 0 then 0 else if c ∈ leVertClassSet K ℝ (2 * k) then
        ∑ m ∈ girardWeightSet k, girardCoeff k m * spanningTupleWeight (S := ℝ)
          (fun (ℓ : Fin (Fintype.card (Σ i : Fin k, Fin (m i)))) d ↦
            let idx := (Fintype.equivFin (Σ i : Fin k, Fin (m i))).symm ℓ
            if d ∈ edgeSpanClassSet K ℝ (idx.1.1 + 1) ∧
                d.AllNodes (fun a ↦ ∑ j : Fin K, a j = 1) then
              d.spanEdgeSum (idx.1.1 + 1) else 0) c
      else 0 := rfl

@[simp, grind =] lemma typeIIRootBeta_zero_left (K : ℕ) (c : DecoratedGraphClass K ℝ) :
    typeIIRootBeta K 0 c = 0 := by rw [typeIIRootBeta_def]; simp

lemma typeIIRootBeta_eq_zero_of_gt {K k : ℕ} {c : DecoratedGraphClass K ℝ}
    (hgt : 2 * k < c.cardVerts) : typeIIRootBeta K k c = 0 := by
  rw [typeIIRootBeta_def]; classical
  have hnot : c ∉ leVertClassSet K ℝ (2 * k) := by rw [mem_leVertClassSet_iff]; omega
  simp only [hnot, ↓reduceIte, ite_self]

lemma typeIIRootBeta_eq_zero_of_cardVerts_zero {K k : ℕ} {c : DecoratedGraphClass K ℝ}
    (hc : c.cardVerts = 0) : typeIIRootBeta K k c = 0 := by
  rw [typeIIRootBeta_def]; classical
  split_ifs with hk0
  · rfl
  · refine Finset.sum_eq_zero fun m hm ↦ ?_; rw [mem_girardWeightSet_iff] at hm
    have hex_i : ∃ i : Fin k, 1 ≤ m i := by
      by_contra! hall
      have h0 : ∑ i : Fin k, (i.1 + 1) * m i = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [Nat.lt_one_iff.mp (hall i)]
      omega
    obtain ⟨i₀, hi₀⟩ := hex_i
    rw [spanningTupleWeight_eq_zero_of_cardVerts_zero
      (Fintype.card_pos_iff.mpr ⟨⟨i₀, ⟨0, hi₀⟩⟩⟩) _ hc, mul_zero]
    intro ℓ d hd0; dsimp only; split_ifs with hcond
    · have h2 := two_le_cardVerts_of_isSpannedByEdges (Nat.succ_pos _)
        (mem_edgeSpanClassSet_iff.mp hcond.1); omega
    · rfl
  · rfl

/-- `typeIIRootBeta K k c` vanishes unless every vertex of $c$ has node weights summing to $1$. -/
theorem typeIIRootBeta_eq_zero_of_not_allNodes {K k : ℕ} {c : DecoratedGraphClass K ℝ}
    (hnot : ¬ c.AllNodes (fun a ↦ ∑ j : Fin K, a j = 1)) : typeIIRootBeta K k c = 0 := by
  rw [typeIIRootBeta_def]; classical
  split_ifs with hk0 hc2k
  · rfl
  · refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hzero : spanningTupleWeight (S := ℝ)
        (fun (ℓ : Fin (Fintype.card (Σ i : Fin k, Fin (m i)))) d ↦
          let idx := (Fintype.equivFin (Σ i : Fin k, Fin (m i))).symm ℓ
          if d ∈ edgeSpanClassSet K ℝ (idx.1.1 + 1) ∧
              d.AllNodes (fun a ↦ ∑ j : Fin K, a j = 1) then
            d.spanEdgeSum (idx.1.1 + 1) else 0) c = 0 := by
      by_contra hne
      exact hnot (allNodes_of_spanningTupleWeight_ne_zero (fun ℓ d hfd ↦ by
        dsimp only at hfd; split_ifs at hfd with hcond
        · exact hcond.2
        · exact False.elim (hfd rfl)) hne)
    rw [hzero, mul_zero]
  · rfl

end DecoratedGraphClass

namespace DecoratedGraph

private lemma finset_sum_finsum_mem_mul_indCount {V α : Type*} [Fintype V] {K : ℕ}
    (s : Finset α) (H : DecoratedGraph V K ℝ) (P : Set (DecoratedGraphClass K ℝ))
    (Φ : α → DecoratedGraphClass K ℝ → ℝ) :
    (∑ a ∈ s, ∑ᶠ c ∈ P, Φ a c * (c.indCount H : ℝ)) =
      ∑ᶠ c ∈ P, (∑ a ∈ s, Φ a c) * (c.indCount H : ℝ) := by
  simp_rw [DecoratedGraphClass.finsum_mem_mul_indCount_eq_sum H P]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun U _ ↦ by
    by_cases hU : (H.induce (U : Set V)).toClass ∈ P <;> simp [Set.indicator, hU]

private lemma ofReal_finsum_mem_mul_indCount {V : Type*} [Fintype V] {K : ℕ}
    (H : DecoratedGraph V K ℝ) (P : Set (DecoratedGraphClass K ℝ))
    (Φ : DecoratedGraphClass K ℝ → ℝ) :
    ((∑ᶠ c ∈ P, Φ c * (c.indCount H : ℝ) : ℝ) : ℂ) =
      ∑ᶠ c ∈ P, (Φ c : ℂ) * (c.indCount H : ℂ) := by
  rw [DecoratedGraphClass.finsum_mem_mul_indCount_eq_sum H P,
    DecoratedGraphClass.finsum_mem_mul_indCount_eq_sum H P, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun U _ ↦ by
    by_cases hU : (H.induce (U : Set V)).toClass ∈ P <;> simp [Set.indicator, hU]

/-- Universal decorated induced-subgraph expansion of the $k$-th reciprocal root power sum of
`typeIIPartitionPoly G` for $k \ge 1$ over graph classes on at most $2k$ vertices. -/
theorem realRecipRootSum_typeIIPartitionPoly_eq_finsum {V : Type*} [Fintype V] {K : ℕ}
    (G : DecoratedGraph V K ℝ) (hG : ∀ u : V, (∑ j : Fin K, G.nodeWeight u j) ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) :
    realRecipRootSum G.typeIIPartitionPoly k =
      ∑ᶠ c ∈ DecoratedGraphClass.leVertClassSet K ℝ (2 * k),
        DecoratedGraphClass.typeIIRootBeta K k c * (c.indCount G.barDecorated : ℝ) := by
  classical
  have hk0 : k ≠ 0 := by omega
  have hL : G.typeIINodeTotal ≠ 0 := (G.typeIINodeTotal_ne_zero_iff).mpr hG
  rw [← realRecipRootSum_typeIIBarPoly_eq hL k,
    realRecipRootSum_eq_girard (eval_zero_typeIIBarPoly_eq_one hL) hk]
  let fn (r : ℕ) (d : DecoratedGraphClass K ℝ) : ℝ :=
    if d ∈ DecoratedGraphClass.edgeSpanClassSet K ℝ r ∧
        d.AllNodes (fun a ↦ ∑ j : Fin K, a j = 1) then d.spanEdgeSum r else 0
  have hterm : ∀ m ∈ girardWeightSet k,
      girardCoeff k m * ∏ i : Fin k, G.typeIIBarPoly.coeff (i.1 + 1) ^ m i =
        ∑ᶠ c ∈ DecoratedGraphClass.leVertClassSet K ℝ (2 * k),
          (girardCoeff k m * DecoratedGraphClass.spanningTupleWeight (S := ℝ)
            (fun ℓ ↦ fn (((Fintype.equivFin (Σ i : Fin k, Fin (m i))).symm ℓ).1.1 + 1)) c) *
            (c.indCount G.barDecorated : ℝ) := by
    intro m hm; have hm_sum : ∑ i : Fin k, (i.1 + 1) * m i = k := mem_girardWeightSet_iff.mp hm
    let fs : Fin (Fintype.card (Σ i : Fin k, Fin (m i))) → DecoratedGraphClass K ℝ → ℝ :=
      fun ℓ ↦ fn (((Fintype.equivFin (Σ i : Fin k, Fin (m i))).symm ℓ).1.1 + 1)
    have hcoeff_fs : ∀ r : ℕ, G.typeIIBarPoly.coeff r =
        ∑ᶠ d : DecoratedGraphClass K ℝ, fn r d * (d.indCount G.barDecorated : ℝ) := fun r ↦ by
      rw [coeff_typeIIBarPoly hG r, DecoratedGraphClass.finsum_mem_mul_indCount_eq_sum,
        DecoratedGraphClass.finsum_mul_indCount_eq_sum]
      refine Finset.sum_congr rfl fun U _ ↦ ?_
      have hall : (G.barDecorated.induce (U : Set V)).toClass.AllNodes
          (fun a ↦ ∑ j : Fin K, a j = 1) :=
        DecoratedGraphClass.allNodes_toClass_iff.mpr
          fun u ↦ sum_barDecorated_nodeWeight_eq_one hG u.1
      by_cases hed : (G.barDecorated.induce (U : Set V)).toClass ∈
          DecoratedGraphClass.edgeSpanClassSet K ℝ r
      · simp only [Set.indicator_of_mem hed, fn, hed, hall, and_self, ↓reduceIte]
      · simp only [Set.indicator_of_notMem hed, fn, hed, false_and, ↓reduceIte]
    have hprod_eq : (∏ i : Fin k, G.typeIIBarPoly.coeff (i.1 + 1) ^ m i) =
        ∏ ℓ : Fin (Fintype.card (Σ i : Fin k, Fin (m i))),
          ∑ᶠ d : DecoratedGraphClass K ℝ, fs ℓ d * (d.indCount G.barDecorated : ℝ) := by
      rw [Equiv.prod_comp (Fintype.equivFin (Σ i : Fin k, Fin (m i))).symm
          (fun p ↦ ∑ᶠ d : DecoratedGraphClass K ℝ,
            fn (p.1.1 + 1) d * (d.indCount G.barDecorated : ℝ)), Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp only; rw [Finset.prod_const, Finset.card_fin, hcoeff_fs (i.1 + 1)]
    have hb_sum : (∑ ℓ : Fin (Fintype.card (Σ i : Fin k, Fin (m i))),
        2 * (((Fintype.equivFin (Σ i : Fin k, Fin (m i))).symm ℓ).1.1 + 1)) = 2 * k := by
      rw [Equiv.sum_comp (Fintype.equivFin (Σ i : Fin k, Fin (m i))).symm
          (fun p ↦ 2 * (p.1.1 + 1)), Fintype.sum_sigma]
      simp_rw [Finset.sum_const, Finset.card_fin, smul_eq_mul]
      rw [show (∑ x : Fin k, m x * (2 * (x.1 + 1))) = 2 * ∑ x : Fin k, (x.1 + 1) * m x by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring, hm_sum]
    have hlin := DecoratedGraphClass.prod_finsum_mul_indCount_eq_finsum (fs := fs)
      (b := fun ℓ ↦ 2 * (((Fintype.equivFin (Σ i : Fin k, Fin (m i))).symm ℓ).1.1 + 1))
      (fun ℓ d hgt ↦ by
        dsimp only [fs, fn]; split_ifs with hcond
        · have hle := DecoratedGraphClass.cardVerts_le_two_mul_of_isSpannedByEdges
            (DecoratedGraphClass.mem_edgeSpanClassSet_iff.mp hcond.1); omega
        · rfl) G.barDecorated
    rw [hb_sum] at hlin
    rw [hprod_eq, hlin, ← DecoratedGraphClass.finsum_mem_mul_indCount_const_mul]
  rw [Finset.sum_congr rfl hterm, finset_sum_finsum_mem_mul_indCount]
  refine finsum_mem_congr rfl fun c hc ↦ ?_
  rw [DecoratedGraphClass.typeIIRootBeta_def]; simp only [hk0, hc, ↓reduceIte]; rfl

end DecoratedGraph

namespace DecoratedGraphClass

/-- **Vanishing of disconnected Type II coefficients**: for every $K, k \in \mathbb{N}$ and every
disconnected $K$-colored decorated graph class $c$, `typeIIRootBeta K k c = 0`. -/
theorem typeIIRootBeta_eq_zero_of_not_isConnected (K k : ℕ) {c : DecoratedGraphClass K ℝ}
    (hnc : ¬ c.IsConnected) : typeIIRootBeta K k c = 0 := by
  rcases k.eq_zero_or_pos with rfl | hk
  · exact typeIIRootBeta_zero_left K c
  · suffices hmain : ∀ r : ℕ, ∀ d : DecoratedGraphClass K ℝ,
        d.cardVerts = r → ¬ d.IsConnected → typeIIRootBeta K k d = 0 from
      hmain c.cardVerts c rfl hnc
    intro r; induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro d hdr hd_nc; rcases r.eq_zero_or_pos with rfl | hr
      · exact typeIIRootBeta_eq_zero_of_cardVerts_zero hdr
      · by_cases hgt : 2 * k < r
        · exact typeIIRootBeta_eq_zero_of_gt (hdr ▸ hgt)
        · by_cases hall : d.AllNodes (fun a ↦ ∑ j : Fin K, a j = 1)
          · push Not at hgt; obtain ⟨n, H₀, rfl⟩ := exists_rep d
            simp only [cardVerts_toClass, Fintype.card_fin] at hdr; subst hdr
            have hH₀_nc : ¬ H₀.graph.Connected := fun hc ↦ hd_nc (isConnected_toClass_iff.mpr hc)
            have : Nonempty (Fin n) := ⟨⟨0, hr⟩⟩
            obtain ⟨n₁, n₂, H₁, H₂, _, _, hlt₁, hlt₂, ⟨eIso⟩⟩ :=
              H₀.exists_fin_sum_iso_of_not_connected hH₀_nc
            rw [Fintype.card_fin] at hlt₁ hlt₂
            have hH₀_all := allNodes_toClass_iff.mp hall
            have hH₁_all : ∀ u : Fin n₁, (∑ j : Fin K, H₁.nodeWeight u j) = 1 := fun u ↦ by
              rw [← DecoratedGraph.sum_nodeWeight_inl H₁ H₂ u, ← eIso.nodeWeight_apply (.inl u)]
              exact hH₀_all _
            have hH₂_all : ∀ v : Fin n₂, (∑ j : Fin K, H₂.nodeWeight v j) = 1 := fun v ↦ by
              rw [← DecoratedGraph.sum_nodeWeight_inr H₁ H₂ v, ← eIso.nodeWeight_apply (.inr v)]
              exact hH₀_all _
            let H₀' := H₀.unbarDecorated; let H₁' := H₁.unbarDecorated; let H₂' := H₂.unbarDecorated
            have hH₀'_ne : ∀ u : Fin n, (∑ j : Fin K, H₀'.nodeWeight u j) ≠ 0 :=
              fun u ↦ by simp [H₀', hH₀_all u]
            have hH₁'_ne : ∀ u : Fin n₁, (∑ j : Fin K, H₁'.nodeWeight u j) ≠ 0 :=
              fun u ↦ by simp [H₁', hH₁_all u]
            have hH₂'_ne : ∀ v : Fin n₂, (∑ j : Fin K, H₂'.nodeWeight v j) ≠ 0 :=
              fun v ↦ by simp [H₂', hH₂_all v]
            set P := leVertClassSet K ℝ (2 * k); set Q := leVertConnClassSet K ℝ (2 * k)
            set β := typeIIRootBeta K k
            have hQP : Q ⊆ P := leVertConnClassSet_subset_leVertClassSet K ℝ (2 * k)
            have hQ_conn : ∀ x ∈ Q, x.IsConnected := fun _ hx ↦ (mem_leVertConnClassSet_iff.mp hx).2
            have hshrink : ∀ {m : ℕ} (Hm : DecoratedGraph (Fin m) K ℝ), m < n →
                (∑ᶠ x ∈ P, β x * (x.indCount Hm : ℝ)) =
                  ∑ᶠ x ∈ Q, β x * (x.indCount Hm : ℝ) := fun {m} Hm hmn ↦ by
              refine finsum_mem_mul_indCount_subset_of_vanish Hm hQP fun x hx ↦ ?_
              by_cases hcard : m < x.cardVerts
              · simp [indCount_eq_zero_of_card_gt (H := Hm) (by simpa using hcard)]
              · have hx_nc : ¬ x.IsConnected := fun hxc ↦
                  hx.2 (mem_leVertConnClassSet_iff.mpr ⟨mem_leVertClassSet_iff.mp hx.1, hxc⟩)
                rw [ih x.cardVerts (by omega) x rfl hx_nc, zero_mul]
            have heIso' : (H₁'.sum H₂').Iso H₀' :=
              (DecoratedGraph.unbarDecorated_sum H₁ H₂).symm.trans
                (DecoratedGraph.unbarDecorated_iso eIso)
            have hsum_roots : realRecipRootSum H₀'.typeIIPartitionPoly k =
                ∑ᶠ x ∈ Q, β x * (x.indCount H₀ : ℝ) := by
              rw [← DecoratedGraph.typeIIPartitionPoly_iso heIso',
                DecoratedGraph.realRecipRootSum_typeIIPartitionPoly_sum
                  ((H₁'.typeIINodeTotal_ne_zero_iff).mpr hH₁'_ne)
                  ((H₂'.typeIINodeTotal_ne_zero_iff).mpr hH₂'_ne) k,
                DecoratedGraph.realRecipRootSum_typeIIPartitionPoly_eq_finsum H₁' hH₁'_ne hk,
                DecoratedGraph.realRecipRootSum_typeIIPartitionPoly_eq_finsum H₂' hH₂'_ne hk,
                DecoratedGraph.barDecorated_unbarDecorated_eq hH₁_all,
                DecoratedGraph.barDecorated_unbarDecorated_eq hH₂_all,
                hshrink H₁ hlt₁, hshrink H₂ hlt₂,
                ← finsum_mem_mul_indCount_sum_of_isConnected hQ_conn H₁ H₂ β]
              exact finsum_mem_congr rfl fun x _ ↦ by rw [indCount_congr_right x eIso]
            let c₀ := H₀.toClass
            have hc₀P : c₀ ∈ P := by simpa [P, c₀, mem_leVertClassSet_iff] using hgt
            have hQ_sub : Q ⊆ P \ {c₀} := fun x hx ↦ ⟨hQP hx, fun hEq ↦ by
              have hconn := (mem_leVertConnClassSet_iff.mp hx).2
              rw [Set.mem_singleton_iff.mp hEq] at hconn; exact hd_nc hconn⟩
            have hexp₀ : realRecipRootSum H₀'.typeIIPartitionPoly k =
                (∑ᶠ x ∈ Q, β x * (x.indCount H₀ : ℝ)) + β c₀ := by
              rw [DecoratedGraph.realRecipRootSum_typeIIPartitionPoly_eq_finsum H₀' hH₀'_ne hk,
                DecoratedGraph.barDecorated_unbarDecorated_eq hH₀_all,
                finsum_mem_mul_indCount_eq_sdiff_singleton_add H₀ hc₀P β,
                show c₀.indCount H₀ = 1 from toClass_indCount_self H₀, Nat.cast_one, mul_one]
              congr 1; refine finsum_mem_mul_indCount_subset_of_vanish H₀ hQ_sub fun x hx ↦ ?_
              have hx_nc : ¬ x.IsConnected := fun hxc ↦
                hx.2 (mem_leVertConnClassSet_iff.mpr ⟨mem_leVertClassSet_iff.mp hx.1.1, hxc⟩)
              rcases lt_trichotomy x.cardVerts n with hlt | heq | hgt_n
              · rw [ih x.cardVerts hlt x rfl hx_nc, zero_mul]
              · simp [indCount_eq_zero_of_card_eq_of_ne (H := H₀) (by simpa using heq) hx.1.2]
              · simp [indCount_eq_zero_of_card_gt (H := H₀) (by simpa using hgt_n)]
            linarith
          · exact typeIIRootBeta_eq_zero_of_not_allNodes hall

end DecoratedGraphClass

namespace DecoratedGraph

section ConnectedExpansion
variable {V : Type*} [Fintype V] {K : ℕ}

/-- **Connected induced-subgraph expansion of Type II reciprocal root power sums**: for $k \ge 1$,
the $k$-th reciprocal root power sum of `typeIIPartitionPoly G` expands over connected decorated
graph classes on at most $2k$ vertices. -/
theorem realRecipRootSum_typeIIPartitionPoly_eq_finsum_conn (G : DecoratedGraph V K ℝ)
    (hG : ∀ u : V, (∑ j : Fin K, G.nodeWeight u j) ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    realRecipRootSum G.typeIIPartitionPoly k =
      ∑ᶠ c ∈ DecoratedGraphClass.leVertConnClassSet K ℝ (2 * k),
        DecoratedGraphClass.typeIIRootBeta K k c * (c.indCount G.barDecorated : ℝ) := by
  rw [realRecipRootSum_typeIIPartitionPoly_eq_finsum G hG hk]
  refine DecoratedGraphClass.finsum_mem_mul_indCount_subset_of_vanish G.barDecorated
    (DecoratedGraphClass.leVertConnClassSet_subset_leVertClassSet K ℝ (2 * k)) fun c hc ↦ ?_
  have hnc : ¬ c.IsConnected := fun hconn ↦ hc.2 (DecoratedGraphClass.mem_leVertConnClassSet_iff.mpr
    ⟨DecoratedGraphClass.mem_leVertClassSet_iff.mp hc.1, hconn⟩)
  rw [DecoratedGraphClass.typeIIRootBeta_eq_zero_of_not_isConnected K k hnc, zero_mul]

/-- **Connected induced-subgraph expansion of Type II origin log-derivatives**: for $k \ge 1$, the
$k$-th derivative at $0$ of `polyAnalyticLog` of complexified `typeIIPartitionPoly G` equals
$-(k - 1)! \sum_{c \in \bar{\mathcal{G}}_{2k,\mathrm{conn}}} \beta_{c,k} \mathrm{Ind}(c, \bar{G})$.
-/
theorem iteratedDeriv_polyAnalyticLog_typeIIPartitionPoly_zero (G : DecoratedGraph V K ℝ)
    (hG : ∀ u : V, (∑ j : Fin K, G.nodeWeight u j) ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    iteratedDeriv k (polyAnalyticLog (G.typeIIPartitionPoly.map (algebraMap ℝ ℂ))) 0 =
      -((k - 1).factorial : ℂ) *
        ∑ᶠ c ∈ DecoratedGraphClass.leVertConnClassSet K ℝ (2 * k),
          (DecoratedGraphClass.typeIIRootBeta K k c : ℂ) * (c.indCount G.barDecorated : ℂ) := by
  have hL : G.typeIINodeTotal ≠ 0 := (G.typeIINodeTotal_ne_zero_iff).mpr hG
  have hp0 : (G.typeIIPartitionPoly.map (algebraMap ℝ ℂ)).eval 0 ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
      eval_zero_typeIIPartitionPoly]; exact Complex.ofReal_ne_zero.mpr hL
  rw [iteratedDeriv_polyAnalyticLog_zero hp0 hk, ← coe_realRecipRootSum (by simp [hL]) k,
    realRecipRootSum_typeIIPartitionPoly_eq_finsum_conn G hG hk, ofReal_finsum_mem_mul_indCount]

/-- **Connected induced-subgraph expansion of `realTruncLogTaylor` for `typeIIPartitionPoly`**:
when every vertex has nonzero total node weight, $T_m(Z(G(\cdot)), z)$ over $\mathbb{R}$ equals
$\log L(G)$ minus a sum over $1 \le k \le m$ of connected subgraph counts on at most $2k$ vertices.
-/
theorem realTruncLogTaylor_typeIIPartitionPoly_eq_sum_finsum_conn (G : DecoratedGraph V K ℝ)
    (hG : ∀ u : V, (∑ j : Fin K, G.nodeWeight u j) ≠ 0) (m : ℕ) (z : ℝ) :
    realTruncLogTaylor G.typeIIPartitionPoly m z =
      Real.log G.typeIINodeTotal - ∑ k ∈ Finset.Icc 1 m,
        (∑ᶠ c ∈ DecoratedGraphClass.leVertConnClassSet K ℝ (2 * k),
          DecoratedGraphClass.typeIIRootBeta K k c * (c.indCount G.barDecorated : ℝ)) /
          (k : ℝ) * z ^ k := by
  rw [realTruncLogTaylor_def, eval_zero_typeIIPartitionPoly]; congr 1
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [realRecipRootSum_typeIIPartitionPoly_eq_finsum_conn G hG (Finset.mem_Icc.mp hk).1]

/-- **Connected induced-subgraph expansion of `truncLogTaylor` for `typeIIPartitionPoly`**:
when every vertex has nonzero total node weight, $T_m(Z(G(\cdot)), z)$ over $\mathbb{C}$ equals
$\log L(G)$ minus a sum over $1 \le k \le m$ of connected subgraph counts on at most $2k$ vertices.
-/
theorem truncLogTaylor_typeIIPartitionPoly_eq_sum_finsum_conn (G : DecoratedGraph V K ℝ)
    (hG : ∀ u : V, (∑ j : Fin K, G.nodeWeight u j) ≠ 0) (m : ℕ) (z : ℂ) :
    truncLogTaylor (G.typeIIPartitionPoly.map (algebraMap ℝ ℂ)) m z =
      Complex.log (G.typeIINodeTotal : ℂ) - ∑ k ∈ Finset.Icc 1 m,
        (∑ᶠ c ∈ DecoratedGraphClass.leVertConnClassSet K ℝ (2 * k),
          (DecoratedGraphClass.typeIIRootBeta K k c : ℂ) * (c.indCount G.barDecorated : ℂ)) /
          (k : ℂ) * z ^ k := by
  have hL : G.typeIINodeTotal ≠ 0 := (G.typeIINodeTotal_ne_zero_iff).mpr hG
  have hev0 : (G.typeIIPartitionPoly.map (algebraMap ℝ ℂ)).eval 0 = (G.typeIINodeTotal : ℂ) := by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
      eval_zero_typeIIPartitionPoly]; rfl
  rw [truncLogTaylor_def, hev0]; congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← coe_realRecipRootSum (by simp [hL]) k,
    realRecipRootSum_typeIIPartitionPoly_eq_finsum_conn G hG (Finset.mem_Icc.mp hk).1,
    ofReal_finsum_mem_mul_indCount]

/-- **Connected induced-subgraph expansion of `realTruncLogTaylor` for `typeIIBarPoly`**. -/
theorem realTruncLogTaylor_typeIIBarPoly_eq_sum_finsum_conn (G : DecoratedGraph V K ℝ)
    (hG : ∀ u : V, (∑ j : Fin K, G.nodeWeight u j) ≠ 0) (m : ℕ) (z : ℝ) :
    realTruncLogTaylor G.typeIIBarPoly m z =
      -∑ k ∈ Finset.Icc 1 m,
        (∑ᶠ c ∈ DecoratedGraphClass.leVertConnClassSet K ℝ (2 * k),
          DecoratedGraphClass.typeIIRootBeta K k c * (c.indCount G.barDecorated : ℝ)) /
          (k : ℝ) * z ^ k := by
  have hL : G.typeIINodeTotal ≠ 0 := (G.typeIINodeTotal_ne_zero_iff).mpr hG
  rw [realTruncLogTaylor_of_eval_zero_eq_one (eval_zero_typeIIBarPoly_eq_one hL)]; congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [realRecipRootSum_typeIIBarPoly_eq hL k,
    realRecipRootSum_typeIIPartitionPoly_eq_finsum_conn G hG (Finset.mem_Icc.mp hk).1]

end ConnectedExpansion
end DecoratedGraph
end Papers.arxiv_2011_04915
