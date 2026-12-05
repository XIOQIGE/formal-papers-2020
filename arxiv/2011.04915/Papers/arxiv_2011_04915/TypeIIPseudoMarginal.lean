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

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2011_04915.TypeIIConnectedExpansion

import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Type II Pseudo-Marginals and Boundary Pseudo-Independence

Type II unconditional and conditional pseudo-marginals over $\mathbb{C}$ and $\mathbb{R}$ via
truncated log-Taylor polynomials of edge-pinned Type II interpolating partition polynomials,
invariance of node-weight normalization $L(G)$ under edge-pinning, connected induced-subgraph count
cancellation across metric boundary spheres $\partial B(S, R)$, exact Type II boundary
pseudo-independence for $2 m \le R$ (together with its $m = R / 2$ specialization), non-degenerate
instantiation on the $3$-vertex path graph $P_3$, and concrete counterexamples for mismatched
truncation orders and for $R = 1, m = 1$.

## Main declarations

* `DecoratedGraph.typeIINodeTotal_edgePin`, `DecoratedGraph.edgePin_edgePin_eq_union`
* `DecoratedGraph.typeIIPseudoMarginalComplex`, `DecoratedGraph.typeIICondPseudoMarginalComplex`,
  `DecoratedGraph.typeIIPseudoMarginal`, `DecoratedGraph.typeIICondPseudoMarginal`,
  `DecoratedGraph.coe_typeIIPseudoMarginal`, `DecoratedGraph.coe_typeIICondPseudoMarginal`
* `DecoratedGraph.indCount_barDecorated_edgePin_sub_eq`,
  `DecoratedGraph.typeIICondPseudoMarginalComplex_eq_typeIIPseudoMarginalComplex`,
  `DecoratedGraph.typeIICondPseudoMarginal_eq_typeIIPseudoMarginal`,
  `DecoratedGraph.typeIICondPseudoMarginal_eq_typeIIPseudoMarginal_div_two`
* `DecoratedGraph.typeIICondPseudoMarginal_ne_typeIIPseudoMarginal_mismatched_order`,
  `DecoratedGraph.typeIICondPseudoMarginal_ne_typeIIPseudoMarginal_radius_one_order_one`,
  `DecoratedGraph.typeIICondPseudoMarginal_pathGraph_three_eq`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2011.04915`):
* Section 2.3 (Pseudo-marginals) — `DecoratedGraph.typeIIPseudoMarginalComplex`,
  `DecoratedGraph.typeIICondPseudoMarginalComplex`,
  `DecoratedGraph.typeIICondPseudoMarginalComplex_eq_div_exp`,
  `DecoratedGraph.typeIIPseudoMarginal`, `DecoratedGraph.typeIICondPseudoMarginal`,
  `DecoratedGraph.typeIICondPseudoMarginal_eq_div_exp`
* `theorem:main-result` (Type II) and Section 5 Type II proof —
  `DecoratedGraph.indCount_barDecorated_edgePin_sub_eq`,
  `DecoratedGraph.typeIICondPseudoMarginalComplex_eq_typeIIPseudoMarginalComplex`,
  `DecoratedGraph.typeIICondPseudoMarginal_eq_typeIIPseudoMarginal`,
  `DecoratedGraph.typeIICondPseudoMarginal_eq_typeIIPseudoMarginal_div_two`,
  `DecoratedGraph.typeIICondPseudoMarginal_pathGraph_three_eq`
-/

@[expose] public section

namespace Papers.arxiv_2011_04915

open SimpleGraph
open scoped Polynomial

namespace DecoratedGraph

/-! ### Edge-pinning invariance and induced-subgraph restriction lemmas -/

section PinningInvariance
variable {V : Type*} {K : ℕ} {R : Type*}

/-- Edge-pinning leaves all node weight vectors unchanged and therefore preserves $L(G)$. -/
@[simp] theorem typeIINodeTotal_edgePin [Fintype V] [CommSemiring R] (G : DecoratedGraph V K R)
    (A : Set V) (α : A → Fin K) : (G.edgePin A α).typeIINodeTotal = G.typeIINodeTotal := rfl

/-- Iterated edge-pinning on consistent partial colorings equals edge-pinning on their union. -/
theorem edgePin_edgePin_eq_union [Zero R] (G : DecoratedGraph V K R) {S T : Set V}
    {σ : S → Fin K} {τ : T → Fin K} (hagree : ColoringsAgree σ τ) :
    (G.edgePin S σ).edgePin T τ = G.edgePin (S ∪ T) (unionColoring σ τ) :=
  G.edgePin_edgePin_of_agree hagree

private lemma edgePin_comm [Zero R] (G : DecoratedGraph V K R) (S : Set V) (σ : S → Fin K)
    (T : Set V) (τ : T → Fin K) :
    (G.edgePin S σ).edgePin T τ = (G.edgePin T τ).edgePin S σ := by
  classical
  refine DecoratedGraph.ext rfl rfl ?_; funext u v i j
  simp only [edgePin_edgeWeight]; split_ifs <;> rfl

private lemma induce_edgePin_of_disjoint [Zero R] (G : DecoratedGraph V K R) {U A : Set V}
    (h : Disjoint U A) (α : A → Fin K) : (G.edgePin A α).induce U = G.induce U := by
  classical
  refine DecoratedGraph.ext rfl rfl ?_; funext u v i j
  simp only [induce_edgeWeight, edgePin_edgeWeight]
  split_ifs with hcond
  · rfl
  · exact False.elim (hcond ⟨fun hA ↦ False.elim (Set.disjoint_left.mp h u.2 hA),
      fun hA ↦ False.elim (Set.disjoint_left.mp h v.2 hA)⟩)

private lemma barDecorated_induce_edgePin_of_disjoint (G : DecoratedGraph V K ℝ) {U A : Set V}
    (h : Disjoint U A) (α : A → Fin K) :
    (G.edgePin A α).barDecorated.induce U = G.barDecorated.induce U := by
  rw [← barDecorated_induce, ← barDecorated_induce, G.induce_edgePin_of_disjoint h α]

end PinningInvariance

/-! ### Type II unconditional and conditional pseudo-marginals over $\mathbb{C}$ and $\mathbb{R}$ -/

section PseudoMarginals
variable {V : Type*} {K : ℕ}

/-- Complex Type II pseudo-marginal $\nu(G, S, \sigma, z, m)$ over $z \in \mathbb{C}$, guarded to
equal $0$ when the node-weight normalization $L(G)$ vanishes. -/
noncomputable def typeIIPseudoMarginalComplex [Fintype V] (G : DecoratedGraph V K ℝ) (S : Set V)
    (σ : S → Fin K) (z : ℂ) (m : ℕ) : ℂ := by
  classical
  exact if G.typeIINodeTotal ≠ 0 then
    Complex.exp (truncLogTaylor (((G.edgePin S σ).typeIIPartitionPoly).map (algebraMap ℝ ℂ)) m z) /
      Complex.exp (truncLogTaylor (G.typeIIPartitionPoly.map (algebraMap ℝ ℂ)) m z)
  else 0

lemma typeIIPseudoMarginalComplex_def [Fintype V] (G : DecoratedGraph V K ℝ) (S : Set V)
    (σ : S → Fin K) (z : ℂ) (m : ℕ) :
    G.typeIIPseudoMarginalComplex S σ z m = by
      classical
      exact if G.typeIINodeTotal ≠ 0 then
        Complex.exp
            (truncLogTaylor (((G.edgePin S σ).typeIIPartitionPoly).map (algebraMap ℝ ℂ)) m z) /
          Complex.exp (truncLogTaylor (G.typeIIPartitionPoly.map (algebraMap ℝ ℂ)) m z)
      else 0 := rfl

lemma typeIIPseudoMarginalComplex_of_ne_zero [Fintype V] {G : DecoratedGraph V K ℝ}
    (hG : G.typeIINodeTotal ≠ 0) (S : Set V) (σ : S → Fin K) (z : ℂ) (m : ℕ) :
    G.typeIIPseudoMarginalComplex S σ z m =
      Complex.exp
          (truncLogTaylor (((G.edgePin S σ).typeIIPartitionPoly).map (algebraMap ℝ ℂ)) m z) /
        Complex.exp (truncLogTaylor (G.typeIIPartitionPoly.map (algebraMap ℝ ℂ)) m z) := by
  rw [typeIIPseudoMarginalComplex_def]
  classical
  simp only [ne_eq, hG, not_false_eq_true, ↓reduceIte]

lemma typeIIPseudoMarginalComplex_of_eq_zero [Fintype V] {G : DecoratedGraph V K ℝ}
    (hG : G.typeIINodeTotal = 0) (S : Set V) (σ : S → Fin K) (z : ℂ) (m : ℕ) :
    G.typeIIPseudoMarginalComplex S σ z m = 0 := by
  rw [typeIIPseudoMarginalComplex_def]
  classical
  simp only [ne_eq, hG, not_true_eq_false, ↓reduceIte]

/-- Whenever $L(G) \neq 0$, the complex Type II pseudo-marginal is nonvanishing for every
$z \in \mathbb{C}$ and $m \in \mathbb{N}$. -/
theorem typeIIPseudoMarginalComplex_ne_zero [Fintype V] {G : DecoratedGraph V K ℝ}
    (hG : G.typeIINodeTotal ≠ 0) (S : Set V) (σ : S → Fin K) (z : ℂ) (m : ℕ) :
    G.typeIIPseudoMarginalComplex S σ z m ≠ 0 := by
  rw [G.typeIIPseudoMarginalComplex_of_ne_zero hG]
  exact div_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

/-- Complex Type II conditional pseudo-marginal $\nu(G, S, \sigma, z, m \mid T, \tau)$. -/
noncomputable def typeIICondPseudoMarginalComplex [Fintype V] (G : DecoratedGraph V K ℝ)
    (S : Set V) (σ : S → Fin K) (T : Set V) (τ : T → Fin K) (z : ℂ) (m : ℕ) : ℂ :=
  G.typeIIPseudoMarginalComplex (S ∪ T) (unionColoring σ τ) z m /
    G.typeIIPseudoMarginalComplex T τ z m

lemma typeIICondPseudoMarginalComplex_def [Fintype V] (G : DecoratedGraph V K ℝ) (S : Set V)
    (σ : S → Fin K) (T : Set V) (τ : T → Fin K) (z : ℂ) (m : ℕ) :
    G.typeIICondPseudoMarginalComplex S σ T τ z m =
      G.typeIIPseudoMarginalComplex (S ∪ T) (unionColoring σ τ) z m /
        G.typeIIPseudoMarginalComplex T τ z m := rfl

/-- When $L(G) \neq 0$, the unpinned denominator $\exp(T_m(G, z))$ cancels out of the complex
Type II conditional pseudo-marginal. -/
theorem typeIICondPseudoMarginalComplex_eq_div_exp [Fintype V] {G : DecoratedGraph V K ℝ}
    (hG : G.typeIINodeTotal ≠ 0) (S : Set V) (σ : S → Fin K) (T : Set V) (τ : T → Fin K)
    (z : ℂ) (m : ℕ) :
    G.typeIICondPseudoMarginalComplex S σ T τ z m =
      Complex.exp (truncLogTaylor
          (((G.edgePin (S ∪ T) (unionColoring σ τ)).typeIIPartitionPoly).map (algebraMap ℝ ℂ))
          m z) /
        Complex.exp (truncLogTaylor
          (((G.edgePin T τ).typeIIPartitionPoly).map (algebraMap ℝ ℂ)) m z) := by
  rw [typeIICondPseudoMarginalComplex_def, G.typeIIPseudoMarginalComplex_of_ne_zero hG,
    G.typeIIPseudoMarginalComplex_of_ne_zero hG,
    div_div_div_cancel_right₀ (Complex.exp_ne_zero _)]

/-- Real Type II pseudo-marginal $\nu(G, S, \sigma, z, m)$ over $z \in \mathbb{R}$, guarded to
equal $0$ when the node-weight normalization $L(G)$ vanishes. -/
noncomputable def typeIIPseudoMarginal [Fintype V] (G : DecoratedGraph V K ℝ) (S : Set V)
    (σ : S → Fin K) (z : ℝ) (m : ℕ) : ℝ := by
  classical
  exact if G.typeIINodeTotal ≠ 0 then
    Real.exp (realTruncLogTaylor (G.edgePin S σ).typeIIPartitionPoly m z) /
      Real.exp (realTruncLogTaylor G.typeIIPartitionPoly m z)
  else 0

lemma typeIIPseudoMarginal_def [Fintype V] (G : DecoratedGraph V K ℝ) (S : Set V)
    (σ : S → Fin K) (z : ℝ) (m : ℕ) :
    G.typeIIPseudoMarginal S σ z m = by
      classical
      exact if G.typeIINodeTotal ≠ 0 then
        Real.exp (realTruncLogTaylor (G.edgePin S σ).typeIIPartitionPoly m z) /
          Real.exp (realTruncLogTaylor G.typeIIPartitionPoly m z)
      else 0 := rfl

lemma typeIIPseudoMarginal_of_ne_zero [Fintype V] {G : DecoratedGraph V K ℝ}
    (hG : G.typeIINodeTotal ≠ 0) (S : Set V) (σ : S → Fin K) (z : ℝ) (m : ℕ) :
    G.typeIIPseudoMarginal S σ z m =
      Real.exp (realTruncLogTaylor (G.edgePin S σ).typeIIPartitionPoly m z) /
        Real.exp (realTruncLogTaylor G.typeIIPartitionPoly m z) := by
  rw [typeIIPseudoMarginal_def]
  classical
  simp only [ne_eq, hG, not_false_eq_true, ↓reduceIte]

lemma typeIIPseudoMarginal_of_eq_zero [Fintype V] {G : DecoratedGraph V K ℝ}
    (hG : G.typeIINodeTotal = 0) (S : Set V) (σ : S → Fin K) (z : ℝ) (m : ℕ) :
    G.typeIIPseudoMarginal S σ z m = 0 := by
  rw [typeIIPseudoMarginal_def]
  classical
  simp only [ne_eq, hG, not_true_eq_false, ↓reduceIte]

/-- Whenever $L(G) \neq 0$, the real Type II pseudo-marginal is strictly positive for every
$z \in \mathbb{R}$ and $m \in \mathbb{N}$. -/
theorem typeIIPseudoMarginal_pos [Fintype V] {G : DecoratedGraph V K ℝ}
    (hG : G.typeIINodeTotal ≠ 0) (S : Set V) (σ : S → Fin K) (z : ℝ) (m : ℕ) :
    0 < G.typeIIPseudoMarginal S σ z m := by
  rw [G.typeIIPseudoMarginal_of_ne_zero hG]; exact div_pos (Real.exp_pos _) (Real.exp_pos _)

/-- Real Type II conditional pseudo-marginal $\nu(G, S, \sigma, z, m \mid T, \tau)$. -/
noncomputable def typeIICondPseudoMarginal [Fintype V] (G : DecoratedGraph V K ℝ) (S : Set V)
    (σ : S → Fin K) (T : Set V) (τ : T → Fin K) (z : ℝ) (m : ℕ) : ℝ :=
  G.typeIIPseudoMarginal (S ∪ T) (unionColoring σ τ) z m / G.typeIIPseudoMarginal T τ z m

lemma typeIICondPseudoMarginal_def [Fintype V] (G : DecoratedGraph V K ℝ) (S : Set V)
    (σ : S → Fin K) (T : Set V) (τ : T → Fin K) (z : ℝ) (m : ℕ) :
    G.typeIICondPseudoMarginal S σ T τ z m =
      G.typeIIPseudoMarginal (S ∪ T) (unionColoring σ τ) z m /
        G.typeIIPseudoMarginal T τ z m := rfl

/-- When $L(G) \neq 0$, the unpinned denominator $\exp(T_m(G, z))$ cancels out of the real
Type II conditional pseudo-marginal. -/
theorem typeIICondPseudoMarginal_eq_div_exp [Fintype V] {G : DecoratedGraph V K ℝ}
    (hG : G.typeIINodeTotal ≠ 0) (S : Set V) (σ : S → Fin K) (T : Set V) (τ : T → Fin K)
    (z : ℝ) (m : ℕ) :
    G.typeIICondPseudoMarginal S σ T τ z m =
      Real.exp (realTruncLogTaylor (G.edgePin (S ∪ T) (unionColoring σ τ)).typeIIPartitionPoly m z)
        / Real.exp (realTruncLogTaylor (G.edgePin T τ).typeIIPartitionPoly m z) := by
  rw [typeIICondPseudoMarginal_def, G.typeIIPseudoMarginal_of_ne_zero hG,
    G.typeIIPseudoMarginal_of_ne_zero hG, div_div_div_cancel_right₀ (Real.exp_ne_zero _)]

/-- When $L(G) > 0$, coercing the real Type II pseudo-marginal at $z \in \mathbb{R}$ to
$\mathbb{C}$ agrees with `typeIIPseudoMarginalComplex`. -/
theorem coe_typeIIPseudoMarginal [Fintype V] {G : DecoratedGraph V K ℝ}
    (hG : 0 < G.typeIINodeTotal) (S : Set V) (σ : S → Fin K) (z : ℝ) (m : ℕ) :
    ((G.typeIIPseudoMarginal S σ z m : ℝ) : ℂ) =
      G.typeIIPseudoMarginalComplex S σ (z : ℂ) m := by
  rw [G.typeIIPseudoMarginal_of_ne_zero hG.ne', G.typeIIPseudoMarginalComplex_of_ne_zero hG.ne']
  have hp_pin : 0 < ((G.edgePin S σ).typeIIPartitionPoly).eval 0 := by
    simpa [eval_zero_typeIIPartitionPoly, typeIINodeTotal_edgePin] using hG
  have hp_G : 0 < G.typeIIPartitionPoly.eval 0 := by simpa [eval_zero_typeIIPartitionPoly] using hG
  push_cast; rw [coe_realTruncLogTaylor hp_pin, coe_realTruncLogTaylor hp_G]

/-- When $L(G) > 0$, coercing the real Type II conditional pseudo-marginal at $z \in \mathbb{R}$
to $\mathbb{C}$ agrees with `typeIICondPseudoMarginalComplex`. -/
theorem coe_typeIICondPseudoMarginal [Fintype V] {G : DecoratedGraph V K ℝ}
    (hG : 0 < G.typeIINodeTotal) (S : Set V) (σ : S → Fin K) (T : Set V) (τ : T → Fin K)
    (z : ℝ) (m : ℕ) :
    ((G.typeIICondPseudoMarginal S σ T τ z m : ℝ) : ℂ) =
      G.typeIICondPseudoMarginalComplex S σ T τ (z : ℂ) m := by
  rw [typeIICondPseudoMarginal_def, typeIICondPseudoMarginalComplex_def, Complex.ofReal_div,
    G.coe_typeIIPseudoMarginal hG, G.coe_typeIIPseudoMarginal hG]

end PseudoMarginals

/-! ### Exact Type II boundary pseudo-independence across metric spheres -/

section BoundaryPseudoIndependence
variable {V : Type*} [Fintype V] {K : ℕ}

private lemma cast_indCount_eq_sum_ite (H : DecoratedGraph V K ℝ) (c : DecoratedGraphClass K ℝ)
    [DecidablePred fun U : Finset V ↦ (H.induce (U : Set V)).toClass = c] :
    (c.indCount H : ℝ) = ∑ U : Finset V, if (H.induce (U : Set V)).toClass = c then 1 else 0 := by
  rw [c.indCount_eq_card_filter H, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun U _ ↦ by split_ifs <;> simp

omit [Fintype V] in
private lemma connected_and_card_le_of_toClass_mem {G₀ : SimpleGraph V} {H : DecoratedGraph V K ℝ}
    {U : Finset V} {b R : ℕ} (hbR : b ≤ R) {c : DecoratedGraphClass K ℝ}
    (hc : c ∈ DecoratedGraphClass.leVertConnClassSet K ℝ b)
    (hU : (H.induce (U : Set V)).toClass = c) (hgr : H.graph = G₀) :
    (G₀.induce (U : Set V)).Connected ∧ U.card ≤ R := by
  obtain ⟨hcv, hcc⟩ := DecoratedGraphClass.mem_leVertConnClassSet_iff.mp hc
  have h1 := DecoratedGraphClass.isConnected_toClass_iff.mp (hU ▸ hcc)
  have h2 : (H.induce (U : Set V)).toClass.cardVerts ≤ b := hU ▸ hcv
  exact ⟨by rwa [induce_graph, hgr] at h1,
    (by simpa [DecoratedGraphClass.cardVerts_toClass] using h2 : U.card ≤ b).trans hbR⟩

/-- **Connected induced-count cancellation across $\partial B(S, R)$**: for $1 \le k$,
$2 k \le R$, $T = \partial B(S, R)$, and any connected decorated graph class $c$ on at most
$2 k$ vertices, pinning $(T, \tau)$ shifts the induced count of $c$ inside $\bar{G}_{S,\sigma}$
and inside $\bar{G}$ by the exact same amount:
$$\mathrm{Ind}(c, \bar{G}_{S \cup T, \sigma \cup \tau}) - \mathrm{Ind}(c, \bar{G}_{T,\tau})
  = \mathrm{Ind}(c, \bar{G}_{S,\sigma}) - \mathrm{Ind}(c, \bar{G}).$$ -/
theorem indCount_barDecorated_edgePin_sub_eq (G : DecoratedGraph V K ℝ) {k R : ℕ} (hk : 1 ≤ k)
    (hkR : 2 * k ≤ R) (S : Set V) (σ : S → Fin K) (τ : setMetricSphere G.graph S R → Fin K)
    {c : DecoratedGraphClass K ℝ}
    (hc : c ∈ DecoratedGraphClass.leVertConnClassSet K ℝ (2 * k)) :
    (c.indCount
          (G.edgePin (S ∪ setMetricSphere G.graph S R) (unionColoring σ τ)).barDecorated : ℝ) -
        (c.indCount (G.edgePin (setMetricSphere G.graph S R) τ).barDecorated : ℝ) =
      (c.indCount (G.edgePin S σ).barDecorated : ℝ) - (c.indCount G.barDecorated : ℝ) := by
  classical
  let T := setMetricSphere G.graph S R
  have hagree : ColoringsAgree σ τ :=
    coloringsAgree_of_disjoint (disjoint_setMetricSphere (by omega)) σ τ
  let HST := (G.edgePin (S ∪ T) (unionColoring σ τ)).barDecorated
  let HT := (G.edgePin T τ).barDecorated
  let HS := (G.edgePin S σ).barDecorated
  let H0 := G.barDecorated
  change (c.indCount HST : ℝ) - (c.indCount HT : ℝ) = (c.indCount HS : ℝ) - (c.indCount H0 : ℝ)
  rw [cast_indCount_eq_sum_ite HST c, cast_indCount_eq_sum_ite HT c,
    cast_indCount_eq_sum_ite HS c, cast_indCount_eq_sum_ite H0 c,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  have hcase : (G.graph.induce (U : Set V)).Connected ∧ U.card ≤ R →
      ((if (HST.induce (U : Set V)).toClass = c then (1 : ℝ) else 0) -
          if (HT.induce (U : Set V)).toClass = c then 1 else 0) =
        (if (HS.induce (U : Set V)).toClass = c then 1 else 0) -
          if (H0.induce (U : Set V)).toClass = c then 1 else 0 := by
    rintro ⟨hUconn, hUcard⟩
    rcases disjoint_of_connected_induce_le_radius hUconn hUcard with hdS | hdT
    · have h1 : HST.induce (U : Set V) = HT.induce (U : Set V) := by
        dsimp only [HST, HT]; rw [← G.edgePin_edgePin_eq_union hagree, G.edgePin_comm S σ T τ]
        exact (G.edgePin T τ).barDecorated_induce_edgePin_of_disjoint hdS σ
      rw [h1, G.barDecorated_induce_edgePin_of_disjoint hdS σ, sub_self, sub_self]
    · have h1 : HST.induce (U : Set V) = HS.induce (U : Set V) := by
        dsimp only [HST, HS]; rw [← G.edgePin_edgePin_eq_union hagree]
        exact (G.edgePin S σ).barDecorated_induce_edgePin_of_disjoint hdT τ
      rw [h1, G.barDecorated_induce_edgePin_of_disjoint hdT τ]
  by_cases hall : (HST.induce (U : Set V)).toClass ≠ c ∧ (HT.induce (U : Set V)).toClass ≠ c ∧
      (HS.induce (U : Set V)).toClass ≠ c ∧ (H0.induce (U : Set V)).toClass ≠ c
  · rcases hall with ⟨h1, h2, h3, h4⟩; simp [h1, h2, h3, h4]
  · simp only [ne_eq, not_and_or, not_not] at hall
    rcases hall with h1 | h2 | h3 | h4
    · exact hcase (connected_and_card_le_of_toClass_mem hkR hc h1 rfl)
    · exact hcase (connected_and_card_le_of_toClass_mem hkR hc h2 rfl)
    · exact hcase (connected_and_card_le_of_toClass_mem hkR hc h3 rfl)
    · exact hcase (connected_and_card_le_of_toClass_mem hkR hc h4 rfl)

private lemma finsum_mem_mul_indCount_sub {S₀ : Type*} [Ring S₀] (H₁ H₂ : DecoratedGraph V K ℝ)
    (Q : Set (DecoratedGraphClass K ℝ)) (β : DecoratedGraphClass K ℝ → S₀) :
    (∑ᶠ c ∈ Q, β c * (c.indCount H₁ : S₀)) - (∑ᶠ c ∈ Q, β c * (c.indCount H₂ : S₀)) =
      ∑ᶠ c ∈ Q, β c * ((c.indCount H₁ : S₀) - (c.indCount H₂ : S₀)) := by
  have hfin₁ := (DecoratedGraphClass.hasFiniteSupport_mul_indCount H₁ β).inter_of_right Q
  have hfin₂ := (DecoratedGraphClass.hasFiniteSupport_mul_indCount H₂ β).inter_of_right Q
  have hneg : -(∑ᶠ c ∈ Q, β c * (c.indCount H₂ : S₀)) =
      ∑ᶠ c ∈ Q, -(β c * (c.indCount H₂ : S₀)) := by
    rw [finsum_mem_def, finsum_mem_def, ← finsum_neg_distrib]
    exact finsum_congr fun c ↦ by by_cases hc : c ∈ Q <;> simp [Set.indicator, hc]
  rw [sub_eq_add_neg, hneg, ← finsum_mem_add_distrib' hfin₁ (by simpa using hfin₂)]
  exact finsum_mem_congr rfl fun c _ ↦ by rw [← sub_eq_add_neg, ← mul_sub]

private lemma truncLogTaylor_typeII_sub {G H₁ H₂ : DecoratedGraph V K ℝ}
    (hG : G.typeIINodeTotal ≠ 0) (hnw₁ : H₁.nodeWeight = G.nodeWeight)
    (hnw₂ : H₂.nodeWeight = G.nodeWeight) (m : ℕ) (z : ℂ) :
    truncLogTaylor (H₁.typeIIPartitionPoly.map (algebraMap ℝ ℂ)) m z -
        truncLogTaylor (H₂.typeIIPartitionPoly.map (algebraMap ℝ ℂ)) m z =
      -∑ k ∈ Finset.Icc 1 m,
        (∑ᶠ c ∈ DecoratedGraphClass.leVertConnClassSet K ℝ (2 * k),
          (DecoratedGraphClass.typeIIRootBeta K k c : ℂ) *
            ((c.indCount H₁.barDecorated : ℂ) - (c.indCount H₂.barDecorated : ℂ))) /
          (k : ℂ) * z ^ k := by
  have hGu := (G.typeIINodeTotal_ne_zero_iff).mp hG
  have hL₁ : H₁.typeIINodeTotal = G.typeIINodeTotal := by simp only [typeIINodeTotal_def, hnw₁]
  have hL₂ : H₂.typeIINodeTotal = G.typeIINodeTotal := by simp only [typeIINodeTotal_def, hnw₂]
  rw [truncLogTaylor_typeIIPartitionPoly_eq_sum_finsum_conn H₁ (by simpa [hnw₁] using hGu) m z,
    truncLogTaylor_typeIIPartitionPoly_eq_sum_finsum_conn H₂ (by simpa [hnw₂] using hGu) m z,
    hL₁, hL₂, sub_sub_sub_cancel_left, ← neg_sub, ← Finset.sum_sub_distrib]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun k _ ↦ by
    rw [← sub_mul, ← sub_div, finsum_mem_mul_indCount_sub])

private lemma realTruncLogTaylor_typeII_sub {G H₁ H₂ : DecoratedGraph V K ℝ}
    (hG : G.typeIINodeTotal ≠ 0) (hnw₁ : H₁.nodeWeight = G.nodeWeight)
    (hnw₂ : H₂.nodeWeight = G.nodeWeight) (m : ℕ) (z : ℝ) :
    realTruncLogTaylor H₁.typeIIPartitionPoly m z -
        realTruncLogTaylor H₂.typeIIPartitionPoly m z =
      -∑ k ∈ Finset.Icc 1 m,
        (∑ᶠ c ∈ DecoratedGraphClass.leVertConnClassSet K ℝ (2 * k),
          DecoratedGraphClass.typeIIRootBeta K k c *
            ((c.indCount H₁.barDecorated : ℝ) - (c.indCount H₂.barDecorated : ℝ))) /
          (k : ℝ) * z ^ k := by
  have hGu := (G.typeIINodeTotal_ne_zero_iff).mp hG
  have hL₁ : H₁.typeIINodeTotal = G.typeIINodeTotal := by simp only [typeIINodeTotal_def, hnw₁]
  have hL₂ : H₂.typeIINodeTotal = G.typeIINodeTotal := by simp only [typeIINodeTotal_def, hnw₂]
  rw [realTruncLogTaylor_typeIIPartitionPoly_eq_sum_finsum_conn H₁ (by simpa [hnw₁] using hGu) m z,
    realTruncLogTaylor_typeIIPartitionPoly_eq_sum_finsum_conn H₂ (by simpa [hnw₂] using hGu) m z,
    hL₁, hL₂, sub_sub_sub_cancel_left, ← neg_sub, ← Finset.sum_sub_distrib]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun k _ ↦ by
    rw [← sub_mul, ← sub_div, finsum_mem_mul_indCount_sub])

/-- **Type II boundary pseudo-independence over $\mathbb{C}$**: for any finite decorated graph $G$
with $L(G) \neq 0$, truncation order $m$ and radius $R$ satisfying $2 m \le R$, vertex subset
$S \subseteq V$, partial coloring $\sigma : S \to \mathrm{Fin}\,K$, boundary coloring
$\tau : \partial B(S, R) \to \mathrm{Fin}\,K$, and complex evaluation point $z \in \mathbb{C}$,
$$\nu(G, S, \sigma, z, m \mid \partial B(S, R), \tau) = \nu(G, S, \sigma, z, m).$$ -/
theorem typeIICondPseudoMarginalComplex_eq_typeIIPseudoMarginalComplex (G : DecoratedGraph V K ℝ)
    (hG : G.typeIINodeTotal ≠ 0) {m R : ℕ} (hm : 2 * m ≤ R) (S : Set V) (σ : S → Fin K)
    (τ : setMetricSphere G.graph S R → Fin K) (z : ℂ) :
    G.typeIICondPseudoMarginalComplex S σ (setMetricSphere G.graph S R) τ z m =
      G.typeIIPseudoMarginalComplex S σ z m := by
  rw [G.typeIICondPseudoMarginalComplex_eq_div_exp hG, G.typeIIPseudoMarginalComplex_of_ne_zero hG,
    ← Complex.exp_sub, ← Complex.exp_sub,
    truncLogTaylor_typeII_sub hG (edgePin_nodeWeight _ _ _) (edgePin_nodeWeight _ _ _),
    truncLogTaylor_typeII_sub hG (edgePin_nodeWeight _ _ _) rfl]
  refine congrArg Complex.exp (congrArg Neg.neg (Finset.sum_congr rfl fun k hk ↦ ?_))
  obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
  congr 2; refine finsum_mem_congr rfl fun c hc ↦ ?_; congr 1
  exact_mod_cast G.indCount_barDecorated_edgePin_sub_eq hk1 (by omega) S σ τ hc

/-- **Type II boundary pseudo-independence over $\mathbb{R}$**: for any finite decorated graph $G$
with $L(G) \neq 0$, truncation order $m$ and radius $R$ satisfying $2 m \le R$, vertex subset
$S \subseteq V$, partial coloring $\sigma : S \to \mathrm{Fin}\,K$, boundary coloring
$\tau : \partial B(S, R) \to \mathrm{Fin}\,K$, and real evaluation point $z \in \mathbb{R}$,
$$\nu(G, S, \sigma, z, m \mid \partial B(S, R), \tau) = \nu(G, S, \sigma, z, m).$$ -/
theorem typeIICondPseudoMarginal_eq_typeIIPseudoMarginal (G : DecoratedGraph V K ℝ)
    (hG : G.typeIINodeTotal ≠ 0) {m R : ℕ} (hm : 2 * m ≤ R) (S : Set V) (σ : S → Fin K)
    (τ : setMetricSphere G.graph S R → Fin K) (z : ℝ) :
    G.typeIICondPseudoMarginal S σ (setMetricSphere G.graph S R) τ z m =
      G.typeIIPseudoMarginal S σ z m := by
  rw [G.typeIICondPseudoMarginal_eq_div_exp hG, G.typeIIPseudoMarginal_of_ne_zero hG,
    ← Real.exp_sub, ← Real.exp_sub,
    realTruncLogTaylor_typeII_sub hG (edgePin_nodeWeight _ _ _) (edgePin_nodeWeight _ _ _),
    realTruncLogTaylor_typeII_sub hG (edgePin_nodeWeight _ _ _) rfl]
  refine congrArg Real.exp (congrArg Neg.neg (Finset.sum_congr rfl fun k hk ↦ ?_))
  obtain ⟨hk1, hkm⟩ := Finset.mem_Icc.mp hk
  congr 2; refine finsum_mem_congr rfl fun c hc ↦ ?_; congr 1
  exact G.indCount_barDecorated_edgePin_sub_eq hk1 (by omega) S σ τ hc

/-- Specialization of real Type II boundary pseudo-independence to truncation order $m = R / 2$
for arbitrary $R \in \mathbb{N}$. -/
theorem typeIICondPseudoMarginal_eq_typeIIPseudoMarginal_div_two (G : DecoratedGraph V K ℝ)
    (hG : G.typeIINodeTotal ≠ 0) (R : ℕ) (S : Set V) (σ : S → Fin K)
    (τ : setMetricSphere G.graph S R → Fin K) (z : ℝ) :
    G.typeIICondPseudoMarginal S σ (setMetricSphere G.graph S R) τ z (R / 2) =
      G.typeIIPseudoMarginal S σ z (R / 2) :=
  G.typeIICondPseudoMarginal_eq_typeIIPseudoMarginal hG (Nat.mul_div_le R 2) S σ τ z

end BoundaryPseudoIndependence

/-! ### Discrepancy, sharpness, and non-vacuity witnesses -/

section Witnesses

private def fin2FunEquiv : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) where
  toFun p i := if i = 0 then p.1 else p.2; invFun φ := (φ 0, φ 1)
  left_inv := fun ⟨_, _⟩ ↦ rfl; right_inv φ := funext fun i ↦ by fin_cases i <;> rfl

private lemma partitionFun_properColoringDecorated_fin_pos {n : ℕ} (G : SimpleGraph (Fin n)) :
    0 < (properColoringDecorated G n).partitionFun := by
  rw [partitionFun_properColoringDecorated]
  exact Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨SimpleGraph.Coloring.mk id fun hadj ↦ hadj.ne⟩)

private lemma realTruncLogTaylor_C_four_mul_one {c : ℝ} (hc : c ≠ 0) (m : ℕ) :
    realTruncLogTaylor (Polynomial.C 4 * (1 + Polynomial.C c * Polynomial.X)) m 1 =
      Real.log 4 - ∑ k ∈ Finset.Icc 1 m, (-c) ^ k / (k : ℝ) := by
  have hev : (Polynomial.C 4 * (1 + Polynomial.C c * Polynomial.X)).eval 0 = 4 := by simp
  rw [realTruncLogTaylor_def, hev]
  refine congrArg (Real.log 4 - ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [one_pow, mul_one, realRecipRootSum_C_mul (by norm_num)]
  have hcC : (-c : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hc)
  have hmap : (1 + Polynomial.C c * Polynomial.X : ℝ[X]).map (algebraMap ℝ ℂ) =
      1 - Polynomial.C (-c : ℂ) * Polynomial.X := by
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, Complex.coe_algebraMap, Polynomial.C_neg]; ring
  rw [realRecipRootSum_def, hmap, recipRootSum_one_sub_C_mul_X hcC,
    ← show (((-c : ℝ) ^ k : ℝ) : ℂ) = (-c : ℂ) ^ k by push_cast; rfl, Complex.ofReal_re]

private lemma typeIIPartitionPoly_fin2_complete (H : DecoratedGraph (Fin 2) 2 ℝ)
    (hgr : H.graph = SimpleGraph.completeGraph (Fin 2))
    (hnw : ∀ u i : Fin 2, H.nodeWeight u i = 1) :
    H.typeIIPartitionPoly =
      Polynomial.C 4 * (1 + Polynomial.C (((H.edgeWeight 0 1 0 0 - 1) +
        (H.edgeWeight 0 1 0 1 - 1) + (H.edgeWeight 0 1 1 0 - 1) +
        (H.edgeWeight 0 1 1 1 - 1)) / 4) * Polynomial.X) := by
  classical
  have hE : H.graph.edgeFinset = {s(0, 1)} := by
    ext e; induction e using Sym2.ind with | _ u v =>
      rw [H.graph.mem_edgeFinset, H.graph.mem_edgeSet, hgr]; fin_cases u <;> fin_cases v <;> decide
  rw [H.typeIIPartitionPoly_eq_sum]
  simp_rw [hE, Finset.prod_singleton, show ∀ φ : Fin 2 → Fin 2,
    (∏ u : Fin 2, H.nodeWeight u (φ u)) = 1 from fun φ ↦ Finset.prod_eq_one fun u _ ↦ hnw u (φ u),
    Polynomial.C_1, one_mul]
  rw [← Equiv.sum_comp fin2FunEquiv, Fintype.sum_prod_type]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Fin.sum_univ_two, fin2FunEquiv, Equiv.coe_fn_mk, ↓reduceIte, h10, edgeFactor_mk]
  refine Polynomial.funext fun x ↦ ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_C,
    Polynomial.eval_X]; ring

private lemma k2_edgePin_poly_of_ew {H : DecoratedGraph (Fin 2) 2 ℝ}
    (hgr : H.graph = SimpleGraph.completeGraph (Fin 2))
    (hnw : ∀ u i : Fin 2, H.nodeWeight u i = 1)
    (hew : ∀ a b : Fin 2, H.edgeWeight 0 1 a b = if a = 0 ∧ b = 1 then 1 else 0) :
    H.typeIIPartitionPoly = Polynomial.C 4 * (1 + Polynomial.C (-3 / 4) * Polynomial.X) := by
  rw [typeIIPartitionPoly_fin2_complete H hgr hnw, hew 0 0, hew 0 1, hew 1 0, hew 1 1]; norm_num

private lemma k2_properColoring_typeIINodeTotal_ne_zero :
    (properColoringDecorated (SimpleGraph.completeGraph (Fin 2)) 2).typeIINodeTotal ≠ 0 := by
  rw [typeIINodeTotal_def, Fin.prod_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  change ((1 + 1) * (1 + 1) : ℝ) ≠ 0; norm_num

private lemma k2_properColoring_polys :
    let G := properColoringDecorated (SimpleGraph.completeGraph (Fin 2)) 2
    let S : Set (Fin 2) := {0}; let σ : S → Fin 2 := fun _ ↦ 0
    G.typeIIPartitionPoly = Polynomial.C 4 * (1 + Polynomial.C (-1 / 2) * Polynomial.X) ∧
      (G.edgePin S σ).typeIIPartitionPoly =
        Polynomial.C 4 * (1 + Polynomial.C (-3 / 4) * Polynomial.X) := by
  intro G S σ; refine ⟨?_, k2_edgePin_poly_of_ew rfl (fun _ _ ↦ rfl) fun a b ↦ ?_⟩
  · rw [typeIIPartitionPoly_fin2_complete G rfl (fun _ _ ↦ rfl)]
    change Polynomial.C 4 * (1 + Polynomial.C (((0 - 1) + (1 - 1) + (1 - 1) + (0 - 1)) / 4) *
      Polynomial.X) = _; norm_num
  · rw [edgePin_edgeWeight, show G.edgeWeight 0 1 a b = if a = b then 0 else 1 from rfl]
    fin_cases a <;> fin_cases b <;> simp [S, σ]

private lemma k2_typeIIPseudoMarginal_order_one :
    let G := properColoringDecorated (SimpleGraph.completeGraph (Fin 2)) 2
    let S : Set (Fin 2) := {0}; let σ : S → Fin 2 := fun _ ↦ 0
    G.typeIIPseudoMarginal S σ 1 1 = Real.exp (-1 / 4) := by
  intro G S σ; obtain ⟨hpG, hpS⟩ := k2_properColoring_polys
  rw [G.typeIIPseudoMarginal_of_ne_zero k2_properColoring_typeIINodeTotal_ne_zero, hpS, hpG,
    realTruncLogTaylor_C_four_mul_one (by norm_num) 1,
    realTruncLogTaylor_C_four_mul_one (by norm_num) 1, Finset.Icc_self, Finset.sum_singleton,
    Finset.sum_singleton, ← Real.exp_sub]; congr 1; norm_num

/-- On $K_2$ with proper $2$-coloring at $R = 2$, $S = \{0\}$, $\sigma \equiv 0$, and $z = 1$,
the partition function is strictly positive and $\partial B(S, 2) = \emptyset$, yet for every
$\tau : \partial B(S, 2) \to \mathrm{Fin}\,2$ the conditional Type II pseudo-marginal of order
$2 / 2 = 1$ equals $e^{-1/4}$ whereas the unconditional Type II pseudo-marginal of order $2$
equals $e^{-13/32}$. -/
theorem typeIICondPseudoMarginal_ne_typeIIPseudoMarginal_mismatched_order :
    let G := properColoringDecorated (SimpleGraph.completeGraph (Fin 2)) 2
    let S : Set (Fin 2) := {0}; let σ : S → Fin 2 := fun _ ↦ 0
    0 < G.partitionFun ∧ ∀ τ : setMetricSphere G.graph S 2 → Fin 2,
      G.typeIICondPseudoMarginal S σ (setMetricSphere G.graph S 2) τ 1 (2 / 2) ≠
        G.typeIIPseudoMarginal S σ 1 2 := by
  intro G S σ; refine ⟨partitionFun_properColoringDecorated_fin_pos _, fun τ ↦ ?_⟩
  have hlhs : G.typeIICondPseudoMarginal S σ (setMetricSphere G.graph S 2) τ 1 (2 / 2) =
      Real.exp (-1 / 4) :=
    (G.typeIICondPseudoMarginal_eq_typeIIPseudoMarginal_div_two
      k2_properColoring_typeIINodeTotal_ne_zero 2 S σ τ 1).trans k2_typeIIPseudoMarginal_order_one
  obtain ⟨hpG, hpS⟩ := k2_properColoring_polys
  have hrhs : G.typeIIPseudoMarginal S σ 1 2 = Real.exp (-13 / 32) := by
    rw [G.typeIIPseudoMarginal_of_ne_zero k2_properColoring_typeIINodeTotal_ne_zero, hpS, hpG,
      realTruncLogTaylor_C_four_mul_one (by norm_num) 2,
      realTruncLogTaylor_C_four_mul_one (by norm_num) 2, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.sum_pair (by decide), Finset.sum_pair (by decide), ← Real.exp_sub]
    congr 1; norm_num
  rw [hlhs, hrhs]; intro hEq; have hlin := Real.exp_injective hEq; norm_num at hlin

/-- Sharpness of $2 m \le R$: on $K_2$ with proper $2$-coloring at $R = 1$, $m = 1$ (so $m \le R$
holds while $2 m \le R$ fails), $S = \{0\}$, $\sigma \equiv 0$, and $z = 1$, choosing
$\tau \equiv 1$ on $\partial B(S, 1) = \{1\}$ yields conditional Type II pseudo-marginal $1$
versus unconditional Type II pseudo-marginal $e^{-1/4}$. -/
theorem typeIICondPseudoMarginal_ne_typeIIPseudoMarginal_radius_one_order_one :
    let G := properColoringDecorated (SimpleGraph.completeGraph (Fin 2)) 2
    let S : Set (Fin 2) := {0}; let σ : S → Fin 2 := fun _ ↦ 0
    0 < G.partitionFun ∧ ∃ τ : setMetricSphere G.graph S 1 → Fin 2,
      G.typeIICondPseudoMarginal S σ (setMetricSphere G.graph S 1) τ 1 1 ≠
        G.typeIIPseudoMarginal S σ 1 1 := by
  intro G S σ; refine ⟨partitionFun_properColoringDecorated_fin_pos _, ⟨fun _ ↦ 1, ?_⟩⟩
  let T := setMetricSphere G.graph S 1; let τ : T → Fin 2 := fun _ ↦ 1
  have hT : T = {1} := by
    ext v; simp only [T, S, mem_setMetricSphere_iff, Set.mem_singleton_iff, exists_eq_left,
      forall_eq]
    fin_cases v
    · simp
    · dsimp; rw [G.graph.edist_eq_one_iff_adj.mpr (show (0 : Fin 2) ≠ 1 by decide)]; simp
  have hagree : ColoringsAgree σ τ :=
    coloringsAgree_of_disjoint (disjoint_setMetricSphere le_rfl) σ τ
  have hpoly_eq : (G.edgePin (S ∪ T) (unionColoring σ τ)).typeIIPartitionPoly =
      (G.edgePin T τ).typeIIPartitionPoly := by
    rw [← G.edgePin_edgePin_eq_union hagree,
      k2_edgePin_poly_of_ew rfl (fun _ _ ↦ rfl) (fun a b ↦ by
        rw [edgePin_edgeWeight, edgePin_edgeWeight,
          show G.edgeWeight 0 1 a b = if a = b then 0 else 1 from rfl]
        fin_cases a <;> fin_cases b <;> simp [S, σ, τ, hT]),
      k2_edgePin_poly_of_ew rfl (fun _ _ ↦ rfl) (fun a b ↦ by
        rw [edgePin_edgeWeight, show G.edgeWeight 0 1 a b = if a = b then 0 else 1 from rfl]
        fin_cases a <;> fin_cases b <;> simp [τ, hT])]
  have hlhs : G.typeIICondPseudoMarginal S σ T τ 1 1 = 1 := by
    rw [G.typeIICondPseudoMarginal_eq_div_exp k2_properColoring_typeIINodeTotal_ne_zero,
      hpoly_eq, div_self (Real.exp_ne_zero _)]
  change G.typeIICondPseudoMarginal S σ T τ 1 1 ≠ G.typeIIPseudoMarginal S σ 1 1
  rw [hlhs, k2_typeIIPseudoMarginal_order_one, ← Real.exp_zero]
  intro hEq; have hlin := Real.exp_injective hEq; norm_num at hlin

/-- Non-degenerate instantiation on the $3$-vertex path graph $P_3$ with proper $3$-coloring at
$R = 2$, $m = 1$ ($2 m \le R$), and $S = \{0\}$, verifying $Z(G) > 0$, $\partial B(S, 2) \neq
\emptyset$, and exact Type II boundary pseudo-independence across all colorings and all
$z \in \mathbb{R}$. -/
theorem typeIICondPseudoMarginal_pathGraph_three_eq :
    let G := properColoringDecorated (SimpleGraph.pathGraph 3) 3
    let S : Set (Fin 3) := {0}
    0 < G.partitionFun ∧ (setMetricSphere G.graph S 2).Nonempty ∧
      ∀ (σ : S → Fin 3) (τ : setMetricSphere G.graph S 2 → Fin 3) (z : ℝ),
        G.typeIICondPseudoMarginal S σ (setMetricSphere G.graph S 2) τ z 1 =
          G.typeIIPseudoMarginal S σ z 1 := by
  intro G S
  have h2_mem : (2 : Fin 3) ∈ setMetricSphere G.graph S 2 := by
    rw [mem_setMetricSphere_iff, show G.graph = SimpleGraph.pathGraph 3 from rfl]
    simp only [S, Set.mem_singleton_iff, exists_eq_left, forall_eq, SimpleGraph.edist_pathGraph]
    decide
  have hL : G.typeIINodeTotal ≠ 0 := by
    rw [typeIINodeTotal_ne_zero_iff]; intro u; rw [Fin.sum_univ_three]
    change (1 + 1 + 1 : ℝ) ≠ 0; norm_num
  exact ⟨partitionFun_properColoringDecorated_fin_pos _, ⟨2, h2_mem⟩,
    fun σ τ z ↦ G.typeIICondPseudoMarginal_eq_typeIIPseudoMarginal hL (by omega) S σ τ z⟩

end Witnesses

end DecoratedGraph

end Papers.arxiv_2011_04915
