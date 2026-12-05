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

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2011_04915.TypeIPolynomial

import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Type I Pseudo-Marginals, Boundary Pseudo-Independence, and Erratum 2b Disproofs

Type I unconditional and conditional pseudo-marginals over $\mathbb{C}$ and $\mathbb{R}$, exact
Type I boundary pseudo-independence across metric spheres $\partial B(S, R)$ for $m + 2 \le R$
(Theorem 3.1, Type I), non-degenerate instantiation on $P_5$, and disproofs of Errata 2b(i),
2b(iii), and 2b(iv).

## Main declarations

* `DecoratedGraph.typeIPseudoMarginalComplex`, `DecoratedGraph.typeICondPseudoMarginalComplex`,
  `DecoratedGraph.typeIPseudoMarginal`, `DecoratedGraph.typeICondPseudoMarginal`,
  `DecoratedGraph.coe_typeIPseudoMarginal`, `DecoratedGraph.coe_typeICondPseudoMarginal`
* `DecoratedGraph.typeICondPseudoMarginalComplex_eq_typeIPseudoMarginalComplex`,
  `DecoratedGraph.typeICondPseudoMarginal_eq_typeIPseudoMarginal`,
  `DecoratedGraph.typeICondPseudoMarginal_eq_typeIPseudoMarginal_sub_two`,
  `DecoratedGraph.typeICondPseudoMarginal_pathGraph_five_eq`
* `DecoratedGraph.typeICondPseudoMarginal_ne_typeIPseudoMarginal_mismatched_order`,
  `DecoratedGraph.typeICondPseudoMarginal_ne_typeIPseudoMarginal_radius_two_order_one`,
  `DecoratedGraph.typeICondPseudoMarginal_ne_typeIPseudoMarginal_infeasible_boundary`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2011.04915`):
* `theorem:main-result` (Type I) —
  `DecoratedGraph.typeICondPseudoMarginalComplex_eq_typeIPseudoMarginalComplex`,
  `DecoratedGraph.typeICondPseudoMarginal_eq_typeIPseudoMarginal`

## Formalization notes

* **Erratum 2b(i) (Mismatched truncation order)**: comparing conditional order $R / 2$ with
  unconditional order $R$ fails on $K_2$ at $\lambda = 1, R = 2, S = \{0\}, \sigma = 0, z = 1$
  (`DecoratedGraph.typeICondPseudoMarginal_ne_typeIPseudoMarginal_mismatched_order`).
* **Erratum 2b(iii) (Deletion radius shift $m + 2 \le R$ versus $m \le R$)**: forcing $\sigma = 1$
  deletes closed $1$-balls, so $R = 2, m = 1$ fails on $P_4$ even though $2 m \le R$
  (`DecoratedGraph.typeICondPseudoMarginal_ne_typeIPseudoMarginal_radius_two_order_one`); repaired
  under the sharp condition $m + 2 \le R$.
* **Erratum 2b(iv) (Infeasible boundary coloring $\tau$)**: non-independent $\tau^{-1}(1)$ on
  $\partial B(S, R)$ annihilates the conditional pseudo-marginal while the unconditional one stays
  positive, disproved on $C_5$ at $R = 2, m = 0$
  (`DecoratedGraph.typeICondPseudoMarginal_ne_typeIPseudoMarginal_infeasible_boundary`).
-/

@[expose] public section

namespace Papers.arxiv_2011_04915

open SimpleGraph
open scoped Polynomial

namespace DecoratedGraph

/-! ### Type I pseudo-marginals, boundary pseudo-independence, and Erratum 2b disproofs -/

section PseudoMarginals
variable {V : Type*}

/-- Complex Type I pseudo-marginal $\nu(G, S, \sigma, z, m)$ over $z \in \mathbb{C}$, guarded to
equal $0$ when the forced-in set $\sigma^{-1}(1)$ is not independent in $G$. -/
noncomputable def typeIPseudoMarginalComplex [Fintype V] (G : SimpleGraph V) (lam : ℝ) (S : Set V)
    (σ : S → Fin 2) (z : ℂ) (m : ℕ) : ℂ := by
  classical
  exact if G.IsIndepSet (forcedInSet S σ) then
    Complex.exp (truncLogTaylor ((typeIPinnedPoly G lam S σ).map (algebraMap ℝ ℂ)) m z) /
      Complex.exp (truncLogTaylor ((typeIPartitionPoly G lam).map (algebraMap ℝ ℂ)) m z)
  else 0

lemma typeIPseudoMarginalComplex_def [Fintype V] (G : SimpleGraph V) (lam : ℝ) (S : Set V)
    (σ : S → Fin 2) (z : ℂ) (m : ℕ) :
    typeIPseudoMarginalComplex G lam S σ z m = by
      classical
      exact if G.IsIndepSet (forcedInSet S σ) then
        Complex.exp (truncLogTaylor ((typeIPinnedPoly G lam S σ).map (algebraMap ℝ ℂ)) m z) /
          Complex.exp (truncLogTaylor ((typeIPartitionPoly G lam).map (algebraMap ℝ ℂ)) m z)
      else 0 := rfl

lemma typeIPseudoMarginalComplex_of_isIndepSet [Fintype V] {G : SimpleGraph V} (lam : ℝ)
    {S : Set V} {σ : S → Fin 2} (h : G.IsIndepSet (forcedInSet S σ)) (z : ℂ) (m : ℕ) :
    typeIPseudoMarginalComplex G lam S σ z m =
      Complex.exp (truncLogTaylor ((typeIPinnedPoly G lam S σ).map (algebraMap ℝ ℂ)) m z) /
        Complex.exp (truncLogTaylor ((typeIPartitionPoly G lam).map (algebraMap ℝ ℂ)) m z) := by
  rw [typeIPseudoMarginalComplex_def]; classical simp only [h, ↓reduceIte]

lemma typeIPseudoMarginalComplex_of_not_isIndepSet [Fintype V] {G : SimpleGraph V} (lam : ℝ)
    {S : Set V} {σ : S → Fin 2} (h : ¬ G.IsIndepSet (forcedInSet S σ)) (z : ℂ) (m : ℕ) :
    typeIPseudoMarginalComplex G lam S σ z m = 0 := by
  rw [typeIPseudoMarginalComplex_def]; classical simp only [h, ↓reduceIte]

/-- Complex Type I conditional pseudo-marginal $\nu(G, S, \sigma, z, m \mid T, \tau)$. -/
noncomputable def typeICondPseudoMarginalComplex [Fintype V] (G : SimpleGraph V) (lam : ℝ)
    (S : Set V) (σ : S → Fin 2) (T : Set V) (τ : T → Fin 2) (z : ℂ) (m : ℕ) : ℂ :=
  typeIPseudoMarginalComplex G lam (S ∪ T) (unionColoring σ τ) z m /
    typeIPseudoMarginalComplex G lam T τ z m

lemma typeICondPseudoMarginalComplex_def [Fintype V] (G : SimpleGraph V) (lam : ℝ) (S : Set V)
    (σ : S → Fin 2) (T : Set V) (τ : T → Fin 2) (z : ℂ) (m : ℕ) :
    typeICondPseudoMarginalComplex G lam S σ T τ z m =
      typeIPseudoMarginalComplex G lam (S ∪ T) (unionColoring σ τ) z m /
        typeIPseudoMarginalComplex G lam T τ z m := rfl

/-- Real Type I pseudo-marginal $\nu(G, S, \sigma, z, m)$ over $z \in \mathbb{R}$, guarded to equal
$0$ when the forced-in set $\sigma^{-1}(1)$ is not independent in $G$. -/
noncomputable def typeIPseudoMarginal [Fintype V] (G : SimpleGraph V) (lam : ℝ) (S : Set V)
    (σ : S → Fin 2) (z : ℝ) (m : ℕ) : ℝ := by
  classical
  exact if G.IsIndepSet (forcedInSet S σ) then
    Real.exp (realTruncLogTaylor (typeIPinnedPoly G lam S σ) m z) /
      Real.exp (realTruncLogTaylor (typeIPartitionPoly G lam) m z)
  else 0

lemma typeIPseudoMarginal_def [Fintype V] (G : SimpleGraph V) (lam : ℝ) (S : Set V)
    (σ : S → Fin 2) (z : ℝ) (m : ℕ) :
    typeIPseudoMarginal G lam S σ z m = by
      classical
      exact if G.IsIndepSet (forcedInSet S σ) then
        Real.exp (realTruncLogTaylor (typeIPinnedPoly G lam S σ) m z) /
          Real.exp (realTruncLogTaylor (typeIPartitionPoly G lam) m z)
      else 0 := rfl

lemma typeIPseudoMarginal_of_isIndepSet [Fintype V] {G : SimpleGraph V} (lam : ℝ) {S : Set V}
    {σ : S → Fin 2} (h : G.IsIndepSet (forcedInSet S σ)) (z : ℝ) (m : ℕ) :
    typeIPseudoMarginal G lam S σ z m =
      Real.exp (realTruncLogTaylor (typeIPinnedPoly G lam S σ) m z) /
        Real.exp (realTruncLogTaylor (typeIPartitionPoly G lam) m z) := by
  rw [typeIPseudoMarginal_def]; classical simp only [h, ↓reduceIte]

lemma typeIPseudoMarginal_of_not_isIndepSet [Fintype V] {G : SimpleGraph V} (lam : ℝ) {S : Set V}
    {σ : S → Fin 2} (h : ¬ G.IsIndepSet (forcedInSet S σ)) (z : ℝ) (m : ℕ) :
    typeIPseudoMarginal G lam S σ z m = 0 := by
  rw [typeIPseudoMarginal_def]; classical simp only [h, ↓reduceIte]

/-- Real Type I conditional pseudo-marginal $\nu(G, S, \sigma, z, m \mid T, \tau)$. -/
noncomputable def typeICondPseudoMarginal [Fintype V] (G : SimpleGraph V) (lam : ℝ) (S : Set V)
    (σ : S → Fin 2) (T : Set V) (τ : T → Fin 2) (z : ℝ) (m : ℕ) : ℝ :=
  typeIPseudoMarginal G lam (S ∪ T) (unionColoring σ τ) z m /
    typeIPseudoMarginal G lam T τ z m

lemma typeICondPseudoMarginal_def [Fintype V] (G : SimpleGraph V) (lam : ℝ) (S : Set V)
    (σ : S → Fin 2) (T : Set V) (τ : T → Fin 2) (z : ℝ) (m : ℕ) :
    typeICondPseudoMarginal G lam S σ T τ z m =
      typeIPseudoMarginal G lam (S ∪ T) (unionColoring σ τ) z m /
        typeIPseudoMarginal G lam T τ z m := rfl

/-- For $\lambda > 0$, coercing the real Type I pseudo-marginal at $z \in \mathbb{R}$ to
$\mathbb{C}$ agrees with `typeIPseudoMarginalComplex`. -/
theorem coe_typeIPseudoMarginal [Fintype V] (G : SimpleGraph V) {lam : ℝ} (hlam : 0 < lam)
    (S : Set V) (σ : S → Fin 2) (z : ℝ) (m : ℕ) :
    ((typeIPseudoMarginal G lam S σ z m : ℝ) : ℂ) =
      typeIPseudoMarginalComplex G lam S σ (z : ℂ) m := by
  by_cases h : G.IsIndepSet (forcedInSet S σ)
  · rw [typeIPseudoMarginal_of_isIndepSet lam h, typeIPseudoMarginalComplex_of_isIndepSet lam h]
    have hp_pin : 0 < (typeIPinnedPoly G lam S σ).eval 0 :=
      (eval_zero_typeIPinnedPoly_of_isIndepSet lam h).symm ▸ pow_pos hlam _
    have hp_G : 0 < (typeIPartitionPoly G lam).eval 0 := by
      rw [eval_zero_typeIPartitionPoly]; exact zero_lt_one
    push_cast
    rw [coe_realTruncLogTaylor hp_pin, coe_realTruncLogTaylor hp_G]
  · rw [typeIPseudoMarginal_of_not_isIndepSet lam h,
      typeIPseudoMarginalComplex_of_not_isIndepSet lam h, Complex.ofReal_zero]

/-- For $\lambda > 0$, coercing the real Type I conditional pseudo-marginal at $z \in \mathbb{R}$
to $\mathbb{C}$ agrees with `typeICondPseudoMarginalComplex`. -/
theorem coe_typeICondPseudoMarginal [Fintype V] (G : SimpleGraph V) {lam : ℝ} (hlam : 0 < lam)
    (S : Set V) (σ : S → Fin 2) (T : Set V) (τ : T → Fin 2) (z : ℝ) (m : ℕ) :
    ((typeICondPseudoMarginal G lam S σ T τ z m : ℝ) : ℂ) =
      typeICondPseudoMarginalComplex G lam S σ T τ (z : ℂ) m := by
  rw [typeICondPseudoMarginal_def, typeICondPseudoMarginalComplex_def, Complex.ofReal_div,
    coe_typeIPseudoMarginal G hlam, coe_typeIPseudoMarginal G hlam]

private lemma mem_forcedInSet_iff {S : Set V} {σ : S → Fin 2} {u : V} :
    u ∈ forcedInSet S σ ↔ ∃ hu : u ∈ S, σ ⟨u, hu⟩ = 1 := Iff.rfl

private lemma forcedInSet_subset (S : Set V) (σ : S → Fin 2) : forcedInSet S σ ⊆ S :=
  fun _ ⟨hu, _⟩ ↦ hu

private lemma forcedInSet_union_of_agree {S T : Set V} {σ : S → Fin 2} {τ : T → Fin 2}
    (hagree : ColoringsAgree σ τ) :
    forcedInSet (S ∪ T) (unionColoring σ τ) = forcedInSet S σ ∪ forcedInSet T τ := by
  ext u; simp only [mem_forcedInSet_iff, Set.mem_union]
  exact ⟨fun ⟨h, hc⟩ ↦ h.elim (fun hs ↦ Or.inl ⟨hs, by rwa [unionColoring_left _ _ _ hs] at hc⟩)
      (fun ht ↦ Or.inr ⟨ht, by rwa [unionColoring_right hagree _ ht] at hc⟩),
    fun h ↦ h.elim (fun ⟨hs, hc⟩ ↦ ⟨Or.inl hs, (unionColoring_left _ _ _ hs).trans hc⟩)
      (fun ⟨ht, hc⟩ ↦ ⟨Or.inr ht, (unionColoring_right hagree _ ht).trans hc⟩)⟩

private lemma hardCoreDeletedSet_union_of_agree (G : SimpleGraph V) {S T : Set V} {σ : S → Fin 2}
    {τ : T → Fin 2} (hagree : ColoringsAgree σ τ) :
    hardCoreDeletedSet G (S ∪ T) (unionColoring σ τ) =
      hardCoreDeletedSet G S σ ∪ hardCoreDeletedSet G T τ := by
  change (S ∪ T) ∪ setMetricBall G (forcedInSet (S ∪ T) (unionColoring σ τ)) 1 =
    (S ∪ setMetricBall G (forcedInSet S σ) 1) ∪ (T ∪ setMetricBall G (forcedInSet T τ) 1)
  rw [forcedInSet_union_of_agree hagree, setMetricBall_union]
  ext v; simp only [Set.mem_union]; tauto

private noncomputable def hitClassCount [Fintype V] (G : SimpleGraph V) (Del : Set V)
    (c : DecoratedGraphClass 1 PUnit.{1}) : ℕ := by
  classical
  exact (Finset.univ.filter fun U : Finset V ↦
    ¬ Disjoint (U : Set V) Del ∧ ((punitDecorated G).induce (U : Set V)).toClass = c).card

private lemma hitClassCount_le_indCount [Fintype V] (G : SimpleGraph V) (Del : Set V)
    (c : DecoratedGraphClass 1 PUnit.{1}) :
    hitClassCount G Del c ≤ c.indCount (punitDecorated G) := by
  classical
  rw [c.indCount_eq_card_filter (punitDecorated G)]
  exact Finset.card_le_card fun U hU ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ U, (Finset.mem_filter.mp hU).2.2⟩

private lemma hasFiniteSupport_mul_hitClassCount [Fintype V] {S : Type*} [Semiring S]
    (G : SimpleGraph V) (Del : Set V) (Φ : DecoratedGraphClass 1 PUnit.{1} → S) :
    (fun c : DecoratedGraphClass 1 PUnit.{1} ↦
      Φ c * (hitClassCount G Del c : S)).HasFiniteSupport :=
  (DecoratedGraphClass.finite_support_indCount (punitDecorated G)).subset fun c hc ↦ by
    rw [Function.mem_support] at hc; rw [Set.mem_ofPred_eq]; intro hc0; apply hc
    simp [Nat.eq_zero_of_le_zero (hc0 ▸ hitClassCount_le_indCount G Del c)]

private lemma indCount_sub_indCount_hardCoreReducedGraph [Fintype V] (G : SimpleGraph V)
    (A : Set V) (α : A → Fin 2) [Fintype (hardCoreRemainingSet G A α)]
    (c : DecoratedGraphClass 1 PUnit.{1}) :
    (c.indCount (punitDecorated G) : ℝ) -
        (c.indCount (punitDecorated (hardCoreReducedGraph G A α)) : ℝ) =
      (hitClassCount G (hardCoreDeletedSet G A α) c : ℝ) := by
  classical
  let Del := hardCoreDeletedSet G A α
  let Rem := hardCoreRemainingSet G A α
  have hindG := c.indCount_eq_card_filter (punitDecorated G)
  have hindRem : c.indCount (punitDecorated (hardCoreReducedGraph G A α)) =
      (Finset.univ.filter fun U : Finset V ↦
        Disjoint (U : Set V) Del ∧ ((punitDecorated G).induce (U : Set V)).toClass = c).card := by
    rw [c.indCount_eq_card_filter (punitDecorated (hardCoreReducedGraph G A α))]
    refine Finset.card_bij (fun (U' : Finset Rem) _ ↦ U'.map (Function.Embedding.subtype _))
      ?_ (fun _ _ _ _ h ↦ Finset.map_injective (Function.Embedding.subtype _) h) ?_
    · intro U' hU'
      have hcls := (Finset.mem_filter.mp hU').2
      have himg : ((U'.map (Function.Embedding.subtype _) : Finset V) : Set V) =
          Subtype.val '' (U' : Set Rem) := by rw [Finset.coe_map, Function.Embedding.coe_subtype]
      have hdisj : Disjoint ((U'.map (Function.Embedding.subtype _) : Finset V) : Set V) Del := by
        rw [himg]; refine Set.disjoint_left.mpr ?_; rintro _ ⟨u, _, rfl⟩ hvDel; exact u.2 hvDel
      have heq_cls : DecoratedGraph.toClass ((punitDecorated G).induce
            ((U'.map (Function.Embedding.subtype _) : Finset V) : Set V)) = c :=
        ((((punitDecorated G).induceInduceIso Rem (U' : Set Rem)).trans
          ((punitDecorated G).induceEqIso himg.symm)).symm).toClass_eq.trans
            (punitDecorated_induce G Rem ▸ hcls)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj, heq_cls⟩
    · intro U hU
      obtain ⟨hdisj, hcls⟩ := (Finset.mem_filter.mp hU).2
      let U' : Finset Rem := Finset.univ.filter fun u : Rem ↦ u.1 ∈ U
      have hmap : U'.map (Function.Embedding.subtype _) = U := by
        ext v; simp only [U', Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coe_subtype, Subtype.exists]
        exact ⟨fun ⟨_, _, hv, rfl⟩ ↦ hv,
          fun hvU ↦ ⟨v, fun hvDel ↦ Set.disjoint_left.mp hdisj hvU hvDel, hvU, rfl⟩⟩
      have himg : Subtype.val '' (U' : Set Rem) = (U : Set V) := by
        rw [← Function.Embedding.coe_subtype, ← Finset.coe_map, hmap]
      have heq_cls :
          ((punitDecorated (hardCoreReducedGraph G A α)).induce (U' : Set Rem)).toClass = c := by
        have h1 := (((punitDecorated G).induceInduceIso Rem (U' : Set Rem)).trans
          ((punitDecorated G).induceEqIso himg)).toClass_eq.trans hcls
        rwa [punitDecorated_induce] at h1
      exact ⟨U', Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq_cls⟩, hmap⟩
  let S₀ := Finset.univ.filter fun U : Finset V ↦
    ((punitDecorated G).induce (U : Set V)).toClass = c
  have hsplit : S₀.card = hitClassCount G Del c + (Finset.univ.filter fun U : Finset V ↦
      Disjoint (U : Set V) Del ∧ ((punitDecorated G).induce (U : Set V)).toClass = c).card := by
    unfold hitClassCount
    have hcard := S₀.card_filter_add_card_filter_not (fun U : Finset V ↦ ¬ Disjoint (U : Set V) Del)
    simp only [not_not, Finset.filter_filter, S₀] at hcard
    rw [← hcard]; congr 2 <;> exact Finset.filter_congr fun _ _ ↦ and_comm
  rw [hindG, hindRem]; change (S₀.card : ℝ) - _ = _; rw [hsplit]; push_cast; ring

private lemma hitClassCount_union_of_conn_le [Fintype V] (G : SimpleGraph V) (S : Set V)
    (σ : S → Fin 2) {R : ℕ} (τ : setMetricSphere G S R → Fin 2)
    {c : DecoratedGraphClass 1 PUnit.{1}} (hc_conn : c.IsConnected) (hc_le : c.cardVerts + 2 ≤ R) :
    hitClassCount G
        (hardCoreDeletedSet G S σ ∪ hardCoreDeletedSet G (setMetricSphere G S R) τ) c =
      hitClassCount G (hardCoreDeletedSet G S σ) c +
        hitClassCount G (hardCoreDeletedSet G (setMetricSphere G S R) τ) c := by
  classical
  unfold hitClassCount
  let DelS := hardCoreDeletedSet G S σ
  let DelT := hardCoreDeletedSet G (setMetricSphere G S R) τ
  let FS := Finset.univ.filter fun U : Finset V ↦
    ¬ Disjoint (U : Set V) DelS ∧ ((punitDecorated G).induce (U : Set V)).toClass = c
  let FT := Finset.univ.filter fun U : Finset V ↦
    ¬ Disjoint (U : Set V) DelT ∧ ((punitDecorated G).induce (U : Set V)).toClass = c
  let FST := Finset.univ.filter fun U : Finset V ↦
    ¬ Disjoint (U : Set V) (DelS ∪ DelT) ∧ ((punitDecorated G).induce (U : Set V)).toClass = c
  have hunion : FST = FS ∪ FT := by
    ext U; simp only [FST, FS, FT, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.disjoint_union_right, not_and_or]; tauto
  have hdisj : Disjoint FS FT := by
    refine Finset.disjoint_left.mpr fun U hUS hUT ↦ ?_
    obtain ⟨hnS, hcls⟩ := (Finset.mem_filter.mp hUS).2
    obtain ⟨hnT, -⟩ := (Finset.mem_filter.mp hUT).2
    have hUconn : (G.induce (U : Set V)).Connected := by
      have h1 := DecoratedGraphClass.isConnected_toClass_iff.mp (hcls ▸ hc_conn)
      rwa [induce_graph, punitDecorated_graph] at h1
    have hUcard : U.card + 2 ≤ R := by
      have h1 := congrArg DecoratedGraphClass.cardVerts hcls
      simp only [DecoratedGraphClass.cardVerts_toClass, Finset.coe_sort_coe,
        Fintype.card_coe] at h1
      omega
    rcases disjoint_setMetricBall_one_of_connected_induce hUconn hUcard with hdS | hdT
    · exact hnS (hdS.mono_right (hardCoreDeletedSet_subset_setMetricBall_one G S σ))
    · exact hnT (hdT.mono_right (hardCoreDeletedSet_subset_setMetricBall_one G _ τ))
  change FST.card = FS.card + FT.card
  rw [hunion, Finset.card_union_of_disjoint hdisj]

private lemma typeIPseudoMarginalComplex_eq_pow_mul_exp_hitClassCount [Fintype V]
    (G : SimpleGraph V) {lam : ℝ} (hlam : 0 < lam) {A : Set V} {α : A → Fin 2}
    (hA : G.IsIndepSet (forcedInSet A α)) (z : ℂ) (m : ℕ) :
    typeIPseudoMarginalComplex G lam A α z m =
      (lam : ℂ) ^ (forcedInSet A α).ncard *
        Complex.exp (∑ k ∈ Finset.Icc 1 m,
          (∑ᶠ c ∈ DecoratedGraphClass.leVertConnClassSet 1 PUnit.{1} k,
            (DecoratedGraphClass.typeIRootBeta lam k c : ℂ) *
              (hitClassCount G (hardCoreDeletedSet G A α) c : ℂ)) / (k : ℂ) * z ^ k) := by
  classical
  rw [typeIPseudoMarginalComplex_of_isIndepSet lam hA, typeIPinnedPoly_of_isIndepSet lam hA]
  set Gred := hardCoreReducedGraph G A α
  set pG := typeIPartitionPoly G lam
  set pRed := typeIPartitionPoly Gred lam
  let cF : ℝ := lam ^ (forcedInSet A α).ncard
  have hcFC_ne : ((cF : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos hlam _).ne'
  have hmap : (Polynomial.C cF * pRed).map (algebraMap ℝ ℂ) =
      Polynomial.C ((cF : ℝ) : ℂ) * pRed.map (algebraMap ℝ ℂ) := by
    rw [Polynomial.map_mul, Polynomial.map_C]; rfl
  have hev_pin : ((Polynomial.C cF * pRed).map (algebraMap ℝ ℂ)).eval 0 = ((cF : ℝ) : ℂ) := by
    rw [hmap, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
      Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero, eval_zero_typeIPartitionPoly,
      map_one, mul_one]
  have hev_G : (pG.map (algebraMap ℝ ℂ)).eval 0 = 1 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
      eval_zero_typeIPartitionPoly, map_one]
  rw [truncLogTaylor_def, truncLogTaylor_def, hev_pin, hev_G,
    Complex.log_one, zero_sub, sub_eq_add_neg, Complex.exp_add, Complex.exp_log hcFC_ne,
    mul_div_assoc, ← Complex.exp_sub, sub_neg_eq_add, neg_add_eq_sub, ← Finset.sum_sub_distrib,
    show ((cF : ℝ) : ℂ) = (lam : ℂ) ^ (forcedInSet A α).ncard by simp [cF]]
  congr 2
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  rw [hmap, recipRootSum_C_mul hcFC_ne,
    ← coe_realRecipRootSum (by simp [pG, eval_zero_typeIPartitionPoly]) k,
    ← coe_realRecipRootSum (by simp [pRed, eval_zero_typeIPartitionPoly]) k,
    ← sub_mul, ← sub_div]
  congr 2
  rw [← Complex.ofReal_sub, realRecipRootSum_typeIPartitionPoly_eq_finsum_conn G lam hk1,
    realRecipRootSum_typeIPartitionPoly_eq_finsum_conn Gred lam hk1]
  set Q := DecoratedGraphClass.leVertConnClassSet 1 PUnit.{1} k
  set β := DecoratedGraphClass.typeIRootBeta lam k
  have hdiff_real :
      (∑ᶠ c ∈ Q, β c * (c.indCount (punitDecorated G) : ℝ)) -
        (∑ᶠ c ∈ Q, β c * (c.indCount (punitDecorated Gred) : ℝ)) =
      ∑ᶠ c ∈ Q, β c * (hitClassCount G (hardCoreDeletedSet G A α) c : ℝ) := by
    have hfinG :=
      (DecoratedGraphClass.hasFiniteSupport_mul_indCount (punitDecorated G) β).inter_of_right Q
    have hfinRed :=
      (DecoratedGraphClass.hasFiniteSupport_mul_indCount (punitDecorated Gred) β).inter_of_right Q
    have hneg : -(∑ᶠ c ∈ Q, β c * (c.indCount (punitDecorated Gred) : ℝ)) =
        ∑ᶠ c ∈ Q, -(β c * (c.indCount (punitDecorated Gred) : ℝ)) := by
      rw [finsum_mem_def, finsum_mem_def, ← finsum_neg_distrib]
      exact finsum_congr fun c ↦ by by_cases hc : c ∈ Q <;> simp [Set.indicator, hc]
    rw [sub_eq_add_neg, hneg, ← finsum_mem_add_distrib' hfinG (by simpa using hfinRed)]
    exact finsum_mem_congr rfl fun c _ ↦ by
      rw [← sub_eq_add_neg, ← mul_sub, indCount_sub_indCount_hardCoreReducedGraph]
  rw [hdiff_real, finsum_mem_def, finsum_mem_def]
  have hsupp : (Q.indicator fun c ↦
      β c * (hitClassCount G (hardCoreDeletedSet G A α) c : ℝ)).HasFiniteSupport := by
    rw [Function.HasFiniteSupport, Set.support_indicator]
    exact (hasFiniteSupport_mul_hitClassCount G (hardCoreDeletedSet G A α) β).inter_of_right Q
  change (Complex.ofRealHom.toAddMonoidHom (∑ᶠ c, Q.indicator
    (fun c ↦ β c * (hitClassCount G (hardCoreDeletedSet G A α) c : ℝ)) c) : ℂ) = _
  rw [AddMonoidHom.map_finsum _ hsupp]
  exact finsum_congr fun c ↦ by by_cases hQ : c ∈ Q <;> simp [Set.indicator, hQ]

/-- **Type I boundary pseudo-independence over $\mathbb{C}$**: for any finite simple graph $G$,
fugacity $\lambda > 0$, vertex subset $S \subseteq V$, partial coloring $\sigma : S \to
\mathrm{Fin}\,2$, radius $R$ and truncation order $m$ satisfying $m + 2 \le R$, feasible boundary
coloring $\tau : \partial B(S, R) \to \mathrm{Fin}\,2$ whose forced-in set is independent in $G$,
and complex evaluation point $z \in \mathbb{C}$,
$$\nu(G, S, \sigma, z, m \mid \partial B(S, R), \tau) = \nu(G, S, \sigma, z, m).$$ -/
theorem typeICondPseudoMarginalComplex_eq_typeIPseudoMarginalComplex [Fintype V]
    (G : SimpleGraph V) {lam : ℝ} (hlam : 0 < lam) (S : Set V) (σ : S → Fin 2) {R m : ℕ}
    (hmR : m + 2 ≤ R) {τ : setMetricSphere G S R → Fin 2}
    (hτ : G.IsIndepSet (forcedInSet (setMetricSphere G S R) τ)) (z : ℂ) :
    typeICondPseudoMarginalComplex G lam S σ (setMetricSphere G S R) τ z m =
      typeIPseudoMarginalComplex G lam S σ z m := by
  let T := setMetricSphere G S R
  have hR1 : 1 ≤ R := by omega
  have hR2 : 2 ≤ R := by omega
  have hdisjST : Disjoint S T := disjoint_setMetricSphere hR1
  have hagree : ColoringsAgree σ τ := coloringsAgree_of_disjoint hdisjST σ τ
  have hF_union : forcedInSet (S ∪ T) (unionColoring σ τ) = forcedInSet S σ ∪ forcedInSet T τ :=
    forcedInSet_union_of_agree hagree
  by_cases hσ : G.IsIndepSet (forcedInSet S σ)
  · have hσ_tau : G.IsIndepSet (forcedInSet (S ∪ T) (unionColoring σ τ)) := by
      rw [hF_union]
      intro u hu v hv hne hadj
      rcases hu with huS | huT <;> rcases hv with hvS | hvT
      · exact hσ huS hvS hne hadj
      · exact not_adj_of_mem_setMetricSphere hR2 (forcedInSet_subset S σ huS)
          (forcedInSet_subset T τ hvT) hadj
      · exact not_adj_of_mem_setMetricSphere hR2 (forcedInSet_subset S σ hvS)
          (forcedInSet_subset T τ huT) hadj.symm
      · exact hτ huT hvT hne hadj
    have hdisjF : Disjoint (forcedInSet S σ) (forcedInSet T τ) :=
      hdisjST.mono (forcedInSet_subset S σ) (forcedInSet_subset T τ)
    have hncard :
        (forcedInSet (S ∪ T) (unionColoring σ τ)).ncard =
          (forcedInSet S σ).ncard + (forcedInSet T τ).ncard := by
      rw [hF_union, Set.ncard_union_eq hdisjF (Set.toFinite _) (Set.toFinite _)]
    rw [typeICondPseudoMarginalComplex_def]
    change typeIPseudoMarginalComplex G lam (S ∪ T) (unionColoring σ τ) z m /
      typeIPseudoMarginalComplex G lam T τ z m = typeIPseudoMarginalComplex G lam S σ z m
    rw [typeIPseudoMarginalComplex_eq_pow_mul_exp_hitClassCount G hlam hσ_tau z m,
      typeIPseudoMarginalComplex_eq_pow_mul_exp_hitClassCount G hlam hτ z m,
      typeIPseudoMarginalComplex_eq_pow_mul_exp_hitClassCount G hlam hσ z m,
      hncard, pow_add, hardCoreDeletedSet_union_of_agree G hagree]
    let Esum (Del : Set V) : ℂ := ∑ k ∈ Finset.Icc 1 m,
      (∑ᶠ c ∈ DecoratedGraphClass.leVertConnClassSet 1 PUnit.{1} k,
        (DecoratedGraphClass.typeIRootBeta lam k c : ℂ) * (hitClassCount G Del c : ℂ)) /
        (k : ℂ) * z ^ k
    have hexp_add : Esum (hardCoreDeletedSet G S σ ∪ hardCoreDeletedSet G T τ) =
        Esum (hardCoreDeletedSet G S σ) + Esum (hardCoreDeletedSet G T τ) := by
      dsimp only [Esum]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
      rw [← add_mul, ← add_div]; congr 2
      set Q := DecoratedGraphClass.leVertConnClassSet 1 PUnit.{1} k
      set β := DecoratedGraphClass.typeIRootBeta lam k
      have hcongr : Set.EqOn
          (fun c ↦ (β c : ℂ) *
            (hitClassCount G (hardCoreDeletedSet G S σ ∪ hardCoreDeletedSet G T τ) c : ℂ))
          (fun c ↦ (β c : ℂ) * (hitClassCount G (hardCoreDeletedSet G S σ) c : ℂ) +
            (β c : ℂ) * (hitClassCount G (hardCoreDeletedSet G T τ) c : ℂ)) Q := fun c hc ↦ by
        obtain ⟨hcv, hcc⟩ := DecoratedGraphClass.mem_leVertConnClassSet_iff.mp hc
        dsimp only
        rw [hitClassCount_union_of_conn_le G S σ τ hcc (by omega), Nat.cast_add, mul_add]
      rw [finsum_mem_congr rfl hcongr]
      exact finsum_mem_add_distrib'
        ((hasFiniteSupport_mul_hitClassCount G _ _).inter_of_right Q)
        ((hasFiniteSupport_mul_hitClassCount G _ _).inter_of_right Q)
    change _ * Complex.exp (Esum _) / _ = _
    rw [hexp_add, Complex.exp_add]
    have hden_ne : (lam : ℂ) ^ (forcedInSet T τ).ncard *
        Complex.exp (Esum (hardCoreDeletedSet G T τ)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hlam.ne')) (Complex.exp_ne_zero _)
    rw [div_eq_iff hden_ne]; ring
  · have hnotST : ¬ G.IsIndepSet (forcedInSet (S ∪ T) (unionColoring σ τ)) := fun hST ↦
      hσ (hST.mono (hF_union ▸ Set.subset_union_left))
    rw [typeICondPseudoMarginalComplex_def]
    change typeIPseudoMarginalComplex G lam (S ∪ T) (unionColoring σ τ) z m /
      typeIPseudoMarginalComplex G lam T τ z m = typeIPseudoMarginalComplex G lam S σ z m
    rw [typeIPseudoMarginalComplex_of_not_isIndepSet lam hnotST,
      typeIPseudoMarginalComplex_of_not_isIndepSet lam hσ, zero_div]

/-- **Type I boundary pseudo-independence over $\mathbb{R}$**: for any finite simple graph $G$,
fugacity $\lambda > 0$, vertex subset $S \subseteq V$, partial coloring $\sigma : S \to
\mathrm{Fin}\,2$, radius $R$ and truncation order $m$ satisfying $m + 2 \le R$, feasible boundary
coloring $\tau : \partial B(S, R) \to \mathrm{Fin}\,2$ whose forced-in set is independent in $G$,
and real evaluation point $z \in \mathbb{R}$,
$$\nu(G, S, \sigma, z, m \mid \partial B(S, R), \tau) = \nu(G, S, \sigma, z, m).$$ -/
theorem typeICondPseudoMarginal_eq_typeIPseudoMarginal [Fintype V] (G : SimpleGraph V) {lam : ℝ}
    (hlam : 0 < lam) (S : Set V) (σ : S → Fin 2) {R m : ℕ} (hmR : m + 2 ≤ R)
    {τ : setMetricSphere G S R → Fin 2}
    (hτ : G.IsIndepSet (forcedInSet (setMetricSphere G S R) τ)) (z : ℝ) :
    typeICondPseudoMarginal G lam S σ (setMetricSphere G S R) τ z m =
      typeIPseudoMarginal G lam S σ z m := by
  apply Complex.ofReal_injective
  rw [coe_typeICondPseudoMarginal G hlam, coe_typeIPseudoMarginal G hlam]
  exact typeICondPseudoMarginalComplex_eq_typeIPseudoMarginalComplex G hlam S σ hmR hτ (z : ℂ)

/-- Specialization of Type I real boundary pseudo-independence to the maximal admissible truncation
order $m = R - 2$ for $R \ge 2$. -/
theorem typeICondPseudoMarginal_eq_typeIPseudoMarginal_sub_two [Fintype V] (G : SimpleGraph V)
    {lam : ℝ} (hlam : 0 < lam) (S : Set V) (σ : S → Fin 2) {R : ℕ} (hR : 2 ≤ R)
    {τ : setMetricSphere G S R → Fin 2}
    (hτ : G.IsIndepSet (forcedInSet (setMetricSphere G S R) τ)) (z : ℝ) :
    typeICondPseudoMarginal G lam S σ (setMetricSphere G S R) τ z (R - 2) =
      typeIPseudoMarginal G lam S σ z (R - 2) :=
  typeICondPseudoMarginal_eq_typeIPseudoMarginal G hlam S σ (by omega) hτ z

/-! ### Concrete Erratum 2b disproofs -/

private lemma card_coe_eq_ncard (A : Set V) [Fintype A] : Fintype.card A = A.ncard := by
  rw [← Set.toFinset_card, ← Set.ncard_eq_toFinset_card']

private lemma realRecipRootSum_one_add_C_mul_X {c : ℝ} (hc : c ≠ 0) (k : ℕ) :
    realRecipRootSum (1 + Polynomial.C c * Polynomial.X) k = (-c) ^ k := by
  have hcC : (-c : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hc)
  have hmap : (1 + Polynomial.C c * Polynomial.X : ℝ[X]).map (algebraMap ℝ ℂ) =
      1 - Polynomial.C (-c : ℂ) * Polynomial.X := by
    simp only [Polynomial.map_add, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_X, Complex.coe_algebraMap, Polynomial.C_neg]
    ring
  rw [realRecipRootSum_def, hmap, recipRootSum_one_sub_C_mul_X hcC]
  have hcast : (((-c : ℝ) ^ k : ℝ) : ℂ) = (-c : ℂ) ^ k := by push_cast; rfl
  rw [← hcast, Complex.ofReal_re]

private lemma realRecipRootSum_one_eq_neg_coeff_one {p : ℝ[X]} (hp0 : p.eval 0 = 1) :
    realRecipRootSum p 1 = -p.coeff 1 := by
  have hset : girardWeightSet 1 = {fun _ : Fin 1 ↦ 1} := by
    ext m; rw [mem_girardWeightSet_iff, Finset.mem_singleton, Fin.sum_univ_one]
    exact ⟨fun hm ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]; omega, fun h ↦ h ▸ rfl⟩
  rw [realRecipRootSum_eq_girard hp0 le_rfl, hset, Finset.sum_singleton,
    girardCoeff_def, Fin.sum_univ_one, Fin.prod_univ_one, Fin.prod_univ_one]
  norm_num

private lemma indepSetCount_one [Fintype V] (G : SimpleGraph V) :
    G.indepSetCount 1 = Fintype.card V := by
  rw [G.indepSetCount_def, ← Nat.card_eq_fintype_card]
  refine (Nat.card_congr
    { toFun := fun v ↦ ⟨{v}, ⟨fun _ ha _ hb hne _ ↦ hne (by
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
        exact ha.trans hb.symm), Finset.card_singleton v⟩⟩
      invFun := fun I ↦ (Finset.card_eq_one.mp I.2.card_eq).choose
      left_inv := fun v ↦ Finset.singleton_injective
        (Finset.card_eq_one.mp (Finset.card_singleton v)).choose_spec.symm
      right_inv := fun I ↦ Subtype.ext
        (Finset.card_eq_one.mp I.2.card_eq).choose_spec.symm }).symm

private lemma realTruncLogTaylor_typeIPartitionPoly_one_one_one [Fintype V] (G : SimpleGraph V) :
    realTruncLogTaylor (typeIPartitionPoly G 1) 1 1 = (Fintype.card V : ℝ) := by
  rw [realTruncLogTaylor_of_eval_zero_eq_one (eval_zero_typeIPartitionPoly G 1),
    Finset.Icc_self, Finset.sum_singleton, realRecipRootSum_one_eq_neg_coeff_one
      (eval_zero_typeIPartitionPoly G 1), coeff_typeIPartitionPoly, indepSetCount_one]
  ring

private lemma typeIPseudoMarginal_one_one_one [Fintype V] (G : SimpleGraph V) {A : Set V}
    {α : A → Fin 2} [Fintype (hardCoreRemainingSet G A α)]
    (hA : G.IsIndepSet (forcedInSet A α)) :
    typeIPseudoMarginal G 1 A α 1 1 =
      Real.exp ((Fintype.card (hardCoreRemainingSet G A α) : ℝ) - (Fintype.card V : ℝ)) := by
  rw [typeIPseudoMarginal_of_isIndepSet 1 hA, typeIPinnedPoly_of_isIndepSet 1 hA, one_pow,
    Polynomial.C_1, one_mul, realTruncLogTaylor_typeIPartitionPoly_one_one_one,
    realTruncLogTaylor_typeIPartitionPoly_one_one_one, ← Real.exp_sub]

/-- On $K_2$ with $\lambda = 1$, $R = 2$, $S = \{0\}$, $\sigma \equiv 0$, $\tau \equiv 0$, and
$z = 1$, the boundary sphere $\partial B(S, 2)$ is empty, yet the conditional Type I
pseudo-marginal of order $R / 2 = 1$ equals $e^{-1}$ whereas the unconditional Type I
pseudo-marginal of order $R = 2$ equals $e^{1/2}$. -/
theorem typeICondPseudoMarginal_ne_typeIPseudoMarginal_mismatched_order :
    let G := SimpleGraph.completeGraph (Fin 2); let S : Set (Fin 2) := {0}
    let σ : S → Fin 2 := fun _ ↦ 0; let τ : setMetricSphere G S 2 → Fin 2 := fun _ ↦ 0
    typeICondPseudoMarginal G 1 S σ (setMetricSphere G S 2) τ 1 (2 / 2) ≠
      typeIPseudoMarginal G 1 S σ 1 2 := by
  classical
  intro G S σ τ
  have hT : setMetricSphere G S 2 = ∅ := by
    ext v; simp only [S, mem_setMetricSphere_iff, Set.mem_singleton_iff, exists_eq_left, forall_eq,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro _; fin_cases v
    · simp
    · dsimp; rw [G.edist_eq_one_iff_adj.mpr (by decide)]; norm_num
  have hFS : forcedInSet S σ = ∅ := by ext v; simp [mem_forcedInSet_iff, σ]
  have hFT : forcedInSet (setMetricSphere G S 2) τ = ∅ := by ext v; simp [mem_forcedInSet_iff, τ]
  have hFST : forcedInSet (S ∪ setMetricSphere G S 2) (unionColoring σ τ) = ∅ := by
    rw [forcedInSet_union_of_agree (coloringsAgree_of_disjoint (by simp [hT]) σ τ), hFS, hFT,
      Set.union_empty]
  have hindS : G.IsIndepSet (forcedInSet S σ) := hFS ▸ fun _ h ↦ False.elim h
  have hindT : G.IsIndepSet (forcedInSet (setMetricSphere G S 2) τ) := hFT ▸ fun _ h ↦ False.elim h
  have hindST : G.IsIndepSet (forcedInSet (S ∪ setMetricSphere G S 2) (unionColoring σ τ)) :=
    hFST ▸ fun _ h ↦ False.elim h
  have hRemS : hardCoreRemainingSet G S σ = {1} := by
    ext v; change v ∉ S ∪ setMetricBall G (forcedInSet S σ) 1 ↔ v = 1
    rw [hFS, setMetricBall_empty, Set.union_empty]; fin_cases v <;> simp [S]
  have hRemT : hardCoreRemainingSet G (setMetricSphere G S 2) τ = Set.univ := by
    ext v; change v ∉ setMetricSphere G S 2 ∪ setMetricBall G (forcedInSet _ τ) 1 ↔ True
    rw [hFT, hT]; simp
  have hRemST : hardCoreRemainingSet G (S ∪ setMetricSphere G S 2) (unionColoring σ τ) = {1} := by
    ext v; change v ∉ (S ∪ setMetricSphere G S 2) ∪ setMetricBall G (forcedInSet _ _) 1 ↔ v = 1
    rw [hFST, hT, setMetricBall_empty, Set.union_empty, Set.union_empty]
    fin_cases v <;> simp [S]
  have hcardS : Fintype.card (hardCoreRemainingSet G S σ) = 1 := by
    rw [card_coe_eq_ncard, hRemS, Set.ncard_singleton]
  have hcardT : Fintype.card (hardCoreRemainingSet G (setMetricSphere G S 2) τ) = 2 := by
    rw [card_coe_eq_ncard, hRemT]; simp [Nat.card_eq_fintype_card]
  have hcardST : Fintype.card
      (hardCoreRemainingSet G (S ∪ setMetricSphere G S 2) (unionColoring σ τ)) = 1 := by
    rw [card_coe_eq_ncard, hRemST, Set.ncard_singleton]
  have hlhs :
      typeICondPseudoMarginal G 1 S σ (setMetricSphere G S 2) τ 1 (2 / 2) = Real.exp (-1) := by
    rw [show 2 / 2 = 1 from rfl, typeICondPseudoMarginal_def,
      typeIPseudoMarginal_one_one_one G hindST, typeIPseudoMarginal_one_one_one G hindT,
      hcardST, hcardT, Fintype.card_fin, ← Real.exp_sub]; congr 1; norm_num
  have hind2_G : G.indepSetCount 2 = 0 := by
    simpa [G, SimpleGraph.completeGraph_eq_top] using SimpleGraph.indepSetCount_top_fin_two
  have hpG : typeIPartitionPoly G 1 = 1 + Polynomial.C 2 * Polynomial.X := by
    rw [typeIPartitionPoly_def, Fintype.card_fin, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, SimpleGraph.indepSetCount_zero, indepSetCount_one, hind2_G,
      Fintype.card_fin]
    simp only [Nat.cast_one, Nat.cast_ofNat, CharP.cast_eq_zero, one_pow, mul_one, zero_mul,
      pow_zero, pow_one, Polynomial.C_1, Polynomial.C_0]; ring
  have hpPin : typeIPinnedPoly G 1 S σ = 1 + Polynomial.C 1 * Polynomial.X := by
    rw [typeIPinnedPoly_of_isIndepSet 1 hindS, one_pow, Polynomial.C_1, one_mul,
      typeIPartitionPoly_def, hcardS, Finset.sum_range_succ, Finset.sum_range_one,
      SimpleGraph.indepSetCount_zero, indepSetCount_one, hcardS]
    simp only [Nat.cast_one, mul_one, pow_zero, pow_one, Polynomial.C_1]
  have hIcc2 : Finset.Icc 1 2 = {1, 2} := by decide
  have hrhs : typeIPseudoMarginal G 1 S σ 1 2 = Real.exp (1 / 2) := by
    rw [typeIPseudoMarginal_of_isIndepSet 1 hindS, hpPin, hpG,
      realTruncLogTaylor_def, realTruncLogTaylor_def, hIcc2,
      Finset.sum_pair (by decide), Finset.sum_pair (by decide),
      realRecipRootSum_one_add_C_mul_X one_ne_zero 1,
      realRecipRootSum_one_add_C_mul_X one_ne_zero 2,
      realRecipRootSum_one_add_C_mul_X two_ne_zero 1,
      realRecipRootSum_one_add_C_mul_X two_ne_zero 2]
    have hev : ∀ a : ℝ, (1 + Polynomial.C a * Polynomial.X).eval 0 = 1 := fun _ ↦ by simp
    rw [hev 1, hev 2, Real.log_one, ← Real.exp_sub]; congr 1; norm_num
  rw [hlhs, hrhs]; intro hEq; have hlin := Real.exp_injective hEq; norm_num at hlin

/-- On the $4$-vertex path graph $P_4$ ($0 - 1 - 2 - 3$) with $\lambda = 1$, $R = 2$, $m = 1$,
$S = \{0\}$, $\sigma \equiv 1$, $\tau \equiv 1$ on $\partial B(S, 2) = \{2\}$, and $z = 1$
(satisfying $m \le R$, $2 m \le R$, and feasibility of both pinnings and their union $\{0, 2\}$),
vertex $1$ is deleted by both pinnings, yielding $\nu(P_4, S, \sigma, 1, 1 \mid \partial B(S, 2),
\tau) = e^{-1} \neq e^{-2} = \nu(P_4, S, \sigma, 1, 1)$ and proving sharpness of $m + 2 \le R$. -/
theorem typeICondPseudoMarginal_ne_typeIPseudoMarginal_radius_two_order_one :
    let G := SimpleGraph.pathGraph 4; let S : Set (Fin 4) := {0}
    let σ : S → Fin 2 := fun _ ↦ 1; let τ : setMetricSphere G S 2 → Fin 2 := fun _ ↦ 1
    G.IsIndepSet (forcedInSet S σ) ∧
      G.IsIndepSet (forcedInSet (setMetricSphere G S 2) τ) ∧
      G.IsIndepSet (forcedInSet (S ∪ setMetricSphere G S 2) (unionColoring σ τ)) ∧
      typeICondPseudoMarginal G 1 S σ (setMetricSphere G S 2) τ 1 1 ≠
        typeIPseudoMarginal G 1 S σ 1 1 := by
  classical
  intro G S σ τ
  have hT : setMetricSphere G S 2 = {2} := by
    ext v; simp only [S, mem_setMetricSphere_iff, Set.mem_singleton_iff, exists_eq_left, forall_eq,
      G, SimpleGraph.edist_pathGraph]
    fin_cases v <;> decide
  have hFS : forcedInSet S σ = {0} := by ext v; simp [mem_forcedInSet_iff, S, σ]
  have hFT : forcedInSet (setMetricSphere G S 2) τ = {2} := by
    ext v; simp only [mem_forcedInSet_iff, τ, exists_prop, and_true, hT, Set.mem_singleton_iff]
  have hdisjST : Disjoint S (setMetricSphere G S 2) := disjoint_setMetricSphere (by omega)
  have hFST : forcedInSet (S ∪ setMetricSphere G S 2) (unionColoring σ τ) = {0, 2} := by
    rw [forcedInSet_union_of_agree (coloringsAgree_of_disjoint hdisjST σ τ), hFS, hFT]
    ext v; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hindS : G.IsIndepSet (forcedInSet S σ) := hFS ▸ by simp [SimpleGraph.IsIndepSet]
  have hindT : G.IsIndepSet (forcedInSet (setMetricSphere G S 2) τ) :=
    hFT ▸ by simp [SimpleGraph.IsIndepSet]
  have hindST : G.IsIndepSet (forcedInSet (S ∪ setMetricSphere G S 2) (unionColoring σ τ)) := by
    rw [hFST]; intro u hu v hv hne hadj; rw [SimpleGraph.pathGraph_adj] at hadj
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp at hne hadj
  refine ⟨hindS, hindT, hindST, ?_⟩
  have hball0 : setMetricBall G ({0} : Set (Fin 4)) 1 = {0, 1} := by
    ext v; simp only [setMetricBall_singleton, SimpleGraph.mem_metricBall_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, G, SimpleGraph.edist_pathGraph]
    fin_cases v <;> decide
  have hball2 : setMetricBall G ({2} : Set (Fin 4)) 1 = {1, 2, 3} := by
    ext v; simp only [setMetricBall_singleton, SimpleGraph.mem_metricBall_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, G, SimpleGraph.edist_pathGraph]
    fin_cases v <;> decide
  have hRemS : hardCoreRemainingSet G S σ = {2, 3} := by
    ext v; change v ∉ S ∪ setMetricBall G (forcedInSet S σ) 1 ↔ v ∈ ({2, 3} : Set (Fin 4))
    rw [hFS, hball0]; fin_cases v <;> simp [S]
  have hRemT : hardCoreRemainingSet G (setMetricSphere G S 2) τ = {0} := by
    ext v; change v ∉ setMetricSphere G S 2 ∪ setMetricBall G (forcedInSet _ τ) 1 ↔ v = 0
    rw [hFT, hT, hball2]; fin_cases v <;> simp
  have hRemST : hardCoreRemainingSet G (S ∪ setMetricSphere G S 2) (unionColoring σ τ) = ∅ := by
    ext v; change v ∉ hardCoreDeletedSet G _ _ ↔ False
    rw [hardCoreDeletedSet_union_of_agree G (coloringsAgree_of_disjoint hdisjST σ τ)]
    change v ∉ (S ∪ setMetricBall G (forcedInSet S σ) 1) ∪
      (setMetricSphere G S 2 ∪ setMetricBall G (forcedInSet _ τ) 1) ↔ False
    rw [hFS, hball0, hFT, hT, hball2]; fin_cases v <;> simp [S]
  have hcardS : Fintype.card (hardCoreRemainingSet G S σ) = 2 := by
    rw [card_coe_eq_ncard, hRemS, Set.ncard_pair (by decide)]
  have hcardT : Fintype.card (hardCoreRemainingSet G (setMetricSphere G S 2) τ) = 1 := by
    rw [card_coe_eq_ncard, hRemT, Set.ncard_singleton]
  have hcardST : Fintype.card
      (hardCoreRemainingSet G (S ∪ setMetricSphere G S 2) (unionColoring σ τ)) = 0 := by
    rw [card_coe_eq_ncard, hRemST, Set.ncard_empty]
  rw [typeICondPseudoMarginal_def, typeIPseudoMarginal_one_one_one G hindST,
    typeIPseudoMarginal_one_one_one G hindT, typeIPseudoMarginal_one_one_one G hindS,
    hcardST, hcardT, hcardS, Fintype.card_fin, ← Real.exp_sub]
  intro hEq; have hlin := Real.exp_injective hEq; norm_num at hlin

/-- On the $5$-cycle $C_5$ with $\lambda = 1$, $R = 2$, $m = 0$ (satisfying $m + 2 \le R$),
$S = \{0\}$, $\sigma \equiv 0$, $z = 1$, and $\tau \equiv 1$ on $\partial B(S, 2)$, the boundary
vertices $2, 3 \in \partial B(S, 2)$ are adjacent in $C_5$, so the infeasible boundary assignment
$\tau$ forces the conditional Type I pseudo-marginal to vanish while the unconditional Type I
pseudo-marginal is strictly positive. -/
theorem typeICondPseudoMarginal_ne_typeIPseudoMarginal_infeasible_boundary :
    let G := SimpleGraph.cycleGraph 5; let S : Set (Fin 5) := {0}
    let σ : S → Fin 2 := fun _ ↦ 0; let τ : setMetricSphere G S 2 → Fin 2 := fun _ ↦ 1
    0 + 2 ≤ 2 ∧ G.IsIndepSet (forcedInSet S σ) ∧
      ¬ G.IsIndepSet (forcedInSet (setMetricSphere G S 2) τ) ∧
      typeICondPseudoMarginal G 1 S σ (setMetricSphere G S 2) τ 1 0 ≠
        typeIPseudoMarginal G 1 S σ 1 0 := by
  intro G S σ τ
  have hFS : forcedInSet S σ = ∅ := by ext v; simp [mem_forcedInSet_iff, σ]
  have hindS : G.IsIndepSet (forcedInSet S σ) := hFS ▸ fun _ h ↦ False.elim h
  have hmem_sph : ∀ (w u : Fin 5), w ≠ 0 → G.Adj 0 u → G.Adj u w → ¬ G.Adj 0 w →
      w ∈ setMetricSphere G S 2 := fun w u hw0 h0u huw hn0w ↦ by
    rw [mem_setMetricSphere_iff]; simp only [S, Set.mem_singleton_iff, exists_eq_left, forall_eq]
    refine ⟨(SimpleGraph.Walk.cons h0u (SimpleGraph.Walk.cons huw .nil)).edist_le, ?_⟩
    by_contra! hlt
    obtain ⟨p, hp⟩ := G.mem_metricBall_iff_exists_walk.mp
      (G.mem_metricBall_iff.mpr (by simpa using Order.le_of_lt_add_one hlt))
    cases p with
    | nil => exact hw0 rfl
    | @cons _ z _ hadj q =>
      cases q with
      | nil => exact hn0w hadj
      | cons _ _ => simp only [SimpleGraph.Walk.length_cons] at hp; omega
  have h2_mem : (2 : Fin 5) ∈ setMetricSphere G S 2 :=
    hmem_sph 2 1 (by decide) (by decide) (by decide) (by decide)
  have h3_mem : (3 : Fin 5) ∈ setMetricSphere G S 2 :=
    hmem_sph 3 4 (by decide) (by decide) (by decide) (by decide)
  have hnindT : ¬ G.IsIndepSet (forcedInSet (setMetricSphere G S 2) τ) := fun hindT ↦
    hindT ⟨h2_mem, rfl⟩ ⟨h3_mem, rfl⟩ (by decide) (by decide)
  refine ⟨by omega, hindS, hnindT, ?_⟩
  rw [typeICondPseudoMarginal_def, typeIPseudoMarginal_of_not_isIndepSet 1 hnindT, div_zero,
    typeIPseudoMarginal_of_isIndepSet 1 hindS]
  exact (div_pos (Real.exp_pos _) (Real.exp_pos _)).ne

/-- Non-degenerate instantiation on the $5$-vertex path graph $P_5$ at arbitrary fugacity
$\lambda > 0$, truncation order $m = 1$, radius $R = 3$ ($m + 2 \le R$), $S = \{0\}$ with
$\sigma \equiv 1$, and $\tau \equiv 1$ on the nonempty boundary sphere $\partial B(S, 3) = \{3\}$.
-/
theorem typeICondPseudoMarginal_pathGraph_five_eq {lam : ℝ} (hlam : 0 < lam) (z : ℝ) :
    let G := SimpleGraph.pathGraph 5; let S : Set (Fin 5) := {0}
    let σ : S → Fin 2 := fun _ ↦ 1; let τ : setMetricSphere G S 3 → Fin 2 := fun _ ↦ 1
    G.Connected ∧ (forcedInSet S σ).Nonempty ∧
      (forcedInSet (setMetricSphere G S 3) τ).Nonempty ∧
      typeICondPseudoMarginal G lam S σ (setMetricSphere G S 3) τ z 1 =
        typeIPseudoMarginal G lam S σ z 1 ∧
      0 < typeIPseudoMarginal G lam S σ z 1 := by
  intro G S σ τ
  have hconn : G.Connected := SimpleGraph.connected_pathGraph.mpr (by decide)
  have hT : setMetricSphere G S 3 = {3} := by
    ext v; simp only [S, mem_setMetricSphere_iff, Set.mem_singleton_iff, exists_eq_left, forall_eq,
      G, SimpleGraph.edist_pathGraph]
    fin_cases v <;> decide
  have h3_mem : (3 : Fin 5) ∈ setMetricSphere G S 3 := by rw [hT]; rfl
  have hindS : G.IsIndepSet (forcedInSet S σ) := fun u hu v hv hne _ ↦
    hne ((forcedInSet_subset S σ hu).trans (forcedInSet_subset S σ hv).symm)
  have hindT : G.IsIndepSet (forcedInSet (setMetricSphere G S 3) τ) := fun u hu v hv hne _ ↦
    hne ((hT ▸ forcedInSet_subset _ τ hu).trans (hT ▸ forcedInSet_subset _ τ hv).symm)
  refine ⟨hconn, ⟨0, rfl, rfl⟩, ⟨3, h3_mem, rfl⟩,
    typeICondPseudoMarginal_eq_typeIPseudoMarginal G hlam S σ (by omega) hindT z, ?_⟩
  rw [typeIPseudoMarginal_of_isIndepSet lam hindS]
  exact div_pos (Real.exp_pos _) (Real.exp_pos _)

end PseudoMarginals

end DecoratedGraph

end Papers.arxiv_2011_04915
