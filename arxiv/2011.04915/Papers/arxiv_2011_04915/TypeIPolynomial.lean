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

public import Papers.arxiv_2011_04915.ConcreteModels
public import Papers.arxiv_2011_04915.InducedCounting
public import Papers.arxiv_2011_04915.LogTaylorBounds

import Mathlib.Tactic.Linarith

/-!
# Type I Hard-Core Interpolation Polynomials and Connected Subgraph Expansions

Type I (hard-core / independent-set) interpolating partition and pinned polynomials on finite
simple graphs, universal induced-subgraph reciprocal root power-sum expansions via Girard's
formula, vanishing of disconnected graph coefficients (Lemma 5.1), and connected-only expansions
of origin log-derivatives and truncated log-Taylor polynomials.

## Main declarations

* `Papers.«arxiv-2011.04915».DecoratedGraph.typeIPartitionPoly`,
  `Papers.«arxiv-2011.04915».DecoratedGraph.eval_typeIPartitionPoly_eq_partitionFun`,
  `Papers.«arxiv-2011.04915».DecoratedGraph.typeIPartitionPoly_sum`,
  `Papers.«arxiv-2011.04915».DecoratedGraph.realRecipRootSum_typeIPartitionPoly_sum`
* `Papers.«arxiv-2011.04915».DecoratedGraph.typeIPinnedPoly`,
  `Papers.«arxiv-2011.04915».DecoratedGraph.naiveTypeIPinnedPoly`,
  `Papers.«arxiv-2011.04915».DecoratedGraph.eval_zero_naiveTypeIPinnedPoly_eq_zero`
* `Papers.«arxiv-2011.04915».DecoratedGraphClass.indepClassTuple`,
  `Papers.«arxiv-2011.04915».DecoratedGraphClass.typeIRootBeta`,
  `Papers.«arxiv-2011.04915».DecoratedGraphClass.typeIRootBeta_eq_zero_of_not_isConnected`
* `DecoratedGraph.realRecipRootSum_typeIPartitionPoly_eq_finsum`,
  `DecoratedGraph.realRecipRootSum_typeIPartitionPoly_eq_finsum_conn`,
  `DecoratedGraph.iteratedDeriv_polyAnalyticLog_typeIPartitionPoly_zero`,
  `DecoratedGraph.realTruncLogTaylor_typeIPartitionPoly_eq_sum_finsum_conn`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2011.04915`):
* `eq:Partition-hard-core-interpolated` — `DecoratedGraph.typeIPartitionPoly`,
  `DecoratedGraph.eval_typeIPartitionPoly_eq_partitionFun`, `DecoratedGraph.typeIPinnedPoly`
* `eq:roots-additive` — `DecoratedGraph.realRecipRootSum_typeIPartitionPoly_sum`
* `eq:roots-k-uncolored` — `DecoratedGraphClass.typeIRootBeta`,
  `DecoratedGraph.realRecipRootSum_typeIPartitionPoly_eq_finsum`
* `lemma:Zero-disconnected-uncolored` —
  `DecoratedGraphClass.typeIRootBeta_eq_zero_of_not_isConnected`,
  `DecoratedGraph.realRecipRootSum_typeIPartitionPoly_eq_finsum_conn`,
  `DecoratedGraph.iteratedDeriv_polyAnalyticLog_typeIPartitionPoly_zero`,
  `DecoratedGraph.realTruncLogTaylor_typeIPartitionPoly_eq_sum_finsum_conn`

## Formalization notes

* **Erratum 2b(ii) (Naive $\lambda z$ on forced-in vertices)**: scaling forced-in vertex weights by
  $z$ creates a root at $z = 0$ whenever $\sigma^{-1}(1) \neq \emptyset$
  (`DecoratedGraph.eval_zero_naiveTypeIPinnedPoly_eq_zero`); repaired via
  `DecoratedGraph.typeIPinnedPoly`.
-/

@[expose] public section

namespace Papers.arxiv_2011_04915

open SimpleGraph
open scoped Polynomial

namespace DecoratedGraph

/-! ### Type I interpolating partition polynomial -/

section PartitionPoly
variable {V V₁ V₂ : Type*}

private lemma coeff_finset_sum {ι R : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private lemma eval_finset_sum {ι R : Type*} [CommSemiring R] (s : Finset ι) (f : ι → R[X])
    (x : R) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Type I interpolating independence polynomial
$Z(G(z)) = \sum_{k=0}^{|V|} i_k(G) \lambda^k X^k \in \mathbb{R}[X]$ of a finite simple graph $G$. -/
noncomputable def typeIPartitionPoly [Fintype V] (G : SimpleGraph V) (lam : ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range (Fintype.card V + 1),
    Polynomial.C ((G.indepSetCount k : ℝ) * lam ^ k) * Polynomial.X ^ k

lemma typeIPartitionPoly_def [Fintype V] (G : SimpleGraph V) (lam : ℝ) :
    typeIPartitionPoly G lam =
      ∑ k ∈ Finset.range (Fintype.card V + 1),
        Polynomial.C ((G.indepSetCount k : ℝ) * lam ^ k) * Polynomial.X ^ k := rfl

@[simp, grind =]
lemma coeff_typeIPartitionPoly [Fintype V] (G : SimpleGraph V) (lam : ℝ) (k : ℕ) :
    (typeIPartitionPoly G lam).coeff k = (G.indepSetCount k : ℝ) * lam ^ k := by
  rw [typeIPartitionPoly_def, coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k ∈ Finset.range (Fintype.card V + 1)
  · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Ne.symm hjk])
      (fun hnot ↦ False.elim (hnot hk))]
    simp
  · have hgt : Fintype.card V < k := by rw [Finset.mem_range] at hk; omega
    rw [Finset.sum_eq_zero (fun j hj ↦ by
      rw [Finset.mem_range] at hj; simp [show k ≠ j by omega]),
      indepSetCount_eq_zero_of_gt G hgt, Nat.cast_zero, zero_mul]

@[simp, grind =]
lemma eval_zero_typeIPartitionPoly [Fintype V] (G : SimpleGraph V) (lam : ℝ) :
    (typeIPartitionPoly G lam).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_typeIPartitionPoly,
    SimpleGraph.indepSetCount_zero]
  simp

/-- `typeIPartitionPoly G lam` is never the zero polynomial since its value at $0$ is $1$. -/
lemma typeIPartitionPoly_ne_zero [Fintype V] (G : SimpleGraph V) (lam : ℝ) :
    typeIPartitionPoly G lam ≠ 0 := fun h0 ↦ by
  have hev := eval_zero_typeIPartitionPoly G lam
  rw [h0, Polynomial.eval_zero] at hev; exact zero_ne_one hev

/-- Evaluating `typeIPartitionPoly G lam` at $z \in \mathbb{R}$ gives the hard-core partition
function of $G$ at fugacity $\lambda z$. -/
theorem eval_typeIPartitionPoly_eq_partitionFun [Fintype V] (G : SimpleGraph V) (lam z : ℝ) :
    (typeIPartitionPoly G lam).eval z = (hardCoreDecorated G (lam * z)).partitionFun := by
  rw [typeIPartitionPoly_def, eval_finset_sum, partitionFun_hardCoreDecorated]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_pow, mul_assoc]

@[simp, grind =]
lemma eval_one_typeIPartitionPoly [Fintype V] (G : SimpleGraph V) (lam : ℝ) :
    (typeIPartitionPoly G lam).eval 1 = (hardCoreDecorated G lam).partitionFun := by
  simpa using eval_typeIPartitionPoly_eq_partitionFun G lam 1

/-- The degree of `typeIPartitionPoly G lam` is at most $|V|$. -/
lemma degree_typeIPartitionPoly_le [Fintype V] (G : SimpleGraph V) (lam : ℝ) :
    (typeIPartitionPoly G lam).degree ≤ Fintype.card V := by
  rw [Polynomial.degree_le_iff_coeff_zero]
  intro m hm
  have hm' : Fintype.card V < m := WithBot.coe_lt_coe.mp hm
  rw [coeff_typeIPartitionPoly, indepSetCount_eq_zero_of_gt G hm', Nat.cast_zero, zero_mul]

/-- Isomorphic finite simple graphs have identical Type I interpolating partition polynomials. -/
theorem typeIPartitionPoly_iso [Fintype V₁] [Fintype V₂] {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (lam : ℝ) :
    typeIPartitionPoly G₁ lam = typeIPartitionPoly G₂ lam := by
  refine Polynomial.funext fun z ↦ ?_
  rw [eval_typeIPartitionPoly_eq_partitionFun, eval_typeIPartitionPoly_eq_partitionFun]
  exact ({ toIso := e, mapNodeWeight := fun _ ↦ rfl, mapEdgeWeight := fun _ _ _ ↦ rfl } :
    (hardCoreDecorated G₁ (lam * z)).Iso (hardCoreDecorated G₂ (lam * z))).partitionFun_eq

/-- Multiplicativity of `typeIPartitionPoly` across disjoint graph unions:
$Z((G_1 \oplus G_2)(z)) = Z(G_1(z)) Z(G_2(z))$. -/
theorem typeIPartitionPoly_sum [Fintype V₁] [Fintype V₂] (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (lam : ℝ) :
    typeIPartitionPoly (G₁ ⊕g G₂) lam =
      typeIPartitionPoly G₁ lam * typeIPartitionPoly G₂ lam := by
  refine Polynomial.funext fun z ↦ ?_
  rw [Polynomial.eval_mul, eval_typeIPartitionPoly_eq_partitionFun,
    eval_typeIPartitionPoly_eq_partitionFun, eval_typeIPartitionPoly_eq_partitionFun,
    ← partitionFun_sum]
  let eSum : ((hardCoreDecorated G₁ (lam * z)).sum (hardCoreDecorated G₂ (lam * z))).Iso
      (hardCoreDecorated (G₁ ⊕g G₂) (lam * z)) :=
    { toIso := SimpleGraph.Iso.refl
      mapNodeWeight := by rintro (u | v) <;> rfl
      mapEdgeWeight := by
        rintro (u | u) (v | v) hadj
        · rfl
        · exact False.elim (SimpleGraph.not_adj_sum_inl_inr u v hadj)
        · exact False.elim (SimpleGraph.not_adj_sum_inl_inr v u hadj.symm)
        · rfl }
  exact eSum.symm.partitionFun_eq

/-- Additivity of reciprocal root power sums of `typeIPartitionPoly` across disjoint unions. -/
theorem realRecipRootSum_typeIPartitionPoly_sum [Fintype V₁] [Fintype V₂] (G₁ : SimpleGraph V₁)
    (G₂ : SimpleGraph V₂) (lam : ℝ) (k : ℕ) :
    realRecipRootSum (typeIPartitionPoly (G₁ ⊕g G₂) lam) k =
      realRecipRootSum (typeIPartitionPoly G₁ lam) k +
        realRecipRootSum (typeIPartitionPoly G₂ lam) k := by
  rw [typeIPartitionPoly_sum, realRecipRootSum_mul
    (typeIPartitionPoly_ne_zero G₁ lam) (typeIPartitionPoly_ne_zero G₂ lam)]

end PartitionPoly

/-! ### Pinned Type I polynomial and Erratum 2b(ii) -/

section PinnedPoly
variable {V : Type*}

/-- Pinned Type I interpolating polynomial $Z(G_{S,\sigma}(z))$: equals
$\lambda^{|\sigma^{-1}(1)|} Z(\tilde{G}(z))$ when $\sigma^{-1}(1)$ is independent in $G$ (where
$\tilde{G}$ is the reduced graph on `hardCoreRemainingSet G S σ`), and $0$ otherwise. -/
noncomputable def typeIPinnedPoly [Fintype V] (G : SimpleGraph V) (lam : ℝ) (S : Set V)
    (σ : S → Fin 2) : ℝ[X] := by
  classical
  exact if G.IsIndepSet (forcedInSet S σ) then
    Polynomial.C (lam ^ (forcedInSet S σ).ncard) *
      typeIPartitionPoly (hardCoreReducedGraph G S σ) lam
  else 0

lemma typeIPinnedPoly_def [Fintype V] (G : SimpleGraph V) (lam : ℝ) (S : Set V)
    (σ : S → Fin 2) :
    typeIPinnedPoly G lam S σ = by
      classical
      exact if G.IsIndepSet (forcedInSet S σ) then
        Polynomial.C (lam ^ (forcedInSet S σ).ncard) *
          typeIPartitionPoly (hardCoreReducedGraph G S σ) lam
      else 0 := rfl

lemma typeIPinnedPoly_of_isIndepSet [Fintype V] {G : SimpleGraph V} (lam : ℝ) {S : Set V}
    {σ : S → Fin 2} [Fintype (hardCoreRemainingSet G S σ)]
    (h : G.IsIndepSet (forcedInSet S σ)) :
    typeIPinnedPoly G lam S σ =
      Polynomial.C (lam ^ (forcedInSet S σ).ncard) *
        typeIPartitionPoly (hardCoreReducedGraph G S σ) lam := by
  rw [typeIPinnedPoly_def]; classical simp only [h, ↓reduceIte]; congr!

lemma typeIPinnedPoly_of_not_isIndepSet [Fintype V] {G : SimpleGraph V} (lam : ℝ) {S : Set V}
    {σ : S → Fin 2} (h : ¬ G.IsIndepSet (forcedInSet S σ)) :
    typeIPinnedPoly G lam S σ = 0 := by
  rw [typeIPinnedPoly_def]; classical simp only [h, ↓reduceIte]

@[simp]
lemma typeIPinnedPoly_empty [Fintype V] (G : SimpleGraph V) (lam : ℝ)
    (σ : (∅ : Set V) → Fin 2) :
    typeIPinnedPoly G lam ∅ σ = typeIPartitionPoly G lam := by
  classical
  have hF : forcedInSet (∅ : Set V) σ = ∅ := by
    ext u; change (∃ hu : u ∈ (∅ : Set V), σ ⟨u, hu⟩ = 1) ↔ False; simp
  have hind : G.IsIndepSet (forcedInSet (∅ : Set V) σ) := by
    rw [hF]; exact fun _ hu ↦ False.elim hu
  rw [typeIPinnedPoly_of_isIndepSet lam hind, hF, Set.ncard_empty, pow_zero, Polynomial.C_1,
    one_mul]
  have hRem : ∀ v : V, v ∈ hardCoreRemainingSet G ∅ σ := fun v ↦ by
    change v ∉ (∅ : Set V) ∪ setMetricBall G (forcedInSet (∅ : Set V) σ) 1; simp [hF]
  let eIso : hardCoreReducedGraph G ∅ σ ≃g G :=
    { toEquiv :=
        { toFun := Subtype.val
          invFun := fun v ↦ ⟨v, hRem v⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := Iff.rfl }
  exact typeIPartitionPoly_iso eIso lam

lemma eval_zero_typeIPinnedPoly_of_isIndepSet [Fintype V] {G : SimpleGraph V} (lam : ℝ)
    {S : Set V} {σ : S → Fin 2} (h : G.IsIndepSet (forcedInSet S σ)) :
    (typeIPinnedPoly G lam S σ).eval 0 = lam ^ (forcedInSet S σ).ncard := by
  classical
  rw [typeIPinnedPoly_of_isIndepSet lam h, Polynomial.eval_mul, Polynomial.eval_C,
    eval_zero_typeIPartitionPoly, mul_one]

@[simp]
lemma eval_one_typeIPinnedPoly [Fintype V] (G : SimpleGraph V) (lam : ℝ) (S : Set V)
    (σ : S → Fin 2) :
    (typeIPinnedPoly G lam S σ).eval 1 = ((hardCoreDecorated G lam).nodePin S σ).partitionFun := by
  classical
  rw [partitionFun_nodePin_hardCoreDecorated]
  by_cases h : G.IsIndepSet (forcedInSet S σ)
  · simp only [typeIPinnedPoly_of_isIndepSet lam h, h, ↓reduceIte, Polynomial.eval_mul,
      Polynomial.eval_C, eval_one_typeIPartitionPoly]
  · simp only [typeIPinnedPoly_of_not_isIndepSet lam h, h, ↓reduceIte, Polynomial.eval_zero]

/-- When every vertex of $S$ is non-isolated in $G$, evaluating `typeIPinnedPoly G lam S σ` at $1$
recovers the edge-pinned hard-core partition function. -/
lemma eval_one_typeIPinnedPoly_eq_edgePin [Fintype V] (G : SimpleGraph V) (lam : ℝ) {S : Set V}
    (hiso : ∀ u ∈ S, ∃ v, G.Adj u v) (σ : S → Fin 2) :
    (typeIPinnedPoly G lam S σ).eval 1 = ((hardCoreDecorated G lam).edgePin S σ).partitionFun := by
  rw [eval_one_typeIPinnedPoly, partitionFun_nodePin_hardCoreDecorated,
    partitionFun_edgePin_hardCoreDecorated G lam hiso σ]

/-- The degree of `typeIPinnedPoly G lam S σ` is at most $|V|$. -/
lemma degree_typeIPinnedPoly_le [Fintype V] (G : SimpleGraph V) (lam : ℝ) (S : Set V)
    (σ : S → Fin 2) :
    (typeIPinnedPoly G lam S σ).degree ≤ Fintype.card V := by
  classical
  by_cases h : G.IsIndepSet (forcedInSet S σ)
  · rw [typeIPinnedPoly_of_isIndepSet lam h, Polynomial.degree_le_iff_coeff_zero]
    intro m hm
    have hm' : Fintype.card (hardCoreRemainingSet G S σ) < m :=
      (Fintype.card_subtype_le _).trans_lt (WithBot.coe_lt_coe.mp hm)
    rw [Polynomial.coeff_C_mul, coeff_typeIPartitionPoly, indepSetCount_eq_zero_of_gt _ hm',
      Nat.cast_zero, zero_mul, mul_zero]
  · rw [typeIPinnedPoly_of_not_isIndepSet lam h, Polynomial.degree_zero]; exact bot_le

/-- Naive Type I pinned polynomial obtained by substituting $\lambda X$ for $\lambda$ on forced-in
vertices as well as on the reduced graph $\tilde{G}$. -/
noncomputable def naiveTypeIPinnedPoly [Fintype V] (G : SimpleGraph V) (lam : ℝ) (S : Set V)
    (σ : S → Fin 2) : ℝ[X] := by
  classical
  exact if G.IsIndepSet (forcedInSet S σ) then
    (Polynomial.C lam * Polynomial.X) ^ (forcedInSet S σ).ncard *
      typeIPartitionPoly (hardCoreReducedGraph G S σ) lam
  else 0

lemma naiveTypeIPinnedPoly_def [Fintype V] (G : SimpleGraph V) (lam : ℝ) (S : Set V)
    (σ : S → Fin 2) :
    naiveTypeIPinnedPoly G lam S σ = by
      classical
      exact if G.IsIndepSet (forcedInSet S σ) then
        (Polynomial.C lam * Polynomial.X) ^ (forcedInSet S σ).ncard *
          typeIPartitionPoly (hardCoreReducedGraph G S σ) lam
      else 0 := rfl

/-- Evaluating `naiveTypeIPinnedPoly G lam S σ` at $z \in \mathbb{R}$ equals the node-pinned
partition function of the hard-core model at fugacity $\lambda z$. -/
theorem eval_naiveTypeIPinnedPoly_eq_partitionFun [Fintype V] (G : SimpleGraph V) (lam : ℝ)
    (S : Set V) (σ : S → Fin 2) (z : ℝ) :
    (naiveTypeIPinnedPoly G lam S σ).eval z =
      ((hardCoreDecorated G (lam * z)).nodePin S σ).partitionFun := by
  classical
  rw [naiveTypeIPinnedPoly_def, partitionFun_nodePin_hardCoreDecorated]
  split_ifs with h
  · simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      eval_typeIPartitionPoly_eq_partitionFun]
  · exact Polynomial.eval_zero

/-- Whenever at least one vertex of $S$ is forced into the independent set ($\sigma(u) = 1$),
`naiveTypeIPinnedPoly G lam S σ` vanishes at $z = 0$, preventing log-Taylor expansion at $0$. -/
theorem eval_zero_naiveTypeIPinnedPoly_eq_zero [Fintype V] (G : SimpleGraph V) (lam : ℝ)
    {S : Set V} {σ : S → Fin 2} (hne : (forcedInSet S σ).Nonempty) :
    (naiveTypeIPinnedPoly G lam S σ).eval 0 = 0 := by
  classical
  rw [eval_naiveTypeIPinnedPoly_eq_partitionFun, mul_zero, partitionFun_nodePin_hardCoreDecorated]
  split_ifs with h
  · have hpos : 0 < (forcedInSet S σ).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hne
    rw [zero_pow hpos.ne', zero_mul]
  · rfl

end PinnedPoly

end DecoratedGraph

/-! ### Universal uncolored graph-polynomial expansion and disconnected vanishing -/

namespace DecoratedGraphClass

/-- Canonical `Fin`-indexed tuple of uncolored edgeless graph classes $(I_{i+1})$ repeated with
multiplicities $m_i$ for a Girard weight vector $m : \mathrm{Fin}\,k \to \mathbb{N}$. -/
noncomputable def indepClassTuple (k : ℕ) (m : Fin k → ℕ) :
    Fin (Fintype.card (Σ i : Fin k, Fin (m i))) → DecoratedGraphClass 1 PUnit.{1} := fun ℓ ↦
  (punitDecorated
    (⊥ : SimpleGraph
      (Fin (((Fintype.equivFin (Σ i : Fin k, Fin (m i))).symm ℓ).1.1 + 1)))).toClass

lemma indepClassTuple_def (k : ℕ) (m : Fin k → ℕ) :
    indepClassTuple k m = fun ℓ ↦
      (punitDecorated
        (⊥ : SimpleGraph
          (Fin (((Fintype.equivFin (Σ i : Fin k, Fin (m i))).symm ℓ).1.1 + 1)))).toClass := rfl

lemma sum_cardVerts_indepClassTuple (k : ℕ) (m : Fin k → ℕ) :
    (∑ ℓ : Fin (Fintype.card (Σ i : Fin k, Fin (m i))), (indepClassTuple k m ℓ).cardVerts) =
      ∑ i : Fin k, (i.1 + 1) * m i := by
  rw [indepClassTuple_def]
  simp only [cardVerts_toClass, Fintype.card_fin]
  rw [Equiv.sum_comp (Fintype.equivFin (Σ i : Fin k, Fin (m i))).symm (fun p ↦ p.1.1 + 1),
    Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Nat.mul_comm]

/-- Universal real coefficient $\beta_{c,k}(\lambda)$ of an uncolored graph class
$c \in \mathrm{DecoratedGraphClass}\,1\,\mathrm{PUnit}$ in the $k$-th reciprocal root power sum of
the Type I interpolating partition polynomial at fugacity $\lambda$. -/
noncomputable def typeIRootBeta (lam : ℝ) (k : ℕ) (c : DecoratedGraphClass 1 PUnit.{1}) : ℝ := by
  classical
  exact if k = 0 then 0
    else if c ∈ leVertClassSet 1 PUnit.{1} k then
      ∑ m ∈ girardWeightSet k,
        girardCoeff k m * lam ^ k * (indProdCoeff (indepClassTuple k m) c : ℝ)
    else 0

lemma typeIRootBeta_def (lam : ℝ) (k : ℕ) (c : DecoratedGraphClass 1 PUnit.{1}) :
    typeIRootBeta lam k c = by
      classical
      exact if k = 0 then 0
        else if c ∈ leVertClassSet 1 PUnit.{1} k then
          ∑ m ∈ girardWeightSet k,
            girardCoeff k m * lam ^ k * (indProdCoeff (indepClassTuple k m) c : ℝ)
        else 0 := rfl

@[simp, grind =]
lemma typeIRootBeta_zero_left (lam : ℝ) (c : DecoratedGraphClass 1 PUnit.{1}) :
    typeIRootBeta lam 0 c = 0 := by rw [typeIRootBeta_def]; simp

/-- `typeIRootBeta lam k c` vanishes whenever $c$ has strictly more than $k$ vertices. -/
lemma typeIRootBeta_eq_zero_of_gt {lam : ℝ} {k : ℕ} {c : DecoratedGraphClass 1 PUnit.{1}}
    (hgt : k < c.cardVerts) : typeIRootBeta lam k c = 0 := by
  rw [typeIRootBeta_def]
  classical
  have hnot : c ∉ leVertClassSet 1 PUnit.{1} k := by rw [mem_leVertClassSet_iff]; omega
  simp only [hnot, ↓reduceIte, ite_self]

/-- `typeIRootBeta lam k c` vanishes on the $0$-vertex graph class for every $k \in \mathbb{N}$. -/
lemma typeIRootBeta_eq_zero_of_cardVerts_zero {lam : ℝ} {k : ℕ}
    {c : DecoratedGraphClass 1 PUnit.{1}} (hc : c.cardVerts = 0) :
    typeIRootBeta lam k c = 0 := by
  rw [typeIRootBeta_def]
  classical
  split_ifs with hk0
  · rfl
  · refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [mem_girardWeightSet_iff] at hm
    have hex_i : ∃ i : Fin k, 1 ≤ m i := by
      by_contra! hall
      have h0 : ∑ i : Fin k, (i.1 + 1) * m i = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [Nat.lt_one_iff.mp (hall i)]
      omega
    obtain ⟨i₀, hi₀⟩ := hex_i
    let ℓ₀ : Fin (Fintype.card (Σ i : Fin k, Fin (m i))) :=
      Fintype.equivFin (Σ i : Fin k, Fin (m i)) ⟨i₀, ⟨0, hi₀⟩⟩
    have hex_ℓ : ∃ ℓ : Fin (Fintype.card (Σ i : Fin k, Fin (m i))),
        1 ≤ (indepClassTuple k m ℓ).cardVerts := by
      refine ⟨ℓ₀, ?_⟩
      rw [indepClassTuple_def, cardVerts_toClass, Fintype.card_fin]; omega
    rw [indProdCoeff_eq_zero_of_cardVerts_zero hex_ℓ hc, Nat.cast_zero, mul_zero]
  · rfl

end DecoratedGraphClass

namespace DecoratedGraph

private lemma finset_sum_finsum_mem_mul_indCount {V α : Type*} [Fintype V] (s : Finset α)
    (H : DecoratedGraph V 1 PUnit.{1}) (P : Set (DecoratedGraphClass 1 PUnit.{1}))
    (Φ : α → DecoratedGraphClass 1 PUnit.{1} → ℝ) :
    (∑ a ∈ s, ∑ᶠ c ∈ P, Φ a c * (c.indCount H : ℝ)) =
      ∑ᶠ c ∈ P, (∑ a ∈ s, Φ a c) * (c.indCount H : ℝ) := by
  simp_rw [DecoratedGraphClass.finsum_mem_mul_indCount_eq_sum H P]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun U _ ↦ by
    by_cases hU : (H.induce (U : Set V)).toClass ∈ P <;> simp [Set.indicator, hU]

private lemma ofReal_finsum_mem_mul_indCount {V : Type*} [Fintype V]
    (H : DecoratedGraph V 1 PUnit.{1}) (P : Set (DecoratedGraphClass 1 PUnit.{1}))
    (Φ : DecoratedGraphClass 1 PUnit.{1} → ℝ) :
    ((∑ᶠ c ∈ P, Φ c * (c.indCount H : ℝ) : ℝ) : ℂ) =
      ∑ᶠ c ∈ P, (Φ c : ℂ) * (c.indCount H : ℂ) := by
  rw [DecoratedGraphClass.finsum_mem_mul_indCount_eq_sum H P,
    DecoratedGraphClass.finsum_mem_mul_indCount_eq_sum H P, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun U _ ↦ by
    by_cases hU : (H.induce (U : Set V)).toClass ∈ P <;> simp [Set.indicator, hU]

/-- Universal uncolored induced-subgraph expansion of the $k$-th reciprocal root power sum of
`typeIPartitionPoly G lam` for $k \ge 1$ over graph classes on at most $k$ vertices. -/
theorem realRecipRootSum_typeIPartitionPoly_eq_finsum {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lam : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    realRecipRootSum (typeIPartitionPoly G lam) k =
      ∑ᶠ c ∈ DecoratedGraphClass.leVertClassSet 1 PUnit.{1} k,
        DecoratedGraphClass.typeIRootBeta lam k c * (c.indCount (punitDecorated G) : ℝ) := by
  have hk0 : k ≠ 0 := by omega
  rw [realRecipRootSum_eq_girard (eval_zero_typeIPartitionPoly G lam) hk]
  have hterm : ∀ m ∈ girardWeightSet k,
      girardCoeff k m * ∏ i : Fin k, (typeIPartitionPoly G lam).coeff (i.1 + 1) ^ m i =
        ∑ᶠ c ∈ DecoratedGraphClass.leVertClassSet 1 PUnit.{1} k,
          (girardCoeff k m * lam ^ k *
            (DecoratedGraphClass.indProdCoeff
              (DecoratedGraphClass.indepClassTuple k m) c : ℝ)) *
            (c.indCount (punitDecorated G) : ℝ) := by
    intro m hm
    have hm_sum : ∑ i : Fin k, (i.1 + 1) * m i = k := mem_girardWeightSet_iff.mp hm
    have hpow : (∏ i : Fin k, (typeIPartitionPoly G lam).coeff (i.1 + 1) ^ m i) =
        lam ^ k * ∏ i : Fin k, (G.indepSetCount (i.1 + 1) : ℝ) ^ m i := by
      simp_rw [coeff_typeIPartitionPoly, mul_pow, ← pow_mul]
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hm_sum, mul_comm]
    have hind_prod : (∏ i : Fin k, (G.indepSetCount (i.1 + 1) : ℝ) ^ m i) =
        ∏ ℓ : Fin (Fintype.card (Σ i : Fin k, Fin (m i))),
          ((DecoratedGraphClass.indepClassTuple k m ℓ).indCount (punitDecorated G) : ℝ) := by
      rw [DecoratedGraphClass.indepClassTuple_def]
      simp only [DecoratedGraphClass.indCount_toClass]
      rw [Equiv.prod_comp (Fintype.equivFin (Σ i : Fin k, Fin (m i))).symm
          (fun p ↦ ((punitDecorated.{0, 0}
            (⊥ : SimpleGraph (Fin (p.1.1 + 1)))).indCount (punitDecorated G) : ℝ)),
        Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp [indepSetCount_eq_indCount_punitDecorated.{_, 0}]
    rw [hpow, ← mul_assoc, hind_prod,
      DecoratedGraphClass.prod_cast_indCount_eq_finsum (DecoratedGraphClass.indepClassTuple k m)
        (punitDecorated G),
      DecoratedGraphClass.sum_cardVerts_indepClassTuple, hm_sum,
      ← DecoratedGraphClass.finsum_mem_mul_indCount_const_mul]
  rw [Finset.sum_congr rfl hterm, finset_sum_finsum_mem_mul_indCount]
  refine finsum_mem_congr rfl fun c hc ↦ ?_
  rw [DecoratedGraphClass.typeIRootBeta_def]
  classical simp only [hk0, hc, ↓reduceIte]

end DecoratedGraph

namespace DecoratedGraphClass

/-- **Vanishing of disconnected Type I coefficients**: for every $\lambda \in \mathbb{R}$, every
$k \in \mathbb{N}$, and every disconnected uncolored graph class $c$, `typeIRootBeta lam k c = 0`.
-/
theorem typeIRootBeta_eq_zero_of_not_isConnected (lam : ℝ) (k : ℕ)
    {c : DecoratedGraphClass 1 PUnit.{1}} (hnc : ¬ c.IsConnected) :
    typeIRootBeta lam k c = 0 := by
  rcases k.eq_zero_or_pos with rfl | hk
  · exact typeIRootBeta_zero_left lam c
  · suffices hmain : ∀ r : ℕ, ∀ d : DecoratedGraphClass 1 PUnit.{1},
        d.cardVerts = r → ¬ d.IsConnected → typeIRootBeta lam k d = 0 from
      hmain c.cardVerts c rfl hnc
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro d hdr hd_nc
      rcases r.eq_zero_or_pos with rfl | hr
      · exact typeIRootBeta_eq_zero_of_cardVerts_zero hdr
      · by_cases hgt : k < r
        · exact typeIRootBeta_eq_zero_of_gt (hdr ▸ hgt)
        · push Not at hgt
          obtain ⟨n, H₀, rfl⟩ := exists_rep d
          simp only [cardVerts_toClass, Fintype.card_fin] at hdr; subst hdr
          have hH₀_nc : ¬ H₀.graph.Connected := fun hc ↦ hd_nc (isConnected_toClass_iff.mpr hc)
          have : Nonempty (Fin n) := ⟨⟨0, hr⟩⟩
          obtain ⟨n₁, n₂, H₁, H₂, _, _, hlt₁, hlt₂, ⟨eIso⟩⟩ :=
            H₀.exists_fin_sum_iso_of_not_connected hH₀_nc
          rw [Fintype.card_fin] at hlt₁ hlt₂
          let G₀ := H₀.graph; let G₁ := H₁.graph; let G₂ := H₂.graph
          have hH₀_eq : H₀ = punitDecorated G₀ := H₀.eq_punitDecorated
          have hH₁_eq : H₁ = punitDecorated G₁ := H₁.eq_punitDecorated
          have hH₂_eq : H₂ = punitDecorated G₂ := H₂.eq_punitDecorated
          set P := leVertClassSet 1 PUnit.{1} k
          set Q := leVertConnClassSet 1 PUnit.{1} k
          set β := typeIRootBeta lam k
          have hQP : Q ⊆ P := leVertConnClassSet_subset_leVertClassSet 1 PUnit.{1} k
          have hQ_conn : ∀ x ∈ Q, x.IsConnected := fun _ hx ↦ (mem_leVertConnClassSet_iff.mp hx).2
          have hshrink : ∀ {m : ℕ} (Hm : SimpleGraph (Fin m)), m < n →
              (∑ᶠ x ∈ P, β x * (x.indCount (punitDecorated Hm) : ℝ)) =
                ∑ᶠ x ∈ Q, β x * (x.indCount (punitDecorated Hm) : ℝ) := fun {m} Hm hmn ↦ by
            refine finsum_mem_mul_indCount_subset_of_vanish (punitDecorated Hm) hQP fun x hx ↦ ?_
            by_cases hcard : m < x.cardVerts
            · simp [indCount_eq_zero_of_card_gt (H := punitDecorated Hm) (by simpa using hcard)]
            · have hx_nc : ¬ x.IsConnected := fun hxc ↦
                hx.2 (mem_leVertConnClassSet_iff.mpr ⟨mem_leVertClassSet_iff.mp hx.1, hxc⟩)
              rw [ih x.cardVerts (by omega) x rfl hx_nc, zero_mul]
          have hsum_roots :
              realRecipRootSum (DecoratedGraph.typeIPartitionPoly G₀ lam) k =
                ∑ᶠ x ∈ Q, β x * (x.indCount H₀ : ℝ) := by
            have he_graph : (G₁ ⊕g G₂) ≃g G₀ := eIso.toIso
            rw [← DecoratedGraph.typeIPartitionPoly_iso he_graph lam,
              DecoratedGraph.realRecipRootSum_typeIPartitionPoly_sum,
              DecoratedGraph.realRecipRootSum_typeIPartitionPoly_eq_finsum G₁ lam hk,
              DecoratedGraph.realRecipRootSum_typeIPartitionPoly_eq_finsum G₂ lam hk,
              hshrink G₁ hlt₁, hshrink G₂ hlt₂, ← hH₁_eq, ← hH₂_eq,
              ← finsum_mem_mul_indCount_sum_of_isConnected hQ_conn H₁ H₂ β]
            exact finsum_mem_congr rfl fun x _ ↦ by rw [indCount_congr_right x eIso]
          let c₀ := H₀.toClass
          have hc₀P : c₀ ∈ P := by simpa [P, c₀, mem_leVertClassSet_iff] using hgt
          have hQ_sub : Q ⊆ P \ {c₀} := fun x hx ↦ ⟨hQP hx, fun hEq ↦ by
            have hconn := (mem_leVertConnClassSet_iff.mp hx).2
            rw [Set.mem_singleton_iff.mp hEq] at hconn
            exact hd_nc hconn⟩
          have hexp₀ :
              realRecipRootSum (DecoratedGraph.typeIPartitionPoly G₀ lam) k =
                (∑ᶠ x ∈ Q, β x * (x.indCount H₀ : ℝ)) + β c₀ := by
            rw [DecoratedGraph.realRecipRootSum_typeIPartitionPoly_eq_finsum G₀ lam hk, ← hH₀_eq,
              finsum_mem_mul_indCount_eq_sdiff_singleton_add H₀ hc₀P β,
              show c₀.indCount H₀ = 1 from toClass_indCount_self H₀, Nat.cast_one, mul_one]
            congr 1
            refine finsum_mem_mul_indCount_subset_of_vanish H₀ hQ_sub fun x hx ↦ ?_
            have hx_nc : ¬ x.IsConnected := fun hxc ↦
              hx.2 (mem_leVertConnClassSet_iff.mpr ⟨mem_leVertClassSet_iff.mp hx.1.1, hxc⟩)
            rcases lt_trichotomy x.cardVerts n with hlt | heq | hgt_n
            · rw [ih x.cardVerts hlt x rfl hx_nc, zero_mul]
            · simp [indCount_eq_zero_of_card_eq_of_ne (H := H₀) (by simpa using heq) hx.1.2]
            · simp [indCount_eq_zero_of_card_gt (H := H₀) (by simpa using hgt_n)]
          linarith

end DecoratedGraphClass

namespace DecoratedGraph

section ConnectedExpansion
variable {V : Type*} [Fintype V]

/-- **Connected induced-subgraph expansion of reciprocal root power sums**: for $k \ge 1$, the
$k$-th reciprocal root power sum of `typeIPartitionPoly G lam` expands over connected graph classes
on at most $k$ vertices. -/
theorem realRecipRootSum_typeIPartitionPoly_eq_finsum_conn (G : SimpleGraph V) (lam : ℝ) {k : ℕ}
    (hk : 1 ≤ k) :
    realRecipRootSum (typeIPartitionPoly G lam) k =
      ∑ᶠ c ∈ DecoratedGraphClass.leVertConnClassSet 1 PUnit.{1} k,
        DecoratedGraphClass.typeIRootBeta lam k c * (c.indCount (punitDecorated G) : ℝ) := by
  rw [realRecipRootSum_typeIPartitionPoly_eq_finsum G lam hk]
  refine DecoratedGraphClass.finsum_mem_mul_indCount_subset_of_vanish (punitDecorated G)
    (DecoratedGraphClass.leVertConnClassSet_subset_leVertClassSet 1 PUnit.{1} k) fun c hc ↦ ?_
  have hnc : ¬ c.IsConnected := fun hconn ↦ hc.2 (DecoratedGraphClass.mem_leVertConnClassSet_iff.mpr
    ⟨DecoratedGraphClass.mem_leVertClassSet_iff.mp hc.1, hconn⟩)
  rw [DecoratedGraphClass.typeIRootBeta_eq_zero_of_not_isConnected lam k hnc, zero_mul]

/-- **Connected induced-subgraph expansion of the $k$-th origin log-derivative**: for $k \ge 1$,
the $k$-th derivative at $0$ of `polyAnalyticLog` of the complexified `typeIPartitionPoly G lam`
equals $-(k - 1)! \sum_{c \in \bar{\mathcal{G}}_{k,\mathrm{conn}}} \beta_{c,k}(\lambda)
\mathrm{Ind}(c, G)$. -/
theorem iteratedDeriv_polyAnalyticLog_typeIPartitionPoly_zero (G : SimpleGraph V) (lam : ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    iteratedDeriv k (polyAnalyticLog ((typeIPartitionPoly G lam).map (algebraMap ℝ ℂ))) 0 =
      -((k - 1).factorial : ℂ) *
        ∑ᶠ c ∈ DecoratedGraphClass.leVertConnClassSet 1 PUnit.{1} k,
          (DecoratedGraphClass.typeIRootBeta lam k c : ℂ) *
            (c.indCount (punitDecorated G) : ℂ) := by
  have hp0 : ((typeIPartitionPoly G lam).map (algebraMap ℝ ℂ)).eval 0 ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero,
      eval_zero_typeIPartitionPoly, map_one]
    exact one_ne_zero
  rw [iteratedDeriv_polyAnalyticLog_zero hp0 hk,
    ← coe_realRecipRootSum (by simp [eval_zero_typeIPartitionPoly]) k,
    realRecipRootSum_typeIPartitionPoly_eq_finsum_conn G lam hk, ofReal_finsum_mem_mul_indCount]

/-- **Connected induced-subgraph expansion of `realTruncLogTaylor` for `typeIPartitionPoly`**:
for every $m \in \mathbb{N}$ and $z \in \mathbb{R}$, $T_m(Z(G(\cdot)), z)$ is a sum over $1 \le k
\le m$ of connected induced-subgraph counts on at most $k$ vertices. -/
theorem realTruncLogTaylor_typeIPartitionPoly_eq_sum_finsum_conn (G : SimpleGraph V) (lam : ℝ)
    (m : ℕ) (z : ℝ) :
    realTruncLogTaylor (typeIPartitionPoly G lam) m z =
      -∑ k ∈ Finset.Icc 1 m,
        (∑ᶠ c ∈ DecoratedGraphClass.leVertConnClassSet 1 PUnit.{1} k,
          DecoratedGraphClass.typeIRootBeta lam k c * (c.indCount (punitDecorated G) : ℝ)) /
          (k : ℝ) * z ^ k := by
  rw [realTruncLogTaylor_of_eval_zero_eq_one (eval_zero_typeIPartitionPoly G lam)]
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [realRecipRootSum_typeIPartitionPoly_eq_finsum_conn G lam (Finset.mem_Icc.mp hk).1]

end ConnectedExpansion

end DecoratedGraph

end Papers.arxiv_2011_04915
