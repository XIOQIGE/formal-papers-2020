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

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Type II Edge-Interpolating Partition Polynomials and Spanning-Edge Sums

Type II edge-interpolating partition polynomial $Z(G(z))$, node-weight normalization $L(G)$,
repaired list-coloring $(1 - z)^{e_E(\phi)}$ specialization and $z = 0$ discrepancy witness on
$K_2$, renormalized decoration $\bar{G}$ and $\bar{Z}(G(z))$, and spanning $i$-edge partition sums
$Z_i(H)$ on decorated graphs and isomorphism classes.

## Main declarations

* `Papers.arxiv_2011_04915.DecoratedGraph.typeIINodeTotal`,
  `Papers.arxiv_2011_04915.DecoratedGraph.typeIIPartitionPoly`,
  `Papers.arxiv_2011_04915.DecoratedGraph.eval_zero_typeIIPartitionPoly`,
  `Papers.arxiv_2011_04915.DecoratedGraph.eval_one_typeIIPartitionPoly`,
  `Papers.arxiv_2011_04915.DecoratedGraph.typeIIPartitionPoly_sum`,
  `Papers.arxiv_2011_04915.DecoratedGraph.realRecipRootSum_typeIIPartitionPoly_sum`
* `Papers.arxiv_2011_04915.DecoratedGraph.eval_typeIIPartitionPoly_nodeListColoringDecorated`,
  `Papers.arxiv_2011_04915.DecoratedGraph.eval_zero_nodeListColoringDecorated_ne_paperRaw`
* `Papers.arxiv_2011_04915.DecoratedGraph.barDecorated`,
  `Papers.arxiv_2011_04915.DecoratedGraph.unbarDecorated`,
  `Papers.arxiv_2011_04915.DecoratedGraph.typeIIBarPoly`,
  `Papers.arxiv_2011_04915.DecoratedGraph.spanEdgeSum`,
  `Papers.arxiv_2011_04915.DecoratedGraphClass.spanEdgeSum`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2011.04915`):
* `eq:LGA` and Type II interpolation (`A^{(u,v)}(z) = J + (A^{(u,v)} - J) z`) —
  `DecoratedGraph.typeIINodeTotal`, `DecoratedGraph.typeIIPartitionPoly`,
  `DecoratedGraph.eval_typeIIPartitionPoly_nodeListColoringDecorated`
* `eq:a-reweighted`, `eq:A-reweighted`, `eq:au-normalized`, and $Z_i(H)$ —
  `DecoratedGraph.barDecorated`, `DecoratedGraph.unbarDecorated`, `DecoratedGraph.typeIIBarPoly`,
  `DecoratedGraph.spanEdgeSum`, `DecoratedGraphClass.spanEdgeSum`
-/

@[expose] public section

namespace Papers.arxiv_2011_04915

open SimpleGraph
open scoped Polynomial

namespace DecoratedGraph

private def fin2FunEquiv : (Fin 2 × Fin 2) ≃ (Fin 2 → Fin 2) where
  toFun p i := if i = 0 then p.1 else p.2; invFun φ := (φ 0, φ 1)
  left_inv := fun ⟨_, _⟩ ↦ rfl; right_inv φ := funext fun i ↦ by fin_cases i <;> rfl

section NodeTotal
variable {V V₁ V₂ : Type*} {K : ℕ} {R : Type*}

/-- Node-weight normalization $L(G) = \prod_{u \in V} \sum_{i \in \mathrm{Fin}\,K} a^u_i$. -/
def typeIINodeTotal [Fintype V] [CommSemiring R] (G : DecoratedGraph V K R) : R :=
  ∏ u : V, ∑ i : Fin K, G.nodeWeight u i

lemma typeIINodeTotal_def [Fintype V] [CommSemiring R] (G : DecoratedGraph V K R) :
    G.typeIINodeTotal = ∏ u : V, ∑ i : Fin K, G.nodeWeight u i := rfl

/-- `typeIINodeTotal` factorizes across disjoint unions of decorated graphs. -/
theorem typeIINodeTotal_sum [Fintype V₁] [Fintype V₂] [CommSemiring R]
    (G₁ : DecoratedGraph V₁ K R) (G₂ : DecoratedGraph V₂ K R) :
    (G₁.sum G₂).typeIINodeTotal = G₁.typeIINodeTotal * G₂.typeIINodeTotal := by
  simp only [typeIINodeTotal_def, Fintype.prod_sum_type]; rfl

/-- Over an integral domain, $L(G) \neq 0$ iff every vertex has nonzero total node weight. -/
theorem typeIINodeTotal_ne_zero_iff [Fintype V] [CommSemiring R] [IsDomain R]
    (G : DecoratedGraph V K R) :
    G.typeIINodeTotal ≠ 0 ↔ ∀ u : V, (∑ i : Fin K, G.nodeWeight u i) ≠ 0 := by
  rw [typeIINodeTotal_def, Finset.prod_ne_zero_iff]; simp only [Finset.mem_univ, forall_true_left]

/-- Color-respecting isomorphisms preserve `typeIINodeTotal`. -/
theorem typeIINodeTotal_iso [Fintype V₁] [Fintype V₂] [CommSemiring R]
    {G₁ : DecoratedGraph V₁ K R} {G₂ : DecoratedGraph V₂ K R} (e : G₁.Iso G₂) :
    G₁.typeIINodeTotal = G₂.typeIINodeTotal := by
  rw [typeIINodeTotal_def, typeIINodeTotal_def, ← Equiv.prod_comp e.toEquiv]
  exact Fintype.prod_congr _ _ fun u ↦ Finset.sum_congr rfl fun i _ ↦ by simp [e.nodeWeight_apply u]
end NodeTotal

section TypeIIPoly
variable {V V₁ V₂ : Type*} {K : ℕ}

private def typeIIInterp (G : DecoratedGraph V K ℝ) (z : ℝ) : DecoratedGraph V K ℝ where
  graph := G.graph; nodeWeight := G.nodeWeight
  edgeWeight u v i j := 1 + z * (G.edgeWeight u v i j - 1)
  edgeWeight_symm u v i j := by rw [G.edgeWeight_symm]

/-- Type II interpolating partition polynomial $Z(G(z)) \in \mathbb{R}[X]$. -/
noncomputable def typeIIPartitionPoly [Fintype V] (G : DecoratedGraph V K ℝ) : ℝ[X] := by
  classical
  exact ∑ φ : V → Fin K, Polynomial.C (∏ u : V, G.nodeWeight u (φ u)) *
    ∏ e ∈ G.graph.edgeFinset, (1 + Polynomial.C (G.edgeFactor φ e - 1) * Polynomial.X)

lemma typeIIPartitionPoly_def [Fintype V] (G : DecoratedGraph V K ℝ) :
    G.typeIIPartitionPoly = by
      classical
      exact ∑ φ : V → Fin K, Polynomial.C (∏ u : V, G.nodeWeight u (φ u)) *
        ∏ e ∈ G.graph.edgeFinset, (1 + Polynomial.C (G.edgeFactor φ e - 1) * Polynomial.X) := rfl

lemma typeIIPartitionPoly_eq_sum [Fintype V] (G : DecoratedGraph V K ℝ)
    [Fintype (V → Fin K)] [Fintype G.graph.edgeSet] :
    G.typeIIPartitionPoly = ∑ φ : V → Fin K, Polynomial.C (∏ u : V, G.nodeWeight u (φ u)) *
      ∏ e ∈ G.graph.edgeFinset, (1 + Polynomial.C (G.edgeFactor φ e - 1) * Polynomial.X) := by
  unfold typeIIPartitionPoly; congr!

private lemma eval_typeIIPartitionPoly_eq_partitionFun [Fintype V]
    (G : DecoratedGraph V K ℝ) (z : ℝ) :
    G.typeIIPartitionPoly.eval z = (G.typeIIInterp z).partitionFun := by
  classical
  rw [G.typeIIPartitionPoly_eq_sum, (G.typeIIInterp z).partitionFun_eq_sum,
    Polynomial.eval_finsetSum]
  refine Fintype.sum_congr _ _ fun φ ↦ ?_; rw [(G.typeIIInterp z).homWeight_eq_prod_edgeFinset]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X, typeIIInterp]
  congr 1; refine Finset.prod_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v => simp only [edgeFactor_mk]; ring

/-- At $z = 0$, the Type II interpolating partition polynomial evaluates to $L(G)$. -/
@[simp, grind =] theorem eval_zero_typeIIPartitionPoly [Fintype V] (G : DecoratedGraph V K ℝ) :
    G.typeIIPartitionPoly.eval 0 = G.typeIINodeTotal := by
  classical
  rw [G.typeIIPartitionPoly_eq_sum, Polynomial.eval_finsetSum, G.typeIINodeTotal_def]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X, mul_zero, add_zero, Finset.prod_const_one, mul_one]
  exact (Fintype.prod_sum (fun u (i : Fin K) ↦ G.nodeWeight u i)).symm

lemma typeIIPartitionPoly_ne_zero [Fintype V] {G : DecoratedGraph V K ℝ}
    (hG : G.typeIINodeTotal ≠ 0) : G.typeIIPartitionPoly ≠ 0 := fun h0 ↦ by
  have hev := G.eval_zero_typeIIPartitionPoly; rw [h0, Polynomial.eval_zero] at hev
  exact hG hev.symm

/-- At $z = 1$, the Type II interpolating partition polynomial recovers $Z(G)$. -/
@[simp, grind =] theorem eval_one_typeIIPartitionPoly [Fintype V] (G : DecoratedGraph V K ℝ) :
    G.typeIIPartitionPoly.eval 1 = G.partitionFun := by
  rw [eval_typeIIPartitionPoly_eq_partitionFun]
  let e1 : (G.typeIIInterp 1).Iso G :=
    { toIso := SimpleGraph.Iso.refl, mapNodeWeight := fun _ ↦ rfl,
      mapEdgeWeight := fun {u v} _ ↦ funext fun i ↦ funext fun j ↦ by
        change G.edgeWeight u v i j = 1 + 1 * (G.edgeWeight u v i j - 1); ring }
  exact e1.partitionFun_eq

/-- The degree of `typeIIPartitionPoly G` is at most $|E(G)|$. -/
theorem degree_typeIIPartitionPoly_le [Fintype V] (G : DecoratedGraph V K ℝ)
    [Fintype G.graph.edgeSet] : G.typeIIPartitionPoly.degree ≤ G.graph.edgeFinset.card := by
  classical
  rw [G.typeIIPartitionPoly_eq_sum]
  refine (Polynomial.degree_sum_le Finset.univ _).trans (Finset.sup_le fun φ _ ↦ ?_)
  refine (Polynomial.degree_mul_le _ _).trans ((add_le_add Polynomial.degree_C_le
    (Polynomial.degree_prod_le _ _)).trans ?_)
  rw [zero_add]; exact (Finset.sum_le_sum fun e _ ↦ (Polynomial.degree_add_le _ _).trans
    (max_le (Polynomial.degree_one_le.trans (by simp))
      (Polynomial.degree_C_mul_X_le _))).trans (by simp)

/-- Color-respectingly isomorphic decorated graphs have identical Type II partition polynomials. -/
theorem typeIIPartitionPoly_iso [Fintype V₁] [Fintype V₂] {G₁ : DecoratedGraph V₁ K ℝ}
    {G₂ : DecoratedGraph V₂ K ℝ} (e : G₁.Iso G₂) :
    G₁.typeIIPartitionPoly = G₂.typeIIPartitionPoly := by
  refine Polynomial.funext fun z ↦ ?_
  rw [eval_typeIIPartitionPoly_eq_partitionFun, eval_typeIIPartitionPoly_eq_partitionFun]
  let ez : (G₁.typeIIInterp z).Iso (G₂.typeIIInterp z) :=
    { toIso := e.toIso, mapNodeWeight := e.mapNodeWeight,
      mapEdgeWeight := fun {u v} hadj ↦ funext fun i ↦ funext fun j ↦ by
        have h := congrFun (congrFun (e.mapEdgeWeight hadj) i) j
        change 1 + z * (G₂.edgeWeight (e.toIso u) (e.toIso v) i j - 1) =
          1 + z * (G₁.edgeWeight u v i j - 1); rw [h] }
  exact ez.partitionFun_eq

/-- Multiplicativity of `typeIIPartitionPoly` across disjoint unions of decorated graphs. -/
theorem typeIIPartitionPoly_sum [Fintype V₁] [Fintype V₂] (G₁ : DecoratedGraph V₁ K ℝ)
    (G₂ : DecoratedGraph V₂ K ℝ) :
    (G₁.sum G₂).typeIIPartitionPoly = G₁.typeIIPartitionPoly * G₂.typeIIPartitionPoly := by
  refine Polynomial.funext fun z ↦ ?_
  rw [Polynomial.eval_mul, eval_typeIIPartitionPoly_eq_partitionFun,
    eval_typeIIPartitionPoly_eq_partitionFun, eval_typeIIPartitionPoly_eq_partitionFun,
    ← partitionFun_sum]
  let eSum : ((G₁.sum G₂).typeIIInterp z).Iso ((G₁.typeIIInterp z).sum (G₂.typeIIInterp z)) :=
    { toIso := SimpleGraph.Iso.refl, mapNodeWeight := by rintro (u | v) <;> rfl,
      mapEdgeWeight := by rintro (u | u) (v | v) hadj <;> first | rfl |
        exact False.elim (SimpleGraph.not_adj_sum_inl_inr _ _ hadj) |
        exact False.elim (SimpleGraph.not_adj_sum_inl_inr _ _ hadj.symm) }
  exact eSum.partitionFun_eq

/-- Additivity of reciprocal root power sums of `typeIIPartitionPoly` across disjoint unions when
both factors have nonzero $L(G_j)$. -/
theorem realRecipRootSum_typeIIPartitionPoly_sum [Fintype V₁] [Fintype V₂]
    {G₁ : DecoratedGraph V₁ K ℝ} {G₂ : DecoratedGraph V₂ K ℝ}
    (h₁ : G₁.typeIINodeTotal ≠ 0) (h₂ : G₂.typeIINodeTotal ≠ 0) (k : ℕ) :
    realRecipRootSum (G₁.sum G₂).typeIIPartitionPoly k =
      realRecipRootSum G₁.typeIIPartitionPoly k + realRecipRootSum G₂.typeIIPartitionPoly k := by
  rw [typeIIPartitionPoly_sum,
    realRecipRootSum_mul (typeIIPartitionPoly_ne_zero h₁) (typeIIPartitionPoly_ne_zero h₂)]
end TypeIIPoly

/-! ### List-coloring Type II polynomial identity and $K_2$ discrepancy -/

section ListColoring
variable {V : Type*}

private lemma nodeListColoringDecorated_nw (G : SimpleGraph V) (K : ℕ) (C : V → Set (Fin K))
    (u : V) (i : Fin K) : (nodeListColoringDecorated G K C).nodeWeight u i =
      @ite ℝ (i ∈ C u) (Classical.propDecidable _) 1 0 := rfl

private lemma nodeListColoringDecorated_ef (G : SimpleGraph V) (K : ℕ) (C : V → Set (Fin K))
    (φ : V → Fin K) (u v : V) :
    (nodeListColoringDecorated G K C).edgeFactor φ s(u, v) = if φ u = φ v then 0 else 1 := rfl

/-- Repaired Type II evaluation identity for `nodeListColoringDecorated G K C`: sum over list-valid
assignments $\varphi \in \prod_u C(u)$ of $(1 - z)^{e_E(\varphi)}$ where $e_E(\varphi)$ counts
monochromatic edges. -/
theorem eval_typeIIPartitionPoly_nodeListColoringDecorated [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (K : ℕ) (C : V → Set (Fin K))
    [DecidablePred fun φ : V → Fin K ↦ ∀ u, φ u ∈ C u] (z : ℝ) :
    (nodeListColoringDecorated G K C).typeIIPartitionPoly.eval z =
      ∑ φ ∈ Finset.univ.filter (fun φ : V → Fin K ↦ ∀ u, φ u ∈ C u),
        (1 - z) ^ (G.edgeFinset.filter fun e ↦ Sym2.lift ⟨fun u v ↦ decide (φ u = φ v),
          fun _ _ ↦ by simp [eq_comm]⟩ e = true).card := by
  classical
  rw [(nodeListColoringDecorated G K C).typeIIPartitionPoly_eq_sum, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X, Finset.sum_filter]
  refine Fintype.sum_congr _ _ fun φ ↦ ?_
  have hnodes : (∏ u : V, (nodeListColoringDecorated G K C).nodeWeight u (φ u)) =
      if ∀ u, φ u ∈ C u then 1 else 0 := by
    split_ifs with hC
    · exact Finset.prod_eq_one fun u _ ↦ by rw [nodeListColoringDecorated_nw]; simp [hC u]
    · push Not at hC; obtain ⟨u, hu⟩ := hC
      exact Finset.prod_eq_zero (Finset.mem_univ u)
        (by rw [nodeListColoringDecorated_nw]; simp [hu])
  rw [hnodes]; split_ifs with hC
  · let p : Sym2 V → Prop := fun e ↦
      Sym2.lift ⟨fun u v ↦ decide (φ u = φ v), fun _ _ ↦ by simp [eq_comm]⟩ e = true
    have hedge : (nodeListColoringDecorated G K C).graph.edgeFinset = G.edgeFinset := by
      ext e; simp only [SimpleGraph.mem_edgeFinset]; exact Iff.rfl
    rw [one_mul, hedge, ← Finset.prod_filter_mul_prod_filter_not G.edgeFinset p]
    have hmono : (∏ e ∈ G.edgeFinset.filter p,
        (1 + ((nodeListColoringDecorated G K C).edgeFactor φ e - 1) * z)) =
        (1 - z) ^ (G.edgeFinset.filter p).card := by
      rw [← Finset.prod_const]; refine Finset.prod_congr rfl fun e he ↦ ?_
      induction e using Sym2.ind with | _ u v =>
        have huv : φ u = φ v := by simpa [p] using (Finset.mem_filter.mp he).2
        rw [nodeListColoringDecorated_ef]; simp [huv]; ring
    have hprop : (∏ e ∈ G.edgeFinset.filter (fun e ↦ ¬ p e),
        (1 + ((nodeListColoringDecorated G K C).edgeFactor φ e - 1) * z)) = 1 :=
      Finset.prod_eq_one fun e he ↦ by induction e using Sym2.ind with | _ u v =>
        have huv : φ u ≠ φ v := by simpa [p] using (Finset.mem_filter.mp he).2
        rw [nodeListColoringDecorated_ef]; simp [huv]
    rw [hmono, hprop, mul_one]
  · rw [zero_mul]

/-- Discrepancy witness on $K_2$ ($K = 2$, full lists) at $z = 0$: $\sum_\varphi 0^{e(\varphi)} = 2$
whereas $Z(K_2(0)) = L(K_2) = 4$. -/
theorem eval_zero_nodeListColoringDecorated_ne_paperRaw :
    let G := SimpleGraph.completeGraph (Fin 2); let C : Fin 2 → Set (Fin 2) := fun _ ↦ Set.univ
    (∑ φ : Fin 2 → Fin 2, (0 : ℝ) ^ ((Finset.univ.filter fun u : Fin 2 ↦ φ u ∉ C u).card +
      (G.edgeFinset.filter fun e ↦ Sym2.lift ⟨fun u v ↦ decide (φ u = φ v),
        fun _ _ ↦ by simp [eq_comm]⟩ e = true).card)) ≠
      (nodeListColoringDecorated G 2 C).typeIIPartitionPoly.eval 0 := by
  classical
  intro G C
  have hRHS : (nodeListColoringDecorated G 2 C).typeIIPartitionPoly.eval 0 = 4 := by
    rw [eval_zero_typeIIPartitionPoly, typeIINodeTotal_def]
    simp_rw [show ∀ u : Fin 2, ∑ i : Fin 2, (nodeListColoringDecorated G 2 C).nodeWeight u i = 2
      from fun u ↦ by simp_rw [nodeListColoringDecorated_nw]; simp [C]]; norm_num
  have hE : G.edgeFinset = {s(0, 1)} := by
    ext e; induction e using Sym2.ind with | _ u v => fin_cases u <;> fin_cases v <;> simp [G]
  have hLHS : (∑ φ : Fin 2 → Fin 2, (0 : ℝ) ^
      ((Finset.univ.filter fun u : Fin 2 ↦ φ u ∉ C u).card +
        (G.edgeFinset.filter fun e ↦ Sym2.lift ⟨fun u v ↦ decide (φ u = φ v),
          fun _ _ ↦ by simp [eq_comm]⟩ e = true).card)) = 2 := by
    rw [← Equiv.sum_comp fin2FunEquiv, Fintype.sum_prod_type]
    have hcard : ∀ a b : Fin 2,
        (Finset.univ.filter fun u : Fin 2 ↦ fin2FunEquiv (a, b) u ∉ C u).card +
          (G.edgeFinset.filter fun e ↦ Sym2.lift ⟨fun u v ↦
            decide (fin2FunEquiv (a, b) u = fin2FunEquiv (a, b) v),
            fun _ _ ↦ by simp [eq_comm]⟩ e = true).card = if a = b then 1 else 0 :=
      fun a b ↦ by
        rw [show (Finset.univ.filter fun u : Fin 2 ↦ fin2FunEquiv (a, b) u ∉ C u).card = 0 by
          simp [C], zero_add, hE, Finset.filter_singleton]
        fin_cases a <;> fin_cases b <;> simp [fin2FunEquiv]
    simp_rw [Fin.sum_univ_two, hcard]; norm_num
  rw [hLHS, hRHS]; norm_num
end ListColoring

/-! ### Renormalized bar decoration $\bar{G}$, $\bar{Z}(G(z))$, and spanning-edge sums -/

section BarDecorated
variable {V V₁ V₂ : Type*} {K : ℕ}

/-- Renormalized decorated graph $\bar{G}$ normalizing node weight vectors by their sum and
subtracting $1$ from all edge interaction entries. -/
noncomputable def barDecorated (G : DecoratedGraph V K ℝ) : DecoratedGraph V K ℝ where
  graph := G.graph; nodeWeight u i := G.nodeWeight u i / ∑ j : Fin K, G.nodeWeight u j
  edgeWeight u v i j := G.edgeWeight u v i j - 1
  edgeWeight_symm u v i j := by rw [G.edgeWeight_symm]

/-- Inverse edge-shifting decoration adding $1$ back to all edge interaction entries. -/
def unbarDecorated (H : DecoratedGraph V K ℝ) : DecoratedGraph V K ℝ where
  graph := H.graph; nodeWeight := H.nodeWeight
  edgeWeight u v i j := H.edgeWeight u v i j + 1
  edgeWeight_symm u v i j := by rw [H.edgeWeight_symm]

@[simp] lemma barDecorated_graph (G : DecoratedGraph V K ℝ) : G.barDecorated.graph = G.graph := rfl
@[simp] lemma barDecorated_nodeWeight (G : DecoratedGraph V K ℝ) (u : V) (i : Fin K) :
    G.barDecorated.nodeWeight u i = G.nodeWeight u i / ∑ j : Fin K, G.nodeWeight u j := rfl
@[simp] lemma barDecorated_edgeWeight (G : DecoratedGraph V K ℝ) (u v : V) (i j : Fin K) :
    G.barDecorated.edgeWeight u v i j = G.edgeWeight u v i j - 1 := rfl
@[simp] lemma barDecorated_edgeFactor (G : DecoratedGraph V K ℝ) (φ : V → Fin K) (e : Sym2 V) :
    G.barDecorated.edgeFactor φ e = G.edgeFactor φ e - 1 := by
  induction e using Sym2.ind with | _ _ _ => rfl
@[simp] lemma unbarDecorated_graph (H : DecoratedGraph V K ℝ) :
    H.unbarDecorated.graph = H.graph := rfl
@[simp] lemma unbarDecorated_nodeWeight (H : DecoratedGraph V K ℝ) (u : V) :
    H.unbarDecorated.nodeWeight u = H.nodeWeight u := rfl
@[simp] lemma unbarDecorated_edgeWeight (H : DecoratedGraph V K ℝ) (u v : V) (i j : Fin K) :
    H.unbarDecorated.edgeWeight u v i j = H.edgeWeight u v i j + 1 := rfl
lemma barDecorated_induce (G : DecoratedGraph V K ℝ) (U : Set V) :
    (G.induce U).barDecorated = G.barDecorated.induce U := rfl

/-- Canonical isomorphism `(G₁.sum G₂).barDecorated ≃ G₁.barDecorated.sum G₂.barDecorated`. -/
noncomputable def barDecorated_sum (G₁ : DecoratedGraph V₁ K ℝ) (G₂ : DecoratedGraph V₂ K ℝ) :
    ((G₁.sum G₂).barDecorated).Iso (G₁.barDecorated.sum G₂.barDecorated) where
  toIso := SimpleGraph.Iso.refl; mapNodeWeight := by rintro (u | v) <;> rfl
  mapEdgeWeight := by rintro (u | u) (v | v) hadj <;> first | rfl |
    exact False.elim (SimpleGraph.not_adj_sum_inl_inr _ _ hadj) |
    exact False.elim (SimpleGraph.not_adj_sum_inl_inr _ _ hadj.symm)

/-- Canonical isomorphism `(H₁.sum H₂).unbarDecorated ≃ H₁.unbarDecorated.sum H₂.unbarDecorated`.
-/
def unbarDecorated_sum (H₁ : DecoratedGraph V₁ K ℝ) (H₂ : DecoratedGraph V₂ K ℝ) :
    ((H₁.sum H₂).unbarDecorated).Iso (H₁.unbarDecorated.sum H₂.unbarDecorated) where
  toIso := SimpleGraph.Iso.refl; mapNodeWeight := by rintro (u | v) <;> rfl
  mapEdgeWeight := by rintro (u | u) (v | v) hadj <;> first | rfl |
    exact False.elim (SimpleGraph.not_adj_sum_inl_inr _ _ hadj) |
    exact False.elim (SimpleGraph.not_adj_sum_inl_inr _ _ hadj.symm)

/-- Lifting a color-respecting isomorphism to `barDecorated`. -/
def barDecorated_iso {G₁ : DecoratedGraph V₁ K ℝ} {G₂ : DecoratedGraph V₂ K ℝ} (e : G₁.Iso G₂) :
    G₁.barDecorated.Iso G₂.barDecorated where
  toIso := e.toIso
  mapNodeWeight u := funext fun i ↦ by
    have h := congrFun (e.mapNodeWeight u)
    change G₂.nodeWeight (e.toIso u) i / ∑ j, G₂.nodeWeight (e.toIso u) j =
      G₁.nodeWeight u i / ∑ j, G₁.nodeWeight u j; simp_rw [h]
  mapEdgeWeight {u v} hadj := funext fun i ↦ funext fun j ↦ by
    have h := congrFun (congrFun (e.mapEdgeWeight hadj) i) j
    change G₂.edgeWeight (e.toIso u) (e.toIso v) i j - 1 = G₁.edgeWeight u v i j - 1; rw [h]

/-- Lifting a color-respecting isomorphism to `unbarDecorated`. -/
def unbarDecorated_iso {H₁ : DecoratedGraph V₁ K ℝ} {H₂ : DecoratedGraph V₂ K ℝ} (e : H₁.Iso H₂) :
    H₁.unbarDecorated.Iso H₂.unbarDecorated where
  toIso := e.toIso; mapNodeWeight u := e.mapNodeWeight u
  mapEdgeWeight {u v} hadj := funext fun i ↦ funext fun j ↦ by
    have h := congrFun (congrFun (e.mapEdgeWeight hadj) i) j
    change H₂.edgeWeight (e.toIso u) (e.toIso v) i j + 1 = H₁.edgeWeight u v i j + 1; rw [h]

/-- Whenever every vertex has nonzero total node weight, `barDecorated` has unit node-weight sums.
-/
theorem sum_barDecorated_nodeWeight_eq_one {G : DecoratedGraph V K ℝ}
    (hG : ∀ u : V, (∑ j : Fin K, G.nodeWeight u j) ≠ 0) (u : V) :
    (∑ j : Fin K, G.barDecorated.nodeWeight u j) = 1 := by
  simp only [barDecorated_nodeWeight, ← Finset.sum_div, div_self (hG u)]

/-- `barDecorated` is a left inverse to `unbarDecorated` on unit-sum node-weighted graphs. -/
theorem barDecorated_unbarDecorated_eq {H : DecoratedGraph V K ℝ}
    (hH : ∀ u : V, (∑ j : Fin K, H.nodeWeight u j) = 1) : H.unbarDecorated.barDecorated = H := by
  refine DecoratedGraph.ext rfl (funext fun u ↦ funext fun i ↦ ?_)
    (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ funext fun _ ↦ ?_)
  · simp only [barDecorated_nodeWeight, unbarDecorated_nodeWeight, hH u, div_one]
  · simp only [barDecorated_edgeWeight, unbarDecorated_edgeWeight, add_sub_cancel_right]

/-- `unbarDecorated` of a unit-sum node-weighted graph has `typeIINodeTotal = 1`. -/
theorem typeIINodeTotal_unbarDecorated_eq_one [Fintype V] {H : DecoratedGraph V K ℝ}
    (hH : ∀ u : V, (∑ j : Fin K, H.nodeWeight u j) = 1) :
    H.unbarDecorated.typeIINodeTotal = 1 := by simp [typeIINodeTotal_def, hH]
end BarDecorated

section BarPolyAndSpanEdgeSum
variable {V V₁ V₂ : Type*} {K : ℕ}

/-- Renormalized Type II partition polynomial $\bar{Z}(G(z)) = L(G)^{-1} Z(G(z))$. -/
noncomputable def typeIIBarPoly [Fintype V] (G : DecoratedGraph V K ℝ) : ℝ[X] :=
  Polynomial.C (G.typeIINodeTotal)⁻¹ * G.typeIIPartitionPoly

lemma typeIIBarPoly_def [Fintype V] (G : DecoratedGraph V K ℝ) :
    G.typeIIBarPoly = Polynomial.C (G.typeIINodeTotal)⁻¹ * G.typeIIPartitionPoly := rfl

/-- When $L(G) \neq 0$, the renormalized Type II polynomial satisfies $\bar{Z}(G(0)) = 1$. -/
@[simp, grind =] theorem eval_zero_typeIIBarPoly_eq_one [Fintype V] {G : DecoratedGraph V K ℝ}
    (hG : G.typeIINodeTotal ≠ 0) : G.typeIIBarPoly.eval 0 = 1 := by
  rw [typeIIBarPoly_def, Polynomial.eval_mul, Polynomial.eval_C, eval_zero_typeIIPartitionPoly,
    inv_mul_cancel₀ hG]

/-- When $L(G) \neq 0$, `typeIIBarPoly` and `typeIIPartitionPoly` have identical reciprocal root
power sums. -/
theorem realRecipRootSum_typeIIBarPoly_eq [Fintype V] {G : DecoratedGraph V K ℝ}
    (hG : G.typeIINodeTotal ≠ 0) (k : ℕ) :
    realRecipRootSum G.typeIIBarPoly k = realRecipRootSum G.typeIIPartitionPoly k := by
  rw [typeIIBarPoly_def, realRecipRootSum_C_mul (inv_ne_zero hG)]

/-- Color-respecting isomorphisms preserve `typeIIBarPoly`. -/
theorem typeIIBarPoly_iso [Fintype V₁] [Fintype V₂] {G₁ : DecoratedGraph V₁ K ℝ}
    {G₂ : DecoratedGraph V₂ K ℝ} (e : G₁.Iso G₂) : G₁.typeIIBarPoly = G₂.typeIIBarPoly := by
  rw [typeIIBarPoly_def, typeIIBarPoly_def, typeIINodeTotal_iso e, typeIIPartitionPoly_iso e]

/-- Spanning $i$-edge partition sum $Z_i(H)$ over all $i$-edge spanning subsets of $E(H)$. -/
noncomputable def spanEdgeSum [Fintype V] (i : ℕ) (H : DecoratedGraph V K ℝ) : ℝ := by
  classical
  exact ∑ E' ∈ H.graph.edgeFinset.powerset.filter
      (fun E' ↦ E'.card = i ∧ ∀ u : V, ∃ e ∈ E', u ∈ e),
    ∑ φ : V → Fin K, (∏ u : V, H.nodeWeight u (φ u)) * ∏ e ∈ E', H.edgeFactor φ e

lemma spanEdgeSum_def [Fintype V] (i : ℕ) (H : DecoratedGraph V K ℝ) :
    H.spanEdgeSum i = by
      classical
      exact ∑ E' ∈ H.graph.edgeFinset.powerset.filter
          (fun E' ↦ E'.card = i ∧ ∀ u : V, ∃ e ∈ E', u ∈ e),
        ∑ φ : V → Fin K, (∏ u : V, H.nodeWeight u (φ u)) * ∏ e ∈ E', H.edgeFactor φ e := rfl

lemma spanEdgeSum_eq_sum [Fintype V] [Fintype (V → Fin K)] (i : ℕ)
    (H : DecoratedGraph V K ℝ) [Fintype H.graph.edgeSet]
    [DecidablePred fun E' : Finset (Sym2 V) ↦ E'.card = i ∧ ∀ u : V, ∃ e ∈ E', u ∈ e] :
    H.spanEdgeSum i = ∑ E' ∈ H.graph.edgeFinset.powerset.filter
        (fun E' ↦ E'.card = i ∧ ∀ u : V, ∃ e ∈ E', u ∈ e),
      ∑ φ : V → Fin K, (∏ u : V, H.nodeWeight u (φ u)) * ∏ e ∈ E', H.edgeFactor φ e := by
  unfold spanEdgeSum; congr!

private lemma mem_spanEdgeFilter_map {H₁ : DecoratedGraph V₁ K ℝ} {H₂ : DecoratedGraph V₂ K ℝ}
    [Fintype H₁.graph.edgeSet] [Fintype H₂.graph.edgeSet] (e : H₁.Iso H₂) (i : ℕ)
    [DecidablePred fun E' : Finset (Sym2 V₁) ↦ E'.card = i ∧ ∀ u : V₁, ∃ ed ∈ E', u ∈ ed]
    [DecidablePred fun E' : Finset (Sym2 V₂) ↦ E'.card = i ∧ ∀ u : V₂, ∃ ed ∈ E', u ∈ ed]
    (E' : Finset (Sym2 V₁)) (hE' : E' ∈ H₁.graph.edgeFinset.powerset.filter
      (fun E' ↦ E'.card = i ∧ ∀ u : V₁, ∃ ed ∈ E', u ∈ ed)) :
    E'.map ⟨Sym2.map e, Sym2.map.injective e.injective⟩ ∈ H₂.graph.edgeFinset.powerset.filter
      (fun E' ↦ E'.card = i ∧ ∀ u : V₂, ∃ ed ∈ E', u ∈ ed) := by
  obtain ⟨hsub, hcard, hspan⟩ := Finset.mem_filter.mp hE'
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun ed hed ↦ ?_, by simp [hcard],
    fun v₂ ↦ ?_⟩
  · obtain ⟨ed₁, hed₁, rfl⟩ := Finset.mem_map.mp hed
    exact H₂.graph.mem_edgeFinset.mpr (e.toIso.map_mem_edgeSet_iff.mpr
      (H₁.graph.mem_edgeFinset.mp (Finset.mem_powerset.mp hsub hed₁)))
  · obtain ⟨ed₁, hed₁, hu⟩ := hspan (e.symm v₂)
    exact ⟨Sym2.map e ed₁, Finset.mem_map.mpr ⟨ed₁, hed₁, rfl⟩,
      Sym2.mem_map.mpr ⟨e.symm v₂, hu, e.apply_symm_apply v₂⟩⟩

private lemma map_sym2_map_symm {A B : Type*} (α : A ≃ B) (E' : Finset (Sym2 A)) :
    (E'.map ⟨Sym2.map α, Sym2.map.injective α.injective⟩).map
      ⟨Sym2.map α.symm, Sym2.map.injective α.symm.injective⟩ = E' := by
  ext ed; simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ by
      rw [← h]; induction a using Sym2.ind with | _ _ _ => simpa using ha,
    fun ha ↦ ⟨Sym2.map α ed, ⟨ed, ha, rfl⟩, by induction ed using Sym2.ind with | _ _ _ => simp⟩⟩

/-- Invariance of `spanEdgeSum` under color-respecting graph isomorphisms. -/
theorem Iso.spanEdgeSum_eq [Fintype V₁] [Fintype V₂] {H₁ : DecoratedGraph V₁ K ℝ}
    {H₂ : DecoratedGraph V₂ K ℝ} (e : H₁.Iso H₂) (i : ℕ) : H₁.spanEdgeSum i = H₂.spanEdgeSum i := by
  classical
  rw [H₁.spanEdgeSum_eq_sum i, H₂.spanEdgeSum_eq_sum i]
  let f : Sym2 V₁ ↪ Sym2 V₂ := ⟨Sym2.map e, Sym2.map.injective e.injective⟩
  let g : Sym2 V₂ ↪ Sym2 V₁ := ⟨Sym2.map e.symm, Sym2.map.injective e.symm.injective⟩
  refine Finset.sum_nbij' (fun E' ↦ E'.map f) (fun E₂ ↦ E₂.map g)
    (fun E' hE' ↦ mem_spanEdgeFilter_map e i E' hE')
    (fun E₂ hE₂ ↦ mem_spanEdgeFilter_map e.symm i E₂ hE₂)
    (fun E' _ ↦ map_sym2_map_symm e.toEquiv E')
    (fun E₂ _ ↦ map_sym2_map_symm e.toEquiv.symm E₂) ?_
  intro E' hE'; have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hE').1
  rw [← Equiv.sum_comp (Equiv.arrowCongr e.toEquiv (Equiv.refl (Fin K)))]
  refine Fintype.sum_congr _ _ fun ψ ↦ ?_
  set φ : V₂ → Fin K := Equiv.arrowCongr e.toEquiv (Equiv.refl (Fin K)) ψ
  have hφ : ∀ u : V₁, φ (e u) = ψ u := fun u ↦ congrArg ψ (e.toEquiv.symm_apply_apply u)
  congr 1
  · rw [← Equiv.prod_comp e.toEquiv]
    exact Fintype.prod_congr _ _ fun u ↦ by simp only [Iso.coe_toEquiv, e.nodeWeight_apply, hφ u]
  · rw [Finset.prod_map]; refine Finset.prod_congr rfl fun ed hed ↦ ?_
    have hadj := H₁.graph.mem_edgeFinset.mp (hsub hed)
    induction ed using Sym2.ind with | _ u v =>
      simp only [f, Function.Embedding.coeFn_mk, Sym2.map_mk, edgeFactor_mk]
      rw [e.edgeWeight_apply (H₁.graph.mem_edgeSet.mp hadj), hφ u, hφ v]
end BarPolyAndSpanEdgeSum
end DecoratedGraph

namespace DecoratedGraphClass

/-- Spanning $i$-edge partition sum $Z_i(c)$ lifted to isomorphism classes `DecoratedGraphClass`. -/
noncomputable def spanEdgeSum {K : ℕ} (c : DecoratedGraphClass K ℝ) (i : ℕ) : ℝ :=
  Quotient.liftOn c (fun p ↦ p.2.spanEdgeSum i) fun _ _ ⟨e⟩ ↦ e.spanEdgeSum_eq i

@[simp, grind =] lemma spanEdgeSum_toClass {V : Type*} [Fintype V] {K : ℕ}
    (H : DecoratedGraph V K ℝ) (i : ℕ) : H.toClass.spanEdgeSum i = H.spanEdgeSum i :=
  (H.comapEquivIso (Fintype.equivFin V).symm).spanEdgeSum_eq i

end DecoratedGraphClass

end Papers.arxiv_2011_04915
