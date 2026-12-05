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

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Papers.arxiv_2011_04915.GibbsPinning
public import TauCeti.Probability.Distributions.HardCore

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Models and Bridges to Canonical Carriers

Decorated graph realizations and partition-function identities for the hard-core (independent-set)
model, proper colorings, list colorings, and the Ising spin model, bridged directly to canonical
upstream carriers `SimpleGraph.indepSetCount`, `SimpleGraph.independencePolynomial`,
`SimpleGraph.hardCorePartition`, and `ProbabilityTheory.isingPartition`.

## Main declarations

* `Papers.arxiv_2011_04915.treeThreshold`,
  `Papers.arxiv_2011_04915.treeThreshold_pos`
* `Papers.arxiv_2011_04915.DecoratedGraph.hardCoreDecorated`,
  `Papers.arxiv_2011_04915.DecoratedGraph.partitionFun_hardCoreDecorated`,
  `DecoratedGraph.partitionFun_hardCoreDecorated_eq_eval_independencePolynomial`,
  `Papers.arxiv_2011_04915.DecoratedGraph.partitionFun_hardCoreDecorated_eq_hardCorePartition`,
  `Papers.arxiv_2011_04915.DecoratedGraph.hardCoreReducedGraph`,
  `Papers.arxiv_2011_04915.DecoratedGraph.partitionFun_nodePin_hardCoreDecorated`,
  `Papers.arxiv_2011_04915.DecoratedGraph.partitionFun_edgePin_hardCoreDecorated`
* `Papers.arxiv_2011_04915.DecoratedGraph.properColoringDecorated`,
  `Papers.arxiv_2011_04915.DecoratedGraph.nodeListColoringDecorated`,
  `Papers.arxiv_2011_04915.DecoratedGraph.listColoringDecorated`
* `Papers.arxiv_2011_04915.DecoratedGraph.isingPaperDecorated`,
  `Papers.arxiv_2011_04915.DecoratedGraph.isingPaperDecorated_partitionFun_ne_isingPartition`,
  `Papers.arxiv_2011_04915.DecoratedGraph.isingDecorated`,
  `Papers.arxiv_2011_04915.DecoratedGraph.partitionFun_isingDecorated`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2011.04915`):
* `eq:lambda_c` and `subsection:examples` (hard-core, proper/list-colorings, Ising model) —
  `treeThreshold`, `hardCoreDecorated`, `hardCoreReducedGraph`,
  `partitionFun_nodePin_hardCoreDecorated`, `properColoringDecorated`, `listColoringDecorated`,
  `isingDecorated`, `partitionFun_isingDecorated`.
-/

@[expose] public section

namespace Papers.arxiv_2011_04915

open SimpleGraph
open scoped NNReal

section Threshold
/-- Weitz--Sly uniaxial tree uniqueness threshold $\lambda_c(d) = (d - 1)^{d - 1} / (d - 2)^d$. -/
noncomputable def treeThreshold (d : ℕ) : ℝ :=
  ((d - 1 : ℕ) : ℝ) ^ (d - 1) / ((d - 2 : ℕ) : ℝ) ^ d

lemma treeThreshold_def (d : ℕ) :
    treeThreshold d = ((d - 1 : ℕ) : ℝ) ^ (d - 1) / ((d - 2 : ℕ) : ℝ) ^ d := rfl

/-- For $d \ge 3$, $\lambda_c(d) > 0$. -/
lemma treeThreshold_pos {d : ℕ} (hd : 3 ≤ d) : 0 < treeThreshold d :=
  div_pos (pow_pos (by exact_mod_cast (by omega : 0 < d - 1)) _)
    (pow_pos (by exact_mod_cast (by omega : 0 < d - 2)) _)
end Threshold

namespace DecoratedGraph

section ConcreteModels
variable {V : Type*}

private lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma sum_fin2 {M : Type*} [AddCommMonoid M] (f : Fin 2 → M) :
    (∑ i : Fin 2, f i) = f 0 + f 1 := by
  have h : (Finset.univ : Finset (Fin 2)) = {0, 1} := rfl
  rw [h, Finset.sum_pair (by decide)]

private def finOneArrowEquiv (α : Type*) : α ≃ (Fin 1 → α) where
  toFun i _ := i
  invFun φ := φ 0
  left_inv _ := rfl
  right_inv φ := funext fun x ↦ by fin_cases x; rfl

lemma indepSetCount_eq_zero_of_gt [Fintype V] (G : SimpleGraph V) {k : ℕ}
    (hk : Fintype.card V < k) : G.indepSetCount k = 0 := by
  have hle := G.indepSetCount_le_choose k
  rw [Nat.choose_eq_zero_of_lt hk] at hle
  exact Nat.le_zero.mp hle

/-- Hard-core (independent-set) decorated graph on $G$ with fugacity $\lambda$. -/
def hardCoreDecorated (G : SimpleGraph V) (lam : ℝ) : DecoratedGraph V 2 ℝ where
  graph := G
  nodeWeight _ i := if i = 0 then 1 else lam
  edgeWeight _ _ i j := if i = 1 ∧ j = 1 then 0 else 1
  edgeWeight_symm _ _ i j := by simp only [and_comm]

@[simp] lemma hardCoreDecorated_graph (G : SimpleGraph V) (lam : ℝ) :
    (hardCoreDecorated G lam).graph = G := rfl

@[simp] lemma hardCoreDecorated_nodeWeight (G : SimpleGraph V) (lam : ℝ) (u : V) (i : Fin 2) :
    (hardCoreDecorated G lam).nodeWeight u i = if i = 0 then 1 else lam := rfl

@[simp] lemma hardCoreDecorated_edgeWeight (G : SimpleGraph V) (lam : ℝ) (u v : V)
    (i j : Fin 2) :
    (hardCoreDecorated G lam).edgeWeight u v i j = if i = 1 ∧ j = 1 then 0 else 1 := rfl

lemma isNonneg_hardCoreDecorated (G : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam) :
    (hardCoreDecorated G lam).IsNonneg :=
  ⟨fun _ i ↦ by change 0 ≤ if i = 0 then (1 : ℝ) else lam; split_ifs <;> linarith,
   fun _ _ i j ↦ by change 0 ≤ if i = 1 ∧ j = 1 then (0 : ℝ) else 1; split_ifs <;> norm_num⟩

private lemma homWeight_hardCoreDecorated [Fintype V] (G : SimpleGraph V) (lam : ℝ)
    (φ : V → Fin 2) :
    (hardCoreDecorated G lam).homWeight φ = by
      classical
      exact if G.IsIndepSet {u : V | φ u = 1} then lam ^ ({u : V | φ u = 1}.ncard) else 0 := by
  classical
  rw [(hardCoreDecorated G lam).homWeight_eq_prod_edgeFinset, hardCoreDecorated_graph]
  let Ifin : Finset V := Finset.univ.filter fun u : V ↦ φ u = 1
  have hIcoe : (Ifin : Set V) = {u : V | φ u = 1} := by ext u; simp [Ifin]
  have hnodes : (∏ u : V, (hardCoreDecorated G lam).nodeWeight u (φ u)) =
      lam ^ ({u : V | φ u = 1}.ncard) := by
    rw [← hIcoe, Set.ncard_coe_finset,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun u : V ↦ φ u = 1)]
    have h1 : (∏ u ∈ Ifin, (hardCoreDecorated G lam).nodeWeight u (φ u)) = lam ^ Ifin.card := by
      rw [← Finset.prod_const]; refine Finset.prod_congr rfl fun u hu ↦ ?_
      change (if φ u = 0 then (1 : ℝ) else lam) = lam; simp [(Finset.mem_filter.mp hu).2]
    have h0 : (∏ u ∈ Finset.univ.filter (fun u : V ↦ ¬ φ u = 1),
        (hardCoreDecorated G lam).nodeWeight u (φ u)) = 1 := Finset.prod_eq_one fun u hu ↦ by
      rcases fin2_eq_zero_or_one (φ u) with h | h
      · change (if φ u = 0 then (1 : ℝ) else lam) = 1; simp [h]
      · exact False.elim ((Finset.mem_filter.mp hu).2 h)
    rw [h1, h0, mul_one]
  rw [hnodes]; split_ifs with hind
  · rw [Finset.prod_eq_one (fun e he ↦ by
      induction e using Sym2.ind with | _ u v =>
        have hadj := G.mem_edgeSet.mp (G.mem_edgeFinset.mp he)
        have hnot : ¬ (φ u = 1 ∧ φ v = 1) := fun ⟨hu, hv⟩ ↦ hind hu hv hadj.ne hadj
        change (if φ u = 1 ∧ φ v = 1 then (0 : ℝ) else 1) = 1; simp [hnot]), mul_one]
  · rw [SimpleGraph.isIndepSet_iff, Set.Pairwise] at hind; push Not at hind
    obtain ⟨u, hu, v, hv, _, hadj⟩ := hind
    have hzero : (hardCoreDecorated G lam).edgeFactor φ s(u, v) = 0 := by
      have hu1 : φ u = 1 := hu; have hv1 : φ v = 1 := hv
      change (if φ u = 1 ∧ φ v = 1 then (0 : ℝ) else 1) = 0; simp [hu1, hv1]
    rw [Finset.prod_eq_zero (G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hadj)) hzero, mul_zero]

/-- The hard-core partition function equals the independence polynomial
$\sum_{k=0}^{|V|} i_k(G) \lambda^k$ expressed on `SimpleGraph.indepSetCount`. -/
theorem partitionFun_hardCoreDecorated [Fintype V] (G : SimpleGraph V) (lam : ℝ) :
    (hardCoreDecorated G lam).partitionFun =
      ∑ k ∈ Finset.range (Fintype.card V + 1), (G.indepSetCount k : ℝ) * lam ^ k := by
  classical
  rw [(hardCoreDecorated G lam).partitionFun_eq_sum]; simp_rw [homWeight_hardCoreDecorated]
  let eqv : Finset V ≃ (V → Fin 2) :=
    { toFun := fun I u ↦ if u ∈ I then 1 else 0
      invFun := fun φ ↦ Finset.univ.filter fun u ↦ φ u = 1
      left_inv := fun I ↦ by ext u; simp
      right_inv := fun φ ↦ funext fun u ↦ by
        rcases fin2_eq_zero_or_one (φ u) with h | h <;> simp [h] }
  rw [← Equiv.sum_comp eqv]
  have hI : ∀ I : Finset V, {u : V | eqv I u = 1} = (I : Set V) := fun I ↦ by ext u; simp [eqv]
  simp_rw [hI, Set.ncard_coe_finset]
  rw [← Finset.sum_filter,
    ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (Fintype.card V + 1))
      (fun I _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le I.card_le_univ))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hflt : (Finset.univ.filter (fun I : Finset V ↦ G.IsIndepSet (I : Set V))).filter
      (fun I : Finset V ↦ I.card = k) = Finset.univ.filter (fun I ↦ G.IsNIndepSet k I) := by
    ext I; simp [SimpleGraph.isNIndepSet_iff]
  rw [hflt, Finset.sum_congr rfl (fun I hI ↦ by rw [(Finset.mem_filter.mp hI).2.card_eq]),
    Finset.sum_const, nsmul_eq_mul, G.indepSetCount_def, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- Bridge from `hardCoreDecorated` to PaperLib's `SimpleGraph.independencePolynomial`. -/
theorem partitionFun_hardCoreDecorated_eq_eval_independencePolynomial [Fintype V]
    (G : SimpleGraph V) (lam : ℝ) :
    (hardCoreDecorated G lam).partitionFun =
      (G.independencePolynomial.map (Int.castRingHom ℝ)).eval lam := by
  rw [partitionFun_hardCoreDecorated, G.independencePolynomial_eq_sum_indepSetCount,
    Polynomial.map_sum, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Polynomial.map_pow]

/-- Bridge from `hardCoreDecorated` to TauCeti's `SimpleGraph.hardCorePartition`. -/
theorem partitionFun_hardCoreDecorated_eq_hardCorePartition [Fintype V] (G : SimpleGraph V)
    (lam : ℝ≥0) :
    (hardCoreDecorated G (lam : ℝ)).partitionFun = (G.hardCorePartition lam : ℝ) := by
  classical
  rw [(hardCoreDecorated G (lam : ℝ)).partitionFun_eq_sum, G.hardCorePartition_def]
  simp_rw [homWeight_hardCoreDecorated]
  let eqv : Finset V ≃ (V → Fin 2) :=
    { toFun := fun I u ↦ if u ∈ I then 1 else 0
      invFun := fun φ ↦ Finset.univ.filter fun u ↦ φ u = 1
      left_inv := fun I ↦ by ext u; simp
      right_inv := fun φ ↦ funext fun u ↦ by
        rcases fin2_eq_zero_or_one (φ u) with h | h <;> simp [h] }
  rw [← Equiv.sum_comp eqv]
  have hI : ∀ I : Finset V, {u : V | eqv I u = 1} = (I : Set V) := fun I ↦ by ext u; simp [eqv]
  simp_rw [hI, Set.ncard_coe_finset, ← Finset.sum_filter,
    ← Finset.sum_coe_sort (Finset.univ.filter fun I : Finset V ↦ G.IsIndepSet (I : Set V)),
    NNReal.coe_sum, NNReal.coe_pow]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ by simp) _ _ fun _ ↦ rfl

lemma partitionFun_hardCoreDecorated_pos [Fintype V] (G : SimpleGraph V) {lam : ℝ}
    (hlam : 0 ≤ lam) : 0 < (hardCoreDecorated G lam).partitionFun := by
  classical
  rw [(hardCoreDecorated G lam).partitionFun_eq_sum]
  have h0 : (hardCoreDecorated G lam).homWeight (fun _ ↦ 0) = 1 := by
    rw [homWeight_hardCoreDecorated]; simp
  exact zero_lt_one.trans_le (h0 ▸ Finset.single_le_sum
    (fun φ _ ↦ (hardCoreDecorated G lam).homWeight_nonneg (isNonneg_hardCoreDecorated G hlam) φ)
    (Finset.mem_univ _))

/-- Subset of vertices in $S$ forced into the independent set ($\sigma(u) = 1$). -/
def forcedInSet (S : Set V) (σ : S → Fin 2) : Set V := {u : V | ∃ hu : u ∈ S, σ ⟨u, hu⟩ = 1}

/-- Vertices deleted from $G$ under a hard-core pinning $(S, \sigma)$. -/
def hardCoreDeletedSet (G : SimpleGraph V) (S : Set V) (σ : S → Fin 2) : Set V :=
  S ∪ setMetricBall G (forcedInSet S σ) 1

/-- Remaining vertex subset $V \setminus \mathrm{hardCoreDeletedSet}(G, S, \sigma)$. -/
def hardCoreRemainingSet (G : SimpleGraph V) (S : Set V) (σ : S → Fin 2) : Set V :=
  (hardCoreDeletedSet G S σ)ᶜ

/-- Reduced simple graph $\tilde{G}$ induced on `hardCoreRemainingSet G S σ`. -/
def hardCoreReducedGraph (G : SimpleGraph V) (S : Set V) (σ : S → Fin 2) :
    SimpleGraph (hardCoreRemainingSet G S σ) := G.induce (hardCoreRemainingSet G S σ)

lemma hardCoreReducedGraph_def (G : SimpleGraph V) (S : Set V) (σ : S → Fin 2) :
    hardCoreReducedGraph G S σ = G.induce (hardCoreRemainingSet G S σ) := rfl

lemma hardCoreDeletedSet_subset_setMetricBall_one (G : SimpleGraph V) (S : Set V)
    (σ : S → Fin 2) : hardCoreDeletedSet G S σ ⊆ setMetricBall G S 1 :=
  Set.union_subset (subset_setMetricBall G S 1)
    (setMetricBall_mono (fun _ ⟨hu, _⟩ ↦ hu) le_rfl)

/-- Self-reducibility of the hard-core model under `nodePin`: the pinned partition function equals
$\lambda^{|F|} Z(\tilde{G})$ when the forced-in set $F$ is independent in $G$, and $0$ otherwise. -/
theorem partitionFun_nodePin_hardCoreDecorated [Fintype V] (G : SimpleGraph V) (lam : ℝ)
    (S : Set V) (σ : S → Fin 2) :
    ((hardCoreDecorated G lam).nodePin S σ).partitionFun = by
      classical
      exact if G.IsIndepSet (forcedInSet S σ) then
        lam ^ (forcedInSet S σ).ncard *
          (hardCoreDecorated (hardCoreReducedGraph G S σ) lam).partitionFun
      else 0 := by
  classical
  set F := forcedInSet S σ; set Rem := hardCoreRemainingSet G S σ
  set Gred := hardCoreReducedGraph G S σ
  rw [((hardCoreDecorated G lam).nodePin S σ).partitionFun_eq_sum]
  simp_rw [(hardCoreDecorated G lam).homWeight_nodePin S σ]; split_ifs with hF
  · rw [(hardCoreDecorated Gred lam).partitionFun_eq_sum, Finset.mul_sum]
    let extCol : (Rem → Fin 2) → (V → Fin 2) := fun ψ u ↦
      if huS : u ∈ S then σ ⟨u, huS⟩ else if huRem : u ∈ Rem then ψ ⟨u, huRem⟩ else 0
    have hext_inj : Function.Injective extCol := fun ψ₁ ψ₂ h ↦ funext fun ⟨u, huRem⟩ ↦ by
      have huS : u ∉ S := fun huS ↦ huRem (Or.inl huS)
      simpa [extCol, huS, huRem] using congrFun h u
    have hvanish : ∀ φ ∉ Finset.univ.image extCol,
        (if ∀ u : S, φ u.1 = σ u then (hardCoreDecorated G lam).homWeight φ else 0) = 0 := by
      intro φ hnot; split_ifs with hφS
      · rw [homWeight_hardCoreDecorated]; split_ifs with hind
        · exfalso; apply hnot
          refine Finset.mem_image.mpr ⟨fun u ↦ φ u.1, Finset.mem_univ _, funext fun x ↦ ?_⟩
          by_cases hxS : x ∈ S
          · simp [extCol, hxS, hφS ⟨x, hxS⟩]
          · by_cases hxRem : x ∈ Rem
            · simp [extCol, hxS, hxRem]
            · obtain ⟨w, ⟨hwS, hσw⟩, hwx⟩ := mem_setMetricBall_iff.mp
                ((Set.not_notMem.mp hxRem).resolve_left hxS)
              have hwx_ne : w ≠ x := fun h ↦ hxS (h ▸ hwS)
              have hadj : G.Adj w x := G.edist_eq_one_iff_adj.mp
                (le_antisymm hwx (Order.one_le_iff_ne_zero.mpr (mt G.edist_eq_zero_iff.mp hwx_ne)))
              rcases fin2_eq_zero_or_one (φ x) with hx0 | hx1
              · simp [extCol, hxS, hxRem, hx0]
              · exact False.elim (hind ((hφS ⟨w, hwS⟩).trans hσw) hx1 hwx_ne hadj)
        · rfl
      · rfl
    rw [← Finset.sum_subset (Finset.subset_univ _) (fun φ _ h ↦ hvanish φ h),
      Finset.sum_image hext_inj.injOn]
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    have hψS : ∀ u : S, extCol ψ u.1 = σ u := fun u ↦ by simp [extCol, u.2]
    split_ifs; rw [homWeight_hardCoreDecorated, homWeight_hardCoreDecorated]
    have hset : {u : V | extCol ψ u = 1} = F ∪ ((↑) '' {u : Rem | ψ u = 1}) := by
      ext u; refine ⟨fun hu1 ↦ ?_, ?_⟩
      · change extCol ψ u = 1 at hu1
        by_cases huS : u ∈ S
        · simp only [extCol, huS, ↓reduceDIte] at hu1; exact Or.inl ⟨huS, hu1⟩
        · by_cases huRem : u ∈ Rem
          · simp only [extCol, huS, huRem, ↓reduceDIte] at hu1; exact Or.inr ⟨⟨u, huRem⟩, hu1, rfl⟩
          · simp [extCol, huS, huRem] at hu1
      · rintro (⟨huS, hσu⟩ | ⟨⟨w, hwRem⟩, hw1, rfl⟩)
        · change extCol ψ u = 1; simp [extCol, huS, hσu]
        · have hwS : w ∉ S := fun hwS ↦ hwRem (Or.inl hwS)
          have hw1' : ψ ⟨w, hwRem⟩ = 1 := hw1
          change extCol ψ w = 1; simp [extCol, hwS, hwRem, hw1']
    have hdisj : Disjoint F ((↑) '' {u : Rem | ψ u = 1}) :=
      Set.disjoint_left.mpr fun _ ⟨huS, _⟩ ⟨⟨_, hwRem⟩, _, rfl⟩ ↦ hwRem (Or.inl huS)
    have hind_iff :
        G.IsIndepSet {u : V | extCol ψ u = 1} ↔ Gred.IsIndepSet {u : Rem | ψ u = 1} := by
      rw [hset]; refine ⟨fun h x hx y hy hne hadj ↦
        h (Or.inr ⟨x, hx, rfl⟩) (Or.inr ⟨y, hy, rfl⟩) (Subtype.coe_ne_coe.mpr hne) hadj, ?_⟩
      intro h x hx y hy hne hadj
      rcases hx with hxF | ⟨x', hx', rfl⟩ <;> rcases hy with hyF | ⟨y', hy', rfl⟩
      · exact hF hxF hyF hne hadj
      · exact y'.2 (Or.inr (mem_setMetricBall_iff.mpr
          ⟨x, hxF, (G.edist_eq_one_iff_adj.mpr hadj).le⟩))
      · exact x'.2 (Or.inr (mem_setMetricBall_iff.mpr
          ⟨y, hyF, (G.edist_eq_one_iff_adj.mpr hadj.symm).le⟩))
      · exact h hx' hy' (Subtype.coe_ne_coe.mp hne) hadj
    split_ifs with hindG hind1 hind2
    · rw [hset, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
        Set.ncard_image_of_injective _ Subtype.val_injective, pow_add]
    · exact False.elim (hind1 (hind_iff.mp hindG))
    · exact False.elim (hindG (hind_iff.mpr hind2))
    · rw [mul_zero]
  · refine Finset.sum_eq_zero fun φ _ ↦ ?_
    split_ifs with hφS
    · rw [homWeight_hardCoreDecorated]; split_ifs with hind
      · exact False.elim (hF fun u ⟨huS, hσu⟩ v ⟨hvS, hσv⟩ ↦
          hind ((hφS ⟨u, huS⟩).trans hσu) ((hφS ⟨v, hvS⟩).trans hσv))
      · rfl
    · rfl

/-- Edge-pinned hard-core self-reducibility identity under non-isolation of $S$. -/
theorem partitionFun_edgePin_hardCoreDecorated [Fintype V] (G : SimpleGraph V) (lam : ℝ)
    {S : Set V} (hiso : ∀ u ∈ S, ∃ v, G.Adj u v) (σ : S → Fin 2) :
    ((hardCoreDecorated G lam).edgePin S σ).partitionFun = by
      classical
      exact if G.IsIndepSet (forcedInSet S σ) then
        lam ^ (forcedInSet S σ).ncard *
          (hardCoreDecorated (hardCoreReducedGraph G S σ) lam).partitionFun
      else 0 := by
  rw [(hardCoreDecorated G lam).partitionFun_edgePin_eq_nodePin hiso σ,
    partitionFun_nodePin_hardCoreDecorated]

/-- Decorated graph whose partition function counts proper `Fin K`-colorings of $G$. -/
def properColoringDecorated (G : SimpleGraph V) (K : ℕ) : DecoratedGraph V K ℝ where
  graph := G
  nodeWeight _ _ := 1
  edgeWeight _ _ i j := if i = j then 0 else 1
  edgeWeight_symm _ _ i j := by simp only [eq_comm]

/-- The partition function of `properColoringDecorated G K` counts proper `Fin K`-colorings. -/
theorem partitionFun_properColoringDecorated [Fintype V] (G : SimpleGraph V) (K : ℕ) :
    (properColoringDecorated G K).partitionFun = (Fintype.card (G.Coloring (Fin K)) : ℝ) := by
  have heq : properColoringDecorated G K = homCountDecorated G
      (SimpleGraph.completeGraph (Fin K)).Adj (SimpleGraph.completeGraph (Fin K)).symm := by
    refine DecoratedGraph.ext rfl rfl ?_; funext _ _ i j
    rw [homCountDecorated_edgeWeight]; unfold properColoringDecorated
    dsimp only [SimpleGraph.completeGraph_eq_top, SimpleGraph.top_adj]; split_ifs <;> simp_all
  rw [heq, partitionFun_homCountDecorated_simpleGraph, Nat.card_eq_fintype_card]

/-- Node-encoded proper list-coloring decorated graph on $G$, valid with isolated vertices. -/
noncomputable def nodeListColoringDecorated (G : SimpleGraph V) (K : ℕ) (C : V → Set (Fin K)) :
    DecoratedGraph V K ℝ where
  graph := G
  nodeWeight := by classical { exact fun u i ↦ if i ∈ C u then 1 else 0 }
  edgeWeight _ _ i j := if i = j then 0 else 1
  edgeWeight_symm _ _ i j := by simp only [eq_comm]

/-- Unconditional list-coloring count identity for `nodeListColoringDecorated`. -/
theorem partitionFun_nodeListColoringDecorated [Fintype V] (G : SimpleGraph V) (K : ℕ)
    (C : V → Set (Fin K)) :
    (nodeListColoringDecorated G K C).partitionFun =
      (Nat.card {φ : G.Coloring (Fin K) // ∀ u, φ u ∈ C u} : ℝ) := by
  classical
  rw [(nodeListColoringDecorated G K C).partitionFun_eq_sum]
  have hterm : ∀ φ : V → Fin K, (nodeListColoringDecorated G K C).homWeight φ =
      if (∀ u, φ u ∈ C u) ∧ ∀ ⦃u v⦄, G.Adj u v → φ u ≠ φ v then 1 else 0 := fun φ ↦ by
    rw [(nodeListColoringDecorated G K C).homWeight_eq_prod_edgeFinset]
    change (∏ u : V, _) * (∏ e ∈ G.edgeFinset, _) = _; split_ifs with hφ
    · have h1 : (∏ u : V, (nodeListColoringDecorated G K C).nodeWeight u (φ u)) = 1 :=
        Finset.prod_eq_one fun u _ ↦ by
          change (if φ u ∈ C u then (1 : ℝ) else 0) = 1; simp [hφ.1 u]
      have h2 : (∏ e ∈ G.edgeFinset, (nodeListColoringDecorated G K C).edgeFactor φ e) = 1 :=
        Finset.prod_eq_one fun e he ↦ by
          induction e using Sym2.ind with | _ u v =>
            change (if φ u = φ v then (0 : ℝ) else 1) = 1
            simp [hφ.2 (G.mem_edgeSet.mp (G.mem_edgeFinset.mp he))]
      rw [h1, h2, mul_one]
    · rw [not_and_or] at hφ; rcases hφ with hnotC | hnotProp
      · push Not at hnotC; obtain ⟨u, huC⟩ := hnotC
        have h0 : (nodeListColoringDecorated G K C).nodeWeight u (φ u) = 0 := by
          change (if φ u ∈ C u then (1 : ℝ) else 0) = 0; simp [huC]
        rw [Finset.prod_eq_zero (Finset.mem_univ u) h0, zero_mul]
      · push Not at hnotProp; obtain ⟨u, v, hadj, heq⟩ := hnotProp
        have h0 : (nodeListColoringDecorated G K C).edgeFactor φ s(u, v) = 0 := by
          change (if φ u = φ v then (0 : ℝ) else 1) = 0; simp [heq]
        rw [Finset.prod_eq_zero (G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hadj)) h0, mul_zero]
  simp_rw [hterm]; rw [Finset.sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact congrArg _ (Nat.card_congr
    { toFun := fun φ ↦ ⟨SimpleGraph.Coloring.mk φ.1 (fun hadj ↦ φ.2.2 hadj), φ.2.1⟩
      invFun := fun ψ ↦ ⟨ψ.1, ψ.2, fun {_ _} hadj ↦ ψ.1.valid hadj⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl })

/-- Edge-encoded proper list-coloring decorated graph on $G$ with color lists $C(u)$. -/
noncomputable def listColoringDecorated (G : SimpleGraph V) (K : ℕ) (C : V → Set (Fin K)) :
    DecoratedGraph V K ℝ where
  graph := G
  nodeWeight _ _ := 1
  edgeWeight := by classical { exact fun u v i j ↦ if i ≠ j ∧ i ∈ C u ∧ j ∈ C v then 1 else 0 }
  edgeWeight_symm := by
    classical
    intro u v i j
    have hiff : (i ≠ j ∧ i ∈ C u ∧ j ∈ C v) ↔ (j ≠ i ∧ j ∈ C v ∧ i ∈ C u) := by rw [ne_comm]; tauto
    simp only [hiff]

/-- When $G$ has no isolated vertices, `listColoringDecorated G K C` counts proper
list-colorings. -/
theorem partitionFun_listColoringDecorated [Fintype V] {G : SimpleGraph V}
    (hiso : ∀ u : V, ∃ v, G.Adj u v) (K : ℕ) (C : V → Set (Fin K)) :
    (listColoringDecorated G K C).partitionFun =
      (Nat.card {φ : G.Coloring (Fin K) // ∀ u, φ u ∈ C u} : ℝ) := by
  classical
  rw [← partitionFun_nodeListColoringDecorated G K C,
    (listColoringDecorated G K C).partitionFun_eq_sum,
    (nodeListColoringDecorated G K C).partitionFun_eq_sum]
  refine Finset.sum_congr rfl fun φ _ ↦ ?_
  rw [(listColoringDecorated G K C).homWeight_eq_prod_edgeFinset,
    (nodeListColoringDecorated G K C).homWeight_eq_prod_edgeFinset]
  change (∏ _ : V, (1 : ℝ)) * (∏ e ∈ G.edgeFinset, (listColoringDecorated G K C).edgeFactor φ e) =
    (∏ u : V, _) * (∏ e ∈ G.edgeFinset, (nodeListColoringDecorated G K C).edgeFactor φ e)
  rw [Finset.prod_const_one, one_mul]; by_cases hC : ∀ u, φ u ∈ C u
  · have h1 : (∏ u : V, (nodeListColoringDecorated G K C).nodeWeight u (φ u)) = 1 :=
      Finset.prod_eq_one fun u _ ↦ by
        change (if φ u ∈ C u then (1 : ℝ) else 0) = 1; simp [hC u]
    rw [h1, one_mul]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with | _ u v =>
      change (if φ u ≠ φ v ∧ φ u ∈ C u ∧ φ v ∈ C v then (1 : ℝ) else 0) = if φ u = φ v then 0 else 1
      by_cases huv : φ u = φ v <;> simp [huv, hC u, hC v]
  · push Not at hC; obtain ⟨u, huC⟩ := hC; obtain ⟨v, hadj⟩ := hiso u
    have hL : (listColoringDecorated G K C).edgeFactor φ s(u, v) = 0 := by
      change (if φ u ≠ φ v ∧ φ u ∈ C u ∧ φ v ∈ C v then (1 : ℝ) else 0) = 0; simp [huC]
    have hR : (nodeListColoringDecorated G K C).nodeWeight u (φ u) = 0 := by
      change (if φ u ∈ C u then (1 : ℝ) else 0) = 0; simp [huC]
    rw [Finset.prod_eq_zero (G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hadj)) hL,
      Finset.prod_eq_zero (Finset.mem_univ u) hR, zero_mul]

private def boolEquivFin2 : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := decide (i = 1)
  left_inv b := by cases b <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Unadjusted Ising decorated graph using $a^u = (1, e^h)$. -/
noncomputable def isingPaperDecorated (G : SimpleGraph V) (h β : ℝ) : DecoratedGraph V 2 ℝ where
  graph := G
  nodeWeight _ := ![1, Real.exp h]
  edgeWeight _ _ i j := if i = j then Real.exp β else Real.exp (-β)
  edgeWeight_symm _ _ i j := by simp only [eq_comm]

/-- Disproof of the unadjusted Ising decoration $a = (1, e^h)$ for $h > 0$ on $1$ vertex, compared
against PaperLib's canonical `ProbabilityTheory.isingPartition`. -/
theorem isingPaperDecorated_partitionFun_ne_isingPartition {h : ℝ} (hh : 0 < h) (β : ℝ) :
    (isingPaperDecorated (⊥ : SimpleGraph (Fin 1)) h β).partitionFun ≠
      ProbabilityTheory.isingPartition 1 (β • (⊥ : SimpleGraph (Fin 1)).adjMatrix ℝ)
        (fun _ ↦ h) := by
  classical
  have hemp : (⊥ : SimpleGraph (Fin 1)).edgeFinset = ∅ := by ext e; simp
  have hPaper : (isingPaperDecorated (⊥ : SimpleGraph (Fin 1)) h β).partitionFun =
      1 + Real.exp h := by
    rw [(isingPaperDecorated (⊥ : SimpleGraph (Fin 1)) h β).partitionFun_eq_sum,
      ← Equiv.sum_comp (finOneArrowEquiv (Fin 2)), sum_fin2]
    simp [finOneArrowEquiv, isingPaperDecorated, homWeight_eq_prod_edgeFinset, hemp]
  have hSpin : ProbabilityTheory.isingPartition 1 (β • (⊥ : SimpleGraph (Fin 1)).adjMatrix ℝ)
      (fun _ ↦ h) = Real.exp (-h) + Real.exp h := by
    rw [ProbabilityTheory.isingPartition_def]
    let _ := Fintype.ofFinite (Fin 1 → Bool)
    rw [← Equiv.sum_comp (finOneArrowEquiv Bool)]
    simp [ProbabilityTheory.isingBoltzmannWeight_def, ProbabilityTheory.isingHamiltonian_def,
      finOneArrowEquiv, add_comm]
  rw [hPaper, hSpin]; intro heq
  have h0 : -h = 0 := Real.exp_injective (by rw [Real.exp_zero]; linarith)
  linarith

/-- Repaired Ising decorated graph with node weight vector $a^u = (e^{-h}, e^h)$. -/
noncomputable def isingDecorated (G : SimpleGraph V) (h β : ℝ) : DecoratedGraph V 2 ℝ where
  graph := G
  nodeWeight _ := ![Real.exp (-h), Real.exp h]
  edgeWeight _ _ i j := if i = j then Real.exp β else Real.exp (-β)
  edgeWeight_symm _ _ i j := by simp only [eq_comm]

private lemma sum_adjMatrix_mul_isingSpin_eq_two_mul_edgeFinset [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.edgeSet] (ω : V → Bool) :
    (∑ i : V, ∑ j : V,
        G.adjMatrix ℝ i j * ProbabilityTheory.isingSpin (ω i) * ProbabilityTheory.isingSpin (ω j)) =
      2 * ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦
          ProbabilityTheory.isingSpin (ω u) * ProbabilityTheory.isingSpin (ω v),
          fun _ _ ↦ mul_comm _ _⟩ e := by
  classical
  let g (e : Sym2 V) : ℝ := Sym2.lift ⟨fun u v ↦
    ProbabilityTheory.isingSpin (ω u) * ProbabilityTheory.isingSpin (ω v),
    fun _ _ ↦ mul_comm _ _⟩ e
  have hdouble : (∑ i : V, ∑ j : V, G.adjMatrix ℝ i j * ProbabilityTheory.isingSpin (ω i) *
        ProbabilityTheory.isingSpin (ω j)) = ∑ d : G.Dart, g d.edge := by
    rw [← Fintype.sum_prod_type', show (∑ p : V × V,
        G.adjMatrix ℝ p.1 p.2 * ProbabilityTheory.isingSpin (ω p.1) *
          ProbabilityTheory.isingSpin (ω p.2)) =
        ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2), g s(p.1, p.2) by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ by by_cases h : G.Adj i j <;> simp [h, g]]
    exact Finset.sum_bij (fun p hp ↦ (⟨p, (Finset.mem_filter.mp hp).2⟩ : G.Dart))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Dart.toProd h)
      (fun d _ ↦ ⟨d.toProd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hdouble, ← Finset.sum_fiberwise Finset.univ
    (fun d : G.Dart ↦ (⟨d.edge, d.edge_mem⟩ : G.edgeSet)) (fun d ↦ g d.edge), Finset.mul_sum,
    ← Finset.sum_coe_sort G.edgeFinset]
  let eEdge : G.edgeSet ≃ G.edgeFinset :=
    { toFun := fun e ↦ ⟨e.1, G.mem_edgeFinset.mpr e.2⟩
      invFun := fun e ↦ ⟨e.1, G.mem_edgeFinset.mp e.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← Equiv.sum_comp eEdge.symm]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [show (Finset.univ.filter fun d : G.Dart ↦ (⟨d.edge, d.edge_mem⟩ : G.edgeSet) = eEdge.symm e) =
      Finset.univ.filter fun d : G.Dart ↦ d.edge = e.1 by ext d; simp [Subtype.ext_iff, eEdge],
    Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2],
    Finset.sum_const, G.dart_edge_fiber_card e.1 (G.mem_edgeFinset.mp e.2),
    nsmul_eq_mul, Nat.cast_ofNat]

/-- Bridge from `isingDecorated` to PaperLib's canonical `ProbabilityTheory.isingPartition`. -/
theorem partitionFun_isingDecorated [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h β : ℝ) :
    (isingDecorated G h β).partitionFun =
      ProbabilityTheory.isingPartition 1 (β • G.adjMatrix ℝ) (fun _ ↦ h) := by
  classical
  rw [(isingDecorated G h β).partitionFun_eq_sum, ProbabilityTheory.isingPartition_def]
  let _ := Fintype.ofFinite (V → Bool)
  rw [← Equiv.sum_comp (Equiv.piCongrRight fun _ : V ↦ boolEquivFin2)]
  refine Fintype.sum_congr _ _ fun ω ↦ ?_
  change (isingDecorated G h β).homWeight (fun u ↦ boolEquivFin2 (ω u)) = _
  rw [(isingDecorated G h β).homWeight_eq_prod_edgeFinset,
    ProbabilityTheory.isingBoltzmannWeight_def, ProbabilityTheory.isingHamiltonian_def]
  have hnode : ∀ u : V, (isingDecorated G h β).nodeWeight u (boolEquivFin2 (ω u)) =
      Real.exp (h * ProbabilityTheory.isingSpin (ω u)) := fun u ↦ by
    cases ω u <;> simp [isingDecorated, boolEquivFin2]
  have hedge : ∀ e : Sym2 V,
      (isingDecorated G h β).edgeFactor (fun u ↦ boolEquivFin2 (ω u)) e =
      Real.exp (β * Sym2.lift ⟨fun u v ↦
        ProbabilityTheory.isingSpin (ω u) * ProbabilityTheory.isingSpin (ω v),
        fun _ _ ↦ mul_comm _ _⟩ e) := fun e ↦ by
    induction e using Sym2.ind with | _ u v =>
      change (if boolEquivFin2 (ω u) = boolEquivFin2 (ω v) then Real.exp β else Real.exp (-β)) =
        Real.exp (β * (ProbabilityTheory.isingSpin (ω u) * ProbabilityTheory.isingSpin (ω v)))
      cases ω u <;> cases ω v <;> simp [boolEquivFin2]
  simp_rw [hnode, hedge, ← Real.exp_sum, ← Real.exp_add]
  congr 1
  have hham : (∑ i : V, ∑ j : V, (β • G.adjMatrix ℝ) i j * ProbabilityTheory.isingSpin (ω i) *
        ProbabilityTheory.isingSpin (ω j)) =
      β * ∑ i : V, ∑ j : V, G.adjMatrix ℝ i j *
        ProbabilityTheory.isingSpin (ω i) * ProbabilityTheory.isingSpin (ω j) := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  have hEdge : (isingDecorated G h β).graph.edgeFinset = G.edgeFinset := by
    ext e; simp only [SimpleGraph.mem_edgeFinset]; exact Iff.rfl
  rw [hham, sum_adjMatrix_mul_isingSpin_eq_two_mul_edgeFinset G ω, hEdge]
  simp_rw [← Finset.mul_sum]
  ring

end ConcreteModels

end DecoratedGraph

end Papers.arxiv_2011_04915
