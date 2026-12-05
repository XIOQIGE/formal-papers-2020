module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simeon Kublenz, Sebastian Siebertz,
   Alexandre Vigny, "Constant round distributed domination on graph classes with bounded
   expansion", arXiv:2012.02701, https://arxiv.org/abs/2012.02701. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02701.PseudoCovers

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Section 4: Finding Dominators via Dominating Sequences

Formalization of Section 4 (`main.tex:597-812`) of Kublenz–Siebertz–Vigny:
the iterative procedure (`lem:sequence`), dominating sequences and the pairwise-distinctness
clarification for `def:dom-sequence`, maximal dominating sequences (`lem:max-dom-sequence`),
the planar ($t = 3$) example (`ex:sequence`), sequence shape bounds (`lem:shape-sequences`),
inclusion $D_2 \subseteq \mathcal{P}^{(\le t)}(D')$ (`lem:inclusion-D-hat`), and the cardinality
bound $|D_2| \le (2k)^{t(2k+1)} |D'|$ (`lem:small-D-hat`).

## Main definitions

- `IsIterSeq`, `IsMaxIterSeq`: the intuitive iterative sequence procedure (`main.tex:605-626`).

## Main results

- `maxIterSeq_length_lt_and_inter_nonempty` (`lem:sequence`, `main.tex:629-633`).
- `self_mem_pseudoCoverElemsAt`: whenever $|N(v)| > \ell(k)$ and $k \ge 1$, `[v] ∈ T(v)` and
  `v ∈ P(v)`.
- `domSequenceRaw_unbounded_length`: witnesses that omitting pairwise distinctness (`L.Nodup`)
  in `def:dom-sequence` allows arbitrarily long sequences `(v, v, ..., v)`, violating `s < t`.
- `domSequence_length_lt`, `maxDomSequence_inter_nonempty`
  (`lem:max-dom-sequence`, `main.tex:685-690`).
- `shape_of_maxDomSequence` (`lem:shape-sequences`, `main.tex:744-752`).
- `card_phase2Set_le_of_k33_free` (`ex:sequence`, `main.tex:722-740`).
- `phase2Set_subset_iterPseudoCoverLe` (`lem:inclusion-D-hat`, `main.tex:789-791`).
- `card_phase2Set_le` (`lem:small-D-hat`, `main.tex:799-801`).
-/

public section

namespace Papers.arxiv_2012_02701

open SimpleGraph

section CommonBicliqueHelper

variable {V : Type*}

/-- If `L` is a pairwise-distinct list of length at least `t` and `B` is a set of size at least `t`
contained in $\bigcap_{j < t} N(L[j])$, then $K_{t,t} \sqsubseteq G$. -/
private lemma completeBipartite_isContained_of_common_neighbors [Finite V] {G : SimpleGraph V}
    {t : ℕ} {L : List V} {B : Set V} (hnd : L.Nodup) (hlen : t ≤ L.length)
    (hBcard : t ≤ B.ncard)
    (hBadj : ∀ (j : Fin t), B ⊆ G.neighborSet (L[j.1]'(j.2.trans_le hlen))) :
    completeBipartiteGraph (Fin t) (Fin t) ⊑ G := by
  classical
  obtain ⟨B', hB'sub, hB'card⟩ := Set.exists_subset_card_eq hBcard
  have : Fintype B' := Fintype.ofFinite B'
  let eB : Fin t ≃ B' :=
    (Fintype.equivFinOfCardEq (by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hB'card])).symm
  let f : Fin t ⊕ Fin t → V
    | Sum.inl i => L[i.1]'(i.2.trans_le hlen)
    | Sum.inr j => (eB j).1
  have hf_inj : Function.Injective f := by
    rintro (i₁ | j₁) (i₂ | j₂) heq
    · have hnd_inj := List.nodup_iff_injective_getElem.mp hnd
      have hfin : (⟨i₁.1, i₁.2.trans_le hlen⟩ : Fin L.length) = ⟨i₂.1, i₂.2.trans_le hlen⟩ :=
        hnd_inj heq
      exact congrArg Sum.inl (Fin.ext (congrArg (Fin.val : Fin L.length → ℕ) hfin))
    · exfalso
      have hmem : (eB j₂).1 ∈ G.neighborSet (L[i₁.1]'(i₁.2.trans_le hlen)) :=
        hBadj i₁ (hB'sub (eB j₂).2)
      rw [mem_neighborSet] at hmem
      have heq' : L[i₁.1]'(i₁.2.trans_le hlen) = (eB j₂).1 := heq
      exact G.loopless.irrefl _ (heq' ▸ hmem)
    · exfalso
      have hmem : (eB j₁).1 ∈ G.neighborSet (L[i₂.1]'(i₂.2.trans_le hlen)) :=
        hBadj i₂ (hB'sub (eB j₁).2)
      rw [mem_neighborSet] at hmem
      have heq' : L[i₂.1]'(i₂.2.trans_le hlen) = (eB j₁).1 := heq.symm
      exact G.loopless.irrefl _ (heq' ▸ hmem)
    · exact congrArg Sum.inr (eB.injective (Subtype.ext heq))
  have hf_adj : ∀ ⦃u v : Fin t ⊕ Fin t⦄,
      (completeBipartiteGraph (Fin t) (Fin t)).Adj u v → G.Adj (f u) (f v) := by
    rintro (i₁ | j₁) (i₂ | j₂) hadj
    · simp [completeBipartiteGraph] at hadj
    · exact hBadj i₁ (hB'sub (eB j₂).2)
    · exact (hBadj i₂ (hB'sub (eB j₁).2)).symm
    · simp [completeBipartiteGraph] at hadj
  exact ⟨⟨⟨f, fun {u v} h ↦ hf_adj h⟩, hf_inj⟩⟩

/-- Auxiliary lower bound: for any `k ≥ 1` and `1 ≤ s < t`,
`paramEll k < domSeqBound k t s`. -/
theorem paramEll_lt_domSeqBound {k t s : ℕ} (hk : 1 ≤ k) (hs1 : 1 ≤ s) (hst : s < t) :
    paramEll k < domSeqBound k t s := by
  rw [paramEll_eq, domSeqBound_eq, paramQ_eq]
  have hpow : 1 ≤ k ^ (t - s) := Nat.one_le_pow _ _ hk
  have h1 : 3 ≤ 2 * t - s := by omega
  have h2 : 1 ≤ t - s := by omega
  have h3 : 4 * k ^ 3 ≤ 4 * k ^ 4 := by
    have : k ^ 3 ≤ k ^ 4 := Nat.pow_le_pow_right hk (by omega)
    omega
  have h4 : 4 * k ^ 4 ≤ (t - s) * (4 * k ^ 4) := Nat.le_mul_of_pos_left _ (by omega)
  have h5 : 4 * k ^ 3 + 3 ≤ 2 * t - s + (t - s) * (4 * k ^ 4) := by omega
  have h6 : 2 * t - s + (t - s) * (4 * k ^ 4) ≤
      k ^ (t - s) * (2 * t - s + (t - s) * (4 * k ^ 4)) :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- Whenever `1 ≤ k` and $|N(v)| > \ell(k)$, the singleton list `[v]` is a pseudo-cover of
`N(v)`, and hence `v ∈ pseudoCoverElemsAt G k v`. -/
theorem self_mem_pseudoCoversAt {G : SimpleGraph V} {k : ℕ} {v : V} (hk : 1 ≤ k)
    (hdeg : paramEll k < (G.neighborSet v).ncard) :
    [v] ∈ pseudoCoversAt G k v := by
  rw [mem_pseudoCoversAt_iff, isPseudoCover_iff]
  refine ⟨?_, by simp [hk], ?_⟩
  · have hemp : uncoveredAfter G (G.neighborSet v) [v] = ∅ := by
      ext x
      simp only [mem_uncoveredAfter_iff, mem_setClosedNeighborSet_iff, Set.mem_ofPred_eq,
        List.mem_singleton, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro hx
      exact Or.inr ⟨v, rfl, hx⟩
    rw [hemp, Set.ncard_empty]
    exact Nat.zero_le _
  · intro i hi
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    have hinter : closedNeighborSet G v ∩ G.neighborSet v = G.neighborSet v :=
      Set.inter_eq_right.mpr (neighborSet_subset_closedNeighborSet G v)
    simp only [List.take_zero, uncoveredAfter_nil, List.getElem_cons_zero]
    refine ⟨?_, by rw [hinter]; omega⟩
    rw [isAlphaStrong_iff, hinter]
    have hinv : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hk)
    have hnn : (0 : ℝ) ≤ ((G.neighborSet v).ncard : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- Whenever `1 ≤ k` and $|N(v)| > \ell(k)$, `v ∈ pseudoCoverElemsAt G k v`. -/
theorem self_mem_pseudoCoverElemsAt {G : SimpleGraph V} {k : ℕ} {v : V} (hk : 1 ≤ k)
    (hdeg : paramEll k < (G.neighborSet v).ncard) :
    v ∈ pseudoCoverElemsAt G k v :=
  mem_pseudoCoverElemsAt_iff.mpr ⟨hdeg, [v], self_mem_pseudoCoversAt hk hdeg, by simp⟩

end CommonBicliqueHelper

/-! ### Iterative sequence procedure (`lem:sequence`, `main.tex:605-653`) -/

section IterativeSequence

variable {V : Type*}

/-- The intuitive iterative sequence (`main.tex:605-626`) starting at `v`:
a pairwise-distinct nonempty list `L` with `L[0] = v` and nested sets `B 0 = N(v)`,
`B (i+1) = N(L[i+1]) ∩ B i` satisfying
$|N[L[i+1]] \cap B_i| \ge k^{t - i - 2} (2t - i - 1)$ and
$|B_i| \ge k^{t - i - 1} (2t - i - 1)$ (0-indexed version of `main.tex:605-626`). -/
def IsIterSeq (G : SimpleGraph V) (k t : ℕ) (v : V) (L : List V) : Prop :=
  L.Nodup ∧
  ∃ (h0 : 0 < L.length), L[0]'h0 = v ∧
  ∃ B : Fin L.length → Set V,
    B ⟨0, h0⟩ = G.neighborSet v ∧
    (∀ i : Fin L.length, k ^ (t - (i.1 + 1)) * (2 * t - (i.1 + 1)) ≤ (B i).ncard) ∧
    (∀ (i : ℕ) (hi : i + 1 < L.length),
      k ^ (t - (i + 2)) * (2 * t - (i + 1)) ≤
        (closedNeighborSet G (L[i + 1]'hi) ∩ B ⟨i, Nat.lt_of_succ_lt hi⟩).ncard ∧
      B ⟨i + 1, hi⟩ = G.neighborSet (L[i + 1]'hi) ∩ B ⟨i, Nat.lt_of_succ_lt hi⟩)

/-- Characterization of `IsIterSeq`. -/
theorem isIterSeq_iff {G : SimpleGraph V} {k t : ℕ} {v : V} {L : List V} :
    IsIterSeq G k t v L ↔
      L.Nodup ∧
      ∃ (h0 : 0 < L.length), L[0]'h0 = v ∧
      ∃ B : Fin L.length → Set V,
        B ⟨0, h0⟩ = G.neighborSet v ∧
        (∀ i : Fin L.length, k ^ (t - (i.1 + 1)) * (2 * t - (i.1 + 1)) ≤ (B i).ncard) ∧
        (∀ (i : ℕ) (hi : i + 1 < L.length),
          k ^ (t - (i + 2)) * (2 * t - (i + 1)) ≤
            (closedNeighborSet G (L[i + 1]'hi) ∩ B ⟨i, Nat.lt_of_succ_lt hi⟩).ncard ∧
          B ⟨i + 1, hi⟩ = G.neighborSet (L[i + 1]'hi) ∩ B ⟨i, Nat.lt_of_succ_lt hi⟩) :=
  Iff.rfl

/-- A sequence `L` is maximal for the iterative procedure (`main.tex:629-633`) if no vertex `u`
extends `L` to `L ++ [u]`. -/
def IsMaxIterSeq (G : SimpleGraph V) (k t : ℕ) (v : V) (L : List V) : Prop :=
  IsIterSeq G k t v L ∧ ∀ u : V, ¬ IsIterSeq G k t v (L ++ [u])

/-- Characterization of `IsMaxIterSeq`. -/
theorem isMaxIterSeq_iff {G : SimpleGraph V} {k t : ℕ} {v : V} {L : List V} :
    IsMaxIterSeq G k t v L ↔ IsIterSeq G k t v L ∧ ∀ u : V, ¬ IsIterSeq G k t v (L ++ [u]) :=
  Iff.rfl

/-- `lem:sequence` (`main.tex:629-633`): if `G` excludes $K_{t,t}$ as a subgraph, $k \ge 1$,
and `L` is a maximal iterative sequence starting at `v`, then `L.length < t` and
`augDomSet G D k ∩ {u | u ∈ L}` is nonempty (for any `D : Set V`, since every vertex outside
`augDomSet G D k` has its open neighborhood covered by at most `k` vertices of `D`). -/
theorem maxIterSeq_length_lt_and_inter_nonempty [Finite V] {G : SimpleGraph V} {k t : ℕ}
    {D : Set V} {v : V} {L : List V}
    (hk : 1 ≤ k) (hKt : ¬ completeBipartiteGraph (Fin t) (Fin t) ⊑ G)
    (hmax : IsMaxIterSeq G k t v L) :
    L.length < t ∧ (augDomSet G D (k : ℝ) ∩ {u : V | u ∈ L}).Nonempty := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨hseq, hnomore⟩ := isMaxIterSeq_iff.mp hmax
  obtain ⟨hnd, h0, hv0, B, hB0, hBcard, hBstep⟩ := isIterSeq_iff.mp hseq
  -- First, `B i ⊆ G.neighborSet (L[j])` for all `j ≤ i`.
  have hB_sub_nb : ∀ (i : Fin L.length) (j : ℕ) (hj : j ≤ i.1),
      B i ⊆ G.neighborSet (L[j]'(hj.trans_lt i.2)) := by
    intro ⟨i, hi⟩
    induction i with
    | zero =>
      intro j hj
      dsimp only at hj
      have hj0 : j = 0 := by omega
      subst hj0
      rw [hB0, hv0]
    | succ i ih =>
      intro j hj
      dsimp only at hj
      have hstep := (hBstep i hi).2
      by_cases hjeq : j = i + 1
      · subst hjeq
        rw [hstep]
        exact Set.inter_subset_left
      · have hjle : j ≤ i := by omega
        rw [hstep]
        exact Set.inter_subset_right.trans (ih (Nat.lt_of_succ_lt hi) j hjle)
  -- Claim 1: `L.length < t`.
  have hlt : L.length < t := by
    by_contra hge
    push Not at hge
    have ht_pos : 0 < t := by
      by_contra h0t
      have ht0 : t = 0 := by omega
      subst ht0
      exact hKt ⟨⟨fun x ↦ x.elim Fin.elim0 Fin.elim0,
        fun {a _} _ ↦ a.elim Fin.elim0 Fin.elim0⟩, fun a _ _ ↦ a.elim Fin.elim0 Fin.elim0⟩
    let idx : Fin L.length := ⟨t - 1, by omega⟩
    have hBt_card : t ≤ (B idx).ncard := by
      have h := hBcard idx
      have hsub1 : t - (idx.1 + 1) = 0 := by simp [idx]; omega
      have hsub2 : 2 * t - (idx.1 + 1) = t := by simp [idx]; omega
      rw [hsub1, hsub2, pow_zero, one_mul] at h
      exact h
    have hBadj : ∀ j : Fin t, B idx ⊆ G.neighborSet (L[j.1]'(j.2.trans_le hge)) := fun j ↦
      hB_sub_nb idx j.1 (by simp [idx]; omega)
    exact hKt (completeBipartite_isContained_of_common_neighbors hnd hge hBt_card hBadj)
  refine ⟨hlt, ?_⟩
  -- Claim 2: `(augDomSet G D k ∩ {u | u ∈ L}).Nonempty`.
  by_cases hvD' : v ∈ augDomSet G D (k : ℝ)
  · exact ⟨v, hvD', hv0 ▸ List.getElem_mem h0⟩
  · -- `v ∉ badDomFromSet G D k`, so some `Z ⊆ D` of size ≤ `k` covers `N(v) = B 0 ⊇ B (s-1)`.
    have hnotBad : v ∉ badDomFromSet G D (k : ℝ) := fun h ↦
      hvD' (badDomFromSet_subset_augDomSet G D (k : ℝ) h)
    rw [mem_badDomFromSet_iff, not_not] at hnotBad
    obtain ⟨Z, _, hZD, _, hZcard_real, hZcov⟩ := hnotBad
    have hZcard : Z.ncard ≤ k := by exact_mod_cast hZcard_real
    let s := L.length
    let Bs : Set V := B ⟨s - 1, by omega⟩
    have hBs_sub_Nv : Bs ⊆ G.neighborSet v := by
      have h := hB_sub_nb ⟨s - 1, by omega⟩ 0 (Nat.zero_le _)
      simpa [hv0] using h
    have hBs_card : k ^ (t - s) * (2 * t - s) ≤ Bs.ncard := by
      have h := hBcard ⟨s - 1, by omega⟩
      have heq : s - 1 + 1 = s := by omega
      simpa [heq] using h
    have hBs_pos : 0 < Bs.ncard := by
      have hpow : 1 ≤ k ^ (t - s) := Nat.one_le_pow _ _ hk
      have h2t : 1 ≤ 2 * t - s := by omega
      have : 1 ≤ k ^ (t - s) * (2 * t - s) := Nat.mul_pos hpow h2t
      omega
    -- `Z` covers `Bs`, so some `u ∈ Z` maximizes `|N[u] ∩ Bs|`, giving `|Bs| ≤ k * |N[u] ∩ Bs|`.
    let Zf : Finset V := Z.toFinset
    have hZf_ne : Zf.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := (Set.ncard_pos (Set.toFinite Bs)).mp hBs_pos
      have hcov := isCover_iff.mp hZcov x₀ (hBs_sub_Nv hx₀)
      rcases hcov with hxZ | ⟨z, hzZ, _⟩
      · exact ⟨x₀, Set.mem_toFinset.mpr hxZ⟩
      · exact ⟨z, Set.mem_toFinset.mpr hzZ⟩
    obtain ⟨u, huZf, humax⟩ :=
      Finset.exists_max_image Zf (fun z ↦ (closedNeighborSet G z ∩ Bs).ncard) hZf_ne
    have huZ : u ∈ Z := Set.mem_toFinset.mp huZf
    have huD' : u ∈ augDomSet G D (k : ℝ) := subset_augDomSet G D (k : ℝ) (hZD huZ)
    have hBs_sub_union : Bs ⊆ ⋃ z ∈ (Zf : Set V), closedNeighborSet G z ∩ Bs := by
      intro x hx
      have hcov := isCover_iff.mp hZcov x (hBs_sub_Nv hx)
      rcases hcov with hxZ | ⟨z, hzZ, hzx⟩
      · exact Set.mem_biUnion (Set.mem_toFinset.mpr hxZ)
          ⟨mem_closedNeighborSet.mpr (Or.inl rfl), hx⟩
      · exact Set.mem_biUnion (Set.mem_toFinset.mpr hzZ)
          ⟨mem_closedNeighborSet.mpr (Or.inr hzx), hx⟩
    have hBs_le_mul : Bs.ncard ≤ k * (closedNeighborSet G u ∩ Bs).ncard := by
      have h1 : Bs.ncard ≤ ∑ z ∈ Zf, (closedNeighborSet G z ∩ Bs).ncard := by
        have ha : Bs.ncard ≤ (⋃ z ∈ (Zf : Set V), closedNeighborSet G z ∩ Bs).ncard :=
          Set.ncard_le_ncard hBs_sub_union (Set.toFinite _)
        have hb : ∀ S : Finset V,
            (⋃ z ∈ (S : Set V), closedNeighborSet G z ∩ Bs).ncard ≤
              ∑ z ∈ S, (closedNeighborSet G z ∩ Bs).ncard := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | @insert a T ha ihT =>
            rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
            exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ihT _)
        exact ha.trans (hb Zf)
      have h2 : ∑ z ∈ Zf, (closedNeighborSet G z ∩ Bs).ncard ≤
          Zf.card * (closedNeighborSet G u ∩ Bs).ncard := by
        calc ∑ z ∈ Zf, (closedNeighborSet G z ∩ Bs).ncard
            ≤ ∑ _z ∈ Zf, (closedNeighborSet G u ∩ Bs).ncard := Finset.sum_le_sum humax
          _ = Zf.card * (closedNeighborSet G u ∩ Bs).ncard := by rw [Finset.sum_const, smul_eq_mul]
      have hZf_le : Zf.card ≤ k := by
        rw [← Set.ncard_eq_toFinset_card']
        exact hZcard
      exact h1.trans (h2.trans (Nat.mul_le_mul_right _ hZf_le))
    have hclosed_ge : k ^ (t - (s + 1)) * (2 * t - s) ≤ (closedNeighborSet G u ∩ Bs).ncard := by
      have hpow_eq : k ^ (t - s) = k * k ^ (t - (s + 1)) := by
        have heq : t - s = (t - (s + 1)) + 1 := by omega
        rw [heq, pow_succ, mul_comm]
      have hmul : k * (k ^ (t - (s + 1)) * (2 * t - s)) ≤
          k * (closedNeighborSet G u ∩ Bs).ncard := by
        calc k * (k ^ (t - (s + 1)) * (2 * t - s))
            = k ^ (t - s) * (2 * t - s) := by rw [hpow_eq, mul_assoc]
          _ ≤ Bs.ncard := hBs_card
          _ ≤ k * (closedNeighborSet G u ∩ Bs).ncard := hBs_le_mul
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    -- If `u ∉ L`, we can extend `L` to `L ++ [u]`, contradicting `hnomore u`.
    by_cases huL : u ∈ L
    · exact ⟨u, huD', huL⟩
    · exfalso
      apply hnomore u
      rw [isIterSeq_iff]
      refine ⟨by rw [List.nodup_append]; exact ⟨hnd, List.nodup_singleton u,
          fun a ha b hb heq ↦ by simp only [List.mem_singleton] at hb; exact huL (hb ▸ heq ▸ ha)⟩,
        by simp, by simp [List.getElem_append_left h0, hv0], ?_⟩
      let B' : Fin (L ++ [u]).length → Set V := fun i ↦
        if hi : i.1 < L.length then B ⟨i.1, hi⟩ else G.neighborSet u ∩ Bs
      refine ⟨B', ?_, ?_, ?_⟩
      · simp [B', h0, hB0]
      · intro i
        by_cases hi : i.1 < L.length
        · simp only [B', hi, dite_true]
          exact hBcard ⟨i.1, hi⟩
        · have his : i.1 = s := by
            have := i.2
            simp only [List.length_append, List.length_singleton] at this
            omega
          simp only [B', his, s, lt_irrefl, dite_false]
          -- `|N(u) ∩ Bs| ≥ |N[u] ∩ Bs| - 1 ≥ k^(t-(s+1))*(2t-s) - 1 ≥ k^(t-(s+1))*(2t-(s+1))`.
          have hsub : closedNeighborSet G u ∩ Bs ⊆ insert u (G.neighborSet u ∩ Bs) := by
            intro x ⟨hxu, hxB⟩
            rcases mem_closedNeighborSet.mp hxu with rfl | hadj
            · exact Set.mem_insert _ _
            · exact Set.mem_insert_of_mem _ ⟨hadj, hxB⟩
          have hdiff : (closedNeighborSet G u ∩ Bs).ncard ≤ (G.neighborSet u ∩ Bs).ncard + 1 :=
            (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
          have hpow : 1 ≤ k ^ (t - (s + 1)) := Nat.one_le_pow _ _ hk
          have hstep_sub : k ^ (t - (s + 1)) * (2 * t - (s + 1)) + 1 ≤
              k ^ (t - (s + 1)) * (2 * t - s) := by
            have heq : 2 * t - s = (2 * t - (s + 1)) + 1 := by omega
            rw [heq, mul_add (k ^ (t - (s + 1))) _ 1, mul_one]
            omega
          change k ^ (t - (s + 1)) * (2 * t - (s + 1)) ≤ (G.neighborSet u ∩ Bs).ncard
          omega
      · intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hil : i + 1 < L.length
        · have hget : (L ++ [u])[i + 1]'(by simp; omega) = L[i + 1]'hil :=
            List.getElem_append_left hil
          have hi0 : i < L.length := Nat.lt_of_succ_lt hil
          simp only [B', hil, hi0, dite_true, hget]
          exact hBstep i hil
        · have hi_eq : i = s - 1 := by omega
          have hi_lt : i < L.length := by omega
          have hget : (L ++ [u])[i + 1]'(by simp; omega) = u := by
            rw [List.getElem_append_right (by omega)]
            have : i + 1 - L.length = 0 := by omega
            simp [this]
          simp only [B', hil, hi_lt, dite_false, dite_true, hget]
          have heq1 : i + 1 = s := by omega
          have heq2 : i + 2 = s + 1 := by omega
          have hBs_eq : B ⟨i, hi_lt⟩ = Bs := by
            congr 1
            exact Fin.ext hi_eq
          rw [heq1, heq2, hBs_eq]
          exact ⟨hclosed_ge, rfl⟩

end IterativeSequence

/-! ### Dominating sequences (`def:dom-sequence` through `lem:small-D-hat`, `main.tex:667-812`) -/

section DomSequences

variable {V : Type*}

/-- Clarification for `def:dom-sequence` (`main.tex:667-678`): without pairwise distinctness
(`L.Nodup`), any vertex `v` with $|N(v)| \ge \mathrm{domSeqBound}(k, t, 1)$ and $k \ge 1, t \ge 2$
admits a literal `IsDomSequenceRaw` of EVERY positive length $m \ge 1$, namely `(v, v, ..., v)`
(since `[v] ∈ T(v)` implies `v ∈ P(v)`), violating `s < t` in `lem:max-dom-sequence`. -/
theorem domSequenceRaw_unbounded_length {G : SimpleGraph V} {k t : ℕ} {v : V}
    (hk : 1 ≤ k) (ht : 2 ≤ t) (hdeg : domSeqBound k t 1 ≤ (G.neighborSet v).ncard)
    (m : ℕ) (hm : 1 ≤ m) :
    IsDomSequenceRaw G k t v (List.replicate m v) := by
  rw [isDomSequenceRaw_iff]
  have hlen : (List.replicate m v).length = m := List.length_replicate
  have h0 : 0 < (List.replicate m v).length := by omega
  have hv_self : v ∈ pseudoCoverElemsAt G k v :=
    self_mem_pseudoCoverElemsAt hk ((paramEll_lt_domSeqBound hk le_rfl (by omega)).trans_le hdeg)
  refine ⟨h0, by simp, ?_, fun _ ↦ G.neighborSet v, Set.Subset.rfl, ?_, ?_⟩
  · intro i hi
    simp only [List.getElem_replicate]
    exact hv_self
  · intro i hi
    simp only [List.getElem_replicate, Set.inter_self]
    exact Set.Subset.rfl
  · intro i
    have hmono : domSeqBound k t (i.1 + 1) ≤ domSeqBound k t 1 := by
      rw [domSeqBound_eq, domSeqBound_eq]
      have h1 : k ^ (t - (i.1 + 1)) ≤ k ^ (t - 1) :=
        Nat.pow_le_pow_right hk (by omega)
      have h2 : 2 * t - (i.1 + 1) + (t - (i.1 + 1)) * paramQ k ≤
          2 * t - 1 + (t - 1) * paramQ k := by
        have hq : (t - (i.1 + 1)) * paramQ k ≤ (t - 1) * paramQ k :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      exact Nat.mul_le_mul h1 h2
    exact hmono.trans hdeg

/-- `lem:max-dom-sequence`, part 1 (`main.tex:685-690`): if `G` excludes $K_{t,t}$ as a subgraph,
every $k$-dominating-sequence `L` of `v` has length strictly less than `t`. -/
theorem domSequence_length_lt [Finite V] {G : SimpleGraph V} {k t : ℕ} {v : V} {L : List V}
    (hKt : ¬ completeBipartiteGraph (Fin t) (Fin t) ⊑ G) (hseq : IsDomSequence G k t v L) :
    L.length < t := by
  obtain ⟨hnd, h0, hv0, _, B, hB0, hBstep, hBcard⟩ := isDomSequence_iff.mp hseq
  have hB_sub_nb : ∀ (i : Fin L.length) (j : ℕ) (hj : j ≤ i.1),
      B i ⊆ G.neighborSet (L[j]'(hj.trans_lt i.2)) := by
    intro ⟨i, hi⟩
    induction i with
    | zero =>
      intro j hj
      dsimp only at hj
      have hj0 : j = 0 := by omega
      subst hj0
      simpa [hv0] using hB0
    | succ i ih =>
      intro j hj
      dsimp only at hj
      have hstep := hBstep i hi
      by_cases hjeq : j = i + 1
      · subst hjeq
        exact hstep.trans Set.inter_subset_left
      · exact hstep.trans
          (Set.inter_subset_right.trans (ih (Nat.lt_of_succ_lt hi) j (by dsimp only; omega)))
  by_contra hge
  push Not at hge
  have ht_pos : 0 < t := by
    by_contra h0t
    have ht0 : t = 0 := by omega
    subst ht0
    exact hKt ⟨⟨fun x ↦ x.elim Fin.elim0 Fin.elim0,
      fun {a _} _ ↦ a.elim Fin.elim0 Fin.elim0⟩, fun a _ _ ↦ a.elim Fin.elim0 Fin.elim0⟩
  let idx : Fin L.length := ⟨t - 1, by omega⟩
  have hBt_card : t ≤ (B idx).ncard := by
    have h := hBcard idx
    rw [domSeqBound_eq] at h
    have hsub1 : t - (idx.1 + 1) = 0 := by simp [idx]; omega
    have hsub2 : 2 * t - (idx.1 + 1) = t := by simp [idx]; omega
    rw [hsub1, hsub2, pow_zero, zero_mul, add_zero, one_mul] at h
    exact h
  have hBadj : ∀ j : Fin t, B idx ⊆ G.neighborSet (L[j.1]'(j.2.trans_le hge)) := fun j ↦
    hB_sub_nb idx j.1 (by simp [idx]; omega)
  exact hKt (completeBipartite_isContained_of_common_neighbors hnd hge hBt_card hBadj)

/-- `lem:max-dom-sequence`, part 2 (`main.tex:685-690`): if `G` excludes $K_{t,t}$ as a subgraph,
$k \ge 1$, and `L` is a maximal $k$-dominating-sequence of `v`, then `L` contains an element of
`augDomSet G D k` (for any `D : Set V`). -/
theorem maxDomSequence_inter_nonempty [Finite V] {G : SimpleGraph V} {k t : ℕ} {D : Set V}
    {v : V} {L : List V} (hk : 1 ≤ k) (hKt : ¬ completeBipartiteGraph (Fin t) (Fin t) ⊑ G)
    (hmax : IsMaxDomSequence G k t v L) :
    (augDomSet G D (k : ℝ) ∩ {u : V | u ∈ L}).Nonempty := by
  classical
  obtain ⟨hseq, hnomore⟩ := isMaxDomSequence_iff.mp hmax
  have hlt : L.length < t := domSequence_length_lt hKt hseq
  obtain ⟨hnd, h0, hv0, hP, B, hB0, hBstep, hBcard⟩ := isDomSequence_iff.mp hseq
  let s := L.length
  let vs : V := L[s - 1]'(by omega)
  let Bs : Set V := B ⟨s - 1, by omega⟩
  have hBs_sub_Nvs : Bs ⊆ G.neighborSet vs := by
    have hBi_sub : ∀ (j : ℕ) (hj : j < L.length), B ⟨j, hj⟩ ⊆ G.neighborSet (L[j]'hj) := by
      intro j hj
      cases j with
      | zero => simpa [hv0] using hB0
      | succ j' => exact (hBstep j' hj).trans Set.inter_subset_left
    exact hBi_sub (s - 1) (by omega)
  have hBs_card : domSeqBound k t s ≤ Bs.ncard := by
    have h := hBcard ⟨s - 1, by omega⟩
    have heq : s - 1 + 1 = s := by omega
    simpa [heq] using h
  have hdeg_vs : paramEll k < (G.neighborSet vs).ncard :=
    (paramEll_lt_domSeqBound hk (by omega) hlt).trans_le
      (hBs_card.trans (Set.ncard_le_ncard hBs_sub_Nvs (Set.toFinite _)))
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hnot_in_D' : ∀ u ∈ L, u ∉ augDomSet G D (k : ℝ) := by
    intro u huL huD'
    have hmem : u ∈ augDomSet G D (k : ℝ) ∩ {w : V | w ∈ L} := ⟨huD', huL⟩
    rw [hemp] at hmem
    exact hmem
  have hvs_notD' : vs ∉ augDomSet G D (k : ℝ) := hnot_in_D' vs (List.getElem_mem _)
  have hvs_notBad : vs ∉ badDomFromSet G D (k : ℝ) := fun h ↦
    hvs_notD' (badDomFromSet_subset_augDomSet G D (k : ℝ) h)
  rw [mem_badDomFromSet_iff, not_not] at hvs_notBad
  obtain ⟨Z, _, hZD, _, hZcard_real, hZcov⟩ := hvs_notBad
  have hZcard : Z.ncard ≤ k := by exact_mod_cast hZcard_real
  -- By `lem:cover-to-pseudo-cover`, extract a pseudo-cover `S` of `N(vs)` contained in `Z`.
  obtain ⟨S, _, hSZ, hSpc⟩ := exists_pseudoCover_of_cover_le hk hZcard hZcov
  let X : Set V := uncoveredAfter G (G.neighborSet vs) S
  have hX_le : X.ncard ≤ paramQ k := (isPseudoCover_iff.mp hSpc).1
  have hS_len : S.length ≤ k := (isPseudoCover_iff.mp hSpc).2.1
  -- Lower bound `|(Bs \ X)|`.
  let r := t - s - 1
  have hr_eq : t - s = r + 1 := by omega
  have hBsX_ge : k * (k ^ r * (2 * t - s + r * paramQ k)) ≤ (Bs \ X).ncard := by
    have hdiff : Bs.ncard - X.ncard ≤ (Bs \ X).ncard := by
      have hsub : Bs ⊆ (Bs \ X) ∪ X := fun x hx ↦
        if hxX : x ∈ X then Or.inr hxX else Or.inl ⟨hx, hxX⟩
      have h1 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      omega
    have hBs_ge : k ^ (r + 1) * (2 * t - s + (r + 1) * paramQ k) ≤ Bs.ncard := by
      rw [domSeqBound_eq, hr_eq] at hBs_card
      exact hBs_card
    have hpow_ge1 : 1 ≤ k ^ (r + 1) := Nat.one_le_pow _ _ hk
    have hq_le : paramQ k ≤ k ^ (r + 1) * paramQ k := Nat.le_mul_of_pos_left _ (by omega)
    have hexp : k ^ (r + 1) * (2 * t - s + (r + 1) * paramQ k) =
        k * (k ^ r * (2 * t - s + r * paramQ k)) + k ^ (r + 1) * paramQ k := by
      rw [pow_succ]
      ring
    omega
  have hBsX_pos : 0 < (Bs \ X).ncard := by
    have hpow : 1 ≤ k ^ r := Nat.one_le_pow _ _ hk
    have h2ts : 1 ≤ 2 * t - s := by omega
    have hpos1 : 1 ≤ k ^ r * (2 * t - s + r * paramQ k) := Nat.mul_pos hpow (by omega)
    have hpos2 : 1 ≤ k * (k ^ r * (2 * t - s + r * paramQ k)) := Nat.mul_pos hk hpos1
    omega
  -- Every vertex of `Bs \ X` is covered by `S`, so some `u ∈ S` covers at least `1/k` of `Bs \ X`.
  let Sf : Finset V := S.toFinset
  have hBsX_sub : Bs \ X ⊆ ⋃ z ∈ (Sf : Set V), closedNeighborSet G z ∩ Bs := by
    intro x ⟨hxB, hxNotX⟩
    have hxN : x ∈ G.neighborSet vs := hBs_sub_Nvs hxB
    have hcov : x ∈ setClosedNeighborSet G {w | w ∈ S} := by
      by_contra hnot
      exact hxNotX (mem_uncoveredAfter_iff.mpr ⟨hxN, hnot⟩)
    rw [mem_setClosedNeighborSet_iff] at hcov
    rcases hcov with hxS | ⟨z, hzS, hzx⟩
    · exact Set.mem_biUnion (List.mem_toFinset.mpr hxS)
        ⟨mem_closedNeighborSet.mpr (Or.inl rfl), hxB⟩
    · exact Set.mem_biUnion (List.mem_toFinset.mpr hzS)
        ⟨mem_closedNeighborSet.mpr (Or.inr hzx), hxB⟩
  have hSf_ne : Sf.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := (Set.ncard_pos (Set.toFinite _)).mp hBsX_pos
    obtain ⟨z, hz, _⟩ := Set.mem_iUnion₂.mp (hBsX_sub hx₀)
    exact ⟨z, hz⟩
  obtain ⟨u, huSf, humax⟩ :=
    Finset.exists_max_image Sf (fun z ↦ (closedNeighborSet G z ∩ Bs).ncard) hSf_ne
  have huS : u ∈ S := List.mem_toFinset.mp huSf
  have huD' : u ∈ augDomSet G D (k : ℝ) := subset_augDomSet G D (k : ℝ) (hZD (hSZ u huS))
  have huNotL : u ∉ L := fun huL ↦ hnot_in_D' u huL huD'
  have huP : u ∈ pseudoCoverElemsAt G k vs :=
    mem_pseudoCoverElemsAt_iff.mpr ⟨hdeg_vs, S, mem_pseudoCoversAt_iff.mpr hSpc, huS⟩
  have hBsX_le_mul : (Bs \ X).ncard ≤ k * (closedNeighborSet G u ∩ Bs).ncard := by
    have h1 : (Bs \ X).ncard ≤ ∑ z ∈ Sf, (closedNeighborSet G z ∩ Bs).ncard := by
      have ha : (Bs \ X).ncard ≤ (⋃ z ∈ (Sf : Set V), closedNeighborSet G z ∩ Bs).ncard :=
        Set.ncard_le_ncard hBsX_sub (Set.toFinite _)
      have hb : ∀ T : Finset V,
          (⋃ z ∈ (T : Set V), closedNeighborSet G z ∩ Bs).ncard ≤
            ∑ z ∈ T, (closedNeighborSet G z ∩ Bs).ncard := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | @insert a R ha ihR =>
          rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
          exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ihR _)
      exact ha.trans (hb Sf)
    have h2 : ∑ z ∈ Sf, (closedNeighborSet G z ∩ Bs).ncard ≤
        Sf.card * (closedNeighborSet G u ∩ Bs).ncard := by
      calc ∑ z ∈ Sf, (closedNeighborSet G z ∩ Bs).ncard
          ≤ ∑ _z ∈ Sf, (closedNeighborSet G u ∩ Bs).ncard := Finset.sum_le_sum humax
        _ = Sf.card * (closedNeighborSet G u ∩ Bs).ncard := by rw [Finset.sum_const, smul_eq_mul]
    have hSf_le : Sf.card ≤ k := (List.toFinset_card_le S).trans hS_len
    exact h1.trans (h2.trans (Nat.mul_le_mul_right _ hSf_le))
  have hclosed_ge : k ^ r * (2 * t - s + r * paramQ k) ≤ (closedNeighborSet G u ∩ Bs).ncard :=
    Nat.le_of_mul_le_mul_left (hBsX_ge.trans hBsX_le_mul) (by omega)
  have hopen_ge : domSeqBound k t (s + 1) ≤ (G.neighborSet u ∩ Bs).ncard := by
    have hsub : closedNeighborSet G u ∩ Bs ⊆ insert u (G.neighborSet u ∩ Bs) := by
      intro x ⟨hxu, hxB⟩
      rcases mem_closedNeighborSet.mp hxu with rfl | hadj
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨hadj, hxB⟩
    have hdiff : (closedNeighborSet G u ∩ Bs).ncard ≤ (G.neighborSet u ∩ Bs).ncard + 1 :=
      (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le _ _)
    rw [domSeqBound_eq]
    have hr_def : t - (s + 1) = r := by omega
    rw [hr_def]
    have hpow : 1 ≤ k ^ r := Nat.one_le_pow _ _ hk
    have hstep_sub : k ^ r * (2 * t - (s + 1) + r * paramQ k) + 1 ≤
        k ^ r * (2 * t - s + r * paramQ k) := by
      have heq : 2 * t - s + r * paramQ k = (2 * t - (s + 1) + r * paramQ k) + 1 := by omega
      rw [heq, mul_add (k ^ r) _ 1, mul_one]
      omega
    omega
  -- Extend `L` by `u`, contradicting maximality of `L`.
  apply hnomore u
  rw [isDomSequence_iff]
  refine ⟨by rw [List.nodup_append]; exact ⟨hnd, List.nodup_singleton u,
      fun a ha b hb heq ↦ by simp only [List.mem_singleton] at hb; exact huNotL (hb ▸ heq ▸ ha)⟩,
    by simp, by simp [List.getElem_append_left h0, hv0], ?_, ?_⟩
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hil : i + 1 < L.length
    · have hi0 : i < L.length := Nat.lt_of_succ_lt hil
      rw [List.getElem_append_left hil, List.getElem_append_left hi0]
      exact hP i hil
    · have hi_eq : i = s - 1 := by omega
      have hi0 : i < L.length := by omega
      have hget1 : (L ++ [u])[i + 1]'(by simp; omega) = u := by
        rw [List.getElem_append_right (by omega)]
        have : i + 1 - L.length = 0 := by omega
        simp [this]
      rw [hget1, List.getElem_append_left hi0]
      simpa [vs, hi_eq] using huP
  · let B' : Fin (L ++ [u]).length → Set V := fun i ↦
      if hi : i.1 < L.length then B ⟨i.1, hi⟩ else G.neighborSet u ∩ Bs
    refine ⟨B', ?_, ?_, ?_⟩
    · simp only [B', h0, dite_true]
      exact hB0
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hil : i + 1 < L.length
      · have hi0 : i < L.length := Nat.lt_of_succ_lt hil
        simp only [B', hil, hi0, dite_true, List.getElem_append_left hil]
        exact hBstep i hil
      · have hi_eq : i = s - 1 := by omega
        have hi0 : i < L.length := by omega
        have hget1 : (L ++ [u])[i + 1]'(by simp; omega) = u := by
          rw [List.getElem_append_right (by omega)]
          have : i + 1 - L.length = 0 := by omega
          simp [this]
        simp only [B', hil, hi0, dite_false, dite_true, hget1]
        have hBs_eq : B ⟨i, hi0⟩ = Bs := by congr 1; exact Fin.ext hi_eq
        rw [hBs_eq]
    · intro i
      by_cases hi : i.1 < L.length
      · simp only [B', hi, dite_true]
        exact hBcard ⟨i.1, hi⟩
      · have his : i.1 = s := by
          have := i.2
          simp only [List.length_append, List.length_singleton] at this
          omega
        simp only [B', his, s, lt_irrefl, dite_false]
        exact hopen_ge

/-- `lem:shape-sequences` (`main.tex:744-752`): for any maximal $k$-dominating-sequence `L`
(with $k \ge 1$, $2\nabla_1(G) \le k$, and $K_{t,t} \not\sqsubseteq G$) and `i + 1 < L.length`,
we have `L[i+1] ∈ P(L[i])`, `paramEll k < |N(L[i])|` (hence `≥ paramEll k`), and
`|P(L[i])| ≤ (2k)^{2k+1}`. -/
theorem shape_of_maxDomSequence [Finite V] {G : SimpleGraph V} {k t : ℕ} {v : V} {L : List V}
    (hk : 1 ≤ k) (hgrad : 2 * grad G 1 ≤ (k : ℝ))
    (hKt : ¬ completeBipartiteGraph (Fin t) (Fin t) ⊑ G)
    (hmax : IsMaxDomSequence G k t v L) (i : ℕ) (hi : i + 1 < L.length) :
    L[i + 1]'hi ∈ pseudoCoverElemsAt G k (L[i]'(Nat.lt_of_succ_lt hi)) ∧
    paramEll k < (G.neighborSet (L[i]'(Nat.lt_of_succ_lt hi))).ncard ∧
    (pseudoCoverElemsAt G k (L[i]'(Nat.lt_of_succ_lt hi))).ncard ≤ (2 * k) ^ (2 * k + 1) := by
  have hseq := (isMaxDomSequence_iff.mp hmax).1
  have hlt := domSequence_length_lt hKt hseq
  obtain ⟨_, h0, hv0, hP, B, hB0, hBstep, hBcard⟩ := isDomSequence_iff.mp hseq
  have hi0 : i < L.length := Nat.lt_of_succ_lt hi
  have hBi_sub : B ⟨i, hi0⟩ ⊆ G.neighborSet (L[i]'hi0) := by
    cases i with
    | zero => simpa [hv0] using hB0
    | succ i' => exact (hBstep i' hi0).trans Set.inter_subset_left
  have hdeg : paramEll k < (G.neighborSet (L[i]'hi0)).ncard :=
    (paramEll_lt_domSeqBound hk (by omega) (by omega)).trans_le
      ((hBcard ⟨i, hi0⟩).trans (Set.ncard_le_ncard hBi_sub (Set.toFinite _)))
  exact ⟨hP i hi, hdeg, card_pseudoCoverElemsAt_le hk hgrad⟩

/-- `ex:sequence` (`main.tex:722-740`): when `G` excludes $K_{3,3}$ (e.g. planar graphs),
every maximal $k$-dominating-sequence has length $1$ or $2$, and
$|D_2| \le ((2k)^{2k+1} + 1) \cdot |D'|$. -/
theorem card_phase2Set_le_of_k33_free [Finite V] {G : SimpleGraph V} {k : ℕ} {D : Set V}
    (hk : 1 ≤ k) (hgrad : 2 * grad G 1 ≤ (k : ℝ))
    (hK33 : ¬ completeBipartiteGraph (Fin 3) (Fin 3) ⊑ G) :
    (phase2Set G k 3).ncard ≤ ((2 * k) ^ (2 * k + 1) + 1) * (augDomSet G D (k : ℝ)).ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let D' := augDomSet G D (k : ℝ)
  have hsub : phase2Set G k 3 ⊆ D' ∪ pseudoCoverImage G k D' := by
    intro u hu
    obtain ⟨v, L, hmax, hlast⟩ := mem_phase2Set_iff.mp hu
    have hlt := domSequence_length_lt hK33 (isMaxDomSequence_iff.mp hmax).1
    have hpos := hmax.length_pos
    obtain ⟨w, hwD', hwL⟩ := maxDomSequence_inter_nonempty (D := D) hk hK33 hmax
    have hcases : L.length = 1 ∨ L.length = 2 := by omega
    rcases hcases with hlen1 | hlen2
    · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen1
      simp only [List.mem_singleton] at hwL
      simp only [List.getLast_singleton] at hlast
      subst hwL; subst hlast
      exact Or.inl hwD'
    · obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hlen2
      simp only [List.getLast_cons_cons, List.getLast_singleton] at hlast
      subst hlast
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hwL
      rcases hwL with rfl | rfl
      · right
        have hP := (isDomSequence_iff.mp (isMaxDomSequence_iff.mp hmax).1).2.2.2.1 0 (by simp)
        exact mem_pseudoCoverImage_iff.mpr ⟨w, hwD', by simpa using hP⟩
      · exact Or.inl hwD'
  have himg_le : (pseudoCoverImage G k D').ncard ≤ (2 * k) ^ (2 * k + 1) * D'.ncard := by
    let D'f : Finset V := D'.toFinset
    have hD'f_card : D'f.card = D'.ncard := (Set.ncard_eq_toFinset_card' D').symm
    have heq : pseudoCoverImage G k D' = ⋃ w ∈ (D'f : Set V), pseudoCoverElemsAt G k w := by
      ext x
      simp [mem_pseudoCoverImage_iff, D'f]
    rw [heq]
    have hsum : ∀ S : Finset V,
        (⋃ w ∈ (S : Set V), pseudoCoverElemsAt G k w).ncard ≤
          ∑ w ∈ S, (pseudoCoverElemsAt G k w).ncard := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a R ha ihR =>
        rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ihR _)
    calc (⋃ w ∈ (D'f : Set V), pseudoCoverElemsAt G k w).ncard
        ≤ ∑ w ∈ D'f, (pseudoCoverElemsAt G k w).ncard := hsum D'f
      _ ≤ ∑ _w ∈ D'f, (2 * k) ^ (2 * k + 1) :=
          Finset.sum_le_sum fun _ _ ↦ card_pseudoCoverElemsAt_le hk hgrad
      _ = D'f.card * (2 * k) ^ (2 * k + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (2 * k) ^ (2 * k + 1) * D'.ncard := by rw [hD'f_card, mul_comm]
  have h1 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  calc (phase2Set G k 3).ncard
      ≤ D'.ncard + (pseudoCoverImage G k D').ncard := h1
    _ ≤ D'.ncard + (2 * k) ^ (2 * k + 1) * D'.ncard := Nat.add_le_add_left himg_le _
    _ = ((2 * k) ^ (2 * k + 1) + 1) * D'.ncard := by ring

/-- `lem:inclusion-D-hat` (`main.tex:789-791`): if `G` excludes $K_{t,t}$ as a subgraph and
$k \ge 1$, then $D_2 \subseteq \mathcal{P}^{(\le t)}(D')$. -/
theorem phase2Set_subset_iterPseudoCoverLe [Finite V] {G : SimpleGraph V} {k t : ℕ} {D : Set V}
    (hk : 1 ≤ k) (hKt : ¬ completeBipartiteGraph (Fin t) (Fin t) ⊑ G) :
    phase2Set G k t ⊆ iterPseudoCoverLe G k t (augDomSet G D (k : ℝ)) := by
  intro u hu
  obtain ⟨v, L, hmax, hlast⟩ := mem_phase2Set_iff.mp hu
  have hseq := (isMaxDomSequence_iff.mp hmax).1
  have hlt := domSequence_length_lt hKt hseq
  obtain ⟨_, h0, hv0, hP, B, hB0, hBstep, hBcard⟩ := isDomSequence_iff.mp hseq
  obtain ⟨w, hwD', hwL⟩ := maxDomSequence_inter_nonempty (D := D) hk hKt hmax
  obtain ⟨i, hi, hwi⟩ := List.mem_iff_getElem.mp hwL
  have hlast_eq : L[L.length - 1]'(by omega) = u := by
    rw [← List.getLast_eq_getElem (List.ne_nil_of_length_pos h0)]
    exact hlast
  -- Walking forward `d` steps along `L` from `i` stays inside `iterPseudoCover G k d D'`.
  have hwalk : ∀ (d : ℕ) (hd : i + d < L.length),
      L[i + d]'hd ∈ iterPseudoCover G k d (augDomSet G D (k : ℝ)) := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa [hwi] using hwD'
    | succ d ih =>
      intro hd
      have hprev : L[i + d]'(by omega) ∈ iterPseudoCover G k d (augDomSet G D (k : ℝ)) :=
        ih (by omega)
      rw [iterPseudoCover_succ, mem_pseudoCoverImage_iff]
      exact ⟨L[i + d]'(by omega), hprev, hP (i + d) hd⟩
  by_cases hlast_i : i = L.length - 1
  · -- `u = L[L.length - 1] = w ∈ D'`, and `|N(u)| > paramEll k`, so `u ∈ P(u) ⊆ P^{(1)}(D')`.
    have huD' : u ∈ augDomSet G D (k : ℝ) := by
      have : w = u := by
        rw [← hwi, ← hlast_eq]
        congr 1
      exact this ▸ hwD'
    have hBs_sub : B ⟨L.length - 1, by omega⟩ ⊆ G.neighborSet u := by
      rw [← hlast_eq]
      have hBi_sub : ∀ (j : ℕ) (hj : j < L.length), B ⟨j, hj⟩ ⊆ G.neighborSet (L[j]'hj) := by
        intro j hj
        cases j with
        | zero => simpa [hv0] using hB0
        | succ j' => exact (hBstep j' hj).trans Set.inter_subset_left
      exact hBi_sub (L.length - 1) (by omega)
    have hBs_card : domSeqBound k t L.length ≤ (B ⟨L.length - 1, by omega⟩).ncard := by
      have h := hBcard ⟨L.length - 1, by omega⟩
      have heq : L.length - 1 + 1 = L.length := by omega
      simpa [heq] using h
    have hdeg_u : paramEll k < (G.neighborSet u).ncard :=
      (paramEll_lt_domSeqBound hk (by omega) hlt).trans_le
        (hBs_card.trans (Set.ncard_le_ncard hBs_sub (Set.toFinite _)))
    have hu_in_P1 : u ∈ iterPseudoCover G k 1 (augDomSet G D (k : ℝ)) := by
      rw [iterPseudoCover_one, mem_pseudoCoverImage_iff]
      exact ⟨u, huD', self_mem_pseudoCoverElemsAt hk hdeg_u⟩
    exact mem_iterPseudoCoverLe_iff.mpr ⟨1, ⟨le_rfl, by omega⟩, hu_in_P1⟩
  · -- `d = (L.length - 1) - i ∈ [1, t]`, so `u = L[i + d] ∈ P^{(d)}(D') ⊆ P^{(\le t)}(D')`.
    let d := (L.length - 1) - i
    have hd_pos : 1 ≤ d := by omega
    have hd_le : d ≤ t := by omega
    have hid : i + d = L.length - 1 := by omega
    have hmem_d := hwalk d (by omega)
    have hEq : L[i + d]'(by omega) = u := by
      rw [← hlast_eq]
      congr 1
    rw [hEq] at hmem_d
    exact mem_iterPseudoCoverLe_iff.mpr ⟨d, ⟨hd_pos, hd_le⟩, hmem_d⟩

/-- Geometric sum bound for $b \ge 2$ and $t \ge 1$: $\sum_{j=1}^t b^j \le 2 b^t$. -/
private lemma sum_Icc_pow_le_two_mul_pow {b : ℕ} (hb : 2 ≤ b) {t : ℕ} (ht : 1 ≤ t) :
    ∑ j ∈ Finset.Icc 1 t, b ^ j ≤ 2 * b ^ t := by
  induction t with
  | zero => omega
  | succ t ih =>
    cases t with
    | zero =>
      simp
      omega
    | succ t' =>
      have hIcc : Finset.Icc 1 (t' + 2) = insert (t' + 2) (Finset.Icc 1 (t' + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : t' + 2 ∉ Finset.Icc 1 (t' + 1) := by simp
      rw [hIcc, Finset.sum_insert hnot]
      have hprev := ih (by omega)
      have hmul : 2 * b ^ (t' + 1) ≤ b ^ (t' + 2) := by
        rw [show t' + 2 = (t' + 1) + 1 from rfl, pow_succ' b (t' + 1)]
        exact Nat.mul_le_mul_right _ hb
      rw [show t' + 1 + 1 = t' + 2 from rfl]
      omega

/-- Cardinality bound on $\mathcal{P}^{(\le t)}(W)$: for $k \ge 1$, $t \ge 1$, and
$2\nabla_1(G) \le k$, $|\mathcal{P}^{(\le t)}(W)| \le (2k)^{t(2k+1)} \cdot |W|$. -/
theorem card_iterPseudoCoverLe_le [Finite V] {G : SimpleGraph V} {k t : ℕ} {W : Set V}
    (hk : 1 ≤ k) (ht : 1 ≤ t) (hgrad : 2 * grad G 1 ≤ (k : ℝ)) :
    (iterPseudoCoverLe G k t W).ncard ≤ (2 * k) ^ (t * (2 * k + 1)) * W.ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let b : ℕ := 2 * k * (2 * k ^ 2) ^ k
  let c : ℕ := (2 * k) ^ (2 * k + 1)
  have hstep_img : ∀ S : Set V, (pseudoCoverImage G k S).ncard ≤ b * S.ncard := by
    intro S
    let Sf : Finset V := S.toFinset
    have hSf_card : Sf.card = S.ncard := (Set.ncard_eq_toFinset_card' S).symm
    have heq : pseudoCoverImage G k S = ⋃ w ∈ (Sf : Set V), pseudoCoverElemsAt G k w := by
      ext x
      simp [mem_pseudoCoverImage_iff, Sf]
    rw [heq]
    have hsum : ∀ T : Finset V,
        (⋃ w ∈ (T : Set V), pseudoCoverElemsAt G k w).ncard ≤
          ∑ w ∈ T, (pseudoCoverElemsAt G k w).ncard := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a R ha ihR =>
        rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ihR _)
    calc (⋃ w ∈ (Sf : Set V), pseudoCoverElemsAt G k w).ncard
        ≤ ∑ w ∈ Sf, (pseudoCoverElemsAt G k w).ncard := hsum Sf
      _ ≤ ∑ _w ∈ Sf, b :=
          Finset.sum_le_sum fun _ _ ↦ card_pseudoCoverElemsAt_le_sharp hk hgrad
      _ = Sf.card * b := by rw [Finset.sum_const, smul_eq_mul]
      _ = b * S.ncard := by rw [hSf_card, mul_comm]
  have hiter_le : ∀ j : ℕ, (iterPseudoCover G k j W).ncard ≤ b ^ j * W.ncard := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iterPseudoCover_succ, pow_succ']
      calc (pseudoCoverImage G k (iterPseudoCover G k j W)).ncard
          ≤ b * (iterPseudoCover G k j W).ncard := hstep_img _
        _ ≤ b * (b ^ j * W.ncard) := Nat.mul_le_mul_left b ih
        _ = (b * b ^ j) * W.ncard := by ring
  have hunion : (iterPseudoCoverLe G k t W).ncard ≤
      ∑ j ∈ Finset.Icc 1 t, (iterPseudoCover G k j W).ncard := by
    have heq : iterPseudoCoverLe G k t W =
        ⋃ j ∈ (Finset.Icc 1 t : Set ℕ), iterPseudoCover G k j W := by
      ext x
      simp [mem_iterPseudoCoverLe_iff]
    rw [heq]
    have hsum : ∀ T : Finset ℕ,
        (⋃ j ∈ (T : Set ℕ), iterPseudoCover G k j W).ncard ≤
          ∑ j ∈ T, (iterPseudoCover G k j W).ncard := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a R ha ihR =>
        rw [Finset.coe_insert, Set.biUnion_insert, Finset.sum_insert ha]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ihR _)
    exact hsum (Finset.Icc 1 t)
  have hb_ge2 : 2 ≤ b := by
    dsimp only [b]
    have hpow : 1 ≤ (2 * k ^ 2) ^ k := Nat.one_le_pow _ _ (by nlinarith)
    nlinarith
  have h2b_le_c : 2 * b ≤ c := two_mul_sharp_pseudoCover_bound_le hk
  have hgeom : ∑ j ∈ Finset.Icc 1 t, b ^ j ≤ c ^ t := by
    have h1 := sum_Icc_pow_le_two_mul_pow hb_ge2 ht
    have h2 : 2 * b ^ t ≤ c ^ t := by
      have ht_eq : t = (t - 1) + 1 := by omega
      rw [ht_eq, pow_succ', pow_succ', ← mul_assoc]
      exact Nat.mul_le_mul h2b_le_c (Nat.pow_le_pow_left (by omega) _)
    exact h1.trans h2
  have hc_pow : c ^ t = (2 * k) ^ (t * (2 * k + 1)) := by
    dsimp only [c]
    rw [← pow_mul, mul_comm (2 * k + 1) t]
  calc (iterPseudoCoverLe G k t W).ncard
      ≤ ∑ j ∈ Finset.Icc 1 t, (iterPseudoCover G k j W).ncard := hunion
    _ ≤ ∑ j ∈ Finset.Icc 1 t, (b ^ j * W.ncard) :=
        Finset.sum_le_sum fun j _ ↦ hiter_le j
    _ = (∑ j ∈ Finset.Icc 1 t, b ^ j) * W.ncard := (Finset.sum_mul _ _ _).symm
    _ ≤ c ^ t * W.ncard := Nat.mul_le_mul_right _ hgeom
    _ = (2 * k) ^ (t * (2 * k + 1)) * W.ncard := by rw [hc_pow]

/-- `lem:small-D-hat` (`main.tex:799-801`): for any finite graph `G` excluding $K_{t,t}$ as a
subgraph, with $k \ge 1$ and $2\nabla_1(G) \le k$,
$|D_2| \le (2k)^{t(2k+1)} \cdot |D'|$. -/
theorem card_phase2Set_le [Finite V] {G : SimpleGraph V} {k t : ℕ} {D : Set V}
    (hk : 1 ≤ k) (hgrad : 2 * grad G 1 ≤ (k : ℝ))
    (hKt : ¬ completeBipartiteGraph (Fin t) (Fin t) ⊑ G) :
    (phase2Set G k t).ncard ≤ (2 * k) ^ (t * (2 * k + 1)) * (augDomSet G D (k : ℝ)).ncard := by
  cases t with
  | zero =>
    have hemp : phase2Set G k 0 = ∅ := by
      ext u
      simp only [mem_phase2Set_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨v, L, hmax, _⟩
      have hlt := domSequence_length_lt hKt (isMaxDomSequence_iff.mp hmax).1
      omega
    rw [hemp, Set.ncard_empty]
    exact Nat.zero_le _
  | succ t' =>
    have hsub := phase2Set_subset_iterPseudoCoverLe (D := D) hk hKt
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
      (card_iterPseudoCoverLe_le hk (Nat.succ_pos t') hgrad)

end DomSequences

end Papers.arxiv_2012_02701
