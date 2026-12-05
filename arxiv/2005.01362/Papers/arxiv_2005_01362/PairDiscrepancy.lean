module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. van Waaij, B. J. K. Kleijn, "Uncertainty
   quantification in the stochastic block model with an unknown number of classes",
   arXiv:2005.01362 (arXiv:2005.01362v1), https://arxiv.org/abs/2005.01362. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Probability.Decision.NeymanPearson
public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2005_01362.BlockSampling
public import Papers.arxiv_2005_01362.PosteriorDisintegration

import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Pair-Discrepancy Sets, Product-Binomial Laws, and Likelihood-Ratio Tests

This module formalizes the vertex-pair discrepancy sets, joint product-binomial edge count laws,
likelihood-ratio factorization, and pairwise Hellinger test error bound from Appendix B of van
Waaij and Kleijn (`arXiv:2005.01362v1`) under standard Lean axioms:

1. **Discrepancy sets and counts**: `sameToDiffPairs` ($D_{1,n}$), `diffToSamePairs` ($D_{2,n}$),
   disjointness and representation-independence equivalences `orderedPairsSameToDiffEquiv` and
   `orderedPairsDiffToSameEquiv`, and edge counts `withinToBetweenCount` ($S_n$) and
   `betweenToWithinCount` ($T_n$).
2. **Product-binomial laws, likelihood ratio, and randomized tests**:
   `hasLaw_withinToBetween_prod_betweenToWithin` and
   `hasLaw_withinToBetween_prod_betweenToWithin_alt`, exact likelihood-ratio identity
   `sbmLikelihood_div_eq`, and `exists_isRandomizedTest_sbm` bounding Type I + Type II error by
   $\rho(p, q)^{|D_{1,n}| + |D_{2,n}|}$ on `ProbabilityTheory.IsRandomizedTest` and
   `ProbabilityTheory.testPower`.

## Main declarations

- `Papers.arxiv_2005_01362.sameToDiffPairs`, `Papers.arxiv_2005_01362.diffToSamePairs`,
  `Papers.arxiv_2005_01362.orderedPairsSameToDiffEquiv`,
  `Papers.arxiv_2005_01362.orderedPairsDiffToSameEquiv`,
  `Papers.arxiv_2005_01362.withinToBetweenCount`,
  `Papers.arxiv_2005_01362.betweenToWithinCount`.
- `Papers.arxiv_2005_01362.hasLaw_withinToBetween_prod_betweenToWithin`,
  `Papers.arxiv_2005_01362.hasLaw_withinToBetween_prod_betweenToWithin_alt`,
  `Papers.arxiv_2005_01362.sbmLikelihood_div_eq`,
  `Papers.arxiv_2005_01362.exists_isRandomizedTest_sbm`.

## Source correspondence

- `hierarchicalprior.tex`: Appendix B (Equations (25)–(26), Lemma B.1).
-/

public section

namespace Papers.arxiv_2005_01362

open Finset InformationTheory MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped ENNReal

/-- Unordered non-diagonal pairs of vertices lying in the same block of `P₀` and distinct blocks of
`P` ($D_{1,n}$). -/
noncomputable def sameToDiffPairs {n : ℕ}
    (P₀ P : Finpartition (Finset.univ : Finset (Fin n))) : Finset (Sym2 (Fin n)) := by
  classical
  exact ((SimpleGraph.nonDiagSym2Finset (Fin n)).filter fun e ↦
    Sym2.lift ⟨fun u v ↦ P₀.part u = P₀.part v ∧ P.part u ≠ P.part v,
      fun _ _ ↦ propext ⟨fun h ↦ ⟨h.1.symm, h.2.symm⟩, fun h ↦ ⟨h.1.symm, h.2.symm⟩⟩⟩ e)

/-- Definitional unfolding of `sameToDiffPairs`. -/
theorem sameToDiffPairs_def {n : ℕ}
    (P₀ P : Finpartition (Finset.univ : Finset (Fin n))) :
    sameToDiffPairs P₀ P = (by classical
      exact ((SimpleGraph.nonDiagSym2Finset (Fin n)).filter fun e ↦
        Sym2.lift ⟨fun u v ↦ P₀.part u = P₀.part v ∧ P.part u ≠ P.part v,
          fun _ _ ↦ propext ⟨fun h ↦ ⟨h.1.symm, h.2.symm⟩, fun h ↦ ⟨h.1.symm, h.2.symm⟩⟩⟩ e)) := by
  rfl

@[simp]
theorem mem_sameToDiffPairs_iff {n : ℕ}
    {P₀ P : Finpartition (Finset.univ : Finset (Fin n))} {u v : Fin n} :
    s(u, v) ∈ sameToDiffPairs P₀ P ↔ u ≠ v ∧ P₀.part u = P₀.part v ∧ P.part u ≠ P.part v := by
  classical
  simp only [sameToDiffPairs, Finset.mem_filter, SimpleGraph.mem_nonDiagSym2Finset_iff,
    Sym2.mk_isDiag_iff, Sym2.lift_mk]

/-- Every element of `sameToDiffPairs P₀ P` is non-diagonal. -/
theorem not_isDiag_of_mem_sameToDiffPairs {n : ℕ}
    {P₀ P : Finpartition (Finset.univ : Finset (Fin n))} {e : Sym2 (Fin n)}
    (he : e ∈ sameToDiffPairs P₀ P) : ¬ e.IsDiag := by
  induction e using Sym2.ind with | _ u v =>
  rw [Sym2.mk_isDiag_iff]
  exact (mem_sameToDiffPairs_iff.mp he).1

/-- Unordered non-diagonal pairs of vertices lying in distinct blocks of `P₀` and the same block of
`P` ($D_{2,n}$). -/
noncomputable def diffToSamePairs {n : ℕ}
    (P₀ P : Finpartition (Finset.univ : Finset (Fin n))) : Finset (Sym2 (Fin n)) := by
  classical
  exact ((SimpleGraph.nonDiagSym2Finset (Fin n)).filter fun e ↦
    Sym2.lift ⟨fun u v ↦ P₀.part u ≠ P₀.part v ∧ P.part u = P.part v,
      fun _ _ ↦ propext ⟨fun h ↦ ⟨h.1.symm, h.2.symm⟩, fun h ↦ ⟨h.1.symm, h.2.symm⟩⟩⟩ e)

/-- Definitional unfolding of `diffToSamePairs`. -/
theorem diffToSamePairs_def {n : ℕ}
    (P₀ P : Finpartition (Finset.univ : Finset (Fin n))) :
    diffToSamePairs P₀ P = (by classical
      exact ((SimpleGraph.nonDiagSym2Finset (Fin n)).filter fun e ↦
        Sym2.lift ⟨fun u v ↦ P₀.part u ≠ P₀.part v ∧ P.part u = P.part v,
          fun _ _ ↦ propext ⟨fun h ↦ ⟨h.1.symm, h.2.symm⟩, fun h ↦ ⟨h.1.symm, h.2.symm⟩⟩⟩ e)) := by
  rfl

@[simp]
theorem mem_diffToSamePairs_iff {n : ℕ}
    {P₀ P : Finpartition (Finset.univ : Finset (Fin n))} {u v : Fin n} :
    s(u, v) ∈ diffToSamePairs P₀ P ↔ u ≠ v ∧ P₀.part u ≠ P₀.part v ∧ P.part u = P.part v := by
  classical
  simp only [diffToSamePairs, Finset.mem_filter, SimpleGraph.mem_nonDiagSym2Finset_iff,
    Sym2.mk_isDiag_iff, Sym2.lift_mk]

/-- Every element of `diffToSamePairs P₀ P` is non-diagonal. -/
theorem not_isDiag_of_mem_diffToSamePairs {n : ℕ}
    {P₀ P : Finpartition (Finset.univ : Finset (Fin n))} {e : Sym2 (Fin n)}
    (he : e ∈ diffToSamePairs P₀ P) : ¬ e.IsDiag := by
  induction e using Sym2.ind with | _ u v =>
  exact Sym2.mk_isDiag_iff.not.mpr (mem_diffToSamePairs_iff.mp he).1

/-- Swapping `P₀` and `P` exchanges `sameToDiffPairs` and `diffToSamePairs`. -/
theorem sameToDiffPairs_swap {n : ℕ} (P₀ P : Finpartition (Finset.univ : Finset (Fin n))) :
    sameToDiffPairs P P₀ = diffToSamePairs P₀ P := by
  ext e; induction e using Sym2.ind with | _ u v => simp [and_comm]

/-- Swapping `P₀` and `P` exchanges `diffToSamePairs` and `sameToDiffPairs`. -/
theorem diffToSamePairs_swap {n : ℕ} (P₀ P : Finpartition (Finset.univ : Finset (Fin n))) :
    diffToSamePairs P P₀ = sameToDiffPairs P₀ P := (sameToDiffPairs_swap P P₀).symm

/-- Disjointness of `sameToDiffPairs P₀ P` and `diffToSamePairs P₀ P`. -/
theorem disjoint_sameToDiffPairs_diffToSamePairs {n : ℕ}
    (P₀ P : Finpartition (Finset.univ : Finset (Fin n))) :
    Disjoint (sameToDiffPairs P₀ P) (diffToSamePairs P₀ P) := by
  rw [Finset.disjoint_left]; intro e he1 he2; induction e using Sym2.ind with | _ u v =>
  exact (mem_diffToSamePairs_iff.mp he2).2.1 (mem_sameToDiffPairs_iff.mp he1).2.1

/-- Canonical bijection between ordered vertex pairs `{(i, j) | i < j, P₀.part i = P₀.part j,
P.part i ≠ P.part j}` and `sameToDiffPairs P₀ P`. -/
noncomputable def orderedPairsSameToDiffEquiv {n : ℕ}
    (P₀ P : Finpartition (Finset.univ : Finset (Fin n))) :
    {ij : Fin n × Fin n // ij.1 < ij.2 ∧ P₀.part ij.1 = P₀.part ij.2 ∧
      P.part ij.1 ≠ P.part ij.2} ≃ sameToDiffPairs P₀ P where
  toFun ij := ⟨s(ij.1.1, ij.1.2), mem_sameToDiffPairs_iff.mpr ⟨ij.2.1.ne, ij.2.2⟩⟩
  invFun e :=
    let p := e.1.out
    if h : p.1 < p.2 then
      ⟨(p.1, p.2), by
        have he := e.2
        rw [← e.1.out_eq, mem_sameToDiffPairs_iff] at he
        exact ⟨h, he.2⟩⟩
    else
      ⟨(p.2, p.1), by
        have he := e.2
        rw [← e.1.out_eq, mem_sameToDiffPairs_iff] at he
        exact ⟨lt_of_le_of_ne (not_lt.mp h) he.1.symm, he.2.1.symm, he.2.2.symm⟩⟩
  left_inv ij := Subtype.ext <| by
    dsimp only
    set e : Sym2 (Fin n) := s(ij.1.1, ij.1.2)
    have hout : s(e.out.1, e.out.2) = s(ij.1.1, ij.1.2) := e.out_eq
    have hrel := Sym2.eq_iff.mp hout
    split_ifs with hlt
    · rcases hrel with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso; exact absurd hlt (not_lt.mpr (by rw [h1, h2]; exact ij.2.1.le))
    · rcases hrel with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exfalso; exact absurd (by rw [h1, h2]; exact ij.2.1) hlt
      · exact Prod.ext h2 h1
  right_inv e := Subtype.ext <| by
    dsimp only
    split_ifs
    · exact e.1.out_eq
    · rw [Sym2.eq_swap]; exact e.1.out_eq

/-- Canonical bijection between ordered vertex pairs `{(i, j) | i < j, P₀.part i ≠ P₀.part j,
P.part i = P.part j}` and `diffToSamePairs P₀ P`. -/
noncomputable def orderedPairsDiffToSameEquiv {n : ℕ}
    (P₀ P : Finpartition (Finset.univ : Finset (Fin n))) :
    {ij : Fin n × Fin n // ij.1 < ij.2 ∧ P₀.part ij.1 ≠ P₀.part ij.2 ∧
      P.part ij.1 = P.part ij.2} ≃ diffToSamePairs P₀ P :=
  (Equiv.subtypeEquivRight fun _ ↦
      ⟨fun h ↦ ⟨h.1, h.2.2, h.2.1⟩, fun h ↦ ⟨h.1, h.2.2, h.2.1⟩⟩).trans
    ((orderedPairsSameToDiffEquiv P P₀).trans
      { toFun := fun x ↦ ⟨x.1, by rw [← sameToDiffPairs_swap]; exact x.2⟩
        invFun := fun x ↦ ⟨x.1, by rw [sameToDiffPairs_swap]; exact x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl })

/-- Number of edges of `G` inside `sameToDiffPairs P₀ P` ($S_n$). -/
noncomputable def withinToBetweenCount {n : ℕ}
    (P₀ P : Finpartition (Finset.univ : Finset (Fin n))) (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact (G.edgeFinset ∩ sameToDiffPairs P₀ P).card

/-- Definitional unfolding of `withinToBetweenCount`. -/
theorem withinToBetweenCount_def {n : ℕ}
    (P₀ P : Finpartition (Finset.univ : Finset (Fin n))) (G : SimpleGraph (Fin n)) :
    withinToBetweenCount P₀ P G =
      (by classical exact (G.edgeFinset ∩ sameToDiffPairs P₀ P).card) := by rfl

/-- Number of edges of `G` inside `diffToSamePairs P₀ P` ($T_n$). -/
noncomputable def betweenToWithinCount {n : ℕ}
    (P₀ P : Finpartition (Finset.univ : Finset (Fin n))) (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact (G.edgeFinset ∩ diffToSamePairs P₀ P).card

/-- Definitional unfolding of `betweenToWithinCount`. -/
theorem betweenToWithinCount_def {n : ℕ}
    (P₀ P : Finpartition (Finset.univ : Finset (Fin n))) (G : SimpleGraph (Fin n)) :
    betweenToWithinCount P₀ P G =
      (by classical exact (G.edgeFinset ∩ diffToSamePairs P₀ P).card) := by rfl

private lemma sbmEdgeProb_eq_p_of_mem_sameToDiff {n : ℕ} (p q : unitInterval)
    {P₀ P : Finpartition (Finset.univ : Finset (Fin n))} {e : Sym2 (Fin n)}
    (he : e ∈ sameToDiffPairs P₀ P) :
    sbmEdgeProb p q P₀ e = p := by
  induction e using Sym2.ind with | _ u v =>
  simp only [sbmEdgeProb_mk, (mem_sameToDiffPairs_iff.mp he).2.1, ↓reduceIte]

private lemma sbmEdgeProb_eq_q_of_mem_sameToDiff {n : ℕ} (p q : unitInterval)
    {P₀ P : Finpartition (Finset.univ : Finset (Fin n))} {e : Sym2 (Fin n)}
    (he : e ∈ sameToDiffPairs P₀ P) :
    sbmEdgeProb p q P e = q := by
  induction e using Sym2.ind with | _ u v =>
  simp only [sbmEdgeProb_mk, (mem_sameToDiffPairs_iff.mp he).2.2, ↓reduceIte]

private lemma sbmEdgeProb_eq_q_of_mem_diffToSame {n : ℕ} (p q : unitInterval)
    {P₀ P : Finpartition (Finset.univ : Finset (Fin n))} {e : Sym2 (Fin n)}
    (he : e ∈ diffToSamePairs P₀ P) :
    sbmEdgeProb p q P₀ e = q := by
  induction e using Sym2.ind with | _ u v =>
  simp only [sbmEdgeProb_mk, (mem_diffToSamePairs_iff.mp he).2.1, ↓reduceIte]

private lemma sbmEdgeProb_eq_p_of_mem_diffToSame {n : ℕ} (p q : unitInterval)
    {P₀ P : Finpartition (Finset.univ : Finset (Fin n))} {e : Sym2 (Fin n)}
    (he : e ∈ diffToSamePairs P₀ P) :
    sbmEdgeProb p q P e = p := by
  induction e using Sym2.ind with | _ u v =>
  simp only [sbmEdgeProb_mk, (mem_diffToSamePairs_iff.mp he).2.2, ↓reduceIte]

private lemma sbmEdgeProb_eq_of_not_mem_union {n : ℕ} (p q : unitInterval)
    {P₀ P : Finpartition (Finset.univ : Finset (Fin n))} {e : Sym2 (Fin n)}
    (hnd : ¬ e.IsDiag) (h1 : e ∉ sameToDiffPairs P₀ P) (h2 : e ∉ diffToSamePairs P₀ P) :
    sbmEdgeProb p q P₀ e = sbmEdgeProb p q P e := by
  induction e using Sym2.ind with | _ u v =>
  have huv : u ≠ v := by rwa [Sym2.mk_isDiag_iff] at hnd
  rw [sbmEdgeProb_mk, sbmEdgeProb_mk]
  by_cases h0 : P₀.part u = P₀.part v
  · have hP : P.part u = P.part v := by
      by_contra hne
      exact h1 (mem_sameToDiffPairs_iff.mpr ⟨huv, h0, hne⟩)
    simp [h0, hP]
  · have hP : P.part u ≠ P.part v := by
      intro heq
      exact h2 (mem_diffToSamePairs_iff.mpr ⟨huv, h0, heq⟩)
    simp [h0, hP]

private lemma measurable_finite {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

/-- Joint product-binomial law of `(withinToBetweenCount P₀ P, betweenToWithinCount P₀ P)` under
the true graph distribution `sbmMeasure p q P₀`:
`(S_n, T_n) ~ Bin(|D_{1,n}|, p) × Bin(|D_{2,n}|, q)`. -/
theorem hasLaw_withinToBetween_prod_betweenToWithin {n : ℕ} (p q : unitInterval)
    (P₀ P : Finpartition (Finset.univ : Finset (Fin n))) :
    HasLaw (fun G : SimpleGraph (Fin n) ↦
        (withinToBetweenCount P₀ P G, betweenToWithinCount P₀ P G))
      ((ProbabilityTheory.binomial (sameToDiffPairs P₀ P).card p).prod
        (ProbabilityTheory.binomial (diffToSamePairs P₀ P).card q))
      (sbmMeasure p q P₀) := by
  classical
  have hmeas : Measurable (fun G : SimpleGraph (Fin n) ↦
      (withinToBetweenCount P₀ P G, betweenToWithinCount P₀ P G)) := measurable_finite _
  refine ⟨hmeas.aemeasurable, Measure.ext_of_singleton fun k ↦ ?_⟩
  rcases k with ⟨k₁, k₂⟩
  rw [Measure.map_apply hmeas (measurableSet_singleton (k₁, k₂))]
  have hprod : ((ProbabilityTheory.binomial (sameToDiffPairs P₀ P).card p).prod
      (ProbabilityTheory.binomial (diffToSamePairs P₀ P).card q)) {(k₁, k₂)} =
      (ProbabilityTheory.binomial (sameToDiffPairs P₀ P).card p) {k₁} *
        (ProbabilityTheory.binomial (diffToSamePairs P₀ P).card q) {k₂} := by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  rw [hprod, ProbabilityTheory.binomial_singleton, ProbabilityTheory.binomial_singleton]
  set D₁ := sameToDiffPairs P₀ P
  set D₂ := diffToSamePairs P₀ P
  have hdisj : Disjoint D₁ D₂ := disjoint_sameToDiffPairs_diffToSamePairs P₀ P
  let cyl : Finset (Sym2 (Fin n)) × Finset (Sym2 (Fin n)) → Set (SimpleGraph (Fin n)) :=
    fun E ↦ {G : SimpleGraph (Fin n) | (∀ e ∈ E.1 ∪ E.2, e ∈ G.edgeSet) ∧
      (∀ e ∈ (D₁ \ E.1) ∪ (D₂ \ E.2), e ∉ G.edgeSet)}
  have hpre : (fun G : SimpleGraph (Fin n) ↦
        (withinToBetweenCount P₀ P G, betweenToWithinCount P₀ P G)) ⁻¹' {(k₁, k₂)} =
      ⋃ E ∈ D₁.powersetCard k₁ ×ˢ D₂.powersetCard k₂, cyl E := by
    ext G
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, withinToBetweenCount_def,
      betweenToWithinCount_def, Set.mem_iUnion, Finset.mem_product, Finset.mem_powersetCard,
      Set.mem_ofPred_eq, cyl]
    constructor
    · rintro ⟨hc1, hc2⟩
      refine ⟨(G.edgeFinset ∩ D₁, G.edgeFinset ∩ D₂), ⟨⟨inter_subset_right, hc1⟩,
        ⟨inter_subset_right, hc2⟩⟩, ?_, ?_⟩
      · intro e he
        rcases Finset.mem_union.mp he with he1 | he2
        · exact G.mem_edgeFinset.mp (Finset.mem_inter.mp he1).1
        · exact G.mem_edgeFinset.mp (Finset.mem_inter.mp he2).1
      · intro e he hed
        rcases Finset.mem_union.mp he with he1 | he2
        · exact (Finset.mem_sdiff.mp he1).2
            (Finset.mem_inter.mpr ⟨G.mem_edgeFinset.mpr hed, (Finset.mem_sdiff.mp he1).1⟩)
        · exact (Finset.mem_sdiff.mp he2).2
            (Finset.mem_inter.mpr ⟨G.mem_edgeFinset.mpr hed, (Finset.mem_sdiff.mp he2).1⟩)
    · rintro ⟨⟨E₁, E₂⟩, ⟨⟨hE1, hc1⟩, ⟨hE2, hc2⟩⟩, hmem, hnot⟩
      have hEq1 : G.edgeFinset ∩ D₁ = E₁ := by
        ext e
        simp only [Finset.mem_inter, G.mem_edgeFinset]
        refine ⟨fun ⟨heG, heD⟩ ↦ by_contra fun hn ↦ hnot e
            (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨heD, hn⟩)) heG,
          fun he ↦ ⟨hmem e (Finset.mem_union_left _ he), hE1 he⟩⟩
      have hEq2 : G.edgeFinset ∩ D₂ = E₂ := by
        ext e
        simp only [Finset.mem_inter, G.mem_edgeFinset]
        refine ⟨fun ⟨heG, heD⟩ ↦ by_contra fun hn ↦ hnot e
            (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨heD, hn⟩)) heG,
          fun he ↦ ⟨hmem e (Finset.mem_union_right _ he), hE2 he⟩⟩
      exact ⟨hEq1 ▸ hc1, hEq2 ▸ hc2⟩
  have hpair : ((D₁.powersetCard k₁ ×ˢ D₂.powersetCard k₂ :
      Finset (Finset (Sym2 (Fin n)) × Finset (Sym2 (Fin n)))) :
      Set (Finset (Sym2 (Fin n)) × Finset (Sym2 (Fin n)))).PairwiseDisjoint cyl := by
    rintro ⟨E₁, E₂⟩ hE ⟨F₁, F₂⟩ hF hne
    dsimp only [Function.onFun]
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard,
      Finset.mem_powersetCard] at hE hF
    rw [Set.disjoint_left]
    intro G hG1 hG2
    apply hne
    have hE1_eq : E₁ = F₁ := by
      ext e
      constructor
      · intro he
        by_contra hn
        exact hG2.2 e (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hE.1.1 he, hn⟩))
          (hG1.1 e (Finset.mem_union_left _ he))
      · intro he
        by_contra hn
        exact hG1.2 e (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hF.1.1 he, hn⟩))
          (hG2.1 e (Finset.mem_union_left _ he))
    have hE2_eq : E₂ = F₂ := by
      ext e
      constructor
      · intro he
        by_contra hn
        exact hG2.2 e (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hE.2.1 he, hn⟩))
          (hG1.1 e (Finset.mem_union_right _ he))
      · intro he
        by_contra hn
        exact hG1.2 e (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hF.2.1 he, hn⟩))
          (hG2.1 e (Finset.mem_union_right _ he))
    exact Prod.ext hE1_eq hE2_eq
  rw [hpre, sbmMeasure_def, MeasureTheory.measure_biUnion_finset hpair
    fun _ _ ↦ (Set.toFinite _).measurableSet]
  have hterm : ∀ E ∈ D₁.powersetCard k₁ ×ˢ D₂.powersetCard k₂,
      SimpleGraph.inhomogeneousRandomMeasure (Fin n) (sbmEdgeProb p q P₀) (cyl E) =
        ENNReal.ofReal ((p : ℝ) ^ k₁ * (1 - (p : ℝ)) ^ (D₁.card - k₁)) *
          ENNReal.ofReal ((q : ℝ) ^ k₂ * (1 - (q : ℝ)) ^ (D₂.card - k₂)) := by
    rintro ⟨E₁, E₂⟩ hE
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hE
    obtain ⟨⟨hE1, hc1⟩, ⟨hE2, hc2⟩⟩ := hE
    have hndA : ∀ e ∈ E₁ ∪ E₂, ¬ e.IsDiag := by
      intro e he
      rcases Finset.mem_union.mp he with he1 | he2
      · exact not_isDiag_of_mem_sameToDiffPairs (hE1 he1)
      · exact not_isDiag_of_mem_diffToSamePairs (hE2 he2)
    have hndB : ∀ e ∈ (D₁ \ E₁) ∪ (D₂ \ E₂), ¬ e.IsDiag := by
      intro e he
      rcases Finset.mem_union.mp he with he1 | he2
      · exact not_isDiag_of_mem_sameToDiffPairs (Finset.mem_sdiff.mp he1).1
      · exact not_isDiag_of_mem_diffToSamePairs (Finset.mem_sdiff.mp he2).1
    have hdisjAB : Disjoint (E₁ ∪ E₂) ((D₁ \ E₁) ∪ (D₂ \ E₂)) := by
      rw [Finset.disjoint_left]
      intro e heA heB
      rcases Finset.mem_union.mp heA with h1 | h2 <;>
        rcases Finset.mem_union.mp heB with h3 | h4
      · exact (Finset.mem_sdiff.mp h3).2 h1
      · exact Finset.disjoint_left.mp hdisj (hE1 h1) (Finset.mem_sdiff.mp h4).1
      · exact Finset.disjoint_right.mp hdisj (hE2 h2) (Finset.mem_sdiff.mp h3).1
      · exact (Finset.mem_sdiff.mp h4).2 h2
    rw [SimpleGraph.inhomogeneousRandomMeasure_cylinder (sbmEdgeProb p q P₀) hndA hndB hdisjAB]
    have hdisjE : Disjoint E₁ E₂ := hdisj.mono hE1 hE2
    have hdisjD : Disjoint (D₁ \ E₁) (D₂ \ E₂) :=
      hdisj.mono Finset.sdiff_subset Finset.sdiff_subset
    have hp1 : ∏ e ∈ E₁ ∪ E₂, (sbmEdgeProb p q P₀ e : ℝ) = (p : ℝ) ^ k₁ * (q : ℝ) ^ k₂ := by
      rw [Finset.prod_union hdisjE]
      have hA1 : ∏ e ∈ E₁, (sbmEdgeProb p q P₀ e : ℝ) = (p : ℝ) ^ k₁ := by
        calc ∏ e ∈ E₁, (sbmEdgeProb p q P₀ e : ℝ) = ∏ _e ∈ E₁, (p : ℝ) :=
              Finset.prod_congr rfl fun e he ↦ by
                rw [sbmEdgeProb_eq_p_of_mem_sameToDiff p q (hE1 he)]
          _ = (p : ℝ) ^ k₁ := by rw [Finset.prod_const, hc1]
      have hA2 : ∏ e ∈ E₂, (sbmEdgeProb p q P₀ e : ℝ) = (q : ℝ) ^ k₂ := by
        calc ∏ e ∈ E₂, (sbmEdgeProb p q P₀ e : ℝ) = ∏ _e ∈ E₂, (q : ℝ) :=
              Finset.prod_congr rfl fun e he ↦ by
                rw [sbmEdgeProb_eq_q_of_mem_diffToSame p q (hE2 he)]
          _ = (q : ℝ) ^ k₂ := by rw [Finset.prod_const, hc2]
      rw [hA1, hA2]
    have hp2 : ∏ e ∈ (D₁ \ E₁) ∪ (D₂ \ E₂), (1 - (sbmEdgeProb p q P₀ e : ℝ)) =
        (1 - (p : ℝ)) ^ (D₁.card - k₁) * (1 - (q : ℝ)) ^ (D₂.card - k₂) := by
      rw [Finset.prod_union hdisjD]
      have hB1 : ∏ e ∈ D₁ \ E₁, (1 - (sbmEdgeProb p q P₀ e : ℝ)) =
          (1 - (p : ℝ)) ^ (D₁.card - k₁) := by
        calc ∏ e ∈ D₁ \ E₁, (1 - (sbmEdgeProb p q P₀ e : ℝ)) = ∏ _e ∈ D₁ \ E₁, (1 - (p : ℝ)) :=
              Finset.prod_congr rfl fun e he ↦ by
                rw [sbmEdgeProb_eq_p_of_mem_sameToDiff p q (Finset.mem_sdiff.mp he).1]
          _ = (1 - (p : ℝ)) ^ (D₁.card - k₁) := by
              rw [Finset.prod_const, Finset.card_sdiff, Finset.inter_eq_left.mpr hE1, hc1]
      have hB2 : ∏ e ∈ D₂ \ E₂, (1 - (sbmEdgeProb p q P₀ e : ℝ)) =
          (1 - (q : ℝ)) ^ (D₂.card - k₂) := by
        calc ∏ e ∈ D₂ \ E₂, (1 - (sbmEdgeProb p q P₀ e : ℝ)) = ∏ _e ∈ D₂ \ E₂, (1 - (q : ℝ)) :=
              Finset.prod_congr rfl fun e he ↦ by
                rw [sbmEdgeProb_eq_q_of_mem_diffToSame p q (Finset.mem_sdiff.mp he).1]
          _ = (1 - (q : ℝ)) ^ (D₂.card - k₂) := by
              rw [Finset.prod_const, Finset.card_sdiff, Finset.inter_eq_left.mpr hE2, hc2]
      rw [hB1, hB2]
    rw [hp1, hp2, show ((p : ℝ) ^ k₁ * (q : ℝ) ^ k₂) *
        ((1 - (p : ℝ)) ^ (D₁.card - k₁) * (1 - (q : ℝ)) ^ (D₂.card - k₂)) =
        ((p : ℝ) ^ k₁ * (1 - (p : ℝ)) ^ (D₁.card - k₁)) *
          ((q : ℝ) ^ k₂ * (1 - (q : ℝ)) ^ (D₂.card - k₂)) by ring,
      ENNReal.ofReal_mul (mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _))]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_product, Finset.card_powersetCard,
    Finset.card_powersetCard, nsmul_eq_mul, Nat.cast_mul,
    ← ENNReal.ofReal_natCast (D₁.card.choose k₁),
    ← ENNReal.ofReal_natCast (D₂.card.choose k₂)]
  have hc1 : (0 : ℝ) ≤ (D₁.card.choose k₁ : ℝ) := Nat.cast_nonneg _
  have hc2 : (0 : ℝ) ≤ (D₂.card.choose k₂ : ℝ) := Nat.cast_nonneg _
  rw [show ENNReal.ofReal (↑(D₁.card.choose k₁)) * ENNReal.ofReal (↑(D₂.card.choose k₂)) *
        (ENNReal.ofReal ((p : ℝ) ^ k₁ * (1 - (p : ℝ)) ^ (D₁.card - k₁)) *
          ENNReal.ofReal ((q : ℝ) ^ k₂ * (1 - (q : ℝ)) ^ (D₂.card - k₂))) =
      (ENNReal.ofReal (↑(D₁.card.choose k₁)) *
          ENNReal.ofReal ((p : ℝ) ^ k₁ * (1 - (p : ℝ)) ^ (D₁.card - k₁))) *
        (ENNReal.ofReal (↑(D₂.card.choose k₂)) *
          ENNReal.ofReal ((q : ℝ) ^ k₂ * (1 - (q : ℝ)) ^ (D₂.card - k₂))) by ring,
    ← ENNReal.ofReal_mul hc1, ← ENNReal.ofReal_mul hc2]
  congr 2 <;> ring

private lemma withinToBetweenCount_swap {n : ℕ}
    (P₀ P : Finpartition (Finset.univ : Finset (Fin n))) (G : SimpleGraph (Fin n)) :
    withinToBetweenCount P P₀ G = betweenToWithinCount P₀ P G := by
  classical
  simp only [withinToBetweenCount_def, betweenToWithinCount_def, sameToDiffPairs_swap]

private lemma betweenToWithinCount_swap {n : ℕ}
    (P₀ P : Finpartition (Finset.univ : Finset (Fin n))) (G : SimpleGraph (Fin n)) :
    betweenToWithinCount P P₀ G = withinToBetweenCount P₀ P G :=
  (withinToBetweenCount_swap P P₀ G).symm

/-- Joint product-binomial law of `(withinToBetweenCount P₀ P, betweenToWithinCount P₀ P)` under
the alternative graph distribution `sbmMeasure p q P`:
`(S_n, T_n) ~ Bin(|D_{1,n}|, q) × Bin(|D_{2,n}|, p)`. -/
theorem hasLaw_withinToBetween_prod_betweenToWithin_alt {n : ℕ} (p q : unitInterval)
    (P₀ P : Finpartition (Finset.univ : Finset (Fin n))) :
    HasLaw (fun G : SimpleGraph (Fin n) ↦
        (withinToBetweenCount P₀ P G, betweenToWithinCount P₀ P G))
      ((ProbabilityTheory.binomial (sameToDiffPairs P₀ P).card q).prod
        (ProbabilityTheory.binomial (diffToSamePairs P₀ P).card p))
      (sbmMeasure p q P) := by
  have hswap := hasLaw_withinToBetween_prod_betweenToWithin p q P P₀
  have hmeas_swap : Measurable (Prod.swap : ℕ × ℕ → ℕ × ℕ) := measurable_swap
  have hmeas_base : Measurable (fun G : SimpleGraph (Fin n) ↦
      (withinToBetweenCount P P₀ G, betweenToWithinCount P P₀ G)) := measurable_finite _
  have hcomp : HasLaw (Prod.swap ∘ fun G : SimpleGraph (Fin n) ↦
      (withinToBetweenCount P P₀ G, betweenToWithinCount P P₀ G))
      (((ProbabilityTheory.binomial (sameToDiffPairs P P₀).card p).prod
        (ProbabilityTheory.binomial (diffToSamePairs P P₀).card q)).map Prod.swap)
      (sbmMeasure p q P) :=
    ⟨(hmeas_swap.comp hmeas_base).aemeasurable, by
      rw [← Measure.map_map hmeas_swap hmeas_base, hswap.map_eq]⟩
  have hfun : (Prod.swap ∘ fun G : SimpleGraph (Fin n) ↦
      (withinToBetweenCount P P₀ G, betweenToWithinCount P P₀ G)) =
      fun G ↦ (withinToBetweenCount P₀ P G, betweenToWithinCount P₀ P G) := by
    ext G
    · simp only [Function.comp_apply, Prod.fst_swap, betweenToWithinCount_swap]
    · simp only [Function.comp_apply, Prod.snd_swap, withinToBetweenCount_swap]
  rwa [hfun, Measure.prod_swap, sameToDiffPairs_swap, diffToSamePairs_swap] at hcomp

/-- Exact likelihood-ratio factorization for $p, q \in (0, 1)$:
$\frac{p_\theta(G)}{p_{\theta_0}(G)} = \bigl(\frac{1-p}{p}\frac{q}{1-q}\bigr)^{S_n - T_n}
\bigl(\frac{1-q}{1-p}\bigr)^{|D_{1,n}| - |D_{2,n}|}$. -/
theorem sbmLikelihood_div_eq {n : ℕ} {p q : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (P₀ P : Finpartition (Finset.univ : Finset (Fin n))) (G : SimpleGraph (Fin n)) :
    sbmLikelihood p q P G / sbmLikelihood p q P₀ G =
      (((1 - (p : ℝ)) / (p : ℝ)) * ((q : ℝ) / (1 - (q : ℝ)))) ^
          ((withinToBetweenCount P₀ P G : ℤ) - (betweenToWithinCount P₀ P G : ℤ)) *
        ((1 - (q : ℝ)) / (1 - (p : ℝ))) ^
          (((sameToDiffPairs P₀ P).card : ℤ) - ((diffToSamePairs P₀ P).card : ℤ)) := by
  classical
  set D₁ := sameToDiffPairs P₀ P
  set D₂ := diffToSamePairs P₀ P
  set U := SimpleGraph.nonDiagSym2Finset (Fin n)
  set R := U \ (D₁ ∪ D₂)
  have hD₁U : D₁ ⊆ U := Finset.filter_subset _ _
  have hD₂U : D₂ ⊆ U := Finset.filter_subset _ _
  have hdisj12 : Disjoint D₁ D₂ := disjoint_sameToDiffPairs_diffToSamePairs P₀ P
  have hdisjR : Disjoint (D₁ ∪ D₂) R := disjoint_sdiff_self_right
  have hunion : (D₁ ∪ D₂) ∪ R = U := Finset.union_sdiff_of_subset (Finset.union_subset hD₁U hD₂U)
  let w : (Sym2 (Fin n) → unitInterval) → Sym2 (Fin n) → ℝ :=
    fun edgeProb e ↦ if e ∈ G.edgeSet then (edgeProb e : ℝ) else 1 - (edgeProb e : ℝ)
  have hw_pos : ∀ edgeProb e, (0 < (edgeProb e : ℝ)) → ((edgeProb e : ℝ) < 1) →
      0 < w edgeProb e := fun edgeProb e h0 h1 ↦ by
    dsimp [w]; split_ifs <;> linarith
  have hwR : ∀ e ∈ R, w (sbmEdgeProb p q P) e = w (sbmEdgeProb p q P₀) e := by
    intro e he
    have he' := Finset.mem_sdiff.mp he
    have hnd : ¬ e.IsDiag := SimpleGraph.mem_nonDiagSym2Finset_iff.mp he'.1
    have h1 : e ∉ D₁ := fun h ↦ he'.2 (Finset.mem_union_left _ h)
    have h2 : e ∉ D₂ := fun h ↦ he'.2 (Finset.mem_union_right _ h)
    dsimp [w]
    rw [sbmEdgeProb_eq_of_not_mem_union p q hnd h1 h2]
  have hR_pos : 0 < ∏ e ∈ R, w (sbmEdgeProb p q P₀) e := by
    refine Finset.prod_pos fun e _ ↦ hw_pos _ e ?_ ?_ <;>
      · induction e using Sym2.ind with | _ u v =>
        rw [sbmEdgeProb_mk]; split_ifs <;> assumption
  have hprod_split : ∀ p_assign, ∏ e ∈ U, w p_assign e =
      (∏ e ∈ D₁, w p_assign e) * (∏ e ∈ D₂, w p_assign e) * ∏ e ∈ R, w p_assign e := by
    intro p_assign
    rw [← hunion, Finset.prod_union hdisjR, Finset.prod_union hdisj12]
  rw [sbmLikelihood_def, sbmLikelihood_def, SimpleGraph.inhomogeneousWeight_def,
    SimpleGraph.inhomogeneousWeight_def]
  change (∏ e ∈ U, w (sbmEdgeProb p q P) e) / (∏ e ∈ U, w (sbmEdgeProb p q P₀) e) = _
  rw [hprod_split (sbmEdgeProb p q P), hprod_split (sbmEdgeProb p q P₀),
    Finset.prod_congr rfl hwR, mul_div_mul_right _ _ hR_pos.ne']
  have hD1_num : ∏ e ∈ D₁, w (sbmEdgeProb p q P) e =
      (q : ℝ) ^ withinToBetweenCount P₀ P G *
        (1 - (q : ℝ)) ^ (D₁.card - withinToBetweenCount P₀ P G) := by
    have hcongr : ∏ e ∈ D₁, w (sbmEdgeProb p q P) e =
        ∏ e ∈ D₁, if e ∈ G.edgeSet then (q : ℝ) else 1 - (q : ℝ) :=
      Finset.prod_congr rfl fun e he ↦ by
        dsimp [w]; rw [sbmEdgeProb_eq_q_of_mem_sameToDiff p q he]
    rw [hcongr, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hfilt1 : D₁.filter (· ∈ G.edgeSet) = G.edgeFinset ∩ D₁ := by
      ext e; simp [G.mem_edgeFinset, and_comm]
    have hfilt2 : D₁.filter (· ∉ G.edgeSet) = D₁ \ (G.edgeFinset ∩ D₁) := by
      ext e; simp [G.mem_edgeFinset]
    rw [hfilt1, hfilt2, Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right,
      withinToBetweenCount_def]
  have hD1_den : ∏ e ∈ D₁, w (sbmEdgeProb p q P₀) e =
      (p : ℝ) ^ withinToBetweenCount P₀ P G *
        (1 - (p : ℝ)) ^ (D₁.card - withinToBetweenCount P₀ P G) := by
    have hcongr : ∏ e ∈ D₁, w (sbmEdgeProb p q P₀) e =
        ∏ e ∈ D₁, if e ∈ G.edgeSet then (p : ℝ) else 1 - (p : ℝ) :=
      Finset.prod_congr rfl fun e he ↦ by
        dsimp [w]; rw [sbmEdgeProb_eq_p_of_mem_sameToDiff p q he]
    rw [hcongr, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hfilt1 : D₁.filter (· ∈ G.edgeSet) = G.edgeFinset ∩ D₁ := by
      ext e; simp [G.mem_edgeFinset, and_comm]
    have hfilt2 : D₁.filter (· ∉ G.edgeSet) = D₁ \ (G.edgeFinset ∩ D₁) := by
      ext e; simp [G.mem_edgeFinset]
    rw [hfilt1, hfilt2, Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right,
      withinToBetweenCount_def]
  have hD2_num : ∏ e ∈ D₂, w (sbmEdgeProb p q P) e =
      (p : ℝ) ^ betweenToWithinCount P₀ P G *
        (1 - (p : ℝ)) ^ (D₂.card - betweenToWithinCount P₀ P G) := by
    have hcongr : ∏ e ∈ D₂, w (sbmEdgeProb p q P) e =
        ∏ e ∈ D₂, if e ∈ G.edgeSet then (p : ℝ) else 1 - (p : ℝ) :=
      Finset.prod_congr rfl fun e he ↦ by
        dsimp [w]; rw [sbmEdgeProb_eq_p_of_mem_diffToSame p q he]
    rw [hcongr, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hfilt1 : D₂.filter (· ∈ G.edgeSet) = G.edgeFinset ∩ D₂ := by
      ext e; simp [G.mem_edgeFinset, and_comm]
    have hfilt2 : D₂.filter (· ∉ G.edgeSet) = D₂ \ (G.edgeFinset ∩ D₂) := by
      ext e; simp [G.mem_edgeFinset]
    rw [hfilt1, hfilt2, Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right,
      betweenToWithinCount_def]
  have hD2_den : ∏ e ∈ D₂, w (sbmEdgeProb p q P₀) e =
      (q : ℝ) ^ betweenToWithinCount P₀ P G *
        (1 - (q : ℝ)) ^ (D₂.card - betweenToWithinCount P₀ P G) := by
    have hcongr : ∏ e ∈ D₂, w (sbmEdgeProb p q P₀) e =
        ∏ e ∈ D₂, if e ∈ G.edgeSet then (q : ℝ) else 1 - (q : ℝ) :=
      Finset.prod_congr rfl fun e he ↦ by
        dsimp [w]; rw [sbmEdgeProb_eq_q_of_mem_diffToSame p q he]
    rw [hcongr, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hfilt1 : D₂.filter (· ∈ G.edgeSet) = G.edgeFinset ∩ D₂ := by
      ext e; simp [G.mem_edgeFinset, and_comm]
    have hfilt2 : D₂.filter (· ∉ G.edgeSet) = D₂ \ (G.edgeFinset ∩ D₂) := by
      ext e; simp [G.mem_edgeFinset]
    rw [hfilt1, hfilt2, Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right,
      betweenToWithinCount_def]
  rw [hD1_num, hD1_den, hD2_num, hD2_den]
  set s := withinToBetweenCount P₀ P G
  set t := betweenToWithinCount P₀ P G
  have hs : s ≤ D₁.card := Finset.card_le_card Finset.inter_subset_right
  have ht : t ≤ D₂.card := Finset.card_le_card Finset.inter_subset_right
  have hp1_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
  have hq1_pos : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
  have hz_d1 : ((q : ℝ) ^ s * (1 - (q : ℝ)) ^ (D₁.card - s)) /
      ((p : ℝ) ^ s * (1 - (p : ℝ)) ^ (D₁.card - s)) =
      (((1 - (p : ℝ)) / (p : ℝ)) * ((q : ℝ) / (1 - (q : ℝ)))) ^ (s : ℤ) *
        ((1 - (q : ℝ)) / (1 - (p : ℝ))) ^ (D₁.card : ℤ) := by
    have hds : D₁.card = s + (D₁.card - s) := by omega
    have hq_split : (1 - (q : ℝ)) ^ D₁.card =
        (1 - (q : ℝ)) ^ s * (1 - (q : ℝ)) ^ (D₁.card - s) := by rw [← pow_add, ← hds]
    have hp_split : (1 - (p : ℝ)) ^ D₁.card =
        (1 - (p : ℝ)) ^ s * (1 - (p : ℝ)) ^ (D₁.card - s) := by rw [← pow_add, ← hds]
    rw [zpow_natCast, zpow_natCast, mul_pow, div_pow, div_pow, div_pow, hq_split, hp_split]
    field_simp [hp0.ne', hp1_pos.ne', hq0.ne', hq1_pos.ne']
  have hz_d2 : ((p : ℝ) ^ t * (1 - (p : ℝ)) ^ (D₂.card - t)) /
      ((q : ℝ) ^ t * (1 - (q : ℝ)) ^ (D₂.card - t)) =
      (((1 - (p : ℝ)) / (p : ℝ)) * ((q : ℝ) / (1 - (q : ℝ)))) ^ (-(t : ℤ)) *
        ((1 - (q : ℝ)) / (1 - (p : ℝ))) ^ (-(D₂.card : ℤ)) := by
    have hdt : D₂.card = t + (D₂.card - t) := by omega
    have hq_split : (1 - (q : ℝ)) ^ D₂.card =
        (1 - (q : ℝ)) ^ t * (1 - (q : ℝ)) ^ (D₂.card - t) := by rw [← pow_add, ← hdt]
    have hp_split : (1 - (p : ℝ)) ^ D₂.card =
        (1 - (p : ℝ)) ^ t * (1 - (p : ℝ)) ^ (D₂.card - t) := by rw [← pow_add, ← hdt]
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, mul_pow, div_pow, div_pow, div_pow,
      hq_split, hp_split]
    field_simp [hp0.ne', hp1_pos.ne', hq0.ne', hq1_pos.ne']
  have hratio_ne : (((1 - (p : ℝ)) / (p : ℝ)) * ((q : ℝ) / (1 - (q : ℝ)))) ≠ 0 := by positivity
  have h1q1p_ne : (1 - (q : ℝ)) / (1 - (p : ℝ)) ≠ 0 := by positivity
  calc (((q : ℝ) ^ s * (1 - (q : ℝ)) ^ (D₁.card - s)) *
          ((p : ℝ) ^ t * (1 - (p : ℝ)) ^ (D₂.card - t))) /
        (((p : ℝ) ^ s * (1 - (p : ℝ)) ^ (D₁.card - s)) *
          ((q : ℝ) ^ t * (1 - (q : ℝ)) ^ (D₂.card - t)))
      = (((q : ℝ) ^ s * (1 - (q : ℝ)) ^ (D₁.card - s)) /
          ((p : ℝ) ^ s * (1 - (p : ℝ)) ^ (D₁.card - s))) *
        (((p : ℝ) ^ t * (1 - (p : ℝ)) ^ (D₂.card - t)) /
          ((q : ℝ) ^ t * (1 - (q : ℝ)) ^ (D₂.card - t))) := by ring
    _ = ((((1 - (p : ℝ)) / (p : ℝ)) * ((q : ℝ) / (1 - (q : ℝ)))) ^ (s : ℤ) *
          ((1 - (q : ℝ)) / (1 - (p : ℝ))) ^ (D₁.card : ℤ)) *
        ((((1 - (p : ℝ)) / (p : ℝ)) * ((q : ℝ) / (1 - (q : ℝ)))) ^ (-(t : ℤ)) *
          ((1 - (q : ℝ)) / (1 - (p : ℝ))) ^ (-(D₂.card : ℤ))) := by rw [hz_d1, hz_d2]
    _ = ((((1 - (p : ℝ)) / (p : ℝ)) * ((q : ℝ) / (1 - (q : ℝ)))) ^ (s : ℤ) *
          (((1 - (p : ℝ)) / (p : ℝ)) * ((q : ℝ) / (1 - (q : ℝ)))) ^ (-(t : ℤ))) *
        (((1 - (q : ℝ)) / (1 - (p : ℝ))) ^ (D₁.card : ℤ) *
          ((1 - (q : ℝ)) / (1 - (p : ℝ))) ^ (-(D₂.card : ℤ))) := by ring
    _ = (((1 - (p : ℝ)) / (p : ℝ)) * ((q : ℝ) / (1 - (q : ℝ)))) ^ ((s : ℤ) - (t : ℤ)) *
          ((1 - (q : ℝ)) / (1 - (p : ℝ))) ^ ((D₁.card : ℤ) - (D₂.card : ℤ)) := by
        rw [← zpow_add₀ hratio_ne, ← zpow_add₀ h1q1p_ne]; rfl

private noncomputable def graphEquivNonDiagPowerset (n : ℕ) :
    SimpleGraph (Fin n) ≃ (SimpleGraph.nonDiagSym2Finset (Fin n)).powerset where
  toFun G :=
    let _ := Classical.decPred (· ∈ G.edgeSet)
    ⟨G.edgeFinset, Finset.mem_powerset.mpr fun e he ↦ by
      simpa using G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he)⟩
  invFun E := SimpleGraph.fromEdgeSet (E.1 : Set (Sym2 (Fin n)))
  left_inv G := by classical simp
  right_inv E := Subtype.ext <| by
    classical
    ext e
    simp only [SimpleGraph.mem_edgeFinset]
    induction e using Sym2.ind with | _ u v =>
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
    refine ⟨fun h ↦ h.1, fun he ↦ ⟨he, ?_⟩⟩
    simpa using SimpleGraph.mem_nonDiagSym2Finset_iff.mp (Finset.mem_powerset.mp E.2 he)

private lemma sum_simpleGraph_prod_ite (n : ℕ) (a b : Sym2 (Fin n) → ℝ) :
    ∑ G : SimpleGraph (Fin n),
        (∏ e ∈ SimpleGraph.nonDiagSym2Finset (Fin n),
          @ite _ (e ∈ G.edgeSet) (Classical.propDecidable _) (a e) (b e)) =
      ∏ e ∈ SimpleGraph.nonDiagSym2Finset (Fin n), (a e + b e) := by
  classical
  rw [Finset.prod_add]
  refine (Fintype.sum_equiv (graphEquivNonDiagPowerset n) _
    (fun E : (SimpleGraph.nonDiagSym2Finset (Fin n)).powerset ↦
      (∏ e ∈ E.1, a e) * ∏ e ∈ SimpleGraph.nonDiagSym2Finset (Fin n) \ E.1, b e)
    fun G ↦ ?_).trans ?_
  · have hite : (∏ e ∈ SimpleGraph.nonDiagSym2Finset (Fin n),
          @ite _ (e ∈ G.edgeSet) (Classical.propDecidable _) (a e) (b e)) =
        ∏ e ∈ SimpleGraph.nonDiagSym2Finset (Fin n),
          if e ∈ G.edgeSet then a e else b e :=
      Finset.prod_congr rfl fun e _ ↦ by by_cases he : e ∈ G.edgeSet <;> simp [he]
    have hmem : ∀ e, e ∈ (graphEquivNonDiagPowerset n G).1 ↔ e ∈ G.edgeSet := fun e ↦ by
      dsimp [graphEquivNonDiagPowerset]
      simp [SimpleGraph.edgeFinset]
    have h1 : (SimpleGraph.nonDiagSym2Finset (Fin n)).filter (· ∈ G.edgeSet) =
        (graphEquivNonDiagPowerset n G).1 := by
      ext e
      simp only [Finset.mem_filter, SimpleGraph.mem_nonDiagSym2Finset_iff, hmem]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨G.not_isDiag_of_mem_edgeSet h, h⟩⟩
    have h2 : (SimpleGraph.nonDiagSym2Finset (Fin n)).filter (· ∉ G.edgeSet) =
        SimpleGraph.nonDiagSym2Finset (Fin n) \ (graphEquivNonDiagPowerset n G).1 := by
      ext e
      simp only [Finset.mem_filter, SimpleGraph.mem_nonDiagSym2Finset_iff, Finset.mem_sdiff, hmem]
    rw [hite, Finset.prod_ite, h1, h2]
  · exact Finset.sum_coe_sort ((SimpleGraph.nonDiagSym2Finset (Fin n)).powerset)
      (fun t ↦ (∏ e ∈ t, a e) * ∏ e ∈ SimpleGraph.nonDiagSym2Finset (Fin n) \ t, b e)

/-- Existence of a randomized test `φ` between `sbmMeasure p q P₀` and `sbmMeasure p q P` whose sum
of Type I and Type II error probabilities is bounded by
`bernoulliHellingerAffinity p q ^ ((sameToDiffPairs P₀ P).card + (diffToSamePairs P₀ P).card)`. -/
theorem exists_isRandomizedTest_sbm {n : ℕ} (p q : unitInterval)
    (P₀ P : Finpartition (Finset.univ : Finset (Fin n))) :
    ∃ φ : SimpleGraph (Fin n) → ℝ,
      IsRandomizedTest φ ∧
      testPower φ (sbmMeasure p q P₀) + testPower (fun G ↦ 1 - φ G) (sbmMeasure p q P) ≤
        bernoulliHellingerAffinity p q ^
          ((sameToDiffPairs P₀ P).card + (diffToSamePairs P₀ P).card) := by
  classical
  let φ : SimpleGraph (Fin n) → ℝ :=
    fun G ↦ if sbmLikelihood p q P₀ G < sbmLikelihood p q P G then 1 else 0
  refine ⟨φ, isRandomizedTest_iff.mpr
    ⟨measurable_finite φ, fun G ↦ by dsimp [φ]; split_ifs <;> norm_num⟩, ?_⟩
  rw [testPower_def, testPower_def, integral_sbmMeasure, integral_sbmMeasure,
    ← Finset.sum_add_distrib]
  have hpt : ∀ G : SimpleGraph (Fin n),
      sbmLikelihood p q P₀ G * φ G + sbmLikelihood p q P G * (1 - φ G) ≤
        √(sbmLikelihood p q P₀ G * sbmLikelihood p q P G) := by
    intro G
    have h0 : 0 ≤ sbmLikelihood p q P₀ G := sbmLikelihood_nonneg p q P₀ G
    have h1 : 0 ≤ sbmLikelihood p q P G := sbmLikelihood_nonneg p q P G
    dsimp [φ]
    split_ifs with hlt
    · have : sbmLikelihood p q P₀ G * 1 + sbmLikelihood p q P G * (1 - 1) =
          sbmLikelihood p q P₀ G := by ring
      rw [this]
      have hsq : sbmLikelihood p q P₀ G ^ 2 ≤ sbmLikelihood p q P₀ G * sbmLikelihood p q P G := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hlt.le h0
      exact (Real.sqrt_sq h0).symm.trans_le (Real.sqrt_le_sqrt hsq)
    · have hle : sbmLikelihood p q P G ≤ sbmLikelihood p q P₀ G := not_lt.mp hlt
      have : sbmLikelihood p q P₀ G * 0 + sbmLikelihood p q P G * (1 - 0) =
          sbmLikelihood p q P G := by ring
      rw [this]
      have hsq : sbmLikelihood p q P G ^ 2 ≤ sbmLikelihood p q P₀ G * sbmLikelihood p q P G := by
        rw [sq, mul_comm (sbmLikelihood p q P₀ G)]
        exact mul_le_mul_of_nonneg_left hle h1
      exact (Real.sqrt_sq h1).symm.trans_le (Real.sqrt_le_sqrt hsq)
  refine (Finset.sum_le_sum fun G _ ↦ hpt G).trans_eq ?_
  have hprod_sqrt : ∀ G : SimpleGraph (Fin n),
      √(sbmLikelihood p q P₀ G * sbmLikelihood p q P G) =
        ∏ e ∈ SimpleGraph.nonDiagSym2Finset (Fin n),
          @ite _ (e ∈ G.edgeSet) (Classical.propDecidable _)
            (√((sbmEdgeProb p q P₀ e : ℝ) * (sbmEdgeProb p q P e : ℝ)))
            (√((1 - (sbmEdgeProb p q P₀ e : ℝ)) * (1 - (sbmEdgeProb p q P e : ℝ)))) := by
    intro G
    rw [sbmLikelihood_def, sbmLikelihood_def, SimpleGraph.inhomogeneousWeight_def,
      SimpleGraph.inhomogeneousWeight_def, ← Finset.prod_mul_distrib]
    have hprod_nonneg : ∀ e ∈ SimpleGraph.nonDiagSym2Finset (Fin n),
        0 ≤ (if e ∈ G.edgeSet then (sbmEdgeProb p q P₀ e : ℝ) else 1 - (sbmEdgeProb p q P₀ e : ℝ)) *
          (if e ∈ G.edgeSet then (sbmEdgeProb p q P e : ℝ) else 1 - (sbmEdgeProb p q P e : ℝ)) := by
      intro e _
      split_ifs <;> refine mul_nonneg ?_ ?_ <;> first | exact (sbmEdgeProb _ _ _ _).2.1 |
        exact sub_nonneg.mpr (sbmEdgeProb _ _ _ _).2.2
    rw [Real.sqrt_prod _ hprod_nonneg]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    by_cases he : e ∈ G.edgeSet <;> simp [he]
  simp_rw [hprod_sqrt]
  rw [sum_simpleGraph_prod_ite]
  set D₁ := sameToDiffPairs P₀ P
  set D₂ := diffToSamePairs P₀ P
  set U := SimpleGraph.nonDiagSym2Finset (Fin n)
  have hdisj : Disjoint D₁ D₂ := disjoint_sameToDiffPairs_diffToSamePairs P₀ P
  have hsub : D₁ ∪ D₂ ⊆ U :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [← Finset.prod_subset hsub]
  · rw [Finset.prod_union hdisj]
    have hD1 : ∏ e ∈ D₁, (√((sbmEdgeProb p q P₀ e : ℝ) * (sbmEdgeProb p q P e : ℝ)) +
          √((1 - (sbmEdgeProb p q P₀ e : ℝ)) * (1 - (sbmEdgeProb p q P e : ℝ)))) =
        bernoulliHellingerAffinity p q ^ D₁.card := by
      calc ∏ e ∈ D₁, _ = ∏ _e ∈ D₁, bernoulliHellingerAffinity p q := by
            refine Finset.prod_congr rfl fun e he ↦ ?_
            rw [sbmEdgeProb_eq_p_of_mem_sameToDiff p q he,
              sbmEdgeProb_eq_q_of_mem_sameToDiff p q he, bernoulliHellingerAffinity_def]
        _ = bernoulliHellingerAffinity p q ^ D₁.card := Finset.prod_const _
    have hD2 : ∏ e ∈ D₂, (√((sbmEdgeProb p q P₀ e : ℝ) * (sbmEdgeProb p q P e : ℝ)) +
          √((1 - (sbmEdgeProb p q P₀ e : ℝ)) * (1 - (sbmEdgeProb p q P e : ℝ)))) =
        bernoulliHellingerAffinity p q ^ D₂.card := by
      calc ∏ e ∈ D₂, _ = ∏ _e ∈ D₂, bernoulliHellingerAffinity p q := by
            refine Finset.prod_congr rfl fun e he ↦ ?_
            rw [sbmEdgeProb_eq_q_of_mem_diffToSame p q he,
              sbmEdgeProb_eq_p_of_mem_diffToSame p q he,
              mul_comm (q : ℝ) (p : ℝ), mul_comm (1 - (q : ℝ)) (1 - (p : ℝ)),
              bernoulliHellingerAffinity_def]
        _ = bernoulliHellingerAffinity p q ^ D₂.card := Finset.prod_const _
    rw [hD1, hD2, pow_add]
  · intro e heU heD
    have h1 : e ∉ D₁ := fun h ↦ heD (Finset.mem_union_left _ h)
    have h2 : e ∉ D₂ := fun h ↦ heD (Finset.mem_union_right _ h)
    rw [sbmEdgeProb_eq_of_not_mem_union p q (SimpleGraph.mem_nonDiagSym2Finset_iff.mp heU) h1 h2,
      ← sq, ← sq, Real.sqrt_sq (sbmEdgeProb p q P e).2.1,
      Real.sqrt_sq (sub_nonneg.mpr (sbmEdgeProb p q P e).2.2), add_sub_cancel]

end Papers.arxiv_2005_01362
