module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Griffiths, Christoph Koch, Matheus
   Secco, "Deviation probabilities for arithmetic progressions and irregular discrete
   structures", arXiv:2012.09280, https://arxiv.org/abs/2012.09280, DOI:
   https://doi.org/10.1214/23-ejp1012. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Instances.Real.Lemmas
public import Papers.arxiv_2012_09280.HypergraphDefs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sidon Equation Hypergraph and Degree-Variance Asymptotics (`lem:var_sidon`)

Section 9.2 (`\label{sec:sidon}`, `\label{lem:var_sidon}`) of Griffiths–Koch–Secco
(`arXiv:2012.09280`):

1. **Sidon $4$-uniform hypergraph**: `sidonUniformHypergraph` on `Fin N` whose edges are
   $4$-element subsets $\{a, b, c, d\}$ with $a + b = c + d$, and its weighted embedding
   `sidonHypergraph`.
2. **Codegree bound**: `sidonHypergraph_maxSetDegree_three_le`
   ($\Delta_3(\mathcal{H}^S) \le 3$).
3. **Degree and variance asymptotics (`lem:var_sidon`)**: `degree_sidonHypergraph_approx`,
   `avgDegree_sidonHypergraph_tendsto` ($\bar{d}(\mathcal{H}^S) / N^2 \to 1/3$),
   `edgeWeightSum_sidonHypergraph_tendsto` ($e(\mathcal{H}^S) / N^3 \to 1/12$),
   `degreeVariance_sidonHypergraph_tendsto` ($\sigma^2(\mathcal{H}^S) / N^4 \to 1/720$), and
   `avgDegree_sq_add_variance_div_edgeWeightSum_sq_sidon_tendsto`.

## Main declarations

- `Papers.«arxiv-2012.09280».sidonUniformHypergraph`
- `Papers.«arxiv-2012.09280».mem_sidonUniformHypergraph_edges_iff`
- `Papers.«arxiv-2012.09280».mem_sidonUniformHypergraph_edges_eq_iff`
- `Papers.«arxiv-2012.09280».sidonHypergraph`
- `Papers.«arxiv-2012.09280».sidonHypergraph_def`
- `Papers.«arxiv-2012.09280».sidonHypergraph_maxSetDegree_three_le`
- `Papers.«arxiv-2012.09280».degree_sidonHypergraph_approx`
- `Papers.«arxiv-2012.09280».avgDegree_sidonHypergraph_tendsto`
- `Papers.«arxiv-2012.09280».edgeWeightSum_sidonHypergraph_tendsto`
- `Papers.«arxiv-2012.09280».degreeVariance_sidonHypergraph_tendsto`
- `Papers.«arxiv-2012.09280».avgDegree_sq_add_variance_div_edgeWeightSum_sq_sidon_tendsto`

## Source correspondence

`irreg.tex`:
- Sec. 9.2 (`\label{sec:sidon}`, `\label{lem:var_sidon}`, lines 1406–1462):
  `sidonUniformHypergraph`, `sidonHypergraph`, `sidonHypergraph_maxSetDegree_three_le`,
  `degree_sidonHypergraph_approx`, `avgDegree_sidonHypergraph_tendsto`,
  `edgeWeightSum_sidonHypergraph_tendsto`, `degreeVariance_sidonHypergraph_tendsto`,
  `avgDegree_sq_add_variance_div_edgeWeightSum_sq_sidon_tendsto`.

## Formalization notes

None for this module.
-/

public section

namespace Papers.arxiv_2012_09280

open Filter TauCeti
open scoped Finset Topology

/-! ### 1. The $4$-Uniform Sidon Hypergraph $\mathcal{H}^S$ -/

section SidonDef

/-- The $4$-uniform Sidon hypergraph $\mathcal{H}^S$ on `Fin N` whose edges are $4$-element
subsets $\{a, b, c, d\}$ with pairwise distinct vertices satisfying $a + b = c + d$. -/
noncomputable def sidonUniformHypergraph (N : ℕ) : UniformHypergraph 4 (Fin N) :=
  let _ := Classical.decPred fun e : Finset (Fin N) ↦
    ∃ a ∈ e, ∃ b ∈ e, ∃ c ∈ e, ∃ d ∈ e,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ a.1 + b.1 = c.1 + d.1
  ⟨((Finset.univ : Finset (Fin N)).powersetCard 4).filter fun e ↦
      ∃ a ∈ e, ∃ b ∈ e, ∃ c ∈ e, ∃ d ∈ e,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ a.1 + b.1 = c.1 + d.1,
    fun _ he ↦ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2⟩

theorem mem_sidonUniformHypergraph_edges_iff {N : ℕ} {e : Finset (Fin N)} :
    e ∈ (sidonUniformHypergraph N).edges ↔
      #e = 4 ∧ ∃ a ∈ e, ∃ b ∈ e, ∃ c ∈ e, ∃ d ∈ e,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ a.1 + b.1 = c.1 + d.1 := by
  dsimp only [sidonUniformHypergraph]
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]

private lemma card_four_of_pairwise_ne {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    #({a, b, c, d} : Finset α) = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]),
    Finset.card_insert_of_notMem (by simp [hcd]), Finset.card_singleton]

theorem mem_sidonUniformHypergraph_edges_eq_iff {N : ℕ} {e : Finset (Fin N)} :
    e ∈ (sidonUniformHypergraph N).edges ↔
      ∃ a b c d : Fin N,
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
          a.1 + b.1 = c.1 + d.1 ∧ e = {a, b, c, d} := by
  rw [mem_sidonUniformHypergraph_edges_iff]
  constructor
  · rintro ⟨hcard, a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd, hsum⟩
    refine ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hsum, ?_⟩
    have hsub : ({a, b, c, d} : Finset (Fin N)) ⊆ e := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    exact (Finset.eq_of_subset_of_card_le hsub
      (by rw [hcard, card_four_of_pairwise_ne hab hac had hbc hbd hcd])).symm
  · rintro ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hsum, rfl⟩
    exact ⟨card_four_of_pairwise_ne hab hac had hbc hbd hcd,
      a, by simp, b, by simp, c, by simp, d, by simp, hab, hac, had, hbc, hbd, hcd, hsum⟩

/-- Weighted $4$-uniform Sidon hypergraph $\mathcal{H}^S$ on `Fin N`. -/
noncomputable def sidonHypergraph (N : ℕ) : WeightedUniformHypergraph 4 (Fin N) :=
  WeightedUniformHypergraph.ofUniform (sidonUniformHypergraph N)

theorem sidonHypergraph_def (N : ℕ) :
    sidonHypergraph N = WeightedUniformHypergraph.ofUniform (sidonUniformHypergraph N) := by
  dsimp only [sidonHypergraph]

end SidonDef

/-! ### 2. Codegree Bound $\Delta_3(\mathcal{H}^S) \le 3$ -/

section CodegreeBound

/-- Every $3$-element subset of `Fin N` extends to at most $3$ Sidon $4$-tuples, so
$\Delta_3(\mathcal{H}^S) \le 3$. -/
theorem sidonHypergraph_maxSetDegree_three_le (N : ℕ) :
    (sidonHypergraph N).maxSetDegree 3 ≤ 3 := by
  classical
  refine ((sidonHypergraph N).maxSetDegree_le_iff (by norm_num)).mpr fun R hR ↦ ?_
  rw [sidonHypergraph_def, WeightedUniformHypergraph.ofUniform_setDegree]
  norm_cast
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hR
  let E := (sidonUniformHypergraph N).edges.filter ({x, y, z} ⊆ ·)
  let f : Fin 3 → Finset (Fin N) := fun i ↦
    match i with
    | ⟨0, _⟩ => if h : z.1 ≤ x.1 + y.1 ∧ x.1 + y.1 - z.1 < N then
                  insert ⟨x.1 + y.1 - z.1, h.2⟩ {x, y, z} else ∅
    | ⟨1, _⟩ => if h : y.1 ≤ x.1 + z.1 ∧ x.1 + z.1 - y.1 < N then
                  insert ⟨x.1 + z.1 - y.1, h.2⟩ {x, y, z} else ∅
    | ⟨2, _⟩ => if h : x.1 ≤ y.1 + z.1 ∧ y.1 + z.1 - x.1 < N then
                  insert ⟨y.1 + z.1 - x.1, h.2⟩ {x, y, z} else ∅
  have hsub : E ⊆ (Finset.univ : Finset (Fin 3)).image f := fun e he ↦ by
    obtain ⟨he_edges, hR_sub⟩ := Finset.mem_filter.mp he
    have he_card : #e = 4 := (sidonUniformHypergraph N).edge_card e he_edges
    have hR_card : #({x, y, z} : Finset (Fin N)) = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
        Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
    have hsdiff_card : #(e \ {x, y, z}) = 1 := by
      rw [Finset.card_sdiff_of_subset hR_sub, he_card, hR_card]
    obtain ⟨w, hw_sdiff⟩ := Finset.card_eq_one.mp hsdiff_card
    have hw_notR : w ∉ ({x, y, z} : Finset (Fin N)) := by
      have : w ∈ e \ {x, y, z} := by rw [hw_sdiff]; simp
      exact (Finset.mem_sdiff.mp this).2
    have he_eq : e = insert w {x, y, z} := by
      rw [← Finset.sdiff_union_of_subset hR_sub, hw_sdiff, Finset.singleton_union]
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hsum, habcd⟩ :=
      mem_sidonUniformHypergraph_edges_eq_iff.mp he_edges
    have hwx : w ≠ x := fun h ↦ hw_notR (by simp [h])
    have hwy : w ≠ y := fun h ↦ hw_notR (by simp [h])
    have hwz : w ≠ z := fun h ↦ hw_notR (by simp [h])
    have hpair : w.1 + z.1 = x.1 + y.1 ∨ w.1 + y.1 = x.1 + z.1 ∨ w.1 + x.1 = y.1 + z.1 := by
      have ha_mem : a ∈ ({w, x, y, z} : Finset (Fin N)) := by
        rw [← he_eq, habcd]; simp
      have hb_mem : b ∈ ({w, x, y, z} : Finset (Fin N)) := by
        rw [← he_eq, habcd]; simp
      have hc_mem : c ∈ ({w, x, y, z} : Finset (Fin N)) := by
        rw [← he_eq, habcd]; simp
      have hd_mem : d ∈ ({w, x, y, z} : Finset (Fin N)) := by
        rw [← he_eq, habcd]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem hc_mem hd_mem
      rcases ha_mem with rfl | rfl | rfl | rfl <;>
        rcases hb_mem with rfl | rfl | rfl | rfl <;>
        rcases hc_mem with rfl | rfl | rfl | rfl <;>
        rcases hd_mem with rfl | rfl | rfl | rfl <;>
        first | contradiction | omega
    refine Finset.mem_image.mpr ?_
    rcases hpair with h1 | h2 | h3
    · refine ⟨0, Finset.mem_univ _, ?_⟩
      have hcond : z.1 ≤ x.1 + y.1 ∧ x.1 + y.1 - z.1 < N := ⟨by omega, by have := w.isLt; omega⟩
      have hw_mk : (⟨x.1 + y.1 - z.1, hcond.2⟩ : Fin N) = w := Fin.ext (by dsimp; omega)
      simp only [f, dite_eq_left_iff.mpr fun h ↦ absurd hcond h, hw_mk, he_eq]
    · refine ⟨1, Finset.mem_univ _, ?_⟩
      have hcond : y.1 ≤ x.1 + z.1 ∧ x.1 + z.1 - y.1 < N := ⟨by omega, by have := w.isLt; omega⟩
      have hw_mk : (⟨x.1 + z.1 - y.1, hcond.2⟩ : Fin N) = w := Fin.ext (by dsimp; omega)
      simp only [f, dite_eq_left_iff.mpr fun h ↦ absurd hcond h, hw_mk, he_eq]
    · refine ⟨2, Finset.mem_univ _, ?_⟩
      have hcond : x.1 ≤ y.1 + z.1 ∧ y.1 + z.1 - x.1 < N := ⟨by omega, by have := w.isLt; omega⟩
      have hw_mk : (⟨y.1 + z.1 - x.1, hcond.2⟩ : Fin N) = w := Fin.ext (by dsimp; omega)
      simp only [f, dite_eq_left_iff.mpr fun h ↦ absurd hcond h, hw_mk, he_eq]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

end CodegreeBound

/-! ### 3. Exact Degree Formula and Pointwise Asymptotic -/

section DegreeApprox

private def sidonTriplesAll (N : ℕ) (a : Fin N) : Finset (Fin N × Fin N × Fin N) :=
  Finset.univ.filter fun t ↦ a.1 + t.1.1 = t.2.1.1 + t.2.2.1

private def sidonTriplesValid (N : ℕ) (a : Fin N) : Finset (Fin N × Fin N × Fin N) :=
  Finset.univ.filter fun t ↦
    a ≠ t.1 ∧ a ≠ t.2.1 ∧ a ≠ t.2.2 ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
      a.1 + t.1.1 = t.2.1.1 + t.2.2.1

private def sidonTriplesLt (N : ℕ) (a : Fin N) : Finset (Fin N × Fin N × Fin N) :=
  Finset.univ.filter fun t ↦
    a ≠ t.1 ∧ a ≠ t.2.1 ∧ a ≠ t.2.2 ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 < t.2.2 ∧
      a.1 + t.1.1 = t.2.1.1 + t.2.2.1

private lemma two_mul_card_sidonTriplesLt {N : ℕ} (a : Fin N) :
    2 * #(sidonTriplesLt N a) = #(sidonTriplesValid N a) := by
  let S_lt := (sidonTriplesValid N a).filter fun t ↦ t.2.1 < t.2.2
  let S_gt := (sidonTriplesValid N a).filter fun t ↦ ¬ t.2.1 < t.2.2
  have h1 : S_lt = sidonTriplesLt N a := by
    ext ⟨b, c, d⟩
    simp only [S_lt, sidonTriplesValid, sidonTriplesLt, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4, h5, _, hsum⟩, hlt⟩; exact ⟨h1, h2, h3, h4, h5, hlt, hsum⟩
    · rintro ⟨h1, h2, h3, h4, h5, hlt, hsum⟩; exact ⟨⟨h1, h2, h3, h4, h5, hlt.ne, hsum⟩, hlt⟩
  have h2 : #S_gt = #(sidonTriplesLt N a) := by
    refine Finset.card_bij (fun t _ ↦ (t.1, t.2.2, t.2.1)) (fun t ht ↦ ?_)
      (fun t₁ _ t₂ _ hEq ↦ ?_) (fun t ht ↦ ?_)
    · simp only [S_gt, sidonTriplesValid, sidonTriplesLt, Finset.mem_filter, Finset.mem_univ,
        true_and] at ht ⊢
      obtain ⟨⟨h1, h2, h3, h4, h5, h6, hsum⟩, hnot⟩ := ht
      exact ⟨h1, h3, h2, h5, h4, lt_of_le_of_ne (not_lt.mp hnot) h6.symm, by omega⟩
    · rcases t₁ with ⟨b₁, c₁, d₁⟩; rcases t₂ with ⟨b₂, c₂, d₂⟩
      simp only [Prod.mk.injEq] at hEq
      exact Prod.ext hEq.1 (Prod.ext hEq.2.2 hEq.2.1)
    · simp only [S_gt, sidonTriplesValid, sidonTriplesLt, Finset.mem_filter, Finset.mem_univ,
        true_and] at ht ⊢
      obtain ⟨h1, h2, h3, h4, h5, hlt, hsum⟩ := ht
      refine ⟨(t.1, t.2.2, t.2.1), ⟨⟨h1, h3, h2, h5, h4, hlt.ne', by dsimp; omega⟩,
        not_lt.mpr hlt.le⟩, rfl⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := sidonTriplesValid N a)
    (fun t ↦ t.2.1 < t.2.2)
  change #S_lt + #S_gt = #(sidonTriplesValid N a) at hsplit
  rw [h1, h2] at hsplit; omega

private lemma card_sidonEdges_containing_eq_card_lt {N : ℕ} (a : Fin N) :
    #((sidonUniformHypergraph N).edges.filter (a ∈ ·)) = #(sidonTriplesLt N a) := by
  symm
  refine Finset.card_bij (fun t _ ↦ ({a, t.1, t.2.1, t.2.2} : Finset (Fin N)))
    (fun t ht ↦ ?_) (fun t₁ ht₁ t₂ ht₂ hEq ↦ ?_) (fun e he ↦ ?_)
  · simp only [sidonTriplesLt, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    obtain ⟨h1, h2, h3, h4, h5, hlt, hsum⟩ := ht
    exact Finset.mem_filter.mpr
      ⟨mem_sidonUniformHypergraph_edges_eq_iff.mpr
        ⟨a, t.1, t.2.1, t.2.2, h1, h2, h3, h4, h5, hlt.ne, hsum, rfl⟩, by simp⟩
  · rcases t₁ with ⟨b₁, c₁, d₁⟩; rcases t₂ with ⟨b₂, c₂, d₂⟩
    simp only [sidonTriplesLt, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    obtain ⟨h1a, h1b, h1c, h1d, h1e, h1lt, h1sum⟩ := ht₁
    obtain ⟨h2a, h2b, h2c, h2d, h2e, h2lt, h2sum⟩ := ht₂
    have hb₂_mem : b₂ ∈ ({a, b₁, c₁, d₁} : Finset (Fin N)) := by rw [hEq]; simp
    have hc₂_mem : c₂ ∈ ({a, b₁, c₁, d₁} : Finset (Fin N)) := by rw [hEq]; simp
    have hd₂_mem : d₂ ∈ ({a, b₁, c₁, d₁} : Finset (Fin N)) := by rw [hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb₂_mem hc₂_mem hd₂_mem
    have hb_eq : b₁ = b₂ := by
      rcases hb₂_mem with rfl | rfl | rfl | rfl
      · exact absurd rfl h2a
      · rfl
      · exfalso
        rcases hc₂_mem with rfl | rfl | rfl | rfl <;>
          rcases hd₂_mem with rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl h2b | exact absurd rfl h2c | exact absurd rfl h2d |
            exact absurd rfl h2e | exact absurd rfl h2lt.ne |
            exact h1d (Fin.ext (by omega))
      · exfalso
        rcases hc₂_mem with rfl | rfl | rfl | rfl <;>
          rcases hd₂_mem with rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl h2b | exact absurd rfl h2c | exact absurd rfl h2d |
            exact absurd rfl h2e | exact absurd rfl h2lt.ne |
            exact h1e (Fin.ext (by omega))
    subst hb_eq
    have hcd : c₁ = c₂ ∧ d₁ = d₂ := by
      rcases hc₂_mem with rfl | rfl | rfl | rfl <;>
        rcases hd₂_mem with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl h2b | exact absurd rfl h2c | exact absurd rfl h2d |
          exact absurd rfl h2e | exact absurd rfl h2lt.ne | exact ⟨rfl, rfl⟩ |
          exact absurd (lt_trans h1lt h2lt) (lt_irrefl _)
    exact Prod.ext rfl (Prod.ext hcd.1 hcd.2)
  · obtain ⟨he_edges, ha_mem⟩ := Finset.mem_filter.mp he
    obtain ⟨w₁, w₂, w₃, w₄, h12, h13, h14, h23, h24, h34, hsum, rfl⟩ :=
      mem_sidonUniformHypergraph_edges_eq_iff.mp he_edges
    have hreord : ∃ b c d : Fin N, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        a.1 + b.1 = c.1 + d.1 ∧ ({w₁, w₂, w₃, w₄} : Finset (Fin N)) = {a, b, c, d} := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem
      rcases ha_mem with rfl | rfl | rfl | rfl
      · exact ⟨w₂, w₃, w₄, h12, h13, h14, h23, h24, h34, hsum, rfl⟩
      · exact ⟨w₁, w₃, w₄, h12.symm, h23, h24, h13, h14, h34, by omega, by ext z; simp; tauto⟩
      · exact ⟨w₄, w₁, w₂, h34, h13.symm, h23.symm, h14.symm, h24.symm, h12, by omega,
          by ext z; simp; tauto⟩
      · exact ⟨w₃, w₁, w₂, h34.symm, h14.symm, h24.symm, h13.symm, h23.symm, h12, by omega,
          by ext z; simp; tauto⟩
    obtain ⟨b, c, d, hab, hac, had, hbc, hbd, hcd, hsum', heq⟩ := hreord
    rcases lt_or_gt_of_ne hcd with hlt | hgt
    · refine ⟨(b, c, d), ?_, heq.symm⟩
      simp only [sidonTriplesLt, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hab, hac, had, hbc, hbd, hlt, hsum'⟩
    · refine ⟨(b, d, c), ?_, ?_⟩
      · simp only [sidonTriplesLt, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hab, had, hac, hbd, hbc, hgt, by omega⟩
      · rw [heq]; ext z; simp; tauto

private lemma two_mul_degree_sidonHypergraph {N : ℕ} (a : Fin N) :
    2 * (sidonHypergraph N).degree a = (#(sidonTriplesValid N a) : ℝ) := by
  classical
  rw [sidonHypergraph_def, WeightedUniformHypergraph.degree_def,
    WeightedUniformHypergraph.ofUniform_setDegree]
  have hfilt : (sidonUniformHypergraph N).edges.filter ({a} ⊆ ·) =
      (sidonUniformHypergraph N).edges.filter (a ∈ ·) := by ext e; simp
  rw [hfilt, card_sidonEdges_containing_eq_card_lt, ← two_mul_card_sidonTriplesLt]
  push_cast; rfl

private lemma card_sidonTriplesAll_sub_valid_le {N : ℕ} (a : Fin N) :
    #(sidonTriplesAll N a \ sidonTriplesValid N a) ≤ 6 * N := by
  let S := sidonTriplesAll N a
  let B₁ := S.filter fun t ↦ a = t.1
  let B₂ := S.filter fun t ↦ a = t.2.1
  let B₃ := S.filter fun t ↦ a = t.2.2
  let B₄ := S.filter fun t ↦ t.1 = t.2.1
  let B₅ := S.filter fun t ↦ t.1 = t.2.2
  let B₆ := S.filter fun t ↦ t.2.1 = t.2.2
  have hsub : S \ sidonTriplesValid N a ⊆ B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆ := fun t ht ↦ by
    obtain ⟨htS, htV⟩ := Finset.mem_sdiff.mp ht
    have hsum : a.1 + t.1.1 = t.2.1.1 + t.2.2.1 := (Finset.mem_filter.mp htS).2
    simp only [sidonTriplesValid, Finset.mem_filter, Finset.mem_univ, true_and] at htV
    simp only [B₁, B₂, B₃, B₄, B₅, B₆, Finset.mem_union, Finset.mem_filter]
    by_contra hnot
    push Not at hnot
    exact htV ⟨hnot.1.1.1.1.1 htS, hnot.1.1.1.1.2 htS, hnot.1.1.1.2 htS,
      hnot.1.1.2 htS, hnot.1.2 htS, hnot.2 htS, hsum⟩
  have hcard_le : ∀ (P : Fin N × Fin N × Fin N → Prop) [DecidablePred P]
      (π : Fin N × Fin N × Fin N → Fin N),
      (∀ t₁ ∈ S.filter P, ∀ t₂ ∈ S.filter P, π t₁ = π t₂ → t₁ = t₂) →
      #(S.filter P) ≤ N := fun P _ π hinj ↦ by
    have := Finset.card_le_card_of_injOn π (fun _ _ ↦ Finset.mem_univ _) hinj
    simpa using this
  have hB₁ : #B₁ ≤ N := hcard_le _ (fun t ↦ t.2.1) fun t₁ ht₁ t₂ ht₂ hEq ↦ by
    obtain ⟨hs1, he1⟩ := Finset.mem_filter.mp ht₁
    obtain ⟨hs2, he2⟩ := Finset.mem_filter.mp ht₂
    have hsum1 := (Finset.mem_filter.mp hs1).2
    have hsum2 := (Finset.mem_filter.mp hs2).2
    have hd : t₁.2.2 = t₂.2.2 := Fin.ext (by
      rw [← he1] at hsum1; rw [← he2] at hsum2; rw [hEq] at hsum1; omega)
    exact Prod.ext (by rw [← he1, ← he2]) (Prod.ext hEq hd)
  have hB₂ : #B₂ ≤ N := hcard_le _ (fun t ↦ t.1) fun t₁ ht₁ t₂ ht₂ hEq ↦ by
    obtain ⟨hs1, he1⟩ := Finset.mem_filter.mp ht₁
    obtain ⟨hs2, he2⟩ := Finset.mem_filter.mp ht₂
    have hsum1 := (Finset.mem_filter.mp hs1).2
    have hsum2 := (Finset.mem_filter.mp hs2).2
    have hd : t₁.2.2 = t₂.2.2 := Fin.ext (by
      rw [← he1] at hsum1; rw [← he2] at hsum2; rw [hEq] at hsum1; omega)
    exact Prod.ext hEq (Prod.ext (by rw [← he1, ← he2]) hd)
  have hB₃ : #B₃ ≤ N := hcard_le _ (fun t ↦ t.1) fun t₁ ht₁ t₂ ht₂ hEq ↦ by
    obtain ⟨hs1, he1⟩ := Finset.mem_filter.mp ht₁
    obtain ⟨hs2, he2⟩ := Finset.mem_filter.mp ht₂
    have hsum1 := (Finset.mem_filter.mp hs1).2
    have hsum2 := (Finset.mem_filter.mp hs2).2
    have hc : t₁.2.1 = t₂.2.1 := Fin.ext (by
      rw [← he1] at hsum1; rw [← he2] at hsum2; rw [hEq] at hsum1; omega)
    exact Prod.ext hEq (Prod.ext hc (by rw [← he1, ← he2]))
  have hB₄ : #B₄ ≤ N := hcard_le _ (fun t ↦ t.1) fun t₁ ht₁ t₂ ht₂ hEq ↦ by
    obtain ⟨hs1, he1⟩ := Finset.mem_filter.mp ht₁
    obtain ⟨hs2, he2⟩ := Finset.mem_filter.mp ht₂
    have hsum1 := (Finset.mem_filter.mp hs1).2
    have hsum2 := (Finset.mem_filter.mp hs2).2
    have hd : t₁.2.2 = t₂.2.2 := Fin.ext (by rw [← he1] at hsum1; rw [← he2] at hsum2; omega)
    exact Prod.ext hEq (Prod.ext (by rw [← he1, ← he2, hEq]) hd)
  have hB₅ : #B₅ ≤ N := hcard_le _ (fun t ↦ t.1) fun t₁ ht₁ t₂ ht₂ hEq ↦ by
    obtain ⟨hs1, he1⟩ := Finset.mem_filter.mp ht₁
    obtain ⟨hs2, he2⟩ := Finset.mem_filter.mp ht₂
    have hsum1 := (Finset.mem_filter.mp hs1).2
    have hsum2 := (Finset.mem_filter.mp hs2).2
    have hc : t₁.2.1 = t₂.2.1 := Fin.ext (by rw [← he1] at hsum1; rw [← he2] at hsum2; omega)
    exact Prod.ext hEq (Prod.ext hc (by rw [← he1, ← he2, hEq]))
  have hB₆ : #B₆ ≤ N := hcard_le _ (fun t ↦ t.2.1) fun t₁ ht₁ t₂ ht₂ hEq ↦ by
    obtain ⟨hs1, he1⟩ := Finset.mem_filter.mp ht₁
    obtain ⟨hs2, he2⟩ := Finset.mem_filter.mp ht₂
    have hsum1 := (Finset.mem_filter.mp hs1).2
    have hsum2 := (Finset.mem_filter.mp hs2).2
    have hb : t₁.1 = t₂.1 := Fin.ext (by
      rw [← he1] at hsum1; rw [← he2] at hsum2; rw [hEq] at hsum1; omega)
    exact Prod.ext hb (Prod.ext hEq (by rw [← he1, ← he2, hEq]))
  have hu : #(sidonTriplesAll N a \ sidonTriplesValid N a) ≤ #(B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ ∪ B₆) :=
    Finset.card_le_card hsub
  have hu1 := Finset.card_union_le (B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅) B₆
  have hu2 := Finset.card_union_le (B₁ ∪ B₂ ∪ B₃ ∪ B₄) B₅
  have hu3 := Finset.card_union_le (B₁ ∪ B₂ ∪ B₃) B₄
  have hu4 := Finset.card_union_le (B₁ ∪ B₂) B₃
  have hu5 := Finset.card_union_le B₁ B₂
  omega

private lemma card_pairs_sum_eq (N s : ℕ) (hs : s < 2 * N) :
    #((Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦ p.1.1 + p.2.1 = s) =
      if s < N then s + 1 else 2 * N - 1 - s := by
  split_ifs with hlt
  · have hbij : #((Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦ p.1.1 + p.2.1 = s) =
        #(Finset.range (s + 1)) := by
      refine Finset.card_bij (fun p _ ↦ p.1.1) (fun p hp ↦ ?_)
        (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_) (fun k hk ↦ ?_)
      · have := (Finset.mem_filter.mp hp).2; exact Finset.mem_range.mpr (by omega)
      · have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext (Fin.ext hEq) (Fin.ext (by omega))
      · have hk' : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        exact ⟨(⟨k, by omega⟩, ⟨s - k, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
    rw [hbij, Finset.card_range]
  · have hbij : #((Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦ p.1.1 + p.2.1 = s) =
        #(Finset.Ico (s + 1 - N) N) := by
      refine Finset.card_bij (fun p _ ↦ p.1.1) (fun p hp ↦ ?_)
        (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_) (fun k hk ↦ ?_)
      · have hsum := (Finset.mem_filter.mp hp).2
        have h2 := p.2.isLt
        exact Finset.mem_Ico.mpr ⟨by omega, p.1.isLt⟩
      · have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext (Fin.ext hEq) (Fin.ext (by omega))
      · obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
        exact ⟨(⟨k, hk2⟩, ⟨s - k, by omega⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
    rw [hbij, Nat.card_Ico]; omega

private lemma sum_range_nat_real (n : ℕ) :
    2 * ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma sum_range_sq_real (n : ℕ) :
    6 * ∑ i ∈ Finset.range n, (i : ℝ) ^ 2 = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma sum_range_cube_real (n : ℕ) :
    4 * ∑ i ∈ Finset.range n, (i : ℝ) ^ 3 = (n : ℝ) ^ 2 * ((n : ℝ) - 1) ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma sum_range_pow_four_real (n : ℕ) :
    30 * ∑ i ∈ Finset.range n, (i : ℝ) ^ 4 =
      (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) * (3 * (n : ℝ) ^ 2 - 3 * (n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma two_mul_card_sidonTriplesAll {N : ℕ} (a : Fin N) :
    2 * (#(sidonTriplesAll N a) : ℝ) =
      (N : ℝ) ^ 2 + 2 * (a.1 : ℝ) * ((N : ℝ) - a.1) + (N : ℝ) - 2 * a.1 := by
  have haN : a.1 < N := a.isLt
  have hfib : #(sidonTriplesAll N a) =
      ∑ b : Fin N, #((Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦
        p.1.1 + p.2.1 = a.1 + b.1) := by
    have hbij : #(sidonTriplesAll N a) =
        #((Finset.univ : Finset (Fin N)).sigma fun b ↦
          (Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦ p.1.1 + p.2.1 = a.1 + b.1) := by
      refine Finset.card_bij (fun t _ ↦ ⟨t.1, t.2⟩) (fun t ht ↦ ?_)
        (fun t₁ _ t₂ _ hEq ↦ ?_) (fun s hs ↦ ?_)
      · have hsum := (Finset.mem_filter.mp ht).2
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum.symm⟩⟩
      · rcases t₁ with ⟨b₁, p₁⟩; rcases t₂ with ⟨b₂, p₂⟩
        have hb : b₁ = b₂ := by simpa using congrArg Sigma.fst hEq
        subst hb
        exact Prod.ext rfl (eq_of_heq (by simpa using congrArg Sigma.snd hEq))
      · have hsum := (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2
        exact ⟨(s.1, s.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum.symm⟩, rfl⟩
    rw [hbij, Finset.card_sigma]
  have hsum_eq : (#(sidonTriplesAll N a) : ℝ) =
      ∑ b ∈ Finset.range N,
        (if a.1 + b < N then ((a.1 + b + 1 : ℕ) : ℝ)
         else ((2 * N - 1 - (a.1 + b) : ℕ) : ℝ)) := by
    rw [hfib, Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun b ↦
      (#((Finset.univ : Finset (Fin N × Fin N)).filter fun p ↦ p.1.1 + p.2.1 = a.1 + b) : ℝ))]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hbN : b < N := Finset.mem_range.mp hb
    rw [card_pairs_sum_eq N (a.1 + b) (by omega)]
    split_ifs <;> rfl
  rw [hsum_eq]
  set m := N - a.1
  have hmN : m ≤ N := Nat.sub_le N a.1
  have hsplit : Finset.range N = Finset.range m ∪ Finset.Ico m N := by
    ext b; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range m) (Finset.Ico m N) := by
    rw [Finset.disjoint_left]; intro b h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj, mul_add]
  have hpart1 : 2 * ∑ b ∈ Finset.range m,
      (if a.1 + b < N then ((a.1 + b + 1 : ℕ) : ℝ) else ((2 * N - 1 - (a.1 + b) : ℕ) : ℝ)) =
      2 * (m : ℝ) * ((a.1 : ℝ) + 1) + (m : ℝ) * ((m : ℝ) - 1) := by
    have hcongr : ∑ b ∈ Finset.range m,
        (if a.1 + b < N then ((a.1 + b + 1 : ℕ) : ℝ) else ((2 * N - 1 - (a.1 + b) : ℕ) : ℝ)) =
        ∑ b ∈ Finset.range m, ((a.1 : ℝ) + 1 + (b : ℝ)) := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hbm : b < m := Finset.mem_range.mp hb
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]; push_cast; ring
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_add, sum_range_nat_real]; ring
  have hpart2 : 2 * ∑ b ∈ Finset.Ico m N,
      (if a.1 + b < N then ((a.1 + b + 1 : ℕ) : ℝ) else ((2 * N - 1 - (a.1 + b) : ℕ) : ℝ)) =
      2 * (a.1 : ℝ) * (m : ℝ) + (a.1 : ℝ) * ((a.1 : ℝ) - 1) := by
    have hbij : ∑ b ∈ Finset.Ico m N,
        (if a.1 + b < N then ((a.1 + b + 1 : ℕ) : ℝ) else ((2 * N - 1 - (a.1 + b) : ℕ) : ℝ)) =
        ∑ j ∈ Finset.range a.1, ((m : ℝ) + (j : ℝ)) := by
      refine Finset.sum_nbij (fun b ↦ N - 1 - b)
        (fun b hb ↦ by
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hb
          exact Finset.mem_range.mpr (by omega))
        (fun b₁ hb₁ b₂ hb₂ hEq ↦ by
          obtain ⟨_, h1⟩ := Finset.mem_Ico.mp hb₁
          obtain ⟨_, h2⟩ := Finset.mem_Ico.mp hb₂
          dsimp at hEq; omega)
        (fun j hj ↦ by
          have hja : j < a.1 := Finset.mem_range.mp hj
          exact ⟨N - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by dsimp; omega⟩)
        (fun b hb ↦ by
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hb
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
          have heq : 2 * N - 1 - (a.1 + b) = m + (N - 1 - b) := by omega
          rw [heq]; push_cast; rfl)
    rw [hbij, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_add, sum_range_nat_real]; ring
  rw [hpart1, hpart2]
  have hm_cast : (m : ℝ) = (N : ℝ) - a.1 := Nat.cast_sub haN.le
  rw [hm_cast]; ring

/-- Pointwise degree asymptotic for the Sidon hypergraph (`irreg.tex:1422–1431`):
$d_{\mathcal{H}^S}(a) = N^2 / 4 + a (N - a) / 2 + O(N)$, with explicit error bound $4 N$. -/
theorem degree_sidonHypergraph_approx (N : ℕ) (a : Fin N) :
    |(sidonHypergraph N).degree a - ((N : ℝ) ^ 2 / 4 + (a.1 : ℝ) * ((N : ℝ) - a.1) / 2)| ≤
      4 * (N : ℝ) := by
  have haN : a.1 < N := a.isLt
  have hsub : sidonTriplesValid N a ⊆ sidonTriplesAll N a := fun t ht ↦ by
    simp only [sidonTriplesValid, sidonTriplesAll, Finset.mem_filter, Finset.mem_univ,
      true_and] at ht ⊢
    exact ht.2.2.2.2.2.2
  have hdiff_nat : #(sidonTriplesAll N a) =
      #(sidonTriplesValid N a) + #(sidonTriplesAll N a \ sidonTriplesValid N a) := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card hsub]
  have hdiff_real : (#(sidonTriplesAll N a) : ℝ) - #(sidonTriplesValid N a) =
      (#(sidonTriplesAll N a \ sidonTriplesValid N a) : ℝ) := by
    have : (#(sidonTriplesAll N a) : ℝ) =
        #(sidonTriplesValid N a) + #(sidonTriplesAll N a \ sidonTriplesValid N a) := by
      exact_mod_cast hdiff_nat
    linarith
  have hdeg := two_mul_degree_sidonHypergraph a
  have hall := two_mul_card_sidonTriplesAll a
  have herr : (#(sidonTriplesAll N a \ sidonTriplesValid N a) : ℝ) ≤ 6 * N := by
    exact_mod_cast card_sidonTriplesAll_sub_valid_le a
  have hnonneg : (0 : ℝ) ≤ #(sidonTriplesAll N a \ sidonTriplesValid N a) := Nat.cast_nonneg _
  have ha_nonneg : (0 : ℝ) ≤ a.1 := Nat.cast_nonneg _
  have ha_le : (a.1 : ℝ) ≤ N := Nat.cast_le.mpr haN.le
  have hrew : (sidonHypergraph N).degree a -
      ((N : ℝ) ^ 2 / 4 + (a.1 : ℝ) * ((N : ℝ) - a.1) / 2) =
      ((N : ℝ) - 2 * a.1) / 4 - (#(sidonTriplesAll N a \ sidonTriplesValid N a) : ℝ) / 2 := by
    linarith
  rw [hrew, abs_le]
  constructor <;> linarith

end DegreeApprox

/-! ### 4. Average Degree, Edge Count, and Variance Asymptotics (`lem:var_sidon`) -/

section SidonAsymptotics

private lemma sum_fin_mul_sub (N : ℕ) :
    ∑ a : Fin N, (a.1 : ℝ) * ((N : ℝ) - a.1) = ((N : ℝ) ^ 3 - N) / 6 := by
  rw [Fin.sum_univ_eq_sum_range (fun a : ℕ ↦ (a : ℝ) * ((N : ℝ) - a)) N]
  have hexp : ∀ a : ℕ, (a : ℝ) * ((N : ℝ) - a) = (N : ℝ) * a - (a : ℝ) ^ 2 := fun _ ↦ by ring
  simp_rw [hexp, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 := sum_range_nat_real N
  have h2 := sum_range_sq_real N
  have h1' : ∑ i ∈ Finset.range N, (i : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by linarith
  have h2' : ∑ i ∈ Finset.range N, (i : ℝ) ^ 2 =
      (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) / 6 := by linarith
  rw [h1', h2']; ring

private lemma sum_fin_mul_sub_sq (N : ℕ) :
    ∑ a : Fin N, ((a.1 : ℝ) * ((N : ℝ) - a.1)) ^ 2 = ((N : ℝ) ^ 5 - N) / 30 := by
  rw [Fin.sum_univ_eq_sum_range (fun a : ℕ ↦ ((a : ℝ) * ((N : ℝ) - a)) ^ 2) N]
  have hexp : ∀ a : ℕ, ((a : ℝ) * ((N : ℝ) - a)) ^ 2 =
      (N : ℝ) ^ 2 * (a : ℝ) ^ 2 - 2 * (N : ℝ) * (a : ℝ) ^ 3 + (a : ℝ) ^ 4 := fun _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h2 := sum_range_sq_real N
  have h3 := sum_range_cube_real N
  have h4 := sum_range_pow_four_real N
  have h2' : ∑ i ∈ Finset.range N, (i : ℝ) ^ 2 =
      (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) / 6 := by linarith
  have h3' : ∑ i ∈ Finset.range N, (i : ℝ) ^ 3 =
      (N : ℝ) ^ 2 * ((N : ℝ) - 1) ^ 2 / 4 := by linarith
  have h4' : ∑ i ∈ Finset.range N, (i : ℝ) ^ 4 =
      (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) * (3 * (N : ℝ) ^ 2 - 3 * (N : ℝ) - 1) / 30 := by
    linarith
  rw [h2', h3', h4']; ring

private lemma tendsto_of_abs_sub_le_div {a b : ℕ → ℝ} {L : ℝ} (C : ℝ)
    (hb : Tendsto b atTop (𝓝 L)) (hbound : ∀ᶠ N in atTop, |a N - b N| ≤ C / N) :
    Tendsto a atTop (𝓝 L) := by
  have hC : Tendsto (fun N : ℕ ↦ C / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using hb.sub hC) (by simpa using hb.add hC)
    (hbound.mono fun N hN ↦ by linarith [(abs_le.mp hN).1])
    (hbound.mono fun N hN ↦ by linarith [(abs_le.mp hN).2])

private lemma tendsto_const_div_mul_pow (c : ℝ) {d : ℕ} (hd : d ≠ 0) :
    Tendsto (fun N : ℕ ↦ (1 : ℝ) / (c * (N : ℝ) ^ d)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) ^ d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop hd).comp tendsto_natCast_atTop_atTop)
  have h := hinv.div_const c
  rw [zero_div] at h
  exact h.congr fun N ↦ by ring

/-- First part of `lem:var_sidon`: $\bar{d}(\mathcal{H}^S) / N^2 \to 1/3$. -/
theorem avgDegree_sidonHypergraph_tendsto :
    Tendsto (fun N : ℕ ↦ (sidonHypergraph N).avgDegree / (N : ℝ) ^ 2) atTop (𝓝 (1 / 3)) := by
  have hmain : Tendsto (fun N : ℕ ↦ (1 / 3 : ℝ) - 1 / (12 * (N : ℝ) ^ 2)) atTop (𝓝 (1 / 3)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_mul_pow 12 (by norm_num : 2 ≠ 0))
  refine tendsto_of_abs_sub_le_div 4 hmain (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let p : Fin N → ℝ := fun a ↦ (N : ℝ) ^ 2 / 4 + (a.1 : ℝ) * ((N : ℝ) - a.1) / 2
  have hp_avg : (∑ a : Fin N, p a) / ((N : ℝ) ^ 3) = 1 / 3 - 1 / (12 * (N : ℝ) ^ 2) := by
    simp only [p, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.sum_div, sum_fin_mul_sub]
    field_simp [hN_pos.ne']; ring
  have havg_eq : (sidonHypergraph N).avgDegree / (N : ℝ) ^ 2 =
      (∑ a : Fin N, (sidonHypergraph N).degree a) / (N : ℝ) ^ 3 := by
    rw [WeightedUniformHypergraph.avgDegree_def, Fintype.card_fin, div_div]
    congr 1; ring
  rw [havg_eq, ← hp_avg, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
    abs_of_pos (pow_pos hN_pos 3)]
  calc |∑ a : Fin N, ((sidonHypergraph N).degree a - p a)| / (N : ℝ) ^ 3
      ≤ (∑ a : Fin N, |(sidonHypergraph N).degree a - p a|) / (N : ℝ) ^ 3 :=
        div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (∑ _a : Fin N, (4 * (N : ℝ))) / (N : ℝ) ^ 3 :=
        div_le_div_of_nonneg_right
          (Finset.sum_le_sum fun a _ ↦ degree_sidonHypergraph_approx N a) (by positivity)
    _ = 4 / N := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hN_pos.ne']

/-- Asymptotic edge count of the Sidon hypergraph (`irreg.tex:1462`):
$e(\mathcal{H}^S) / N^3 \to 1/12$. -/
theorem edgeWeightSum_sidonHypergraph_tendsto :
    Tendsto (fun N : ℕ ↦ (sidonHypergraph N).edgeWeightSum / (N : ℝ) ^ 3) atTop (𝓝 (1 / 12)) := by
  have hlim := avgDegree_sidonHypergraph_tendsto.div_const 4
  rw [show (1 / 3 : ℝ) / 4 = 1 / 12 by norm_num] at hlim
  refine hlim.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [WeightedUniformHypergraph.avgDegree_eq_mul_edgeWeightSum_div, Fintype.card_fin]
  push_cast; field_simp [hN_ne]

/-- Second part of `lem:var_sidon`: $\sigma^2(\mathcal{H}^S) / N^4 \to 1/720$. -/
theorem degreeVariance_sidonHypergraph_tendsto :
    Tendsto (fun N : ℕ ↦ (sidonHypergraph N).degreeVariance / (N : ℝ) ^ 4) atTop (𝓝 (1 / 720)) := by
  have hm2 : Tendsto (fun N : ℕ ↦ (sidonHypergraph N).degreeSecondMoment / (N : ℝ) ^ 4) atTop
      (𝓝 (9 / 80)) := by
    have hmain : Tendsto
        (fun N : ℕ ↦ (9 / 80 : ℝ) - 1 / (24 * (N : ℝ) ^ 2) - 1 / (120 * (N : ℝ) ^ 4))
        atTop (𝓝 (9 / 80)) := by
      have h2 := tendsto_const_div_mul_pow 24 (by norm_num : 2 ≠ 0)
      have h4 := tendsto_const_div_mul_pow 120 (by norm_num : 4 ≠ 0)
      simpa using (tendsto_const_nhds.sub h2).sub h4
    refine tendsto_of_abs_sub_le_div 20 hmain (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let p : Fin N → ℝ := fun a ↦ (N : ℝ) ^ 2 / 4 + (a.1 : ℝ) * ((N : ℝ) - a.1) / 2
    have hp_sq : (∑ a : Fin N, p a ^ 2) / (N : ℝ) ^ 5 =
        9 / 80 - 1 / (24 * (N : ℝ) ^ 2) - 1 / (120 * (N : ℝ) ^ 4) := by
      have hexp : ∀ a : Fin N, p a ^ 2 =
          (N : ℝ) ^ 4 / 16 + ((N : ℝ) ^ 2 / 4) * ((a.1 : ℝ) * ((N : ℝ) - a.1)) +
            (1 / 4) * ((a.1 : ℝ) * ((N : ℝ) - a.1)) ^ 2 := fun a ↦ by dsimp only [p]; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, sum_fin_mul_sub, sum_fin_mul_sub_sq]
      field_simp [hN_pos.ne']; ring
    have hm2_eq : (sidonHypergraph N).degreeSecondMoment / (N : ℝ) ^ 4 =
        (∑ a : Fin N, (sidonHypergraph N).degree a ^ 2) / (N : ℝ) ^ 5 := by
      rw [WeightedUniformHypergraph.degreeSecondMoment_def, Fintype.card_fin, div_div]
      congr 1; ring
    rw [hm2_eq, ← hp_sq, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
      abs_of_pos (pow_pos hN_pos 5)]
    have hterm : ∀ a : Fin N,
        |(sidonHypergraph N).degree a ^ 2 - p a ^ 2| ≤ 20 * (N : ℝ) ^ 3 := fun a ↦ by
      have ha_nonneg : (0 : ℝ) ≤ a.1 := Nat.cast_nonneg _
      have ha_le : (a.1 : ℝ) ≤ N := Nat.cast_le.mpr a.isLt.le
      have hp_nonneg : 0 ≤ p a := by
        dsimp only [p]; have : 0 ≤ (a.1 : ℝ) * ((N : ℝ) - a.1) := mul_nonneg ha_nonneg (by linarith)
        positivity
      have hp_le : p a ≤ (N : ℝ) ^ 2 / 2 := by
        dsimp only [p]
        have hquad : (a.1 : ℝ) * ((N : ℝ) - a.1) ≤ (N : ℝ) ^ 2 / 4 := by
          nlinarith [sq_nonneg ((a.1 : ℝ) - (N : ℝ) / 2)]
        linarith [sq_nonneg (N : ℝ)]
      have hdiff := degree_sidonHypergraph_approx N a
      have hN_le_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
        have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
        nlinarith
      have hdeg_le : (sidonHypergraph N).degree a ≤ 9 / 2 * (N : ℝ) ^ 2 := by
        have h1 := (abs_le.mp hdiff).2
        dsimp only [p] at hp_le
        linarith
      have hsum_le : |(sidonHypergraph N).degree a + p a| ≤ 5 * (N : ℝ) ^ 2 := by
        rw [abs_of_nonneg (add_nonneg ((sidonHypergraph N).degree_nonneg a) hp_nonneg)]
        linarith
      rw [show (sidonHypergraph N).degree a ^ 2 - p a ^ 2 =
          ((sidonHypergraph N).degree a - p a) * ((sidonHypergraph N).degree a + p a) by ring,
        abs_mul]
      exact (mul_le_mul hdiff hsum_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
    calc |∑ a : Fin N, ((sidonHypergraph N).degree a ^ 2 - p a ^ 2)| / (N : ℝ) ^ 5
        ≤ (∑ a : Fin N, |(sidonHypergraph N).degree a ^ 2 - p a ^ 2|) / (N : ℝ) ^ 5 :=
          div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (∑ _a : Fin N, (20 * (N : ℝ) ^ 3)) / (N : ℝ) ^ 5 :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ ↦ hterm a) (by positivity)
      _ = 20 / N := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hN_pos.ne']
  have hvar := hm2.sub (avgDegree_sidonHypergraph_tendsto.pow 2)
  rw [show (9 / 80 : ℝ) - (1 / 3) ^ 2 = 1 / 720 by norm_num] at hvar
  exact hvar.congr fun N ↦ by
    rw [WeightedUniformHypergraph.degreeVariance_eq_sub_sq, sub_div, div_pow,
      show ((N : ℝ) ^ 2) ^ 2 = (N : ℝ) ^ 4 by ring]

/-- Binomial-model variance-to-edge-squared asymptotic for the Sidon hypergraph
(`irreg.tex:1462–1473`):
$\frac{\bar{d}(\mathcal{H}^S)^2 + \sigma^2(\mathcal{H}^S)}{e(\mathcal{H}^S)^2} N^2 \to
81 / 5$. -/
theorem avgDegree_sq_add_variance_div_edgeWeightSum_sq_sidon_tendsto :
    Tendsto
      (fun N : ℕ ↦
        (((sidonHypergraph N).avgDegree ^ 2 + (sidonHypergraph N).degreeVariance) /
          (sidonHypergraph N).edgeWeightSum ^ 2) * (N : ℝ) ^ 2)
      atTop (𝓝 (81 / 5)) := by
  have hden_ne : (1 / 12 : ℝ) ^ 2 ≠ 0 := by norm_num
  have hquot := ((avgDegree_sidonHypergraph_tendsto.pow 2).add
    degreeVariance_sidonHypergraph_tendsto).div
    (edgeWeightSum_sidonHypergraph_tendsto.pow 2) hden_ne
  rw [show ((1 / 3 : ℝ) ^ 2 + 1 / 720) / (1 / 12 : ℝ) ^ 2 = 81 / 5 by norm_num] at hquot
  refine hquot.congr' (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Pi.div_apply]; field_simp [hN_ne]

end SidonAsymptotics

end Papers.arxiv_2012_09280
