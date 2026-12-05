module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Florez, Jonathan Higgins, Kyle Huang,
   Thomas Michael Keller, Dawei Shen, "The Adjacency Spectra of Some Families of Minimally
   Connected Prime Graphs", arXiv:2011.08938, https://arxiv.org/abs/2011.08938. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_08938.ReseminantStructure
public import Mathlib.NumberTheory.Real.GoldenRatio

import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
import PaperLib.Combinatorics.SpectralGraph.Nosal

/-!
# Adjacency Characteristic Polynomial and Spectral Bounds of `\tilde{R}_n` (`arxiv-2011.08938`)

Formalization of the first three results in Section 4 on `\tilde{R}_n` from Chris Florez, Jonathan
Higgins, Kyle Huang, Thomas Michael Keller, and Dawei Shen, *The Adjacency Spectra of Some Families
of Minimally Connected Prime Graphs* (`arXiv:2011.08938`, https://arxiv.org/abs/2011.08938):

1. **Degrees, edge count, and `λ₁` bounds for `\tilde{R}_n`**: vertex degrees (`n + 2` outside
   the two degree-`2` vertices), edge count `2 + (n + 2) * (n + 3) / 2`, and the spectral-radius
   bounds `(n + 1) * (n + 4) / (n + 3) ≤ λ₁ ≤ n + 2`.
2. **Golden ratio eigenvalues**: explicit row-dependence relations and eigenvectors establishing
   that `-\varphi` and `\varphi⁻¹` are adjacency eigenvalues of `\tilde{R}_n` (and of every graph in
   `\tilde{\mathcal{R}}`) for all `n : ℕ`.
3. **Characteristic polynomial of `\tilde{R}_n`**: definition and basic API for `tildeRCubicPoly`,
   and the exact factorization
   `χ(A(\tilde{R}_n)) = (X ^ 3 - (n + 1) * X ^ 2 - (n + 3) * X + (3 * n + 2)) * (X + 1) ^ n *
   (X ^ 2 + X - 1)` over any commutative ring `R`.

## Main declarations

- **Degrees, edge count & `λ₁` bounds**: `degree_tildeRGraph`, `maxDegree_tildeRGraph`,
  `card_edgeFinset_tildeRGraph`, `adjEigenvalues_zero_tildeRGraph_bounds`,
  `adjEigenvalues_zero_of_isSameVertexReseminant`.
- **Golden ratio eigenvalues**: `row_neg_goldenRatio_sub_adjMatrix_tildeRGraph`,
  `row_inv_goldenRatio_sub_adjMatrix_tildeRGraph`,
  `neg_goldenRatio_mem_spectrumMultiset_tildeRGraph`,
  `inv_goldenRatio_mem_spectrumMultiset_tildeRGraph`,
  `neg_goldenRatio_mem_spectrumMultiset_of_isSameVertexReseminant`,
  `inv_goldenRatio_mem_spectrumMultiset_of_isSameVertexReseminant`.
- **Characteristic polynomial**: `tildeRCubicPoly`, `tildeRCubicPoly_def`,
  `tildeRCubicPoly_eval`, `tildeRCubicPoly_monic`, `tildeRCubicPoly_natDegree`,
  `tildeRCubicPoly_ne_zero`, `tildeRCubicPoly_map`, `charpoly_adjMatrix_tildeRGraph`,
  `charpoly_adjMatrix_of_isSameVertexReseminant`.

## Source correspondence

- Section 4: `degree_tildeRGraph`,
  `maxDegree_tildeRGraph`, `adjEigenvalues_zero_tildeRGraph_bounds`,
  `adjEigenvalues_zero_of_isSameVertexReseminant`.
- Section 4:
  `row_neg_goldenRatio_sub_adjMatrix_tildeRGraph`,
  `row_inv_goldenRatio_sub_adjMatrix_tildeRGraph`,
  `neg_goldenRatio_mem_spectrumMultiset_tildeRGraph`,
  `inv_goldenRatio_mem_spectrumMultiset_tildeRGraph`,
  `neg_goldenRatio_mem_spectrumMultiset_of_isSameVertexReseminant`,
  `inv_goldenRatio_mem_spectrumMultiset_of_isSameVertexReseminant`.
- Section 4: `tildeRCubicPoly`,
  `card_edgeFinset_tildeRGraph`, `charpoly_adjMatrix_tildeRGraph`,
  `charpoly_adjMatrix_of_isSameVertexReseminant`.

## Formalization Notes

None in the results formalized in this file (the printed `-1` multiplicity error in the proof of
 and the final spectrum theorem display is disproved and
logged in `Papers/arxiv_2011_08938/ReseminantSpectrum.lean` and
`README.md#formalization-notes`).
-/

public section

open SimpleGraph Matrix
open scoped Matrix Polynomial

namespace Papers.arxiv_2011_08938

/-! ### 0. Partition Equivalence of `\tilde{R}_n` -/

private def tildeREquiv (n : ℕ) : Fin (n + 5) ≃ Fin (n + 1) ⊕ Fin 4 where
  toFun x :=
    if x.1 = 0 then .inl ⟨0, by omega⟩
    else if h14 : x.1 ≤ 4 then .inr ⟨x.1 - 1, by omega⟩
    else .inl ⟨x.1 - 4, by have := x.isLt; omega⟩
  invFun
    | .inl u => if u.1 = 0 then ⟨0, by omega⟩ else ⟨u.1 + 4, by have := u.isLt; omega⟩
    | .inr v => ⟨v.1 + 1, by have := v.isLt; omega⟩
  left_inv x := by
    apply Fin.ext
    dsimp only
    have hx := x.isLt
    by_cases h0 : x.1 = 0
    · simp [h0]
    · by_cases h14 : x.1 ≤ 4
      · simp [h0, h14]
        omega
      · simp only [h0, ↓reduceIte, h14, ↓reduceDIte]
        have hsub : x.1 - 4 ≠ 0 := by omega
        simp [hsub]
        omega
  right_inv y := by
    rcases y with u | v
    · by_cases h0 : u.1 = 0
      · simp only [h0, ↓reduceIte]
        exact congrArg Sum.inl (Fin.ext (by simp [h0]))
      · simp only [h0, ↓reduceIte, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
          show ¬ u.1 + 4 ≤ 4 by omega, ↓reduceDIte]
        exact congrArg Sum.inl (Fin.ext (by simp))
    · have hv := v.isLt
      simp only [show v.1 + 1 ≠ 0 by omega, ↓reduceIte, show v.1 + 1 ≤ 4 by omega, ↓reduceDIte]
      exact congrArg Sum.inr (Fin.ext (by simp))

private lemma tildeREquiv_symm_inl_clique (n : ℕ) (u : Fin (n + 1)) :
    ((tildeREquiv n).symm (.inl u)).1 = 0 ∨ 5 ≤ ((tildeREquiv n).symm (.inl u)).1 := by
  dsimp only [tildeREquiv, Equiv.coe_fn_symm_mk]
  by_cases h0 : u.1 = 0
  · simp [h0]
  · simp [h0]; omega

private lemma tildeREquiv_symm_inr_val (n : ℕ) (v : Fin 4) :
    ((tildeREquiv n).symm (.inr v)).1 = v.1 + 1 :=
  rfl

private lemma tildeRGraph_adj_symm_inl_inl (n : ℕ) (u v : Fin (n + 1)) :
    (tildeRGraph n).Adj ((tildeREquiv n).symm (.inl u)) ((tildeREquiv n).symm (.inl v)) ↔
      u ≠ v := by
  rw [tildeRGraph_adj_iff, (tildeREquiv n).symm.injective.ne_iff]
  simp only [ne_eq, Sum.inl.injEq]
  have hu := tildeREquiv_symm_inl_clique n u
  have hv := tildeREquiv_symm_inl_clique n v
  exact ⟨fun h ↦ h.1, fun huv ↦ ⟨huv, Or.inl ⟨hu, hv⟩⟩⟩

private lemma tildeRGraph_adj_symm_inl_inr (n : ℕ) (u : Fin (n + 1)) (v : Fin 4) :
    (tildeRGraph n).Adj ((tildeREquiv n).symm (.inl u)) ((tildeREquiv n).symm (.inr v)) ↔
      v = 0 ∨ v = 3 := by
  rw [tildeRGraph_adj_iff]
  have hu := tildeREquiv_symm_inl_clique n u
  have hv := tildeREquiv_symm_inr_val n v
  have hne : (tildeREquiv n).symm (.inl u) ≠ (tildeREquiv n).symm (.inr v) :=
    (tildeREquiv n).symm.injective.ne (by simp)
  constructor
  · rintro ⟨_, hc⟩
    have hv_or : v.1 = 0 ∨ v.1 = 3 := by
      rcases hc with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    fin_cases v <;> simp at hv_or <;> simp
  · rintro (rfl | rfl)
    · exact ⟨hne, Or.inr (Or.inl ⟨hu, Or.inl hv⟩)⟩
    · exact ⟨hne, Or.inr (Or.inl ⟨hu, Or.inr hv⟩)⟩

private lemma tildeRGraph_adj_symm_inr_inl (n : ℕ) (v : Fin 4) (u : Fin (n + 1)) :
    (tildeRGraph n).Adj ((tildeREquiv n).symm (.inr v)) ((tildeREquiv n).symm (.inl u)) ↔
      v = 0 ∨ v = 3 := by
  rw [adj_comm, tildeRGraph_adj_symm_inl_inr]

private lemma tildeRGraph_adj_symm_inr_inr (n : ℕ) (v w : Fin 4) :
    (tildeRGraph n).Adj ((tildeREquiv n).symm (.inr v)) ((tildeREquiv n).symm (.inr w)) ↔
      (v.1 + 1 = w.1 ∨ w.1 + 1 = v.1) := by
  rw [tildeRGraph_adj_iff]
  have hv := tildeREquiv_symm_inr_val n v
  have hw := tildeREquiv_symm_inr_val n w
  have hvlt : v.1 < 4 := v.isLt
  have hwlt : w.1 < 4 := w.isLt
  have hne : v ≠ w → (tildeREquiv n).symm (.inr v) ≠ (tildeREquiv n).symm (.inr w) :=
    fun h ↦ (tildeREquiv n).symm.injective.ne (by simp [h])
  constructor
  · rintro ⟨_, hc⟩
    rcases hc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · intro hpath
    have hvw : v ≠ w := fun h ↦ by subst h; omega
    refine ⟨hne hvw, ?_⟩
    rw [hv, hw]
    omega

/-! ### 1. Degrees, Edge Count, and `λ₁` Bounds for `\tilde{R}_n` -/

section TildeRDegreesAndBounds

/-- Vertex degrees of `tildeRGraph n`: vertices `2` and `3` have degree `2`, while all other
`n + 3` vertices (`0`, `1`, `4`, and `5, ..., n + 4`) have degree `n + 2`. -/
theorem degree_tildeRGraph (n : ℕ) (x : Fin (n + 5)) :
    (tildeRGraph n).degree x = if x.1 = 2 ∨ x.1 = 3 then 2 else n + 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  have hcard :
      (Finset.univ.filter fun y : Fin (n + 5) ↦ (tildeRGraph n).Adj x y).card =
        (Finset.univ.filter fun b : Fin (n + 1) ⊕ Fin 4 ↦
          (tildeRGraph n).Adj ((tildeREquiv n).symm (tildeREquiv n x))
            ((tildeREquiv n).symm b)).card := by
    refine Finset.card_bij (fun y _ ↦ tildeREquiv n y) ?_
      (fun _ _ _ _ h ↦ (tildeREquiv n).injective h) ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at hy ⊢
      exact hy
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply] at hb
      exact ⟨(tildeREquiv n).symm b, by simpa, (tildeREquiv n).apply_symm_apply b⟩
  rw [hcard]
  classical
  have hsplit :
      (Finset.univ.filter fun b : Fin (n + 1) ⊕ Fin 4 ↦
          (tildeRGraph n).Adj ((tildeREquiv n).symm (tildeREquiv n x))
            ((tildeREquiv n).symm b)).card =
        (Finset.univ.filter fun u : Fin (n + 1) ↦
          (tildeRGraph n).Adj ((tildeREquiv n).symm (tildeREquiv n x))
            ((tildeREquiv n).symm (.inl u))).card +
          (Finset.univ.filter fun v : Fin 4 ↦
            (tildeRGraph n).Adj ((tildeREquiv n).symm (tildeREquiv n x))
              ((tildeREquiv n).symm (.inr v))).card := by
    simp only [Finset.card_filter, Fintype.sum_sum_type]
  rw [hsplit]
  have hx_lt : x.1 < n + 5 := x.isLt
  rcases eq_or_ne x.1 0 with h0 | h0
  · have heq : tildeREquiv n x = .inl ⟨0, by omega⟩ := by
      simp only [tildeREquiv, Equiv.coe_fn_mk, h0, ↓reduceIte]
    have hL : (Finset.univ.filter fun u : Fin (n + 1) ↦
        (tildeRGraph n).Adj ((tildeREquiv n).symm (tildeREquiv n x))
          ((tildeREquiv n).symm (.inl u))).card = n := by
      have hf : (Finset.univ.filter fun u : Fin (n + 1) ↦
          (tildeRGraph n).Adj ((tildeREquiv n).symm (tildeREquiv n x))
            ((tildeREquiv n).symm (.inl u))) = Finset.univ.erase ⟨0, by omega⟩ := by
        ext u
        simp only [heq, tildeRGraph_adj_symm_inl_inl, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_erase, ne_eq, and_true]
        exact eq_comm.not
      rw [hf, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    have hR : (Finset.univ.filter fun v : Fin 4 ↦
        (tildeRGraph n).Adj ((tildeREquiv n).symm (tildeREquiv n x))
          ((tildeREquiv n).symm (.inr v))).card = 2 := by
      have hf : (Finset.univ.filter fun v : Fin 4 ↦
          (tildeRGraph n).Adj ((tildeREquiv n).symm (tildeREquiv n x))
            ((tildeREquiv n).symm (.inr v))) = {(0 : Fin 4), 3} := by
        ext v
        simp only [heq, tildeRGraph_adj_symm_inl_inr, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.mem_insert, Finset.mem_singleton]
      rw [hf, Finset.card_pair (by decide)]
    rw [hL, hR]
    simp only [h0, OfNat.zero_ne_ofNat, or_self, ↓reduceIte]
  · by_cases h14 : x.1 ≤ 4
    · have heq : tildeREquiv n x = .inr ⟨x.1 - 1, by omega⟩ := by
        simp only [tildeREquiv, Equiv.coe_fn_mk, h0, ↓reduceIte, h14, ↓reduceDIte]
      have hx_cases : x.1 = 1 ∨ x.1 = 2 ∨ x.1 = 3 ∨ x.1 = 4 := by omega
      rcases hx_cases with h1 | h2 | h3 | h4
      · have hL : (Finset.univ.filter fun u : Fin (n + 1) ↦
            (tildeRGraph n).Adj ((tildeREquiv n).symm (tildeREquiv n x))
              ((tildeREquiv n).symm (.inl u))).card = n + 1 := by
          have hf : (Finset.univ.filter fun u : Fin (n + 1) ↦
              (tildeRGraph n).Adj ((tildeREquiv n).symm (tildeREquiv n x))
                ((tildeREquiv n).symm (.inl u))) = Finset.univ := by
            ext u
            simp [heq, tildeRGraph_adj_symm_inr_inl, h1, Fin.ext_iff]
          rw [hf, Finset.card_univ, Fintype.card_fin]
        have hR : (Finset.univ.filter fun v : Fin 4 ↦
            (tildeRGraph n).Adj ((tildeREquiv n).symm (tildeREquiv n x))
              ((tildeREquiv n).symm (.inr v))).card = 1 := by
          have hf : (Finset.univ.filter fun v : Fin 4 ↦
              (tildeRGraph n).Adj ((tildeREquiv n).symm (tildeREquiv n x))
                ((tildeREquiv n).symm (.inr v))) = {1} := by
            ext v
            simp only [heq, tildeRGraph_adj_symm_inr_inr, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_singleton, h1]
            fin_cases v <;> decide
          rw [hf, Finset.card_singleton]
        rw [hL, hR]
        simp only [show ¬(x.1 = 2 ∨ x.1 = 3) by omega, ↓reduceIte]
      · have hL : (Finset.univ.filter fun u : Fin (n + 1) ↦
            (tildeRGraph n).Adj ((tildeREquiv n).symm (tildeREquiv n x))
              ((tildeREquiv n).symm (.inl u))).card = 0 := by
          have hf : (Finset.univ.filter fun u : Fin (n + 1) ↦
              (tildeRGraph n).Adj ((tildeREquiv n).symm (tildeREquiv n x))
                ((tildeREquiv n).symm (.inl u))) = ∅ := by
            ext u
            simp [heq, tildeRGraph_adj_symm_inr_inl, h2, Fin.ext_iff]
          rw [hf, Finset.card_empty]
        have hR : (Finset.univ.filter fun v : Fin 4 ↦
            (tildeRGraph n).Adj ((tildeREquiv n).symm (tildeREquiv n x))
              ((tildeREquiv n).symm (.inr v))).card = 2 := by
          have hf : (Finset.univ.filter fun v : Fin 4 ↦
              (tildeRGraph n).Adj ((tildeREquiv n).symm (tildeREquiv n x))
                ((tildeREquiv n).symm (.inr v))) = {(0 : Fin 4), 2} := by
            ext v
            simp only [heq, tildeRGraph_adj_symm_inr_inr, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_insert, Finset.mem_singleton, h2]
            fin_cases v <;> decide
          rw [hf, Finset.card_pair (by decide)]
        rw [hL, hR]
        simp only [h2, true_or, ↓reduceIte]
      · have hL : (Finset.univ.filter fun u : Fin (n + 1) ↦
            (tildeRGraph n).Adj ((tildeREquiv n).symm (tildeREquiv n x))
              ((tildeREquiv n).symm (.inl u))).card = 0 := by
          have hf : (Finset.univ.filter fun u : Fin (n + 1) ↦
              (tildeRGraph n).Adj ((tildeREquiv n).symm (tildeREquiv n x))
                ((tildeREquiv n).symm (.inl u))) = ∅ := by
            ext u
            simp [heq, tildeRGraph_adj_symm_inr_inl, h3, Fin.ext_iff]
          rw [hf, Finset.card_empty]
        have hR : (Finset.univ.filter fun v : Fin 4 ↦
            (tildeRGraph n).Adj ((tildeREquiv n).symm (tildeREquiv n x))
              ((tildeREquiv n).symm (.inr v))).card = 2 := by
          have hf : (Finset.univ.filter fun v : Fin 4 ↦
              (tildeRGraph n).Adj ((tildeREquiv n).symm (tildeREquiv n x))
                ((tildeREquiv n).symm (.inr v))) = {(1 : Fin 4), 3} := by
            ext v
            simp only [heq, tildeRGraph_adj_symm_inr_inr, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_insert, Finset.mem_singleton, h3]
            fin_cases v <;> decide
          rw [hf, Finset.card_pair (by decide)]
        rw [hL, hR]
        simp only [h3, or_true, ↓reduceIte]
      · have hL : (Finset.univ.filter fun u : Fin (n + 1) ↦
            (tildeRGraph n).Adj ((tildeREquiv n).symm (tildeREquiv n x))
              ((tildeREquiv n).symm (.inl u))).card = n + 1 := by
          have hf : (Finset.univ.filter fun u : Fin (n + 1) ↦
              (tildeRGraph n).Adj ((tildeREquiv n).symm (tildeREquiv n x))
                ((tildeREquiv n).symm (.inl u))) = Finset.univ := by
            ext u
            simp [heq, tildeRGraph_adj_symm_inr_inl, h4, Fin.ext_iff]
          rw [hf, Finset.card_univ, Fintype.card_fin]
        have hR : (Finset.univ.filter fun v : Fin 4 ↦
            (tildeRGraph n).Adj ((tildeREquiv n).symm (tildeREquiv n x))
              ((tildeREquiv n).symm (.inr v))).card = 1 := by
          have hf : (Finset.univ.filter fun v : Fin 4 ↦
              (tildeRGraph n).Adj ((tildeREquiv n).symm (tildeREquiv n x))
                ((tildeREquiv n).symm (.inr v))) = {2} := by
            ext v
            simp only [heq, tildeRGraph_adj_symm_inr_inr, Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_singleton, h4]
            fin_cases v <;> decide
          rw [hf, Finset.card_singleton]
        rw [hL, hR]
        simp only [show ¬(x.1 = 2 ∨ x.1 = 3) by omega, ↓reduceIte]
    · have heq : tildeREquiv n x = .inl ⟨x.1 - 4, by omega⟩ := by
        simp only [tildeREquiv, Equiv.coe_fn_mk, h0, ↓reduceIte, h14, ↓reduceDIte]
      have hL : (Finset.univ.filter fun u : Fin (n + 1) ↦
          (tildeRGraph n).Adj ((tildeREquiv n).symm (tildeREquiv n x))
            ((tildeREquiv n).symm (.inl u))).card = n := by
        have hf : (Finset.univ.filter fun u : Fin (n + 1) ↦
            (tildeRGraph n).Adj ((tildeREquiv n).symm (tildeREquiv n x))
              ((tildeREquiv n).symm (.inl u))) = Finset.univ.erase ⟨x.1 - 4, by omega⟩ := by
          ext u
          simp only [heq, tildeRGraph_adj_symm_inl_inl, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_erase, ne_eq, and_true]
          exact eq_comm.not
        rw [hf, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      have hR : (Finset.univ.filter fun v : Fin 4 ↦
          (tildeRGraph n).Adj ((tildeREquiv n).symm (tildeREquiv n x))
            ((tildeREquiv n).symm (.inr v))).card = 2 := by
        have hf : (Finset.univ.filter fun v : Fin 4 ↦
            (tildeRGraph n).Adj ((tildeREquiv n).symm (tildeREquiv n x))
              ((tildeREquiv n).symm (.inr v))) = {(0 : Fin 4), 3} := by
          ext v
          simp only [heq, tildeRGraph_adj_symm_inl_inr, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_insert, Finset.mem_singleton]
        rw [hf, Finset.card_pair (by decide)]
      rw [hL, hR]
      simp only [show ¬(x.1 = 2 ∨ x.1 = 3) by omega, ↓reduceIte]

/-- The maximum vertex degree of `tildeRGraph n` is `n + 2`. -/
theorem maxDegree_tildeRGraph (n : ℕ) : (tildeRGraph n).maxDegree = n + 2 := by
  refine le_antisymm (maxDegree_le_of_forall_degree_le _ (n + 2) fun x ↦ ?_) ?_
  · rw [degree_tildeRGraph]
    split_ifs <;> omega
  · have hle := (tildeRGraph n).degree_le_maxDegree ⟨0, by omega⟩
    rw [degree_tildeRGraph] at hle
    dsimp only at hle
    simp only [OfNat.zero_ne_ofNat, or_self, ↓reduceIte] at hle
    exact hle

/-- The number of edges of `tildeRGraph n` is `2 + (n + 2) * (n + 3) / 2`. -/
theorem card_edgeFinset_tildeRGraph (n : ℕ) :
    (tildeRGraph n).edgeFinset.card = 2 + (n + 2) * (n + 3) / 2 := by
  have hsum := (tildeRGraph n).sum_degrees_eq_twice_card_edges
  have hdeg :
      (∑ x : Fin (n + 5), (tildeRGraph n).degree x) =
        ∑ x : Fin (n + 5), ((n + 2) - if x.1 = 2 ∨ x.1 = 3 then n else 0) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [degree_tildeRGraph]
    split_ifs <;> omega
  have hsplit :
      (∑ x : Fin (n + 5), ((n + 2) - if x.1 = 2 ∨ x.1 = 3 then n else 0)) =
        (n + 5) * (n + 2) - 2 * n := by
    have hle : ∀ x : Fin (n + 5), (if x.1 = 2 ∨ x.1 = 3 then n else 0) ≤ n + 2 := by
      intro x; split_ifs <;> omega
    have hadd :
        (∑ x : Fin (n + 5), ((n + 2) - if x.1 = 2 ∨ x.1 = 3 then n else 0)) +
          ∑ x : Fin (n + 5), (if x.1 = 2 ∨ x.1 = 3 then n else 0) =
            ∑ _x : Fin (n + 5), (n + 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ Nat.sub_add_cancel (hle x)
    have hconst : (∑ _x : Fin (n + 5), (n + 2)) = (n + 5) * (n + 2) := by
      simp [Finset.sum_const, Fintype.card_fin]
    have htwo :
        (∑ x : Fin (n + 5), if x.1 = 2 ∨ x.1 = 3 then n else 0) = 2 * n := by
      let x₂ : Fin (n + 5) := ⟨2, by omega⟩
      let x₃ : Fin (n + 5) := ⟨3, by omega⟩
      have hne : x₂ ≠ x₃ := by simp [x₂, x₃, Fin.ext_iff]
      rw [← Finset.sum_filter, show (Finset.univ.filter fun x : Fin (n + 5) ↦
          x.1 = 2 ∨ x.1 = 3) = {x₂, x₃} by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, x₂, x₃],
        Finset.sum_pair hne]
      ring
    rw [hconst, htwo] at hadd
    omega
  rw [hdeg, hsplit] at hsum
  have hmul_even : 2 ∣ (n + 2) * (n + 3) :=
    (Nat.even_mul_succ_self (n + 2)).two_dvd
  have hdiv : 2 * ((n + 2) * (n + 3) / 2) = (n + 2) * (n + 3) :=
    Nat.mul_div_cancel' hmul_even
  have hexpand : (n + 5) * (n + 2) - 2 * n = 4 + (n + 2) * (n + 3) := by
    have h1 : 2 * n ≤ (n + 5) * (n + 2) := by nlinarith
    zify [h1]
    ring
  omega

private def tildeRAlmostCompleteSubgraph (n : ℕ) : SimpleGraph (Fin (n + 1) ⊕ Fin 2) where
  Adj a b :=
    a ≠ b ∧ ¬ (a = .inr 0 ∧ b = .inr 1) ∧ ¬ (a = .inr 1 ∧ b = .inr 0)
  symm.symm _ _ h := ⟨h.1.symm, fun ⟨h1, h2⟩ ↦ h.2.2 ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ h.2.1 ⟨h2, h1⟩⟩
  loopless.irrefl _ h := h.1 rfl

private instance instDecidableRelTildeRAlmostCompleteAdj (n : ℕ) :
    DecidableRel (tildeRAlmostCompleteSubgraph n).Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private def tildeRAlmostCompleteHom (n : ℕ) :
    tildeRAlmostCompleteSubgraph n →g tildeRGraph n where
  toFun
    | .inl u => (tildeREquiv n).symm (.inl u)
    | .inr v => if v.1 = 0 then (tildeREquiv n).symm (.inr 0) else (tildeREquiv n).symm (.inr 3)
  map_rel' {a b} hab := by
    rcases hab with ⟨hne, h01, h10⟩
    rcases a with u₁ | v₁ <;> rcases b with u₂ | v₂
    · exact (tildeRGraph_adj_symm_inl_inl n u₁ u₂).mpr (fun h ↦ hne (congrArg Sum.inl h))
    · fin_cases v₂ <;> simp [tildeRGraph_adj_symm_inl_inr]
    · fin_cases v₁ <;> simp [tildeRGraph_adj_symm_inr_inl]
    · fin_cases v₁ <;> fin_cases v₂
      · exact absurd rfl hne
      · exact absurd ⟨rfl, rfl⟩ h01
      · exact absurd ⟨rfl, rfl⟩ h10
      · exact absurd rfl hne

private lemma tildeRAlmostCompleteHom_injective (n : ℕ) :
    Function.Injective (tildeRAlmostCompleteHom n) := by
  intro a b h
  rcases a with u₁ | v₁ <;> rcases b with u₂ | v₂
  · exact congrArg Sum.inl (Sum.inl.inj ((tildeREquiv n).symm.injective h))
  · exfalso
    fin_cases v₂
    · exact absurd ((tildeREquiv n).symm.injective h) (by simp)
    · exact absurd ((tildeREquiv n).symm.injective h) (by simp)
  · exfalso
    fin_cases v₁
    · exact absurd ((tildeREquiv n).symm.injective h) (by simp)
    · exact absurd ((tildeREquiv n).symm.injective h) (by simp)
  · fin_cases v₁ <;> fin_cases v₂
    · rfl
    · exact absurd ((tildeREquiv n).symm.injective h) (by simp)
    · exact absurd ((tildeREquiv n).symm.injective h) (by simp)
    · rfl

private lemma degree_tildeRAlmostCompleteSubgraph_inl (n : ℕ) (u : Fin (n + 1)) :
    (tildeRAlmostCompleteSubgraph n).degree (.inl u) = n + 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter,
    Fintype.sum_sum_type]
  have hL :
      (∑ x : Fin (n + 1),
          if (tildeRAlmostCompleteSubgraph n).Adj (.inl u) (.inl x) then 1 else 0) = n := by
    have hite :
        (∑ x : Fin (n + 1),
            if (tildeRAlmostCompleteSubgraph n).Adj (.inl u) (.inl x) then 1 else 0) =
          ∑ x : Fin (n + 1), if x ≠ u then 1 else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [tildeRAlmostCompleteSubgraph, eq_comm]
    rw [hite, ← Finset.card_filter, Finset.filter_ne',
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hR :
      (∑ y : Fin 2,
          if (tildeRAlmostCompleteSubgraph n).Adj (.inl u) (.inr y) then 1 else 0) = 2 := by
    rw [Fin.sum_univ_two]
    simp [tildeRAlmostCompleteSubgraph]
  rw [hL, hR]

private lemma degree_tildeRAlmostCompleteSubgraph_inr (n : ℕ) (v : Fin 2) :
    (tildeRAlmostCompleteSubgraph n).degree (.inr v) = n + 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter,
    Fintype.sum_sum_type]
  have hL :
      (∑ x : Fin (n + 1),
          if (tildeRAlmostCompleteSubgraph n).Adj (.inr v) (.inl x) then 1 else 0) = n + 1 := by
    have hite :
        (∑ x : Fin (n + 1),
            if (tildeRAlmostCompleteSubgraph n).Adj (.inr v) (.inl x) then 1 else 0) =
          ∑ _x : Fin (n + 1), 1 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [tildeRAlmostCompleteSubgraph]
    rw [hite, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hR :
      (∑ y : Fin 2,
          if (tildeRAlmostCompleteSubgraph n).Adj (.inr v) (.inr y) then 1 else 0) = 0 := by
    rw [Fin.sum_univ_two]
    fin_cases v <;> simp [tildeRAlmostCompleteSubgraph]
  rw [hL, hR, add_zero]

/-- For every `n : ℕ`, the largest adjacency eigenvalue `λ₁` of `tildeRGraph n` satisfies
`(n + 1) * (n + 4) / (n + 3) ≤ λ₁ ≤ n + 2`. -/
theorem adjEigenvalues_zero_tildeRGraph_bounds (n : ℕ) :
    ((n : ℝ) + 1) * ((n : ℝ) + 4) / ((n : ℝ) + 3) ≤
        (tildeRGraph n).adjEigenvalues ⟨0, by simp⟩ ∧
      (tildeRGraph n).adjEigenvalues ⟨0, by simp⟩ ≤ (n : ℝ) + 2 := by
  have hne : Nonempty (Fin (n + 5)) := ⟨⟨0, by omega⟩⟩
  have hneH : Nonempty (Fin (n + 1) ⊕ Fin 2) := ⟨.inl ⟨0, by omega⟩⟩
  rw [← (tildeRGraph n).adjSpectralRadius_eq_adjEigenvalues_zero]
  constructor
  · have havg := (tildeRAlmostCompleteSubgraph n).avgDegree_le_adjSpectralRadius
    have hle := (tildeRAlmostCompleteHom n).adjSpectralRadius_le_of_injective
      (tildeRAlmostCompleteHom_injective n)
    have hsum :
        (∑ v : Fin (n + 1) ⊕ Fin 2, ((tildeRAlmostCompleteSubgraph n).degree v : ℝ)) =
          ((n : ℝ) + 1) * ((n : ℝ) + 4) := by
      rw [Fintype.sum_sum_type, Fin.sum_univ_two]
      simp_rw [degree_tildeRAlmostCompleteSubgraph_inl, degree_tildeRAlmostCompleteSubgraph_inr]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    have hcard : (Fintype.card (Fin (n + 1) ⊕ Fin 2) : ℝ) = (n : ℝ) + 3 := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      push_cast
      ring
    rw [hsum, hcard] at havg
    exact havg.trans hle
  · have hle := (tildeRGraph n).adjSpectralRadius_le_maxDegree
    rwa [maxDegree_tildeRGraph, Nat.cast_add, Nat.cast_ofNat] at hle

/-- Every graph `G` in `\tilde{\mathcal{R}}` on `n + 5` vertices has largest adjacency eigenvalue
bounded by `(n + 1) * (n + 4) / (n + 3) ≤ λ₁ ≤ n + 2`. -/
theorem adjEigenvalues_zero_of_isSameVertexReseminant {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsSameVertexReseminant G)
    (n : ℕ) (hcard : Fintype.card V = n + 5) :
    ((n : ℝ) + 1) * ((n : ℝ) + 4) / ((n : ℝ) + 3) ≤
        G.adjEigenvalues ⟨0, by rw [hcard]; omega⟩ ∧
      G.adjEigenvalues ⟨0, by rw [hcard]; omega⟩ ≤ (n : ℝ) + 2 := by
  obtain ⟨e⟩ := nonempty_iso_tildeRGraph_of_isSameVertexReseminant hG n hcard
  have heig : G.adjEigenvalues ⟨0, by rw [hcard]; omega⟩ =
      (tildeRGraph n).adjEigenvalues ⟨0, by simp⟩ := by
    rw [Iso.adjEigenvalues_eq e]
    rfl
  rw [heig]
  exact adjEigenvalues_zero_tildeRGraph_bounds n

end TildeRDegreesAndBounds

/-! ### 2. Golden Ratio Eigenvalues `-\varphi` and `\varphi^{-1}` -/

section GoldenRatioEigenvalues

private lemma inv_goldenRatio_sq :
    (Real.goldenRatio⁻¹ : ℝ) ^ 2 = 1 - Real.goldenRatio⁻¹ := by
  have hne : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero
  apply mul_left_cancel₀ (pow_ne_zero 2 hne)
  calc
    Real.goldenRatio ^ 2 * Real.goldenRatio⁻¹ ^ 2
        = (Real.goldenRatio * Real.goldenRatio⁻¹) ^ 2 := by ring
    _ = 1 := by rw [mul_inv_cancel₀ hne, one_pow]
    _ = Real.goldenRatio ^ 2 - Real.goldenRatio := by rw [Real.goldenRatio_sq]; ring
    _ = Real.goldenRatio ^ 2 * (1 - Real.goldenRatio⁻¹) := by
        rw [mul_sub, mul_one, sq, mul_assoc, mul_inv_cancel₀ hne, mul_one]

private lemma tildeRGraph_adj_one_iff (n : ℕ) (j : Fin (n + 5)) :
    (tildeRGraph n).Adj ⟨1, by omega⟩ j ↔ (j.1 = 0 ∨ 5 ≤ j.1) ∨ j.1 = 2 := by
  rw [tildeRGraph_adj_iff]
  constructor
  · rintro ⟨_, hc⟩
    dsimp only at hc
    rcases hc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨hj, _⟩ | ⟨_, hj⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · omega
    · omega
    · exact Or.inl hj
    · exact Or.inr hj
    · omega
    · omega
    · omega
    · omega
    · omega
  · rintro ((h0 | h5) | h2)
    · refine ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; omega,
        Or.inr (Or.inr (Or.inl ⟨Or.inl h0, Or.inl rfl⟩))⟩
    · refine ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; omega,
        Or.inr (Or.inr (Or.inl ⟨Or.inr h5, Or.inl rfl⟩))⟩
    · refine ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; omega,
        Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h2⟩)))⟩

private lemma tildeRGraph_adj_two_iff (n : ℕ) (j : Fin (n + 5)) :
    (tildeRGraph n).Adj ⟨2, by omega⟩ j ↔ j.1 = 1 ∨ j.1 = 3 := by
  rw [tildeRGraph_adj_iff]
  constructor
  · rintro ⟨_, hc⟩
    dsimp only at hc
    rcases hc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, hj⟩ | ⟨_, hj⟩ |
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · omega
    · omega
    · omega
    · omega
    · exact Or.inl hj
    · exact Or.inr hj
    · omega
    · omega
    · omega
  · rintro (h1 | h3)
    · refine ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; omega,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h1⟩))))⟩
    · refine ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; omega,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h3⟩)))))⟩

private lemma tildeRGraph_adj_three_iff (n : ℕ) (j : Fin (n + 5)) :
    (tildeRGraph n).Adj ⟨3, by omega⟩ j ↔ j.1 = 2 ∨ j.1 = 4 := by
  rw [tildeRGraph_adj_iff]
  constructor
  · rintro ⟨_, hc⟩
    dsimp only at hc
    rcases hc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨_, hj⟩ | ⟨_, hj⟩ | ⟨h, _⟩
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact Or.inl hj
    · exact Or.inr hj
    · omega
  · rintro (h2 | h4)
    · refine ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; omega,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h2⟩))))))⟩
    · refine ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; omega,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h4⟩)))))))⟩

private lemma tildeRGraph_adj_four_iff (n : ℕ) (j : Fin (n + 5)) :
    (tildeRGraph n).Adj ⟨4, by omega⟩ j ↔ (j.1 = 0 ∨ 5 ≤ j.1) ∨ j.1 = 3 := by
  rw [tildeRGraph_adj_iff]
  constructor
  · rintro ⟨_, hc⟩
    dsimp only at hc
    rcases hc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨hj, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hj⟩
    · omega
    · omega
    · exact Or.inl hj
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact Or.inr hj
  · rintro ((h0 | h5) | h3)
    · refine ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; omega,
        Or.inr (Or.inr (Or.inl ⟨Or.inl h0, Or.inr rfl⟩))⟩
    · refine ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; omega,
        Or.inr (Or.inr (Or.inl ⟨Or.inr h5, Or.inr rfl⟩))⟩
    · refine ⟨fun h ↦ by have hv := congrArg Fin.val h; dsimp only at hv; omega,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, h3⟩)))))))⟩

private lemma row_comb_tildeRGraph (n : ℕ) {lam : ℝ} (hlam : lam ^ 2 + lam - 1 = 0) :
    let M : Matrix (Fin (n + 5)) (Fin (n + 5)) ℝ :=
      lam • 1 - (tildeRGraph n).adjMatrix ℝ
    M.row ⟨4, by omega⟩ =
      M.row ⟨1, by omega⟩ + lam • M.row ⟨2, by omega⟩ - lam • M.row ⟨3, by omega⟩ := by
  intro M
  ext j
  simp only [M, Matrix.row_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    adjMatrix_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    tildeRGraph_adj_one_iff, tildeRGraph_adj_two_iff, tildeRGraph_adj_three_iff,
    tildeRGraph_adj_four_iff, Fin.ext_iff]
  have hcases : (j.1 = 0 ∨ 5 ≤ j.1) ∨ j.1 = 1 ∨ j.1 = 2 ∨ j.1 = 3 ∨ j.1 = 4 := by omega
  rcases hcases with hc | h1 | h2 | h3 | h4
  · rw [ite_eq_right (by omega : (4 : ℕ) ≠ j.1),
      ite_eq_left (Or.inl hc : (j.1 = 0 ∨ 5 ≤ j.1) ∨ j.1 = 3),
      ite_eq_right (by omega : (1 : ℕ) ≠ j.1),
      ite_eq_left (Or.inl hc : (j.1 = 0 ∨ 5 ≤ j.1) ∨ j.1 = 2),
      ite_eq_right (by omega : (2 : ℕ) ≠ j.1),
      ite_eq_right (by omega : ¬(j.1 = 1 ∨ j.1 = 3)),
      ite_eq_right (by omega : (3 : ℕ) ≠ j.1),
      ite_eq_right (by omega : ¬(j.1 = 2 ∨ j.1 = 4))]
    ring
  · rw [ite_eq_right (by omega : (4 : ℕ) ≠ j.1),
      ite_eq_right (by omega : ¬((j.1 = 0 ∨ 5 ≤ j.1) ∨ j.1 = 3)),
      ite_eq_left (by omega : (1 : ℕ) = j.1),
      ite_eq_right (by omega : ¬((j.1 = 0 ∨ 5 ≤ j.1) ∨ j.1 = 2)),
      ite_eq_right (by omega : (2 : ℕ) ≠ j.1),
      ite_eq_left (by omega : j.1 = 1 ∨ j.1 = 3),
      ite_eq_right (by omega : (3 : ℕ) ≠ j.1),
      ite_eq_right (by omega : ¬(j.1 = 2 ∨ j.1 = 4))]
    ring
  · rw [ite_eq_right (by omega : (4 : ℕ) ≠ j.1),
      ite_eq_right (by omega : ¬((j.1 = 0 ∨ 5 ≤ j.1) ∨ j.1 = 3)),
      ite_eq_right (by omega : (1 : ℕ) ≠ j.1),
      ite_eq_left (by omega : (j.1 = 0 ∨ 5 ≤ j.1) ∨ j.1 = 2),
      ite_eq_left (by omega : (2 : ℕ) = j.1),
      ite_eq_right (by omega : ¬(j.1 = 1 ∨ j.1 = 3)),
      ite_eq_right (by omega : (3 : ℕ) ≠ j.1),
      ite_eq_left (by omega : j.1 = 2 ∨ j.1 = 4)]
    linear_combination -hlam
  · rw [ite_eq_right (by omega : (4 : ℕ) ≠ j.1),
      ite_eq_left (by omega : (j.1 = 0 ∨ 5 ≤ j.1) ∨ j.1 = 3),
      ite_eq_right (by omega : (1 : ℕ) ≠ j.1),
      ite_eq_right (by omega : ¬((j.1 = 0 ∨ 5 ≤ j.1) ∨ j.1 = 2)),
      ite_eq_right (by omega : (2 : ℕ) ≠ j.1),
      ite_eq_left (by omega : j.1 = 1 ∨ j.1 = 3),
      ite_eq_left (by omega : (3 : ℕ) = j.1),
      ite_eq_right (by omega : ¬(j.1 = 2 ∨ j.1 = 4))]
    linear_combination hlam
  · rw [ite_eq_left (by omega : (4 : ℕ) = j.1),
      ite_eq_right (by omega : ¬((j.1 = 0 ∨ 5 ≤ j.1) ∨ j.1 = 3)),
      ite_eq_right (by omega : (1 : ℕ) ≠ j.1),
      ite_eq_right (by omega : ¬((j.1 = 0 ∨ 5 ≤ j.1) ∨ j.1 = 2)),
      ite_eq_right (by omega : (2 : ℕ) ≠ j.1),
      ite_eq_right (by omega : ¬(j.1 = 1 ∨ j.1 = 3)),
      ite_eq_right (by omega : (3 : ℕ) ≠ j.1),
      ite_eq_left (by omega : j.1 = 2 ∨ j.1 = 4)]
    ring

/-- Row linear dependence for `(-φ • I - A(\tilde{R}_n))`:
`row 4 = row 1 + φ • row 3 - φ • row 2`. -/
theorem row_neg_goldenRatio_sub_adjMatrix_tildeRGraph (n : ℕ) :
    let M : Matrix (Fin (n + 5)) (Fin (n + 5)) ℝ :=
      (-Real.goldenRatio) • 1 - (tildeRGraph n).adjMatrix ℝ
    M.row ⟨4, by omega⟩ =
      M.row ⟨1, by omega⟩ + Real.goldenRatio • M.row ⟨3, by omega⟩ -
        Real.goldenRatio • M.row ⟨2, by omega⟩ := by
  intro M
  have h : (-Real.goldenRatio) ^ 2 + (-Real.goldenRatio) - 1 = 0 := by
    linarith [Real.goldenRatio_sq]
  have hrow : M.row ⟨4, by omega⟩ =
      M.row ⟨1, by omega⟩ + (-Real.goldenRatio) • M.row ⟨2, by omega⟩ -
        (-Real.goldenRatio) • M.row ⟨3, by omega⟩ :=
    row_comb_tildeRGraph n h
  rw [hrow, neg_smul, neg_smul]
  abel

/-- Row linear dependence for `(φ⁻¹ • I - A(\tilde{R}_n))`:
`row 4 = row 1 + φ⁻¹ • row 2 - φ⁻¹ • row 3`. -/
theorem row_inv_goldenRatio_sub_adjMatrix_tildeRGraph (n : ℕ) :
    let M : Matrix (Fin (n + 5)) (Fin (n + 5)) ℝ :=
      Real.goldenRatio⁻¹ • 1 - (tildeRGraph n).adjMatrix ℝ
    M.row ⟨4, by omega⟩ =
      M.row ⟨1, by omega⟩ + Real.goldenRatio⁻¹ • M.row ⟨2, by omega⟩ -
        Real.goldenRatio⁻¹ • M.row ⟨3, by omega⟩ :=
  row_comb_tildeRGraph n (by linarith [inv_goldenRatio_sq])

private lemma mem_spectrumMultiset_of_row_linear_rel {n : ℕ} (G : SimpleGraph (Fin (n + 5)))
    [DecidableRel G.Adj] (lam : ℝ) (v : Fin (n + 5) → ℝ) (hv : v ≠ 0)
    (hrow : ∑ i : Fin (n + 5), v i • (lam • (1 : Matrix (Fin (n + 5)) (Fin (n + 5)) ℝ) -
      G.adjMatrix ℝ).row i = 0) :
    lam ∈ G.spectrumMultiset := by
  rw [mem_spectrumMultiset_iff_eval_charpoly_eq_zero, Matrix.eval_charpoly]
  let M : Matrix (Fin (n + 5)) (Fin (n + 5)) ℝ :=
    Matrix.scalar (Fin (n + 5)) lam - G.adjMatrix ℝ
  have hM : lam • (1 : Matrix (Fin (n + 5)) (Fin (n + 5)) ℝ) - G.adjMatrix ℝ = M := by
    ext i j
    simp [M, Matrix.one_apply, Matrix.diagonal_apply]
  rw [hM] at hrow
  have hsymm : Mᵀ = M := by
    ext i j
    simp [M, adjMatrix_apply, Matrix.diagonal_apply, eq_comm, adj_comm]
  have hmul : M *ᵥ v = 0 := by
    ext j
    have hj := congrFun hrow j
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, Matrix.row_apply, smul_eq_mul] at hj
    have hcol : (M *ᵥ v) j = ∑ i : Fin (n + 5), v i * M i j := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hs := congrFun (congrFun hsymm j) i
      simp only [Matrix.transpose_apply] at hs
      rw [hs, mul_comm]
    rw [hcol]
    exact hj
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hmul⟩

/-- `-Real.goldenRatio` belongs to the adjacency spectrum multiset of `tildeRGraph n` for all
`n : ℕ`. -/
theorem neg_goldenRatio_mem_spectrumMultiset_tildeRGraph (n : ℕ) :
    -Real.goldenRatio ∈ (tildeRGraph n).spectrumMultiset := by
  let v : Fin (n + 5) → ℝ := fun i ↦
    if i.1 = 1 then 1
    else if i.1 = 2 then -Real.goldenRatio
    else if i.1 = 3 then Real.goldenRatio
    else if i.1 = 4 then -1
    else 0
  have hv : v ≠ 0 := by
    intro h0
    have h1 := congrFun h0 ⟨1, by omega⟩
    simp [v] at h1
  refine mem_spectrumMultiset_of_row_linear_rel (tildeRGraph n) (-Real.goldenRatio) v hv ?_
  let M : Matrix (Fin (n + 5)) (Fin (n + 5)) ℝ :=
    (-Real.goldenRatio) • 1 - (tildeRGraph n).adjMatrix ℝ
  have hsum :
      (∑ i : Fin (n + 5), v i • M.row i) =
        M.row ⟨1, by omega⟩ + (-Real.goldenRatio) • M.row ⟨2, by omega⟩ +
          Real.goldenRatio • M.row ⟨3, by omega⟩ - M.row ⟨4, by omega⟩ := by
    let i₁ : Fin (n + 5) := ⟨1, by omega⟩
    let i₂ : Fin (n + 5) := ⟨2, by omega⟩
    let i₃ : Fin (n + 5) := ⟨3, by omega⟩
    let i₄ : Fin (n + 5) := ⟨4, by omega⟩
    have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
    have h13 : i₁ ≠ i₃ := by simp [i₁, i₃, Fin.ext_iff]
    have h14 : i₁ ≠ i₄ := by simp [i₁, i₄, Fin.ext_iff]
    have h23 : i₂ ≠ i₃ := by simp [i₂, i₃, Fin.ext_iff]
    have h24 : i₂ ≠ i₄ := by simp [i₂, i₄, Fin.ext_iff]
    have h34 : i₃ ≠ i₄ := by simp [i₃, i₄, Fin.ext_iff]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (n + 5) ↦
      i = i₁ ∨ i = i₂ ∨ i = i₃ ∨ i = i₄)]
    have hzero :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 5) ↦
            ¬ (i = i₁ ∨ i = i₂ ∨ i = i₃ ∨ i = i₄)), v i • M.row i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, i₁, i₂, i₃, i₄] at hi
      push Not at hi
      simp [v, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]
    have hfilt :
        Finset.univ.filter (fun i : Fin (n + 5) ↦ i = i₁ ∨ i = i₂ ∨ i = i₃ ∨ i = i₄) =
          {i₁, i₂, i₃, i₄} := by
      ext i
      simp
    rw [hzero, add_zero, hfilt,
      Finset.sum_insert (by simp [h12, h13, h14]),
      Finset.sum_insert (by simp [h23, h24]),
      Finset.sum_insert (by simp [h34]),
      Finset.sum_singleton]
    have hv1 : v i₁ = 1 := by simp [v, i₁]
    have hv2 : v i₂ = -Real.goldenRatio := by simp [v, i₂]
    have hv3 : v i₃ = Real.goldenRatio := by simp [v, i₃]
    have hv4 : v i₄ = -1 := by simp [v, i₄]
    rw [hv1, hv2, hv3, hv4, one_smul, neg_one_smul]
    abel
  rw [hsum, row_neg_goldenRatio_sub_adjMatrix_tildeRGraph n]
  ext j
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  ring

/-- `Real.goldenRatio⁻¹` belongs to the adjacency spectrum multiset of `tildeRGraph n` for all
`n : ℕ`. -/
theorem inv_goldenRatio_mem_spectrumMultiset_tildeRGraph (n : ℕ) :
    Real.goldenRatio⁻¹ ∈ (tildeRGraph n).spectrumMultiset := by
  let v : Fin (n + 5) → ℝ := fun i ↦
    if i.1 = 1 then 1
    else if i.1 = 2 then Real.goldenRatio⁻¹
    else if i.1 = 3 then -Real.goldenRatio⁻¹
    else if i.1 = 4 then -1
    else 0
  have hv : v ≠ 0 := by
    intro h0
    have h1 := congrFun h0 ⟨1, by omega⟩
    simp [v] at h1
  refine mem_spectrumMultiset_of_row_linear_rel (tildeRGraph n) Real.goldenRatio⁻¹ v hv ?_
  let M : Matrix (Fin (n + 5)) (Fin (n + 5)) ℝ :=
    Real.goldenRatio⁻¹ • 1 - (tildeRGraph n).adjMatrix ℝ
  have hsum :
      (∑ i : Fin (n + 5), v i • M.row i) =
        M.row ⟨1, by omega⟩ + Real.goldenRatio⁻¹ • M.row ⟨2, by omega⟩ +
          (-Real.goldenRatio⁻¹) • M.row ⟨3, by omega⟩ - M.row ⟨4, by omega⟩ := by
    let i₁ : Fin (n + 5) := ⟨1, by omega⟩
    let i₂ : Fin (n + 5) := ⟨2, by omega⟩
    let i₃ : Fin (n + 5) := ⟨3, by omega⟩
    let i₄ : Fin (n + 5) := ⟨4, by omega⟩
    have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
    have h13 : i₁ ≠ i₃ := by simp [i₁, i₃, Fin.ext_iff]
    have h14 : i₁ ≠ i₄ := by simp [i₁, i₄, Fin.ext_iff]
    have h23 : i₂ ≠ i₃ := by simp [i₂, i₃, Fin.ext_iff]
    have h24 : i₂ ≠ i₄ := by simp [i₂, i₄, Fin.ext_iff]
    have h34 : i₃ ≠ i₄ := by simp [i₃, i₄, Fin.ext_iff]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (n + 5) ↦
      i = i₁ ∨ i = i₂ ∨ i = i₃ ∨ i = i₄)]
    have hzero :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 5) ↦
            ¬ (i = i₁ ∨ i = i₂ ∨ i = i₃ ∨ i = i₄)), v i • M.row i = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, i₁, i₂, i₃, i₄] at hi
      push Not at hi
      simp [v, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2]
    have hfilt :
        Finset.univ.filter (fun i : Fin (n + 5) ↦ i = i₁ ∨ i = i₂ ∨ i = i₃ ∨ i = i₄) =
          {i₁, i₂, i₃, i₄} := by
      ext i
      simp
    rw [hzero, add_zero, hfilt,
      Finset.sum_insert (by simp [h12, h13, h14]),
      Finset.sum_insert (by simp [h23, h24]),
      Finset.sum_insert (by simp [h34]),
      Finset.sum_singleton]
    have hv1 : v i₁ = 1 := by simp [v, i₁]
    have hv2 : v i₂ = Real.goldenRatio⁻¹ := by simp [v, i₂]
    have hv3 : v i₃ = -Real.goldenRatio⁻¹ := by simp [v, i₃]
    have hv4 : v i₄ = -1 := by simp [v, i₄]
    rw [hv1, hv2, hv3, hv4, one_smul, neg_one_smul]
    abel
  rw [hsum, row_inv_goldenRatio_sub_adjMatrix_tildeRGraph n]
  ext j
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
  ring

/-- Every finite graph `G` in `\tilde{\mathcal{R}}` has `-Real.goldenRatio` in its adjacency
spectrum multiset. -/
theorem neg_goldenRatio_mem_spectrumMultiset_of_isSameVertexReseminant {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsSameVertexReseminant G) :
    -Real.goldenRatio ∈ G.spectrumMultiset := by
  obtain ⟨n, v₀, ⟨e⟩⟩ := hG
  have hcard : Fintype.card V = n + 5 := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_fin]
  obtain ⟨iso⟩ := nonempty_iso_tildeRGraph_of_isSameVertexReseminant ⟨n, v₀, ⟨e⟩⟩ n hcard
  rw [Iso.spectrumMultiset_eq iso]
  exact neg_goldenRatio_mem_spectrumMultiset_tildeRGraph n

/-- Every finite graph `G` in `\tilde{\mathcal{R}}` has `Real.goldenRatio⁻¹` in its adjacency
spectrum multiset. -/
theorem inv_goldenRatio_mem_spectrumMultiset_of_isSameVertexReseminant {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsSameVertexReseminant G) :
    Real.goldenRatio⁻¹ ∈ G.spectrumMultiset := by
  obtain ⟨n, v₀, ⟨e⟩⟩ := hG
  have hcard : Fintype.card V = n + 5 := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_fin]
  obtain ⟨iso⟩ := nonempty_iso_tildeRGraph_of_isSameVertexReseminant ⟨n, v₀, ⟨e⟩⟩ n hcard
  rw [Iso.spectrumMultiset_eq iso]
  exact inv_goldenRatio_mem_spectrumMultiset_tildeRGraph n

end GoldenRatioEigenvalues

/-! ### 3. Characteristic Polynomial of `\tilde{R}_n` -/

section TildeRCharpoly

/-- The cubic polynomial `X ^ 3 - (n + 1) * X ^ 2 - (n + 3) * X + (3 * n + 2)` governing the
three roots `θ₁ ≥ θ₂ ≥ θ₃` of `tildeRGraph n`. -/
@[expose] noncomputable def tildeRCubicPoly (n : ℕ) (R : Type*) [CommRing R] : R[X] :=
  Polynomial.X ^ 3 - ((n : R[X]) + 1) * Polynomial.X ^ 2 -
    ((n : R[X]) + 3) * Polynomial.X + (3 * (n : R[X]) + 2)

/-- Definitional expansion of `tildeRCubicPoly`. -/
theorem tildeRCubicPoly_def (n : ℕ) (R : Type*) [CommRing R] :
    tildeRCubicPoly n R =
      Polynomial.X ^ 3 - ((n : R[X]) + 1) * Polynomial.X ^ 2 -
        ((n : R[X]) + 3) * Polynomial.X + (3 * (n : R[X]) + 2) :=
  rfl

@[simp, grind =]
theorem tildeRCubicPoly_eval (n : ℕ) (R : Type*) [CommRing R] (x : R) :
    (tildeRCubicPoly n R).eval x =
      x ^ 3 - ((n : R) + 1) * x ^ 2 - ((n : R) + 3) * x + (3 * (n : R) + 2) := by
  rw [tildeRCubicPoly_def]
  simp

private lemma tildeRCubicPoly_eq_add_C (n : ℕ) (R : Type*) [CommRing R] :
    tildeRCubicPoly n R =
      Polynomial.X ^ 3 +
        (Polynomial.C (-((n : R) + 1)) * Polynomial.X ^ 2 +
          Polynomial.C (-((n : R) + 3)) * Polynomial.X + Polynomial.C (3 * (n : R) + 2)) := by
  rw [tildeRCubicPoly_def]
  simp only [map_neg, map_add, map_mul, map_one, map_ofNat, Polynomial.C_eq_natCast]
  ring

/-- Over any commutative ring `R`, `tildeRCubicPoly n R` is monic. -/
theorem tildeRCubicPoly_monic (n : ℕ) (R : Type*) [CommRing R] :
    (tildeRCubicPoly n R).Monic := by
  nontriviality R
  rw [tildeRCubicPoly_eq_add_C]
  refine (Polynomial.monic_X_pow 3).add_of_left ?_
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) ?_
  have hdeg3 : (Polynomial.X ^ 3 : R[X]).degree = 3 := by compute_degree!
  rw [hdeg3]
  refine max_lt (lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)) ?_ <;>
    compute_degree!

/-- Over any nontrivial commutative ring `R`, `tildeRCubicPoly n R` has degree `3`. -/
theorem tildeRCubicPoly_natDegree (n : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    (tildeRCubicPoly n R).natDegree = 3 := by
  rw [tildeRCubicPoly_eq_add_C]
  have hlt :
      (Polynomial.C (-((n : R) + 1)) * Polynomial.X ^ 2 +
        Polynomial.C (-((n : R) + 3)) * Polynomial.X +
        Polynomial.C (3 * (n : R) + 2)).natDegree < (Polynomial.X ^ 3 : R[X]).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_) <;>
        compute_degree!
    · compute_degree!
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

/-- Over any nontrivial commutative ring `R`, `tildeRCubicPoly n R` is nonzero. -/
theorem tildeRCubicPoly_ne_zero (n : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    tildeRCubicPoly n R ≠ 0 :=
  (tildeRCubicPoly_monic n R).ne_zero

@[simp, grind =]
theorem tildeRCubicPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (n : ℕ) :
    (tildeRCubicPoly n R).map f = tildeRCubicPoly n S := by
  rw [tildeRCubicPoly_def, tildeRCubicPoly_def]
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one, Polynomial.map_natCast, Polynomial.map_ofNat]

private lemma mulVec_adjugate_eq_of_mulVec_eq_smul {R : Type*} [CommRing R] [IsDomain R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (u : Fin m → R) {c d : R} (hc : c ≠ 0)
    (hAu : A *ᵥ u = c • u) (hdet : A.det = c * d) :
    A.adjugate *ᵥ u = d • u := by
  have h1 : c • (A.adjugate *ᵥ u) = c • (d • u) := by
    calc
      c • (A.adjugate *ᵥ u) = A.adjugate *ᵥ (c • u) := (Matrix.mulVec_smul A.adjugate c u).symm
      _ = A.adjugate *ᵥ (A *ᵥ u) := by rw [hAu]
      _ = (A.adjugate * A) *ᵥ u := Matrix.mulVec_mulVec u A.adjugate A
      _ = A.det • u := by rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (c * d) • u := by rw [hdet]
      _ = c • (d • u) := mul_smul c d u
  ext i : 1
  exact mul_left_cancel₀ hc (congrFun h1 i)

private noncomputable def tildeRPathBlock : Matrix (Fin 4) (Fin 4) ℤ[X] :=
  ![![Polynomial.X, -1, 0, 0], ![-1, Polynomial.X, -1, 0],
    ![0, -1, Polynomial.X, -1], ![0, 0, -1, Polynomial.X]]

private lemma tildeRPathBlock_det :
    tildeRPathBlock.det = Polynomial.X ^ 4 - 3 * Polynomial.X ^ 2 + 1 := by
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.isValue, Fin.succAbove,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  simp [tildeRPathBlock]
  ring

private lemma tildeRPathBlock_sub_vecMulVec_det :
    (tildeRPathBlock - Matrix.vecMulVec ![1, 0, 0, 1] ![1, 0, 0, 1]).det =
      Polynomial.X ^ 4 - 2 * Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 + 4 * Polynomial.X - 1 := by
  have hdet :
      (tildeRPathBlock - Matrix.vecMulVec ![1, 0, 0, 1] ![1, 0, 0, 1]).det =
        Matrix.det (Matrix.of
          ![![Polynomial.X - 1, -1, 0, -1], ![-1, Polynomial.X, -1, 0],
            ![0, -1, Polynomial.X, -1], ![-1, 0, -1, Polynomial.X - 1]]) := by
    congr 1
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.sub_apply, Matrix.vecMulVec_apply]
    fin_cases i <;> fin_cases j <;> simp [tildeRPathBlock]
  rw [hdet, Matrix.det_succ_column_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.isValue, Fin.succAbove,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  simp
  ring

private lemma tildeR_top_charmatrix_mulVec_one (n : ℕ) :
    (((⊤ : SimpleGraph (Fin (n + 1))).adjMatrix ℤ).charmatrix) *ᵥ (fun _ ↦ 1) =
      (Polynomial.X - (n : ℤ[X])) • (fun _ ↦ 1) := by
  ext i : 1
  rw [Matrix.mulVec, dotProduct]
  have hterm :
      (∑ j : Fin (n + 1),
          (((⊤ : SimpleGraph (Fin (n + 1))).adjMatrix ℤ).charmatrix) i j * (1 : ℤ[X])) =
        ∑ j : Fin (n + 1), (if j = i then Polynomial.X else (-1 : ℤ[X])) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.charmatrix_apply, adjMatrix_apply, top_adj, mul_one,
      Matrix.diagonal_apply]
    by_cases hji : j = i
    · subst hji; simp
    · have hij : i ≠ j := Ne.symm hji
      simp [hji, hij]
  have hsum_ite :
      (∑ j : Fin (n + 1), if j = i then Polynomial.X else (-1 : ℤ[X])) =
        Polynomial.X + ∑ _j ∈ Finset.univ.erase i, (-1 : ℤ[X]) := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun j : Fin (n + 1) ↦ if j = i then Polynomial.X else (-1 : ℤ[X]))
      (Finset.mem_univ i), ite_eq_left rfl]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact ite_eq_right (Finset.mem_erase.mp hj).1
  have hsub : (∑ _j ∈ Finset.univ.erase i, (-1 : ℤ[X])) = -(n : ℤ[X]) := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, mul_neg_one]
  rw [hterm, hsum_ite, hsub, Pi.smul_apply, smul_eq_mul, mul_one, sub_eq_add_neg]

private lemma charpoly_adjMatrix_tildeRGraph_int (n : ℕ) :
    ((tildeRGraph n).adjMatrix ℤ).charpoly =
      tildeRCubicPoly n ℤ * (Polynomial.X + 1) ^ n * (Polynomial.X ^ 2 + Polynomial.X - 1) := by
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ[X] :=
    ((⊤ : SimpleGraph (Fin (n + 1))).adjMatrix ℤ).charmatrix
  let u₁ : Fin (n + 1) → ℤ[X] := fun _ ↦ 1
  let v₄ : Fin 4 → ℤ[X] := ![1, 0, 0, 1]
  have hre :
      Matrix.reindex (tildeREquiv n) (tildeREquiv n) (((tildeRGraph n).adjMatrix ℤ).charmatrix) =
        Matrix.fromBlocks A (-Matrix.vecMulVec u₁ v₄) (-Matrix.vecMulVec v₄ u₁)
          tildeRPathBlock := by
    ext (i | i) (j | j) : 2
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.charmatrix_apply, Matrix.diagonal_apply, adjMatrix_apply, top_adj, ne_eq,
        tildeRGraph_adj_symm_inl_inl, (tildeREquiv n).symm.injective.eq_iff, Sum.inl.injEq, A]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂,
        Matrix.neg_apply, Matrix.vecMulVec_apply, Matrix.charmatrix_apply, Matrix.diagonal_apply,
        adjMatrix_apply, tildeRGraph_adj_symm_inl_inr, u₁]
      fin_cases j <;> simp [v₄]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁,
        Matrix.neg_apply, Matrix.vecMulVec_apply, Matrix.charmatrix_apply, Matrix.diagonal_apply,
        adjMatrix_apply, tildeRGraph_adj_symm_inr_inl, u₁]
      fin_cases i <;> simp [v₄]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂,
        Matrix.charmatrix_apply, Matrix.diagonal_apply, adjMatrix_apply,
        tildeRGraph_adj_symm_inr_inr, (tildeREquiv n).symm.injective.eq_iff, Sum.inr.injEq]
      fin_cases i <;> fin_cases j <;> simp [tildeRPathBlock]
  have hA_det : A.det = (Polynomial.X - (n : ℤ[X])) * (Polynomial.X + 1) ^ n := by
    have hne : Nonempty (Fin (n + 1)) := ⟨⟨0, by omega⟩⟩
    have htop := charpoly_adjMatrix_top (V := Fin (n + 1)) ℤ
    rw [Fintype.card_fin, Nat.add_sub_cancel, Matrix.charpoly] at htop
    exact htop
  have hXn_ne : Polynomial.X - (n : ℤ[X]) ≠ 0 := by
    simpa [Polynomial.C_eq_natCast] using Polynomial.X_sub_C_ne_zero (n : ℤ)
  have hAdj_u : A.adjugate *ᵥ u₁ = (Polynomial.X + 1) ^ n • u₁ :=
    mulVec_adjugate_eq_of_mulVec_eq_smul A u₁ hXn_ne
      (tildeR_top_charmatrix_mulVec_one n) hA_det
  have huAu : u₁ ⬝ᵥ (A.adjugate *ᵥ u₁) = ((n : ℤ[X]) + 1) * (Polynomial.X + 1) ^ n := by
    rw [hAdj_u, dotProduct_smul, smul_eq_mul]
    have hdot : u₁ ⬝ᵥ u₁ = (n : ℤ[X]) + 1 := by
      simp [dotProduct, u₁, Finset.sum_const, Fintype.card_fin]
    rw [hdot, mul_comm]
  have hvBv : v₄ ⬝ᵥ (tildeRPathBlock.adjugate *ᵥ v₄) =
      2 * Polynomial.X ^ 3 - 4 * Polynomial.X + 2 := by
    have hsub := Matrix.det_sub_vecMulVec_adjugate tildeRPathBlock v₄ v₄
    rw [tildeRPathBlock_det, tildeRPathBlock_sub_vecMulVec_det] at hsub
    linear_combination hsub
  calc
    ((tildeRGraph n).adjMatrix ℤ).charpoly
        = (((tildeRGraph n).adjMatrix ℤ).charmatrix).det := rfl
    _ = (Matrix.reindex (tildeREquiv n) (tildeREquiv n)
          (((tildeRGraph n).adjMatrix ℤ).charmatrix)).det :=
        (Matrix.det_reindex_self (tildeREquiv n) _).symm
    _ = (Matrix.fromBlocks A (-Matrix.vecMulVec u₁ v₄) (-Matrix.vecMulVec v₄ u₁)
          tildeRPathBlock).det := by rw [hre]
    _ = A.det * tildeRPathBlock.det -
          (u₁ ⬝ᵥ (A.adjugate *ᵥ u₁)) * (v₄ ⬝ᵥ (tildeRPathBlock.adjugate *ᵥ v₄)) :=
        Matrix.det_fromBlocks_neg_vecMulVec A tildeRPathBlock u₁ u₁ v₄ v₄
    _ = tildeRCubicPoly n ℤ * (Polynomial.X + 1) ^ n * (Polynomial.X ^ 2 + Polynomial.X - 1) := by
        rw [hA_det, tildeRPathBlock_det, huAu, hvBv, tildeRCubicPoly_def]
        ring

/-- Over any commutative ring `R`, the monic adjacency characteristic polynomial of `tildeRGraph n`
factors as
`tildeRCubicPoly n R * (X + 1) ^ n * (X ^ 2 + X - 1)`. -/
theorem charpoly_adjMatrix_tildeRGraph (n : ℕ) (R : Type*) [CommRing R] :
    ((tildeRGraph n).adjMatrix R).charpoly =
      tildeRCubicPoly n R * (Polynomial.X + 1) ^ n * (Polynomial.X ^ 2 + Polynomial.X - 1) := by
  have hadj : (tildeRGraph n).adjMatrix R =
      ((tildeRGraph n).adjMatrix ℤ).map (Int.castRingHom R) := by
    ext i j
    simp [adjMatrix_apply]
  rw [hadj, Matrix.charpoly_map, charpoly_adjMatrix_tildeRGraph_int n]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_one, tildeRCubicPoly_map]

/-- Over any commutative ring `R`, every finite graph `G` in `\tilde{\mathcal{R}}` on `n + 5`
vertices has the same adjacency characteristic polynomial as `tildeRGraph n`. -/
theorem charpoly_adjMatrix_of_isSameVertexReseminant {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsSameVertexReseminant G)
    (n : ℕ) (hcard : Fintype.card V = n + 5) (R : Type*) [CommRing R] :
    (G.adjMatrix R).charpoly =
      tildeRCubicPoly n R * (Polynomial.X + 1) ^ n * (Polynomial.X ^ 2 + Polynomial.X - 1) := by
  obtain ⟨e⟩ := nonempty_iso_tildeRGraph_of_isSameVertexReseminant hG n hcard
  rw [e.charpoly_adjMatrix_eq R, charpoly_adjMatrix_tildeRGraph]

end TildeRCharpoly

end Papers.arxiv_2011_08938
