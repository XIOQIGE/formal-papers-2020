module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dániel Korándi, Alexander Roberts, Alex
   Scott, "Exact stability for Tur\'an's Theorem", arXiv:2004.10685,
   https://arxiv.org/abs/2004.10685, DOI: https://doi.org/10.19086/aic.31079. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.BrouwerStability
public import PaperLib.Combinatorics.ExtremalGraphTheory.MultipartiteEditDistance
public import Mathlib.Combinatorics.SimpleGraph.FiveWheelLike

import PaperLib.Combinatorics.ExtremalGraphTheory.TriangleStability
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complete Pentagon-r-Partite (CPR) and Pentagonal Turán Graphs

This module formalizes the base graph `L_r`, its vertex blow-ups `L_r[x, y, y, n_1, ..., n_r]`
(`CPR_r` graphs when `x ≤ y ≤ n_i`), pentagonal Turán graphs, `K_{r+1}`-freeness, edge formulas,
Corollary 2.6 (`D_r(G) = x y`), and Lemma 2.7 (the benchmark `CPR_r` construction) from
Sections 1 and 2 of Korándi, Roberts, and Scott (`arXiv:2004.10685`):

## Main declarations

- `pentagonalTuranSeed`, `cprSizes`, `CPRVertex`, `cprGraph`, `IsCPR`, `ptgPartSize`,
  `IsPentagonalTuran`, `IsCPRGraph`, `IsPentagonalTuranGraph`, `cprGraph_cliqueFree`.
- `card_cprVertex`, `card_edgeFinset_cprGraph_eq_std`, `card_edgeFinset_cprGraph_eq_symm_int`,
  `card_edgeFinset_cprGraph_add_sq_le_turanNumber`, `partiteDist_cprGraph`, `partiteDist_eq_of_iso`,
  `partiteDist_of_isCPRGraph`, `cprGraphOnFin`, `equipartitionSize`, `exists_cprGraph_sample`.

## Source correspondence

- Section 1 (`fig:ptg`): `pentagonalTuranSeed`, `cprGraph`, `IsCPR`, `IsPentagonalTuran`,
  `IsCPRGraph`, `IsPentagonalTuranGraph`, `cprGraph_cliqueFree`.
-  (Corollary 2.6): `partiteDist_cprGraph`, `partiteDist_of_isCPRGraph`.
-  (Lemma 2.7): `exists_cprGraph_sample`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2004_10685

/-! ### 1. Base Graph `L_r`, Blow-Ups, and Predicate Definitions -/

/-- Base graph `L_r` on `Fin 5 ⊕ Fin (r - 2)`: `Sum.inl 0..4` represent `X, Y_1, Z_2, Z_1, Y_2`
inducing `cycleGraph 5`, while `Sum.inr k` represents `Z_{k+3}` joined to every other vertex. -/
def pentagonalTuranSeed (r : ℕ) : SimpleGraph (Fin 5 ⊕ Fin (r - 2)) where
  Adj
    | Sum.inl a, Sum.inl b => (SimpleGraph.cycleGraph 5).Adj a b
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | Sum.inr a, Sum.inr b => a ≠ b
  symm := ⟨by
    rintro (a | a) (b | b) hab
    · exact hab.symm
    · trivial
    · trivial
    · exact hab.symm⟩
  loopless := ⟨by
    rintro (a | a) ha
    · exact (SimpleGraph.cycleGraph 5).loopless.irrefl a ha
    · exact ha rfl⟩

/-- Decidability instance for adjacency in `pentagonalTuranSeed r`. -/
instance instDecidableRelPentagonalTuranSeedAdj (r : ℕ) :
    DecidableRel (pentagonalTuranSeed r).Adj
  | Sum.inl a, Sum.inl b => inferInstanceAs (Decidable ((SimpleGraph.cycleGraph 5).Adj a b))
  | Sum.inl _, Sum.inr _ => isTrue trivial
  | Sum.inr _, Sum.inl _ => isTrue trivial
  | Sum.inr a, Sum.inr b => inferInstanceAs (Decidable (a ≠ b))

@[simp]
lemma pentagonalTuranSeed_adj_inl_inl (r : ℕ) (a b : Fin 5) :
    (pentagonalTuranSeed r).Adj (Sum.inl a) (Sum.inl b) ↔ (SimpleGraph.cycleGraph 5).Adj a b :=
  Iff.rfl

@[simp]
lemma pentagonalTuranSeed_adj_inl_inr (r : ℕ) (a : Fin 5) (b : Fin (r - 2)) :
    (pentagonalTuranSeed r).Adj (Sum.inl a) (Sum.inr b) :=
  trivial

@[simp]
lemma pentagonalTuranSeed_adj_inr_inl (r : ℕ) (a : Fin (r - 2)) (b : Fin 5) :
    (pentagonalTuranSeed r).Adj (Sum.inr a) (Sum.inl b) :=
  trivial

@[simp]
lemma pentagonalTuranSeed_adj_inr_inr (r : ℕ) (a b : Fin (r - 2)) :
    (pentagonalTuranSeed r).Adj (Sum.inr a) (Sum.inr b) ↔ a ≠ b :=
  Iff.rfl

private lemma card_isClique_cycleGraph_five_le (S : Finset (Fin 5))
    (hS : (SimpleGraph.cycleGraph 5).IsClique (S : Set (Fin 5))) :
    S.card ≤ 2 := by
  by_contra hgt
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ S.card)
  exact SimpleGraph.cycleGraph_five_cliqueFree_three T ⟨Set.Pairwise.mono hTS hS, hTcard⟩

/-- For `r ≥ 2`, `pentagonalTuranSeed r` is `K_{r+1}`-free. -/
theorem pentagonalTuranSeed_cliqueFree {r : ℕ} (hr : 2 ≤ r) :
    (pentagonalTuranSeed r).CliqueFree (r + 1) := by
  intro C hC
  let A : Finset (Fin 5) := Finset.univ.filter fun a ↦ Sum.inl a ∈ C
  let B : Finset (Fin (r - 2)) := Finset.univ.filter fun b ↦ Sum.inr b ∈ C
  have hA : A.card ≤ 2 := card_isClique_cycleGraph_five_le A fun a ha b hb hab ↦ by
    rw [Finset.mem_coe, Finset.mem_filter] at ha hb
    exact hC.1 ha.2 hb.2 (fun h ↦ hab (Sum.inl.inj h))
  have hB : B.card ≤ r - 2 := by
    simpa [B] using (Finset.card_filter_le (Finset.univ : Finset (Fin (r - 2)))
      (fun b ↦ Sum.inr b ∈ C))
  have hcov : C ⊆ A.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ B.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    rintro (a | b) hx
    · exact Finset.mem_union_left _
        (Finset.mem_map.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_map.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
  have hC_le : C.card ≤ A.card + B.card :=
    (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans_eq (by simp))
  have hcard := hC.2
  omega

/-- Fiber sizes of `L_r[x, y, y, n_1, ..., n_r]` on `Fin 5 ⊕ Fin (r - 2)` (totalized cleanly for
`r < 2`). -/
def cprSizes (r x y : ℕ) (n : Fin r → ℕ) : Fin 5 ⊕ Fin (r - 2) → ℕ
  | Sum.inl 0 => x
  | Sum.inl 1 => y
  | Sum.inl 2 => if h : 1 < r then n ⟨1, h⟩ else 0
  | Sum.inl 3 => if h : 0 < r then n ⟨0, h⟩ else 0
  | Sum.inl 4 => y
  | Sum.inr k => if h : k.1 + 2 < r then n ⟨k.1 + 2, h⟩ else 0

/-- Vertex type of `L_r[x, y, y, n_1, ..., n_r]`. -/
abbrev CPRVertex (r x y : ℕ) (n : Fin r → ℕ) : Type :=
  Σ w : Fin 5 ⊕ Fin (r - 2), Fin (cprSizes r x y n w)

/-- Explicit graph blow-up `L_r[x, y, y, n_1, ..., n_r]`. -/
def cprGraph (r x y : ℕ) (n : Fin r → ℕ) : SimpleGraph (CPRVertex r x y n) :=
  (pentagonalTuranSeed r).blowup (cprSizes r x y n)

/-- Decidability instance for adjacency in `cprGraph r x y n`. -/
instance instDecidableRelCprGraphAdj (r x y : ℕ) (n : Fin r → ℕ) :
    DecidableRel (cprGraph r x y n).Adj :=
  SimpleGraph.instDecidableRelBlowupAdj (pentagonalTuranSeed r) (cprSizes r x y n)

/-- Parameter condition `x ≤ y ≤ n_i` for a `CPR_r` graph. -/
def IsCPR {r : ℕ} (x y : ℕ) (n : Fin r → ℕ) : Prop :=
  x ≤ y ∧ ∀ i : Fin r, y ≤ n i

/-- Standard-partition class sizes `x + y + n_1, x + y + n_2, n_3, ..., n_r` (0-indexed). -/
def ptgPartSize {r : ℕ} (x y : ℕ) (n : Fin r → ℕ) (i : Fin r) : ℕ :=
  if i.1 = 0 then x + y + n i
  else if i.1 = 1 then x + y + n i
  else n i

/-- Parameter condition for a pentagonal Turán graph: `IsCPR` plus `ptgPartSize` differing by at
most `1`. -/
def IsPentagonalTuran {r : ℕ} (x y : ℕ) (n : Fin r → ℕ) : Prop :=
  IsCPR x y n ∧ ∀ i j : Fin r, ptgPartSize x y n i ≤ ptgPartSize x y n j + 1

/-- Predicate stating that `G` is a `CPR_r` graph (`L_r[x, y, y, n_1, ..., n_r]` with
`x ≤ y ≤ n_i`). -/
def IsCPRGraph {W : Type*} (r : ℕ) (G : SimpleGraph W) : Prop :=
  ∃ (x y : ℕ) (n : Fin r → ℕ), IsCPR x y n ∧ Nonempty (G ≃g cprGraph r x y n)

/-- Predicate stating that `G` is a pentagonal Turán graph. -/
def IsPentagonalTuranGraph {W : Type*} (r : ℕ) (G : SimpleGraph W) : Prop :=
  ∃ (x y : ℕ) (n : Fin r → ℕ), IsPentagonalTuran x y n ∧ Nonempty (G ≃g cprGraph r x y n)

/-- Every pentagonal Turán graph is a `CPR_r` graph. -/
lemma isCPRGraph_of_isPentagonalTuranGraph {W : Type*} {r : ℕ} {G : SimpleGraph W}
    (h : IsPentagonalTuranGraph r G) : IsCPRGraph r G :=
  let ⟨x, y, n, hptg, hiso⟩ := h
  ⟨x, y, n, hptg.1, hiso⟩

/-- Every `cprGraph r x y n` (`r ≥ 2`) is `K_{r+1}`-free. -/
theorem cprGraph_cliqueFree {r : ℕ} (hr : 2 ≤ r) (x y : ℕ) (n : Fin r → ℕ) :
    (cprGraph r x y n).CliqueFree (r + 1) :=
  SimpleGraph.cliqueFree_blowup_of_cliqueFree (pentagonalTuranSeed_cliqueFree hr)

/-! ### 2. Vertex and Edge Counting on `cprGraph` -/

private lemma sum_fin_sub_two_eq_sum_filter {r : ℕ} (hr : 2 ≤ r) (f : Fin r → ℕ) :
    (∑ k : Fin (r - 2), f ⟨k.1 + 2, by omega⟩) =
      ∑ i : Fin r, if 2 ≤ i.1 then f i else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun k _ ↦ ⟨k.1 + 2, by omega⟩)
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
    (fun k₁ _ k₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun i hi ↦ ?_) (fun _ _ ↦ rfl)
  rw [Finset.mem_filter] at hi
  exact ⟨⟨i.1 - 2, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩

/-- Splits a sum over `Fin r` (`r ≥ 2`) into its `0`, `1`, and `≥ 2` terms. -/
lemma sum_fin_split_two {r : ℕ} (hr : 2 ≤ r) (f : Fin r → ℕ) :
    (∑ i : Fin r, f i) =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + ∑ i : Fin r, if 2 ≤ i.1 then f i else 0 := by
  have hpart : ∀ i : Fin r,
      f i = (if i.1 = 0 then f i else 0) + (if i.1 = 1 then f i else 0) +
        (if 2 ≤ i.1 then f i else 0) := fun i ↦ by
    split_ifs <;> omega
  conv_lhs => arg 2; ext i; rw [hpart i]
  simp_rw [Finset.sum_add_distrib]
  have hs0 : (∑ i : Fin r, if i.1 = 0 then f i else 0) = f ⟨0, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro i _ hi
      exact ite_eq_right fun h ↦ False.elim (hi (Fin.ext h))
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hs1 : (∑ i : Fin r, if i.1 = 1 then f i else 0) = f ⟨1, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨1, by omega⟩]
    · simp
    · intro i _ hi
      exact ite_eq_right fun h ↦ False.elim (hi (Fin.ext h))
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hs0, hs1]

/-- Vertex count of `cprGraph r x y n` for `r ≥ 2`. -/
theorem card_cprVertex {r : ℕ} (hr : 2 ≤ r) (x y : ℕ) (n : Fin r → ℕ) :
    Fintype.card (CPRVertex r x y n) = x + 2 * y + ∑ i : Fin r, n i := by
  simp only [CPRVertex, Fintype.card_sigma, Fintype.card_fin]
  rw [Fintype.sum_sum_type, Fin.sum_univ_five]
  have h01 : (0 : ℕ) < r := by omega
  have h11 : (1 : ℕ) < r := by omega
  have hR : (∑ k : Fin (r - 2), cprSizes r x y n (Sum.inr k)) =
      ∑ k : Fin (r - 2), n ⟨k.1 + 2, by omega⟩ := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [cprSizes, show k.1 + 2 < r by omega]
  rw [hR]
  simp only [cprSizes, h01, h11, dite_true]
  rw [sum_fin_sub_two_eq_sum_filter hr n, sum_fin_split_two hr n]
  ring

private lemma sum_pair_lt_tail_congr {r : ℕ} {f g : Fin r → ℕ}
    (h : ∀ i : Fin r, 2 ≤ i.1 → f i = g i) :
    (∑ i : Fin r, ∑ j : Fin r, if 2 ≤ i.1 ∧ i < j then f i * f j else 0) =
      ∑ i : Fin r, ∑ j : Fin r, if 2 ≤ i.1 ∧ i < j then g i * g j else 0 := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : 2 ≤ i.1 ∧ i < j
  · have hj : 2 ≤ j.1 := by have : i.1 < j.1 := hij.2; omega
    simp [hij, h i hij.1, h j hj]
  · simp [hij]

/-- Splits the off-diagonal sum `∑_{i < j} T i * T j` (`r ≥ 2`) around indices `0` and `1`. -/
lemma sum_pair_lt_split_two {r : ℕ} (hr : 2 ≤ r) (T : Fin r → ℕ) :
    (∑ i : Fin r, ∑ j : Fin r, if i < j then T i * T j else 0) =
      T ⟨0, by omega⟩ * T ⟨1, by omega⟩ +
      (T ⟨0, by omega⟩ + T ⟨1, by omega⟩) * (∑ j : Fin r, if 2 ≤ j.1 then T j else 0) +
      ∑ i : Fin r, ∑ j : Fin r, if 2 ≤ i.1 ∧ i < j then T i * T j else 0 := by
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  have h01 : i₀ < i₁ := by simp [i₀, i₁, Fin.lt_def]
  have houter : ∀ i : Fin r,
      (∑ j : Fin r, if i < j then T i * T j else 0) =
        (if i.1 = 0 then ∑ j : Fin r, if i₀ < j then T i₀ * T j else 0 else 0) +
        (if i.1 = 1 then ∑ j : Fin r, if i₁ < j then T i₁ * T j else 0 else 0) +
        (if 2 ≤ i.1 then ∑ j : Fin r, if i < j then T i * T j else 0 else 0) := fun i ↦ by
    rcases Nat.lt_trichotomy i.1 1 with hi0 | hi1 | hi2
    · have hi : i = i₀ := Fin.ext (by simp [i₀]; omega)
      subst hi
      simp [i₀]
    · have hi : i = i₁ := Fin.ext (by simp [i₁, hi1])
      subst hi
      simp [i₁]
    · have h0 : i.1 ≠ 0 := by omega
      have h1 : i.1 ≠ 1 := by omega
      simp [h0, h1, hi2]
  conv_lhs => arg 2; ext i; rw [houter i]
  simp_rw [Finset.sum_add_distrib]
  have hs0 :
      (∑ i : Fin r, if i.1 = 0 then ∑ j : Fin r, if i₀ < j then T i₀ * T j else 0 else 0) =
        ∑ j : Fin r, if i₀ < j then T i₀ * T j else 0 := by
    rw [Finset.sum_eq_single i₀]
    · simp [i₀]
    · intro i _ hi
      exact ite_eq_right fun h ↦ False.elim (hi (Fin.ext h))
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hs1 :
      (∑ i : Fin r, if i.1 = 1 then ∑ j : Fin r, if i₁ < j then T i₁ * T j else 0 else 0) =
        ∑ j : Fin r, if i₁ < j then T i₁ * T j else 0 := by
    rw [Finset.sum_eq_single i₁]
    · simp [i₁]
    · intro i _ hi
      exact ite_eq_right fun h ↦ False.elim (hi (Fin.ext h))
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hs2 :
      (∑ i : Fin r, if 2 ≤ i.1 then ∑ j : Fin r, if i < j then T i * T j else 0 else 0) =
        ∑ i : Fin r, ∑ j : Fin r, if 2 ≤ i.1 ∧ i < j then T i * T j else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : 2 ≤ i.1 <;> simp [hi]
  have hj0 :
      (∑ j : Fin r, if i₀ < j then T i₀ * T j else 0) =
        T i₀ * T i₁ + T i₀ * ∑ j : Fin r, if 2 ≤ j.1 then T j else 0 := by
    rw [Finset.mul_sum]
    have hpt : ∀ j : Fin r,
        (if i₀ < j then T i₀ * T j else 0) =
          (if j = i₁ then T i₀ * T i₁ else 0) + (if 2 ≤ j.1 then T i₀ * T j else 0) := fun j ↦ by
      rcases Nat.lt_trichotomy j.1 1 with hj0' | hj1 | hj2
      · have hj : j = i₀ := Fin.ext (by simp [i₀]; omega)
        subst hj; simp [i₀, i₁]
      · have hj : j = i₁ := Fin.ext (by simp [i₁, hj1])
        subst hj; simp [h01, i₁]
      · have hne1 : j ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; simp [i₁] at this; omega
        have hlt0 : i₀ < j := by simp [i₀, Fin.lt_def]; omega
        simp [hlt0, hne1, hj2]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, reduceIte,
      mul_ite, mul_zero]
  have hj1 :
      (∑ j : Fin r, if i₁ < j then T i₁ * T j else 0) =
        T i₁ * ∑ j : Fin r, if 2 ≤ j.1 then T j else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hiff : i₁ < j ↔ 2 ≤ j.1 := by simp [i₁, Fin.lt_def]; omega
    simp [hiff]
  rw [hs0, hs1, hs2, hj0, hj1]
  ring

private lemma two_mul_sum_pair_lt_eq_sum_ne {r : ℕ} (T : Fin r → ℕ) :
    2 * (∑ i : Fin r, ∑ j : Fin r, if i < j then T i * T j else 0) =
      ∑ i : Fin r, ∑ j : Fin r, if i ≠ j then T i * T j else 0 := by
  have h1 :
      (∑ i : Fin r, ∑ j : Fin r, if i ≠ j then T i * T j else 0) =
        (∑ i : Fin r, ∑ j : Fin r, if i < j then T i * T j else 0) +
        (∑ i : Fin r, ∑ j : Fin r, if j < i then T i * T j else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hne : i ≠ j := hij.ne
      have hnot : ¬ j < i := hij.not_gt
      simp [hij, hne, hnot]
    · simp
    · have hne : i ≠ j := hji.ne'
      have hnot : ¬ i < j := hji.not_gt
      simp [hji, hne, hnot]
  have h2 :
      (∑ i : Fin r, ∑ j : Fin r, if j < i then T i * T j else 0) =
        ∑ i : Fin r, ∑ j : Fin r, if i < j then T i * T j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm]
  omega

private lemma cycleGraph5_adj_iff :
    ∀ a b : Fin 5, (SimpleGraph.cycleGraph 5).Adj a b ↔
      (a = 0 ∧ (b = 1 ∨ b = 4)) ∨ (a = 1 ∧ (b = 0 ∨ b = 2)) ∨
      (a = 2 ∧ (b = 1 ∨ b = 3)) ∨ (a = 3 ∧ (b = 2 ∨ b = 4)) ∨
      (a = 4 ∧ (b = 3 ∨ b = 0)) := by
  decide

private lemma card_edgeFinset_cprGraph_raw {r : ℕ} (hr : 2 ≤ r) (x y : ℕ) (n : Fin r → ℕ) :
    (cprGraph r x y n).edgeFinset.card =
      2 * x * y + y * n ⟨0, by omega⟩ + y * n ⟨1, by omega⟩ + n ⟨0, by omega⟩ * n ⟨1, by omega⟩ +
      (x + 2 * y + n ⟨0, by omega⟩ + n ⟨1, by omega⟩) *
        (∑ j : Fin r, if 2 ≤ j.1 then n j else 0) +
      ∑ i : Fin r, ∑ j : Fin r, if 2 ≤ i.1 ∧ i < j then n i * n j else 0 := by
  have h01 : (0 : ℕ) < r := by omega
  have h11 : (1 : ℕ) < r := by omega
  have hcard_blow : (cprGraph r x y n).edgeFinset.card =
      ((pentagonalTuranSeed r).blowup (cprSizes r x y n)).edgeFinset.card := by
    refine Finset.card_bij (fun e _ ↦ e) (fun e he ↦ ?_) (fun _ _ _ _ h ↦ h) (fun e he ↦ ?_)
    · induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he ⊢
      exact he
    · induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeFinset] at he
      exact ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr he, rfl⟩
  have h2e :
      2 * ((pentagonalTuranSeed r).blowup (cprSizes r x y n)).edgeFinset.card =
        2 * (2 * x * y + y * n ⟨0, by omega⟩ + y * n ⟨1, by omega⟩ +
          n ⟨0, by omega⟩ * n ⟨1, by omega⟩ +
          (x + 2 * y + n ⟨0, by omega⟩ + n ⟨1, by omega⟩) *
            (∑ j : Fin r, if 2 ≤ j.1 then n j else 0) +
          ∑ i : Fin r, ∑ j : Fin r, if 2 ≤ i.1 ∧ i < j then n i * n j else 0) := by
    rw [SimpleGraph.two_mul_card_edgeFinset_blowup]
    rw [Fintype.sum_sum_type]
    simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib, pentagonalTuranSeed_adj_inl_inl,
      pentagonalTuranSeed_adj_inl_inr, pentagonalTuranSeed_adj_inr_inl,
      pentagonalTuranSeed_adj_inr_inr, reduceIte]
    have h55 :
        (∑ a : Fin 5, ∑ b : Fin 5,
          if (SimpleGraph.cycleGraph 5).Adj a b then
            cprSizes r x y n (Sum.inl a) * cprSizes r x y n (Sum.inl b)
          else 0) =
          4 * x * y + 2 * y * n ⟨0, by omega⟩ + 2 * y * n ⟨1, by omega⟩ +
            2 * n ⟨0, by omega⟩ * n ⟨1, by omega⟩ := by
      simp_rw [cycleGraph5_adj_iff]
      rw [Fin.sum_univ_five]
      simp_rw [Fin.sum_univ_five]
      simp [cprSizes, h01, h11]
      ring
    have hsumL : (∑ a : Fin 5, cprSizes r x y n (Sum.inl a)) =
        x + 2 * y + n ⟨0, by omega⟩ + n ⟨1, by omega⟩ := by
      rw [Fin.sum_univ_five]
      simp only [cprSizes, h01, h11, dite_true]
      ring
    have hsumR : (∑ k : Fin (r - 2), cprSizes r x y n (Sum.inr k)) =
        ∑ j : Fin r, if 2 ≤ j.1 then n j else 0 := by
      rw [← sum_fin_sub_two_eq_sum_filter hr n]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [cprSizes, show k.1 + 2 < r by omega]
    have h5R :
        (∑ a : Fin 5, ∑ k : Fin (r - 2),
          cprSizes r x y n (Sum.inl a) * cprSizes r x y n (Sum.inr k)) =
          (x + 2 * y + n ⟨0, by omega⟩ + n ⟨1, by omega⟩) *
            (∑ j : Fin r, if 2 ≤ j.1 then n j else 0) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsumL, hsumR]
    have hR5 :
        (∑ k : Fin (r - 2), ∑ a : Fin 5,
          cprSizes r x y n (Sum.inr k) * cprSizes r x y n (Sum.inl a)) =
          (x + 2 * y + n ⟨0, by omega⟩ + n ⟨1, by omega⟩) *
            (∑ j : Fin r, if 2 ≤ j.1 then n j else 0) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hsumL, hsumR, mul_comm]
    have hRR :
        (∑ k : Fin (r - 2), ∑ l : Fin (r - 2),
          if k ≠ l then cprSizes r x y n (Sum.inr k) * cprSizes r x y n (Sum.inr l) else 0) =
          2 * ∑ i : Fin r, ∑ j : Fin r, if 2 ≤ i.1 ∧ i < j then n i * n j else 0 := by
      let m' : Fin r → ℕ := fun i ↦ if 2 ≤ i.1 then n i else 0
      have hm'_eq :
          (∑ i : Fin r, ∑ j : Fin r, if 2 ≤ i.1 ∧ i < j then n i * n j else 0) =
            ∑ i : Fin r, ∑ j : Fin r, if i < j then m' i * m' j else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hi : 2 ≤ i.1
        · by_cases hij : i < j
          · have hj : 2 ≤ j.1 := (lt_of_le_of_lt hi hij).le
            simp [m', hi, hij, hj]
          · simp [hi, hij]
        · simp [m', hi]
      rw [hm'_eq, two_mul_sum_pair_lt_eq_sum_ne m']
      have hbij : ∀ a : Fin (r - 2),
          (∑ b : Fin (r - 2),
            if a ≠ b then cprSizes r x y n (Sum.inr a) * cprSizes r x y n (Sum.inr b) else 0) =
          ∑ j : Fin r, if (⟨a.1 + 2, by omega⟩ : Fin r) ≠ j then
            n ⟨a.1 + 2, by omega⟩ * m' j else 0 := fun a ↦ by
        let f : Fin r → ℕ := fun j ↦
          if (⟨a.1 + 2, by omega⟩ : Fin r) ≠ j then n ⟨a.1 + 2, by omega⟩ * m' j else 0
        have hzero : ∀ j : Fin r, ¬ 2 ≤ j.1 → f j = 0 := fun j hj ↦ by
          have hne : (⟨a.1 + 2, by omega⟩ : Fin r) ≠ j := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          simp [f, hne, m', hj]
        have hsplit := sum_fin_split_two hr f
        have hf0 : ∀ h : 0 < r, f ⟨0, h⟩ = 0 := fun h ↦ hzero ⟨0, h⟩ (by simp)
        have hf1 : ∀ h : 1 < r, f ⟨1, h⟩ = 0 := fun h ↦ hzero ⟨1, h⟩ (by simp)
        rw [hf0 _, hf1 _, zero_add, zero_add, ← sum_fin_sub_two_eq_sum_filter hr f] at hsplit
        change _ = ∑ j : Fin r, f j
        rw [hsplit]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hne_iff : a ≠ b ↔ (⟨a.1 + 2, by omega⟩ : Fin r) ≠ ⟨b.1 + 2, by omega⟩ := by
          simp [Fin.ext_iff]
        simp only [f, hne_iff, cprSizes, show a.1 + 2 < r by omega, show b.1 + 2 < r by omega,
          dite_true, m', show 2 ≤ b.1 + 2 by omega, reduceIte]
      simp_rw [hbij]
      let g : Fin r → ℕ := fun i ↦ ∑ j : Fin r, if i ≠ j then m' i * m' j else 0
      have hg0 : ∀ h : 0 < r, g ⟨0, h⟩ = 0 := fun _ ↦ by simp [g, m']
      have hg1 : ∀ h : 1 < r, g ⟨1, h⟩ = 0 := fun _ ↦ by simp [g, m']
      have hgsplit := sum_fin_split_two hr g
      rw [hg0 _, hg1 _, zero_add, zero_add, ← sum_fin_sub_two_eq_sum_filter hr g] at hgsplit
      change _ = ∑ i : Fin r, g i
      rw [hgsplit]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [g, m', show 2 ≤ a.1 + 2 by omega]
    rw [h55, h5R, hR5, hRR]
    ring
  omega

/-- Standard-partition edge formula for `cprGraph r x y n` (`r ≥ 2`):
with `T = (y + n₁, x + y + n₂, n₃, ..., n_r)`,
`e(L_r[x, y, y, n_1, ..., n_r]) + y² + x n₁ = ∑_{i < j} T_i T_j + x y`. -/
theorem card_edgeFinset_cprGraph_eq_std {r : ℕ} (hr : 2 ≤ r) (x y : ℕ) (n : Fin r → ℕ) :
    let T : Fin r → ℕ := fun i ↦
      if i.1 = 0 then y + n i else if i.1 = 1 then x + y + n i else n i
    (cprGraph r x y n).edgeFinset.card + y ^ 2 + x * n ⟨0, by omega⟩ =
      (∑ i : Fin r, ∑ j : Fin r, if i < j then T i * T j else 0) + x * y := by
  intro T
  rw [card_edgeFinset_cprGraph_raw hr x y n, sum_pair_lt_split_two hr T]
  have hT0 : T ⟨0, by omega⟩ = y + n ⟨0, by omega⟩ := by simp [T]
  have hT1 : T ⟨1, by omega⟩ = x + y + n ⟨1, by omega⟩ := by simp [T]
  have htail :
      (∑ j : Fin r, if 2 ≤ j.1 then T j else 0) =
        ∑ j : Fin r, if 2 ≤ j.1 then n j else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : 2 ≤ j.1
    · have h0 : j.1 ≠ 0 := by omega
      have h1 : j.1 ≠ 1 := by omega
      simp [T, hj, h0, h1]
    · simp [hj]
  have hpairs :
      (∑ i : Fin r, ∑ j : Fin r, if 2 ≤ i.1 ∧ i < j then T i * T j else 0) =
        ∑ i : Fin r, ∑ j : Fin r, if 2 ≤ i.1 ∧ i < j then n i * n j else 0 :=
    sum_pair_lt_tail_congr fun i hi ↦ by
      have h0 : i.1 ≠ 0 := by omega
      have h1 : i.1 ≠ 1 := by omega
      simp [T, h0, h1]
  rw [hT0, hT1, htail, hpairs]
  ring

/-- Symmetric integer edge formula for `cprGraph r x y n` (`r ≥ 2`):
with `S = ptgPartSize x y n` and `N = x + 2y + ∑ i, n_i`,
`e(L_r[x, y, y, n_1, ..., n_r]) = ∑_{i < j} S_i S_j - y² - x (N - 2y)`. -/
theorem card_edgeFinset_cprGraph_eq_symm_int {r : ℕ} (hr : 2 ≤ r) (x y : ℕ) (n : Fin r → ℕ) :
    let S := ptgPartSize x y n
    let N := x + 2 * y + ∑ i : Fin r, n i
    ((cprGraph r x y n).edgeFinset.card : ℤ) =
      (∑ i : Fin r, ∑ j : Fin r, if i < j then (S i : ℤ) * (S j : ℤ) else 0) -
        (y : ℤ) ^ 2 - (x : ℤ) * ((N : ℤ) - 2 * (y : ℤ)) := by
  intro S N
  have hraw : ((cprGraph r x y n).edgeFinset.card : ℤ) =
      ((2 * x * y + y * n ⟨0, by omega⟩ + y * n ⟨1, by omega⟩ +
        n ⟨0, by omega⟩ * n ⟨1, by omega⟩ +
        (x + 2 * y + n ⟨0, by omega⟩ + n ⟨1, by omega⟩) *
          (∑ j : Fin r, if 2 ≤ j.1 then n j else 0) +
        ∑ i : Fin r, ∑ j : Fin r, if 2 ≤ i.1 ∧ i < j then n i * n j else 0 : ℕ) : ℤ) :=
    congrArg Nat.cast (card_edgeFinset_cprGraph_raw hr x y n)
  have hsum_nat :
      (∑ i : Fin r, ∑ j : Fin r, if i < j then S i * S j else 0) =
        S ⟨0, by omega⟩ * S ⟨1, by omega⟩ +
        (S ⟨0, by omega⟩ + S ⟨1, by omega⟩) * (∑ j : Fin r, if 2 ≤ j.1 then S j else 0) +
        ∑ i : Fin r, ∑ j : Fin r, if 2 ≤ i.1 ∧ i < j then S i * S j else 0 :=
    sum_pair_lt_split_two hr S
  have hS0 : S ⟨0, by omega⟩ = x + y + n ⟨0, by omega⟩ := by simp [S, ptgPartSize]
  have hS1 : S ⟨1, by omega⟩ = x + y + n ⟨1, by omega⟩ := by simp [S, ptgPartSize]
  have htail :
      (∑ j : Fin r, if 2 ≤ j.1 then S j else 0) =
        ∑ j : Fin r, if 2 ≤ j.1 then n j else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : 2 ≤ j.1
    · have h0 : j.1 ≠ 0 := by omega
      have h1 : j.1 ≠ 1 := by omega
      simp [S, ptgPartSize, hj, h0, h1]
    · simp [hj]
  have hpairs :
      (∑ i : Fin r, ∑ j : Fin r, if 2 ≤ i.1 ∧ i < j then S i * S j else 0) =
        ∑ i : Fin r, ∑ j : Fin r, if 2 ≤ i.1 ∧ i < j then n i * n j else 0 :=
    sum_pair_lt_tail_congr fun i hi ↦ by
      have h0 : i.1 ≠ 0 := by omega
      have h1 : i.1 ≠ 1 := by omega
      simp [S, ptgPartSize, h0, h1]
  rw [hS0, hS1, htail, hpairs] at hsum_nat
  have hsum_int :
      (∑ i : Fin r, ∑ j : Fin r, if i < j then (S i : ℤ) * (S j : ℤ) else 0) =
        (((x + y + n ⟨0, by omega⟩) * (x + y + n ⟨1, by omega⟩) +
          ((x + y + n ⟨0, by omega⟩) + (x + y + n ⟨1, by omega⟩)) *
            (∑ j : Fin r, if 2 ≤ j.1 then n j else 0) +
          ∑ i : Fin r, ∑ j : Fin r, if 2 ≤ i.1 ∧ i < j then n i * n j else 0 : ℕ) : ℤ) := by
    rw [← hsum_nat]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  have hN_eq : N = x + 2 * y + n ⟨0, by omega⟩ + n ⟨1, by omega⟩ +
      ∑ j : Fin r, if 2 ≤ j.1 then n j else 0 := by
    dsimp [N]
    rw [sum_fin_split_two hr n]
    ring
  rw [hraw, hsum_int, hN_eq]
  push_cast
  ring

/-- Helper relating `∑_{i < j} T_i T_j` to
`((⊤ : SimpleGraph (Fin r)).blowup T).edgeFinset.card`. -/
lemma sum_pair_lt_eq_card_edgeFinset_blowup_top {r : ℕ} (T : Fin r → ℕ) :
    (∑ i : Fin r, ∑ j : Fin r, if i < j then T i * T j else 0) =
      ((⊤ : SimpleGraph (Fin r)).blowup T).edgeFinset.card := by
  have h2 := two_mul_sum_pair_lt_eq_sum_ne T
  have hblow := SimpleGraph.two_mul_card_edgeFinset_blowup (⊤ : SimpleGraph (Fin r)) T
  simp only [SimpleGraph.top_adj] at hblow
  omega

/-- Turán upper bound for `CPR_r` graphs: `e(G) + y² ≤ t_r(N)`. -/
theorem card_edgeFinset_cprGraph_add_sq_le_turanNumber {r : ℕ} (hr : 2 ≤ r) {x y : ℕ}
    {n : Fin r → ℕ} (hcpr : IsCPR x y n) :
    (cprGraph r x y n).edgeFinset.card + y ^ 2 ≤
      turanNumber (x + 2 * y + ∑ i : Fin r, n i) r := by
  let T : Fin r → ℕ := fun i ↦
    if i.1 = 0 then y + n i else if i.1 = 1 then x + y + n i else n i
  have hstd := card_edgeFinset_cprGraph_eq_std hr x y n
  dsimp only at hstd
  change (cprGraph r x y n).edgeFinset.card + y ^ 2 + x * n ⟨0, by omega⟩ =
    (∑ i : Fin r, ∑ j : Fin r, if i < j then T i * T j else 0) + x * y at hstd
  rw [sum_pair_lt_eq_card_edgeFinset_blowup_top T] at hstd
  have hT_le := SimpleGraph.card_edgeFinset_blowup_top_le_turanNumber T
  have hsumT : (∑ i : Fin r, T i) = x + 2 * y + ∑ i : Fin r, n i := by
    rw [sum_fin_split_two hr T, sum_fin_split_two hr n]
    have hT0 : T ⟨0, by omega⟩ = y + n ⟨0, by omega⟩ := by simp [T]
    have hT1 : T ⟨1, by omega⟩ = x + y + n ⟨1, by omega⟩ := by simp [T]
    have htail :
        (∑ i : Fin r, if 2 ≤ i.1 then T i else 0) =
          ∑ i : Fin r, if 2 ≤ i.1 then n i else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : 2 ≤ i.1
      · have h0 : i.1 ≠ 0 := by omega
        have h1 : i.1 ≠ 1 := by omega
        simp [T, hi, h0, h1]
      · simp [hi]
    rw [hT0, hT1, htail]
    ring
  rw [hsumT] at hT_le
  have hxy : x * y ≤ x * n ⟨0, by omega⟩ := Nat.mul_le_mul_left x (hcpr.2 ⟨0, by omega⟩)
  omega

/-! ### 3. Corollary 2.6 (`lem:ptgcount`): `D_r(L_r[x, y, y, n_1, ..., n_r]) = x * y` -/

private lemma card_monoEdges_cprGraph_comp {r : ℕ} (x y : ℕ) (n : Fin r → ℕ)
    (c : Fin 5 ⊕ Fin (r - 2) → Fin r) :
    2 * ((cprGraph r x y n).monoEdges (c ∘ Sigma.fst)).card =
      ∑ u : Fin 5 ⊕ Fin (r - 2), ∑ v : Fin 5 ⊕ Fin (r - 2),
        if (pentagonalTuranSeed r).Adj u v ∧ c u = c v then
          cprSizes r x y n u * cprSizes r x y n v
        else 0 := by
  classical
  rw [SimpleGraph.two_mul_card_monoEdges, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hfib : ∀ i : Fin (cprSizes r x y n u),
      (∑ x_1 : CPRVertex r x y n,
        if (cprGraph r x y n).Adj (⟨u, i⟩ : CPRVertex r x y n) x_1 ∧
          (c ∘ Sigma.fst) (⟨u, i⟩ : CPRVertex r x y n) = (c ∘ Sigma.fst) x_1
        then 1 else 0) =
      ∑ v : Fin 5 ⊕ Fin (r - 2),
        if (pentagonalTuranSeed r).Adj u v ∧ c u = c v then cprSizes r x y n v else 0 :=
    fun i ↦ by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp [cprGraph, SimpleGraph.blowup_adj]
  simp_rw [hfib, Finset.sum_const, Finset.card_fin, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  split_ifs <;> simp

/-- For every `r ≥ 2` and every `CPR_r` graph `G = L_r[x, y, y, n_1, ..., n_r]` with
`x ≤ y ≤ n_i`, `D_r(G) = x * y`. -/
theorem partiteDist_cprGraph {r : ℕ} (hr : 2 ≤ r) {x y : ℕ} {n : Fin r → ℕ}
    (hcpr : IsCPR x y n) :
    (cprGraph r x y n).partiteDist r = x * y := by
  have hr_pos : 0 < r := by omega
  have h01 : (0 : ℕ) < r := by omega
  have h11 : (1 : ℕ) < r := by omega
  apply le_antisymm
  · let c : Fin 5 ⊕ Fin (r - 2) → Fin r
      | Sum.inl 0 => ⟨1, h11⟩
      | Sum.inl 1 => ⟨0, h01⟩
      | Sum.inl 2 => ⟨1, h11⟩
      | Sum.inl 3 => ⟨0, h01⟩
      | Sum.inl 4 => ⟨1, h11⟩
      | Sum.inr k => ⟨k.1 + 2, by omega⟩
    have hle := (cprGraph r x y n).partiteDist_le_card_monoEdges (c ∘ Sigma.fst)
    have hcard2 : 2 * ((cprGraph r x y n).monoEdges (c ∘ Sigma.fst)).card = 2 * (x * y) := by
      rw [card_monoEdges_cprGraph_comp x y n c, Fintype.sum_sum_type]
      simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
      have h55 :
          (∑ a : Fin 5, ∑ b : Fin 5,
            if (pentagonalTuranSeed r).Adj (Sum.inl a) (Sum.inl b) ∧
              c (Sum.inl a) = c (Sum.inl b) then
              cprSizes r x y n (Sum.inl a) * cprSizes r x y n (Sum.inl b) else 0) =
            2 * (x * y) := by
        simp_rw [pentagonalTuranSeed_adj_inl_inl, cycleGraph5_adj_iff]
        rw [Fin.sum_univ_five]
        simp_rw [Fin.sum_univ_five]
        have hne01 : (⟨0, h01⟩ : Fin r) ≠ ⟨1, h11⟩ := by simp [Fin.ext_iff]
        simp [c, cprSizes, hne01, hne01.symm]
        ring
      have h5R :
          (∑ a : Fin 5, ∑ k : Fin (r - 2),
            if (pentagonalTuranSeed r).Adj (Sum.inl a) (Sum.inr k) ∧
              c (Sum.inl a) = c (Sum.inr k) then
              cprSizes r x y n (Sum.inl a) * cprSizes r x y n (Sum.inr k) else 0) = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : c (Sum.inl a) ≠ c (Sum.inr k) := by
          fin_cases a <;> simp [c, Fin.ext_iff]
        simp [hne]
      have hR5 :
          (∑ k : Fin (r - 2), ∑ a : Fin 5,
            if (pentagonalTuranSeed r).Adj (Sum.inr k) (Sum.inl a) ∧
              c (Sum.inr k) = c (Sum.inl a) then
              cprSizes r x y n (Sum.inr k) * cprSizes r x y n (Sum.inl a) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
        have hne : c (Sum.inr k) ≠ c (Sum.inl a) := by
          fin_cases a <;> simp [c, Fin.ext_iff]
        simp [hne]
      have hRR :
          (∑ k : Fin (r - 2), ∑ l : Fin (r - 2),
            if (pentagonalTuranSeed r).Adj (Sum.inr k) (Sum.inr l) ∧
              c (Sum.inr k) = c (Sum.inr l) then
              cprSizes r x y n (Sum.inr k) * cprSizes r x y n (Sum.inr l) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_
        by_cases hkl : k = l
        · subst hkl; simp
        · have hne : c (Sum.inr k) ≠ c (Sum.inr l) := by
            simp only [c, ne_eq, Fin.ext_iff]
            exact fun h ↦ hkl (Fin.ext (by omega))
          simp [hne]
      rw [h55, h5R, hR5, hRR, add_zero, add_zero, add_zero]
    exact hle.trans (Nat.le_of_mul_le_mul_left hcard2.le two_pos)
  · obtain ⟨c, hc⟩ :=
      SimpleGraph.exists_color_comp_card_monoEdges_eq_partiteDist (pentagonalTuranSeed r)
        (cprSizes r x y n) hr_pos
    change (((cprGraph r x y n).monoEdges (c ∘ Sigma.fst)).card) =
      (cprGraph r x y n).partiteDist r at hc
    rw [← hc]
    by_cases hex : ∃ u v : Fin 5 ⊕ Fin (r - 2), (pentagonalTuranSeed r).Adj u v ∧ c u = c v
    · obtain ⟨u, v, huv, hcuv⟩ := hex
      have hne : u ≠ v := (pentagonalTuranSeed r).ne_of_adj huv
      have hsz_ge : ∀ w : Fin 5 ⊕ Fin (r - 2), x ≤ cprSizes r x y n w := by
        rintro (a | k)
        · fin_cases a
          · exact le_rfl
          · exact hcpr.1
          · simp only [cprSizes, h11, dite_true]; exact hcpr.1.trans (hcpr.2 ⟨1, h11⟩)
          · simp only [cprSizes, h01, dite_true]; exact hcpr.1.trans (hcpr.2 ⟨0, h01⟩)
          · exact hcpr.1
        · simp only [cprSizes, show k.1 + 2 < r by omega, dite_true]
          exact hcpr.1.trans (hcpr.2 ⟨k.1 + 2, by omega⟩)
      have hsz_y : ∀ w : Fin 5 ⊕ Fin (r - 2), w ≠ Sum.inl 0 → y ≤ cprSizes r x y n w := by
        rintro (a | k) hw
        · fin_cases a
          · exact (hw rfl).elim
          · exact le_rfl
          · simp only [cprSizes, h11, dite_true]; exact hcpr.2 ⟨1, h11⟩
          · simp only [cprSizes, h01, dite_true]; exact hcpr.2 ⟨0, h01⟩
          · exact le_rfl
        · simp only [cprSizes, show k.1 + 2 < r by omega, dite_true]
          exact hcpr.2 ⟨k.1 + 2, by omega⟩
      have hprod : x * y ≤ cprSizes r x y n u * cprSizes r x y n v := by
        by_cases hu0 : u = Sum.inl 0
        · have hv0 : v ≠ Sum.inl 0 := fun h ↦ hne (hu0.trans h.symm)
          exact Nat.mul_le_mul (hsz_ge u) (hsz_y v hv0)
        · rw [mul_comm]
          exact Nat.mul_le_mul (hsz_y u hu0) (hsz_ge v)
      have h2_ge :
          2 * (cprSizes r x y n u * cprSizes r x y n v) ≤
            2 * ((cprGraph r x y n).monoEdges (c ∘ Sigma.fst)).card := by
        rw [card_monoEdges_cprGraph_comp x y n c]
        let f : Fin 5 ⊕ Fin (r - 2) → Fin 5 ⊕ Fin (r - 2) → ℕ := fun a b ↦
          if (pentagonalTuranSeed r).Adj a b ∧ c a = c b then
            cprSizes r x y n a * cprSizes r x y n b
          else 0
        let rowSum : Fin 5 ⊕ Fin (r - 2) → ℕ := fun a ↦ ∑ b : Fin 5 ⊕ Fin (r - 2), f a b
        have huv_f : f u v = cprSizes r x y n u * cprSizes r x y n v := by simp [f, huv, hcuv]
        have hvu_f : f v u = cprSizes r x y n u * cprSizes r x y n v := by
          simp [f, huv.symm, hcuv.symm, mul_comm]
        have hrow_u : cprSizes r x y n u * cprSizes r x y n v ≤ rowSum u := by
          rw [← huv_f]
          exact Finset.single_le_sum (fun b _ ↦ Nat.zero_le (f u b)) (Finset.mem_univ v)
        have hrow_v : cprSizes r x y n u * cprSizes r x y n v ≤ rowSum v := by
          rw [← hvu_f]
          exact Finset.single_le_sum (fun b _ ↦ Nat.zero_le (f v b)) (Finset.mem_univ u)
        have hsum_rows :
            rowSum u + rowSum v ≤ ∑ a : Fin 5 ⊕ Fin (r - 2), rowSum a :=
          Finset.add_le_sum (fun a _ ↦ Nat.zero_le (rowSum a))
            (Finset.mem_univ u) (Finset.mem_univ v) hne
        change 2 * (cprSizes r x y n u * cprSizes r x y n v) ≤ ∑ a : Fin 5 ⊕ Fin (r - 2), rowSum a
        omega
      exact hprod.trans (Nat.le_of_mul_le_mul_left h2_ge two_pos)
    · push Not at hex
      exfalso
      let used : Finset (Fin r) := Finset.univ.image (fun k : Fin (r - 2) ↦ c (Sum.inr k))
      have hinj : Function.Injective (fun k : Fin (r - 2) ↦ c (Sum.inr k)) := by
        intro k₁ k₂ heq
        by_contra hne
        exact hex (Sum.inr k₁) (Sum.inr k₂) hne heq
      have hused_card : used.card = r - 2 := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      let rem : Finset (Fin r) := Finset.univ \ used
      have hrem_card : rem.card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          hused_card]
        omega
      let eRem : rem ≃ Fin 2 := Fintype.equivFinOfCardEq (by simp [hrem_card])
      have ha_mem : ∀ a : Fin 5, c (Sum.inl a) ∈ rem := fun a ↦ by
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Finset.mem_image]
        intro hmem
        obtain ⟨k, _, hka⟩ := hmem
        exact hex (Sum.inl a) (Sum.inr k) trivial hka.symm
      have hcol2 : (SimpleGraph.cycleGraph 5).Colorable 2 := by
        refine ⟨SimpleGraph.Coloring.mk (fun a ↦ eRem ⟨c (Sum.inl a), ha_mem a⟩)
          fun {a b} hab heq ↦ ?_⟩
        have hceq : c (Sum.inl a) = c (Sum.inl b) :=
          Subtype.ext_iff.mp (eRem.injective heq)
        exact hex (Sum.inl a) (Sum.inl b) hab hceq
      exact SimpleGraph.not_isBipartite_cycleGraph_five hcol2

private lemma sym2_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro x y h
  induction x using Sym2.ind with | _ a b =>
  induction y using Sym2.ind with | _ c d =>
  rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hf h1, hf h2]
  · rw [hf h1, hf h2, Sym2.eq_swap]

/-- Isomorphism invariance of `partiteDist`. -/
theorem partiteDist_eq_of_iso {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (r : ℕ) :
    G.partiteDist r = H.partiteDist r := by
  classical
  let emb : Sym2 V ↪ Sym2 W := ⟨Sym2.map e, sym2_map_injective e.injective⟩
  have hcol_iff : ∀ s : Finset (Sym2 V),
      (G.deleteEdges (s : Set (Sym2 V))).Colorable r ↔
        (H.deleteEdges ((s.map emb) : Set (Sym2 W))).Colorable r := fun s ↦ by
    have hiso : G.deleteEdges (s : Set (Sym2 V)) ≃g
        H.deleteEdges ((s.map emb) : Set (Sym2 W)) :=
      { toEquiv := e.toEquiv
        map_rel_iff' := by
          intro a b
          have hmem : s(a, b) ∈ s ↔ s(e a, e b) ∈ s.map emb := by
            rw [Finset.mem_map]
            constructor
            · intro ha
              exact ⟨s(a, b), ha, rfl⟩
            · rintro ⟨e', he', heq⟩
              induction e' using Sym2.ind with | _ u v =>
              change Sym2.map e s(u, v) = s(e a, e b) at heq
              rw [Sym2.map_mk, Sym2.eq_iff] at heq
              rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
              · exact (e.injective hu) ▸ (e.injective hv) ▸ he'
              · exact (e.injective hu) ▸ (e.injective hv) ▸ Sym2.eq_swap ▸ he'
          simp only [SimpleGraph.deleteEdges_adj, Finset.mem_coe]
          exact and_congr e.map_rel_iff (not_congr hmem.symm) }
    exact ⟨fun ⟨C⟩ ↦ ⟨C.comp hiso.symm.toHom⟩, fun ⟨C⟩ ↦ ⟨C.comp hiso.toHom⟩⟩
  simp only [SimpleGraph.partiteDist_def]
  congr 1
  ext k
  constructor
  · rintro ⟨s, rfl, hs⟩
    exact ⟨s.map emb, Finset.card_map _, (hcol_iff s).mp hs⟩
  · rintro ⟨t, rfl, ht⟩
    let embInv : Sym2 W ↪ Sym2 V := ⟨Sym2.map e.symm, sym2_map_injective e.symm.injective⟩
    let s' : Finset (Sym2 V) := t.map embInv
    have hmap : s'.map emb = t := by
      ext x
      induction x using Sym2.ind with | _ u v =>
      simp only [s', emb, embInv, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨y, ⟨z, hz, hz_eq⟩, hy_eq⟩
        induction z using Sym2.ind with | _ p q =>
        change Sym2.map e.symm s(p, q) = y at hz_eq
        rw [← hz_eq] at hy_eq
        change Sym2.map e (Sym2.map e.symm s(p, q)) = s(u, v) at hy_eq
        simp only [Sym2.map_map, Function.comp_def, e.apply_symm_apply] at hy_eq
        exact hy_eq ▸ hz
      · intro huv
        refine ⟨Sym2.map e.symm s(u, v), ⟨s(u, v), huv, rfl⟩, ?_⟩
        simp
    refine ⟨s', Finset.card_map embInv, (hcol_iff s').mpr ?_⟩
    simpa [hmap] using ht

/-- `partiteDist` of any graph satisfying `IsCPRGraph r G`. -/
theorem partiteDist_of_isCPRGraph {W : Type*} [Fintype W] {r : ℕ} (hr : 2 ≤ r)
    {G : SimpleGraph W} (hG : IsCPRGraph r G) :
    ∃ (x y : ℕ) (n : Fin r → ℕ),
      IsCPR x y n ∧ Fintype.card W = x + 2 * y + ∑ i : Fin r, n i ∧
        G.partiteDist r = x * y := by
  obtain ⟨x, y, n, hcpr, ⟨hiso⟩⟩ := hG
  refine ⟨x, y, n, hcpr, ?_, ?_⟩
  · rw [Fintype.card_congr hiso.toEquiv, card_cprVertex hr x y n]
  · rw [partiteDist_eq_of_iso hiso r, partiteDist_cprGraph hr hcpr]

/-- Canonical `SimpleGraph (Fin N)` copy of `cprGraph r x y n` when `x + 2y + ∑ n = N`. -/
noncomputable def cprGraphOnFin {r : ℕ} (hr : 2 ≤ r) (x y : ℕ) (n : Fin r → ℕ)
    {N : ℕ} (hN : x + 2 * y + ∑ i : Fin r, n i = N) : SimpleGraph (Fin N) :=
  (cprGraph r x y n).comap
    (Fintype.equivFinOfCardEq ((card_cprVertex hr x y n).trans hN)).symm

/-- Graph isomorphism `cprGraphOnFin hr x y n hN ≃g cprGraph r x y n`. -/
noncomputable def cprGraphOnFinIso {r : ℕ} (hr : 2 ≤ r) (x y : ℕ) (n : Fin r → ℕ)
    {N : ℕ} (hN : x + 2 * y + ∑ i : Fin r, n i = N) :
    cprGraphOnFin hr x y n hN ≃g cprGraph r x y n where
  toEquiv := (Fintype.equivFinOfCardEq ((card_cprVertex hr x y n).trans hN)).symm
  map_rel_iff' := Iff.rfl

/-- `cprGraphOnFin` is a `CPR_r` graph whenever `IsCPR x y n` holds. -/
theorem isCPRGraph_cprGraphOnFin {r : ℕ} (hr : 2 ≤ r) {x y : ℕ} {n : Fin r → ℕ}
    (hcpr : IsCPR x y n) {N : ℕ} (hN : x + 2 * y + ∑ i : Fin r, n i = N) :
    IsCPRGraph r (cprGraphOnFin hr x y n hN) :=
  ⟨x, y, n, hcpr, ⟨cprGraphOnFinIso hr x y n hN⟩⟩

/-- `cprGraphOnFin` is a pentagonal Turán graph whenever `IsPentagonalTuran x y n` holds. -/
theorem isPentagonalTuranGraph_cprGraphOnFin {r : ℕ} (hr : 2 ≤ r) {x y : ℕ} {n : Fin r → ℕ}
    (hptg : IsPentagonalTuran x y n) {N : ℕ} (hN : x + 2 * y + ∑ i : Fin r, n i = N) :
    IsPentagonalTuranGraph r (cprGraphOnFin hr x y n hN) :=
  ⟨x, y, n, hptg, ⟨cprGraphOnFinIso hr x y n hN⟩⟩

/-- Edge count of `cprGraphOnFin hr x y n hN` equals that of `cprGraph r x y n`. -/
theorem card_edgeFinset_cprGraphOnFin {r : ℕ} (hr : 2 ≤ r) (x y : ℕ) (n : Fin r → ℕ)
    {N : ℕ} (hN : x + 2 * y + ∑ i : Fin r, n i = N)
    [DecidableRel (cprGraphOnFin hr x y n hN).Adj] :
    (cprGraphOnFin hr x y n hN).edgeFinset.card = (cprGraph r x y n).edgeFinset.card := by
  classical
  convert (cprGraphOnFinIso hr x y n hN).card_edgeFinset_eq

/-- `r`-partite edit distance of `cprGraphOnFin hr x y n hN` equals `x * y`. -/
theorem partiteDist_cprGraphOnFin {r : ℕ} (hr : 2 ≤ r) {x y : ℕ} {n : Fin r → ℕ}
    (hcpr : IsCPR x y n) {N : ℕ} (hN : x + 2 * y + ∑ i : Fin r, n i = N) :
    (cprGraphOnFin hr x y n hN).partiteDist r = x * y := by
  rw [partiteDist_eq_of_iso (cprGraphOnFinIso hr x y n hN) r, partiteDist_cprGraph hr hcpr]

/-! ### 4. Equipartition Sizes and Lemma 2.7 (`lem:sampleptg`) -/

/-- Canonical `r`-equipartition sizes of `n` vertices: `⌊n/r⌋ + 1` for `i < n % r` and `⌊n/r⌋`
otherwise. -/
def equipartitionSize (n r : ℕ) (i : Fin r) : ℕ :=
  n / r + if i.1 < n % r then 1 else 0

/-- The equipartition sizes sum to `n` for `r > 0`. -/
lemma sum_equipartitionSize (n r : ℕ) (hr : 0 < r) :
    (∑ i : Fin r, equipartitionSize n r i) = n := by
  simp only [equipartitionSize, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Finset.sum_boole]
  have hfilt : (Finset.univ.filter fun i : Fin r ↦ i.1 < n % r).card = n % r := by
    conv_rhs => rw [← Finset.card_range (n % r)]
    refine Finset.card_bij (fun i _ ↦ i.1)
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, (Finset.mem_range.mp hk).trans (Nat.mod_lt n hr)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
  rw [hfilt, mul_comm]
  exact Nat.div_add_mod' n r

/-- Each equipartition part has size at least `⌊n / r⌋`. -/
lemma div_le_equipartitionSize (n r : ℕ) (i : Fin r) :
    n / r ≤ equipartitionSize n r i := by
  simp [equipartitionSize]

/-- Each equipartition part has size at most `n / r + 1` in `ℝ`. -/
lemma equipartitionSize_le_real (n r : ℕ) (hr : 0 < r) (i : Fin r) :
    (equipartitionSize n r i : ℝ) ≤ (n : ℝ) / (r : ℝ) + 1 := by
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hdiv : ((n / r : ℕ) : ℝ) ≤ (n : ℝ) / (r : ℝ) := by
    rw [le_div_iff₀ hrR]
    exact_mod_cast Nat.div_mul_le_self n r
  have hite : ((if i.1 < n % r then 1 else 0 : ℕ) : ℝ) ≤ 1 := by
    split_ifs <;> norm_num
  simp only [equipartitionSize, Nat.cast_add]
  linarith

/-- Crossing edge count of the `r`-equipartition equals `turanNumber n r`. -/
lemma sum_pair_lt_equipartitionSize (n r : ℕ) (hr : 0 < r) :
    (∑ i : Fin r, ∑ j : Fin r,
      if i < j then equipartitionSize n r i * equipartitionSize n r j else 0) =
      turanNumber n r := by
  rw [sum_pair_lt_eq_card_edgeFinset_blowup_top]
  have hto : ∀ x : Σ i : Fin r, Fin (equipartitionSize n r i), x.2.1 * r + x.1.1 < n := by
    rintro ⟨i, k⟩
    dsimp only
    have hn : n = (n / r) * r + n % r := (Nat.div_add_mod' n r).symm
    by_cases hi : i.1 < n % r
    · have hk : k.1 < n / r + 1 := by simpa [equipartitionSize, hi] using k.2
      have hkr : k.1 * r ≤ (n / r) * r := Nat.mul_le_mul_right r (by omega)
      omega
    · have hk : k.1 < n / r := by simpa [equipartitionSize, hi] using k.2
      have hk1 : k.1 * r + r ≤ (n / r) * r := by
        simpa [Nat.add_mul] using Nat.mul_le_mul_right r (by omega : k.1 + 1 ≤ n / r)
      have hir : i.1 < r := i.2
      omega
  have hinv : ∀ v : Fin n, v.1 / r < equipartitionSize n r ⟨v.1 % r, Nat.mod_lt v.1 hr⟩ := by
    intro v
    have hn : n = (n / r) * r + n % r := (Nat.div_add_mod' n r).symm
    have hv : v.1 = (v.1 / r) * r + v.1 % r := (Nat.div_add_mod' v.1 r).symm
    have hvlt : v.1 < n := v.2
    simp only [equipartitionSize]
    by_cases hmod : v.1 % r < n % r
    · simp only [hmod, reduceIte]
      by_contra hge
      have h1 : (n / r) * r + r ≤ (v.1 / r) * r := by
        simpa [Nat.add_mul] using Nat.mul_le_mul_right r (by omega : n / r + 1 ≤ v.1 / r)
      have h2 : n % r < r := Nat.mod_lt n hr
      omega
    · simp only [hmod, reduceIte]
      have h1 : (v.1 / r) * r < (n / r) * r := by omega
      exact Nat.lt_of_mul_lt_mul_right h1
  let iso : (⊤ : SimpleGraph (Fin r)).blowup (equipartitionSize n r) ≃g turanGraph n r :=
    { toFun := fun x ↦ ⟨x.2.1 * r + x.1.1, hto x⟩
      invFun := fun v ↦ ⟨⟨v.1 % r, Nat.mod_lt v.1 hr⟩, ⟨v.1 / r, hinv v⟩⟩
      left_inv := fun ⟨i, k⟩ ↦ by
        dsimp only
        have h1 : (k.1 * r + i.1) % r = i.1 := by
          rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt i.2]
        have h2 : (k.1 * r + i.1) / r = k.1 := by
          rw [Nat.add_div hr, Nat.mul_div_cancel _ hr, Nat.div_eq_of_lt i.2, add_zero]
          simp [Nat.not_le.mpr (Nat.mod_lt _ hr)]
        let i' : Fin r := ⟨(k.1 * r + i.1) % r, Nat.mod_lt _ hr⟩
        have hi' : i' = i := Fin.ext h1
        exact Sigma.ext hi' ((Fin.heq_ext_iff (congrArg (equipartitionSize n r) hi')).mpr h2)
      right_inv := fun v ↦ Fin.ext (by simp [Nat.div_add_mod'])
      map_rel_iff' := by
        rintro ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
        simp only [SimpleGraph.blowup_adj, SimpleGraph.top_adj, turanGraph_adj]
        have h1 : (k₁.1 * r + i₁.1) % r = i₁.1 := by
          rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt i₁.2]
        have h2 : (k₂.1 * r + i₂.1) % r = i₂.1 := by
          rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt i₂.2]
        change (k₁.1 * r + i₁.1) % r ≠ (k₂.1 * r + i₂.1) % r ↔ i₁ ≠ i₂
        rw [h1, h2]
        exact not_congr Fin.ext_iff.symm }
  exact iso.card_edgeFinset_eq

private lemma nat_le_half_mul_ceil_half_add_one (s : ℕ) :
    s ≤ ((s + 1) / 2) * (s / 2) + 1 := by
  have hs : s = 2 * (s / 2) + s % 2 := (Nat.div_add_mod s 2).symm
  rcases Nat.mod_two_eq_zero_or_one s with h0 | h1
  · rw [h0, add_zero] at hs
    have hdiv : (s + 1) / 2 = s / 2 := by omega
    rw [hdiv]
    nlinarith
  · rw [h1] at hs
    have hdiv : (s + 1) / 2 = s / 2 + 1 := by omega
    rw [hdiv, Nat.add_mul, Nat.one_mul]
    have hsq : s / 2 ≤ (s / 2) * (s / 2) := Nat.le_mul_self (s / 2)
    omega

/-- For any `r ≥ 2`, `n : ℕ`, and `0 ≤ s ≤ n / r⁴`, there exists a `CPR_r` graph `G*` on `n`
vertices with `e(G*) ≥ t_r(n) - (s n / r)(1 + 1 / r³)` and `D_r(G*) ≥ √(s³ n) / r²`. -/
theorem exists_cprGraph_sample {r n s : ℕ} (hr : 2 ≤ r)
    (hs : (s : ℝ) ≤ (n : ℝ) / (r : ℝ) ^ 4) :
    ∃ (x y : ℕ) (m : Fin r → ℕ),
      IsCPR x y m ∧
      Fintype.card (CPRVertex r x y m) = n ∧
      (turanNumber n r : ℝ) -
        ((s : ℝ) * (n : ℝ) / (r : ℝ)) * (1 + 1 / (r : ℝ) ^ 3) ≤
        ((cprGraph r x y m).edgeFinset.card : ℝ) ∧
      Real.sqrt ((s : ℝ) ^ 3 * (n : ℝ)) / (r : ℝ) ^ 2 ≤
        ((cprGraph r x y m).partiteDist r : ℝ) := by
  have hr_pos : 0 < r := by omega
  have hrR : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · refine ⟨0, 0, equipartitionSize n r, ⟨le_rfl, fun _ ↦ Nat.zero_le _⟩, ?_, ?_, ?_⟩
    · rw [card_cprVertex hr 0 0 (equipartitionSize n r), sum_equipartitionSize n r hr_pos]
      ring
    · have hstd := card_edgeFinset_cprGraph_eq_std hr 0 0 (equipartitionSize n r)
      dsimp only at hstd
      have hsum_T :
          (∑ i : Fin r, ∑ j : Fin r,
            if i < j then
              (if i.1 = 0 then 0 + equipartitionSize n r i
               else if i.1 = 1 then 0 + 0 + equipartitionSize n r i
               else equipartitionSize n r i) *
              (if j.1 = 0 then 0 + equipartitionSize n r j
               else if j.1 = 1 then 0 + 0 + equipartitionSize n r j
               else equipartitionSize n r j)
            else 0) = turanNumber n r := by
        rw [← sum_pair_lt_equipartitionSize n r hr_pos]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hTi :
            (if i.1 = 0 then 0 + equipartitionSize n r i
             else if i.1 = 1 then 0 + 0 + equipartitionSize n r i
             else equipartitionSize n r i) = equipartitionSize n r i := by
          split_ifs <;> ring
        have hTj :
            (if j.1 = 0 then 0 + equipartitionSize n r j
             else if j.1 = 1 then 0 + 0 + equipartitionSize n r j
             else equipartitionSize n r j) = equipartitionSize n r j := by
          split_ifs <;> ring
        rw [hTi, hTj]
      rw [hsum_T] at hstd
      have hedge : (cprGraph r 0 0 (equipartitionSize n r)).edgeFinset.card = turanNumber n r := by
        simpa using hstd
      rw [hedge]
      simp
    · simp
  · have hr4_pos : (0 : ℝ) < (r : ℝ) ^ 4 := by positivity
    have hsn_real : (s : ℝ) * (r : ℝ) ^ 4 ≤ (n : ℝ) := (le_div_iff₀ hr4_pos).mp hs
    have hsn_nat : s * r ^ 4 ≤ n := by exact_mod_cast hsn_real
    have hr4_le_n : r ^ 4 ≤ n := le_trans (Nat.le_mul_of_pos_left (r ^ 4) hs_pos) hsn_nat
    let x₀ : ℝ := Real.sqrt ((s : ℝ) * (n : ℝ)) / (r : ℝ) ^ 2
    let t : ℕ := Nat.ceil x₀
    have hx₀_ge1 : 1 ≤ x₀ := by
      have h1 : ((r : ℝ) ^ 2) ^ 2 ≤ (s : ℝ) * (n : ℝ) := by
        have : r ^ 4 ≤ s * n := by nlinarith
        have h2 : ((r ^ 4 : ℕ) : ℝ) ≤ ((s * n : ℕ) : ℝ) := Nat.cast_le.mpr this
        push_cast at h2
        linarith
      have h2 : (r : ℝ) ^ 2 ≤ Real.sqrt ((s : ℝ) * (n : ℝ)) :=
        Real.le_sqrt_of_sq_le h1
      exact (one_le_div (by positivity)).mpr h2
    have ht_ge1 : 1 ≤ t := Nat.one_le_cast.mp (hx₀_ge1.trans (Nat.le_ceil x₀))
    have hs_le_t : s ≤ t := by
      have h1 : ((s : ℝ) * (r : ℝ) ^ 2) ^ 2 ≤ (s : ℝ) * (n : ℝ) := by
        have : s ^ 2 * r ^ 4 ≤ s * n := by nlinarith
        have h2 : ((s ^ 2 * r ^ 4 : ℕ) : ℝ) ≤ ((s * n : ℕ) : ℝ) := Nat.cast_le.mpr this
        push_cast at h2
        linarith
      have h2 : (s : ℝ) * (r : ℝ) ^ 2 ≤ Real.sqrt ((s : ℝ) * (n : ℝ)) :=
        Real.le_sqrt_of_sq_le h1
      have h3 : (s : ℝ) ≤ x₀ := (le_div_iff₀ (by positivity)).mpr h2
      exact Nat.cast_le.mp (h3.trans (Nat.le_ceil x₀))
    have hx₀_le : x₀ ≤ (n : ℝ) / (r : ℝ) ^ 4 := by
      have h1 : (s : ℝ) * (n : ℝ) ≤ ((n : ℝ) / (r : ℝ) ^ 2) ^ 2 := by
        have h2 : (s : ℝ) * (n : ℝ) ≤ ((n : ℝ) / (r : ℝ) ^ 4) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg n)
        have h3 : ((n : ℝ) / (r : ℝ) ^ 4) * (n : ℝ) = ((n : ℝ) / (r : ℝ) ^ 2) ^ 2 := by
          field_simp
        linarith
      have h2 : Real.sqrt ((s : ℝ) * (n : ℝ)) ≤ (n : ℝ) / (r : ℝ) ^ 2 :=
        Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩
      have h3 : x₀ ≤ ((n : ℝ) / (r : ℝ) ^ 2) / (r : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right h2 (by positivity)
      have h4 : ((n : ℝ) / (r : ℝ) ^ 2) / (r : ℝ) ^ 2 = (n : ℝ) / (r : ℝ) ^ 4 := by
        field_simp
      linarith
    have ht_le_real : (t : ℝ) ≤ 2 * (n : ℝ) / (r : ℝ) ^ 4 := by
      have hceil : (t : ℝ) < x₀ + 1 := Nat.ceil_lt_add_one (by positivity)
      have hdiv2 : 2 * ((n : ℝ) / (r : ℝ) ^ 4) = 2 * (n : ℝ) / (r : ℝ) ^ 4 := by ring
      linarith
    have ht_sq_le : (t : ℝ) ^ 2 ≤ (s : ℝ) * (n : ℝ) / (r : ℝ) ^ 4 + 2 * (t : ℝ) - 1 := by
      have hceil : (t : ℝ) < x₀ + 1 := Nat.ceil_lt_add_one (by positivity)
      have hsub : (t : ℝ) - 1 ≤ x₀ := by linarith
      have hsub_nn : 0 ≤ (t : ℝ) - 1 := by
        have : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht_ge1
        linarith
      have hsq : ((t : ℝ) - 1) ^ 2 ≤ x₀ ^ 2 := sq_le_sq' (by linarith) hsub
      have hx₀_sq : x₀ ^ 2 = (s : ℝ) * (n : ℝ) / (r : ℝ) ^ 4 := by
        dsimp [x₀]
        rw [div_pow, Real.sq_sqrt (by positivity)]
        ring
      nlinarith
    have hsub_t : 1 - (s : ℝ) * (n : ℝ) / (r : ℝ) ^ 4 ≤ 2 * (t : ℝ) - (t : ℝ) ^ 2 := by
      linarith [ht_sq_le]
    have h3t_le_div : 3 * t ≤ n / r := by
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hr2R : (2 : ℝ) ≤ r := Nat.cast_le.mpr hr
      have hr3_ge : (8 : ℝ) ≤ (r : ℝ) ^ 3 := by
        calc (8 : ℝ) = 2 ^ 3 := by norm_num
          _ ≤ (r : ℝ) ^ 3 := by gcongr
      have hn_posN : 0 < n := lt_of_lt_of_le (by positivity) hr4_le_n
      have hn_posR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_posN
      have h3tR : 3 * (t : ℝ) < ((n / r : ℕ) : ℝ) + 1 := by
        have hmul3 : 3 * (t : ℝ) ≤ 6 * (n : ℝ) / (r : ℝ) ^ 4 := by
          have h1 : 3 * (t : ℝ) ≤ 3 * (2 * (n : ℝ) / (r : ℝ) ^ 4) := by linarith
          have h2 : 3 * (2 * (n : ℝ) / (r : ℝ) ^ 4) = 6 * (n : ℝ) / (r : ℝ) ^ 4 := by ring
          linarith
        have h8n : 8 * (n : ℝ) ≤ (n : ℝ) * (r : ℝ) ^ 3 := by nlinarith
        have h2 : 6 * (n : ℝ) / (r : ℝ) ^ 4 ≤ 3 * (n : ℝ) / (4 * (r : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have h3 : 3 * (n : ℝ) / (4 * (r : ℝ)) < (n : ℝ) / (r : ℝ) := by
          rw [div_lt_div_iff₀ (by positivity) hrR]
          nlinarith
        have hdiv_gt : (n : ℝ) / (r : ℝ) < ((n / r : ℕ) : ℝ) + 1 := by
          have hlt : n < (n / r + 1) * r := by
            have := Nat.div_add_mod' n r
            have := Nat.mod_lt n hr_pos
            nlinarith
          have hltR : (n : ℝ) < (((n / r : ℕ) : ℝ) + 1) * (r : ℝ) := by exact_mod_cast hlt
          exact (div_lt_iff₀ hrR).mpr hltR
        linarith
      have h3t_lt_nat : 3 * t < n / r + 1 := by exact_mod_cast h3tR
      omega
    let s₁ : ℕ := (s + 1) / 2
    let s₂ : ℕ := s / 2
    have hs12 : s₁ + s₂ = s := by omega
    have hs1_le_t : s₁ ≤ t := by omega
    have hs2_le_t : s₂ ≤ t := by omega
    let E := equipartitionSize n r
    have hE_ge : ∀ i : Fin r, 3 * t ≤ E i := fun i ↦
      h3t_le_div.trans (div_le_equipartitionSize n r i)
    let m : Fin r → ℕ := fun i ↦
      if i.1 = 0 then E i - t - s₁
      else if i.1 = 1 then E i - t - s₂
      else E i
    have hm_cpr : IsCPR s t m := by
      refine ⟨hs_le_t, fun i ↦ ?_⟩
      have hEi := hE_ge i
      dsimp [m]
      split_ifs <;> omega
    have hcard_m : Fintype.card (CPRVertex r s t m) = n := by
      rw [card_cprVertex hr s t m, sum_fin_split_two hr m]
      have hE0 := hE_ge ⟨0, by omega⟩
      have hE1 := hE_ge ⟨1, by omega⟩
      have hm0 : m ⟨0, by omega⟩ = E ⟨0, by omega⟩ - t - s₁ := by simp [m]
      have hm1 : m ⟨1, by omega⟩ = E ⟨1, by omega⟩ - t - s₂ := by simp [m]
      have htail :
          (∑ i : Fin r, if 2 ≤ i.1 then m i else 0) =
            ∑ i : Fin r, if 2 ≤ i.1 then E i else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : 2 ≤ i.1
        · have h0 : i.1 ≠ 0 := by omega
          have h1 : i.1 ≠ 1 := by omega
          simp [m, hi, h0, h1]
        · simp [hi]
      have hsumE := sum_equipartitionSize n r hr_pos
      rw [sum_fin_split_two hr E] at hsumE
      rw [hm0, hm1, htail]
      omega
    refine ⟨s, t, m, hm_cpr, hcard_m, ?_, ?_⟩
    · have hsymm := card_edgeFinset_cprGraph_eq_symm_int hr s t m
      dsimp only at hsymm
      have hN_eq : s + 2 * t + ∑ i : Fin r, m i = n := by
        simpa [card_cprVertex hr s t m] using hcard_m
      rw [hN_eq] at hsymm
      let S := ptgPartSize s t m
      have hS0 : S ⟨0, by omega⟩ = E ⟨0, by omega⟩ + s₂ := by
        have hE0 := hE_ge ⟨0, by omega⟩
        simp only [S, ptgPartSize, m, reduceIte]
        omega
      have hS1 : S ⟨1, by omega⟩ = E ⟨1, by omega⟩ + s₁ := by
        have hE1 := hE_ge ⟨1, by omega⟩
        simp only [S, ptgPartSize, m, reduceIte, one_ne_zero]
        omega
      have hStail :
          (∑ j : Fin r, if 2 ≤ j.1 then S j else 0) =
            ∑ j : Fin r, if 2 ≤ j.1 then E j else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : 2 ≤ j.1
        · have h0 : j.1 ≠ 0 := by omega
          have h1 : j.1 ≠ 1 := by omega
          simp [S, ptgPartSize, m, hj, h0, h1]
        · simp [hj]
      have hSpairs :
          (∑ i : Fin r, ∑ j : Fin r, if 2 ≤ i.1 ∧ i < j then S i * S j else 0) =
            ∑ i : Fin r, ∑ j : Fin r, if 2 ≤ i.1 ∧ i < j then E i * E j else 0 :=
        sum_pair_lt_tail_congr fun i hi ↦ by
          have h0 : i.1 ≠ 0 := by omega
          have h1 : i.1 ≠ 1 := by omega
          simp [S, ptgPartSize, m, h0, h1]
      have hsumS :
          (∑ i : Fin r, ∑ j : Fin r, if i < j then S i * S j else 0) +
            s₁ * E ⟨1, by omega⟩ + s₂ * E ⟨0, by omega⟩ =
          turanNumber n r + s * n + s₁ * s₂ := by
        rw [← sum_pair_lt_equipartitionSize n r hr_pos]
        rw [sum_pair_lt_split_two hr S, sum_pair_lt_split_two hr E]
        have hsumE := sum_equipartitionSize n r hr_pos
        rw [sum_fin_split_two hr E] at hsumE
        rw [hS0, hS1, hStail, hSpairs, ← hsumE, ← hs12]
        ring
      have hsumS_int :
          (∑ i : Fin r, ∑ j : Fin r, if i < j then (S i : ℤ) * (S j : ℤ) else 0) =
            (turanNumber n r : ℤ) + (s : ℤ) * (n : ℤ) + (s₁ : ℤ) * (s₂ : ℤ) -
              (s₁ : ℤ) * (E ⟨1, by omega⟩ : ℤ) - (s₂ : ℤ) * (E ⟨0, by omega⟩ : ℤ) := by
        have hnat :
            (∑ i : Fin r, ∑ j : Fin r, if i < j then (S i : ℤ) * (S j : ℤ) else 0) =
              ((∑ i : Fin r, ∑ j : Fin r, if i < j then S i * S j else 0 : ℕ) : ℤ) := by
          push_cast
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> simp
        have h2 : ((∑ i : Fin r, ∑ j : Fin r, if i < j then S i * S j else 0 : ℕ) : ℤ) +
            (s₁ : ℤ) * (E ⟨1, by omega⟩ : ℤ) + (s₂ : ℤ) * (E ⟨0, by omega⟩ : ℤ) =
            (turanNumber n r : ℤ) + (s : ℤ) * (n : ℤ) + (s₁ : ℤ) * (s₂ : ℤ) := by
          exact_mod_cast hsumS
        linarith
      set Ecard : ℝ := ((cprGraph r s t m).edgeFinset.card : ℝ)
      have hedgeR :
          Ecard =
            (turanNumber n r : ℝ) + 2 * (s : ℝ) * (t : ℝ) -
              (s₁ : ℝ) * (E ⟨1, by omega⟩ : ℝ) - (s₂ : ℝ) * (E ⟨0, by omega⟩ : ℝ) +
              (s₁ : ℝ) * (s₂ : ℝ) - (t : ℝ) ^ 2 := by
        have hZ : ((cprGraph r s t m).edgeFinset.card : ℤ) =
            (turanNumber n r : ℤ) + 2 * (s : ℤ) * (t : ℤ) -
              (s₁ : ℤ) * (E ⟨1, by omega⟩ : ℤ) - (s₂ : ℤ) * (E ⟨0, by omega⟩ : ℤ) +
              (s₁ : ℤ) * (s₂ : ℤ) - (t : ℤ) ^ 2 := by
          rw [hsymm, hsumS_int]
          ring
        dsimp only [Ecard]
        exact_mod_cast hZ
      have hE0_le : (E ⟨0, by omega⟩ : ℝ) ≤ (n : ℝ) / (r : ℝ) + 1 :=
        equipartitionSize_le_real n r hr_pos ⟨0, by omega⟩
      have hE1_le : (E ⟨1, by omega⟩ : ℝ) ≤ (n : ℝ) / (r : ℝ) + 1 :=
        equipartitionSize_le_real n r hr_pos ⟨1, by omega⟩
      have hs1_nn : (0 : ℝ) ≤ s₁ := Nat.cast_nonneg s₁
      have hs2_nn : (0 : ℝ) ≤ s₂ := Nat.cast_nonneg s₂
      have hs12R : (s₁ : ℝ) + (s₂ : ℝ) = (s : ℝ) := by exact_mod_cast hs12
      have hprod_ge : (s : ℝ) ≤ (s₁ : ℝ) * (s₂ : ℝ) + 1 := by
        exact_mod_cast nat_le_half_mul_ceil_half_add_one s
      have hcross_le :
          (s₁ : ℝ) * (E ⟨1, by omega⟩ : ℝ) + (s₂ : ℝ) * (E ⟨0, by omega⟩ : ℝ) ≤
            (s : ℝ) * (n : ℝ) / (r : ℝ) + (s : ℝ) := by
        have hm1 := mul_le_mul_of_nonneg_left hE1_le hs1_nn
        have hm2 := mul_le_mul_of_nonneg_left hE0_le hs2_nn
        have hsum_eq :
            (s₁ : ℝ) * ((n : ℝ) / (r : ℝ) + 1) + (s₂ : ℝ) * ((n : ℝ) / (r : ℝ) + 1) =
              (s : ℝ) * (n : ℝ) / (r : ℝ) + (s : ℝ) := by
          calc (s₁ : ℝ) * ((n : ℝ) / (r : ℝ) + 1) + (s₂ : ℝ) * ((n : ℝ) / (r : ℝ) + 1)
              = ((s₁ : ℝ) + (s₂ : ℝ)) * ((n : ℝ) / (r : ℝ) + 1) := by ring
            _ = (s : ℝ) * ((n : ℝ) / (r : ℝ) + 1) := by rw [hs12R]
            _ = (s : ℝ) * (n : ℝ) / (r : ℝ) + (s : ℝ) := by ring
        linarith only [hm1, hm2, hsum_eq]
      have hst_ge : 2 * (t : ℝ) ≤ 2 * (s : ℝ) * (t : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right (Nat.one_le_cast.mpr hs_pos : (1 : ℝ) ≤ s)
          (Nat.cast_nonneg t)
        linarith only [hm]
      have hdiv_eq :
          ((s : ℝ) * (n : ℝ) / (r : ℝ)) * (1 + 1 / (r : ℝ) ^ 3) =
            (s : ℝ) * (n : ℝ) / (r : ℝ) + (s : ℝ) * (n : ℝ) / (r : ℝ) ^ 4 := by
        have hr_ne : (r : ℝ) ≠ 0 := hrR.ne'
        field_simp [hr_ne]
      change (turanNumber n r : ℝ) -
        ((s : ℝ) * (n : ℝ) / (r : ℝ)) * (1 + 1 / (r : ℝ) ^ 3) ≤ Ecard
      linarith only [hedgeR, hcross_le, hprod_ge, hst_ge, hsub_t, hdiv_eq]
    · rw [partiteDist_cprGraph hr hm_cpr, Nat.cast_mul]
      have hsqrt : Real.sqrt ((s : ℝ) ^ 3 * (n : ℝ)) =
          (s : ℝ) * Real.sqrt ((s : ℝ) * (n : ℝ)) := by
        have hrew : (s : ℝ) ^ 3 * (n : ℝ) = (s : ℝ) ^ 2 * ((s : ℝ) * (n : ℝ)) := by ring
        rw [hrew, Real.sqrt_mul (sq_nonneg (s : ℝ)), Real.sqrt_sq (Nat.cast_nonneg s)]
      have hceil : x₀ ≤ (t : ℝ) := Nat.le_ceil x₀
      have hs_nn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
      rw [hsqrt]
      calc (s : ℝ) * Real.sqrt ((s : ℝ) * (n : ℝ)) / (r : ℝ) ^ 2
          = (s : ℝ) * x₀ := by dsimp [x₀]; ring
        _ ≤ (s : ℝ) * (t : ℝ) := mul_le_mul_of_nonneg_left hceil hs_nn

end Papers.arxiv_2004_10685

