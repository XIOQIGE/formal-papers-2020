module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adarsh Srinivasan, N S Narayanaswamy, "The
   Connected Domination Number of Grids", arXiv:2011.11328 (v1),
   https://arxiv.org/abs/2011.11328v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_11328.Defs
public import Mathlib.Data.Rat.Floor

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fujie's Upper Bounds and Section 2.3 Gap Analysis

Formalization of Fujie's connected dominating set constructions $D_1$ and $D_2$ for finite
rectangular grids `Combinatorics.Grid.rectGridGraph n m` (`arXiv:2011.11328v1`, Section 2.1,
Eq. (1), and Figure 1), together with the Section 2.3 asymptotic gap comparisons and Tables 1–2,
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2011_11328.fujieD1`, `Papers.arxiv_2011_11328.fujieD2`: Fujie's vertical-rung
  and horizontal-rung connected dominating sets on `Fin n × Fin m`, related via
  `Papers.arxiv_2011_11328.fujieD2_eq_map_fujieD1`.
- `Papers.arxiv_2011_11328.card_fujieD1`, `Papers.arxiv_2011_11328.card_fujieD2`,
  `Papers.arxiv_2011_11328.fujieD1_isConnectedDominatingSet`,
  `Papers.arxiv_2011_11328.fujieD2_isConnectedDominatingSet`: exact cardinalities and connected
  domination proofs for `4 ≤ n, 4 ≤ m`.
- `Papers.arxiv_2011_11328.connectedDominationNumber_rectGridGraph_le_fujie`,
  `Papers.arxiv_2011_11328.toNat_connectedDominationNumber_rectGridGraph_le_fujie`: Eq. (1)
  upper bound on $\gamma_{\mathrm{c}}(G_{n,m})$.
- `Papers.arxiv_2011_11328.paperApproxLower`: the paper's approximate lower bound
  $L = mn / 3 + 2m / 9$, exact $\mathbb{Q}$ formulas for Tables 1–2 (`m % 3` and `n % 3` in
  `{0, 1, 2}`), size comparisons `card_fujieD1_le_card_fujieD2_of_dvd_three` and
  `card_fujieD2_le_card_fujieD1_of_not_dvd_three_of_dvd_three`, and ceiling approximation bounds
  `paperApproxLower_le_mainLower_div` and `mainLower_lt_paperApproxLower_add_two`.

## Source correspondence

- `paper.tex:69-82` and Fig. 1 (, `paper.tex:88-130`): `fujieD1`, `fujieD2`,
  `errata_fujieD2_counterexample_of_lt`, `errata_fujieD2_counterexample`.
- `paper.tex:84-86`: `connectedDominationNumber_rectGridGraph_le_fujie`.
- `paper.tex:407-441` (Section 2.3, Tables 1–2 , ):
  `paperApproxLower`, gap formulas, comparisons, and ceiling bounds.

## Formalization Notes

- `paper.tex:80`: in the vertex listing of $D_2$, the paper writes `(3,2),(4,2),...,(m-2,2)`,
  which swaps the dimension bound, goes out of range when $m > n$, and produces a disconnected
  non-CDS of strictly smaller cardinality when $4 \le m < n$; the intended endpoint (matching
  Figure 1 for $G_{7,11}$, Eq. (1), and transpose symmetry with $D_1$) is `(n-2, 2)`. `fujieD2`
  formalizes the corrected transpose construction, while `errata_fujieD2_counterexample_of_lt`
  and `errata_fujieD2_counterexample` refute the literal `paper.tex:80` specification.
-/

public section

namespace Papers.arxiv_2011_11328

open Combinatorics.Grid SimpleGraph

/-! ### 1. Fujie's Constructions $D_1$ and $D_2$ -/

section FujieConstructions

/-- Fujie's first connected dominating set $D_1$ of `rectGridGraph n m` (`paper.tex:69-75`) in
$0$-based coordinates `(i, j) : Fin n × Fin m`: column `1`, column `m - 2`, row `1` on columns
`2 .. m - 3`, and internal vertical rungs `(i, 3 * k + 1)` for `2 ≤ i` and `1 ≤ k ≤ (m - 4) / 3`. -/
def fujieD1 (n m : ℕ) : Finset (Fin n × Fin m) :=
  Finset.univ.filter fun u ↦
    u.2.1 = 1 ∨ u.2.1 = m - 2 ∨
      (u.1.1 = 1 ∧ 2 ≤ u.2.1 ∧ u.2.1 ≤ m - 3) ∨
      (2 ≤ u.1.1 ∧ 4 ≤ u.2.1 ∧ u.2.1 ≤ m - 3 ∧ u.2.1 % 3 = 1)

lemma fujieD1_def (n m : ℕ) :
    fujieD1 n m =
      Finset.univ.filter fun u ↦
        u.2.1 = 1 ∨ u.2.1 = m - 2 ∨
          (u.1.1 = 1 ∧ 2 ≤ u.2.1 ∧ u.2.1 ≤ m - 3) ∨
          (2 ≤ u.1.1 ∧ 4 ≤ u.2.1 ∧ u.2.1 ≤ m - 3 ∧ u.2.1 % 3 = 1) := by
  unfold fujieD1; rfl

@[simp, grind =] lemma mem_fujieD1 {n m : ℕ} {u : Fin n × Fin m} :
    u ∈ fujieD1 n m ↔
      u.2.1 = 1 ∨ u.2.1 = m - 2 ∨
        (u.1.1 = 1 ∧ 2 ≤ u.2.1 ∧ u.2.1 ≤ m - 3) ∨
        (2 ≤ u.1.1 ∧ 4 ≤ u.2.1 ∧ u.2.1 ≤ m - 3 ∧ u.2.1 % 3 = 1) := by
  simp [fujieD1_def]

/-- Equivalent parameterization of `fujieD1` rungs using explicit `k` with
`1 ≤ k ≤ (m - 4) / 3` (`paper.tex:74`). -/
theorem mem_fujieD1_iff_exists {n m : ℕ} {u : Fin n × Fin m} :
    u ∈ fujieD1 n m ↔
      u.2.1 = 1 ∨ u.2.1 = m - 2 ∨
        (u.1.1 = 1 ∧ 2 ≤ u.2.1 ∧ u.2.1 ≤ m - 3) ∨
        (2 ≤ u.1.1 ∧ ∃ k : ℕ, 1 ≤ k ∧ k ≤ (m - 4) / 3 ∧ u.2.1 = 3 * k + 1) := by
  rw [mem_fujieD1]
  have hrung : (4 ≤ u.2.1 ∧ u.2.1 ≤ m - 3 ∧ u.2.1 % 3 = 1) ↔
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ (m - 4) / 3 ∧ u.2.1 = 3 * k + 1 := by
    constructor
    · rintro ⟨h4, hm3, hmod⟩
      exact ⟨u.2.1 / 3, by omega, by omega, by omega⟩
    · rintro ⟨k, hk1, hkm, heq⟩
      omega
  simp only [hrung]

/-- Fujie's second connected dominating set $D_2$ of `rectGridGraph n m` (`paper.tex:76-82`),
defined as the exact transpose of `fujieD1 m n` (fixing the `paper.tex:80` typo `(m - 2, 2)` to
`(n - 2, 2)`). -/
def fujieD2 (n m : ℕ) : Finset (Fin n × Fin m) :=
  Finset.univ.filter fun u ↦
    u.1.1 = 1 ∨ u.1.1 = n - 2 ∨
      (u.2.1 = 1 ∧ 2 ≤ u.1.1 ∧ u.1.1 ≤ n - 3) ∨
      (2 ≤ u.2.1 ∧ 4 ≤ u.1.1 ∧ u.1.1 ≤ n - 3 ∧ u.1.1 % 3 = 1)

lemma fujieD2_def (n m : ℕ) :
    fujieD2 n m =
      Finset.univ.filter fun u ↦
        u.1.1 = 1 ∨ u.1.1 = n - 2 ∨
          (u.2.1 = 1 ∧ 2 ≤ u.1.1 ∧ u.1.1 ≤ n - 3) ∨
          (2 ≤ u.2.1 ∧ 4 ≤ u.1.1 ∧ u.1.1 ≤ n - 3 ∧ u.1.1 % 3 = 1) := by
  unfold fujieD2; rfl

@[simp, grind =] lemma mem_fujieD2 {n m : ℕ} {u : Fin n × Fin m} :
    u ∈ fujieD2 n m ↔
      u.1.1 = 1 ∨ u.1.1 = n - 2 ∨
        (u.2.1 = 1 ∧ 2 ≤ u.1.1 ∧ u.1.1 ≤ n - 3) ∨
        (2 ≤ u.2.1 ∧ 4 ≤ u.1.1 ∧ u.1.1 ≤ n - 3 ∧ u.1.1 % 3 = 1) := by
  simp [fujieD2_def]

lemma mem_fujieD2_iff_swap {n m : ℕ} {u : Fin n × Fin m} :
    u ∈ fujieD2 n m ↔ u.swap ∈ fujieD1 m n := by
  simp [mem_fujieD2, mem_fujieD1]

/-- `fujieD2 n m` is the image of `fujieD1 m n` under the transpose graph isomorphism
`rectGridSwapIso m n`. -/
theorem fujieD2_eq_map_fujieD1 (n m : ℕ) :
    fujieD2 n m = (fujieD1 m n).map (rectGridSwapIso m n).toEquiv.toEmbedding := by
  ext u
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv, rectGridSwapIso_apply,
    mem_fujieD2_iff_swap]
  constructor
  · intro hu
    exact ⟨u.swap, hu, u.swap_swap⟩
  · rintro ⟨v, hv, rfl⟩
    simpa using hv

theorem coe_fujieD2 (n m : ℕ) :
    (fujieD2 n m : Set (Fin n × Fin m)) =
      (rectGridSwapIso m n) '' (fujieD1 m n : Set (Fin m × Fin n)) := by
  rw [fujieD2_eq_map_fujieD1, Finset.coe_map]
  rfl

/-- Exact cardinality of `fujieD1 n m` for `4 ≤ n, 4 ≤ m`. -/
theorem card_fujieD1 {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m) :
    (fujieD1 n m).card = 2 * n + (m - 4) + ((m - 4) / 3) * (n - 2) := by
  let c1 : Finset (Fin n × Fin m) := Finset.univ.image fun i ↦ (i, ⟨1, by omega⟩)
  let c2 : Finset (Fin n × Fin m) := Finset.univ.image fun i ↦ (i, ⟨m - 2, by omega⟩)
  let r1 : Finset (Fin n × Fin m) := (Finset.Icc 2 (m - 3)).attach.image
    fun j ↦ (⟨1, by omega⟩, ⟨j.1, by have := Finset.mem_Icc.mp j.2; omega⟩)
  let idx : Finset (ℕ × ℕ) := Finset.Icc 1 ((m - 4) / 3) ×ˢ Finset.Icc 2 (n - 1)
  let fRung : idx → Fin n × Fin m := fun x ↦
    (⟨x.1.2, by have := Finset.mem_Icc.mp (Finset.mem_product.mp x.2).2; omega⟩,
     ⟨3 * x.1.1 + 1, by have := Finset.mem_Icc.mp (Finset.mem_product.mp x.2).1; omega⟩)
  let rungs : Finset (Fin n × Fin m) := idx.attach.image fRung
  have hc1_mem (u : Fin n × Fin m) : u ∈ c1 ↔ u.2.1 = 1 := by
    simp only [c1, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; rfl
    · intro hj; exact ⟨u.1, Prod.ext rfl (Fin.ext hj.symm)⟩
  have hc2_mem (u : Fin n × Fin m) : u ∈ c2 ↔ u.2.1 = m - 2 := by
    simp only [c2, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; rfl
    · intro hj; exact ⟨u.1, Prod.ext rfl (Fin.ext hj.symm)⟩
  have hr1_mem (u : Fin n × Fin m) :
      u ∈ r1 ↔ u.1.1 = 1 ∧ 2 ≤ u.2.1 ∧ u.2.1 ≤ m - 3 := by
    simp only [r1, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Icc]
    constructor
    · rintro ⟨j, ⟨hj2, hjm⟩, rfl⟩; exact ⟨rfl, hj2, hjm⟩
    · rintro ⟨hi, hj2, hjm⟩
      exact ⟨u.2.1, ⟨hj2, hjm⟩, Prod.ext (Fin.ext hi.symm) (Fin.ext rfl)⟩
  have hrungs_mem (u : Fin n × Fin m) :
      u ∈ rungs ↔ 2 ≤ u.1.1 ∧ 4 ≤ u.2.1 ∧ u.2.1 ≤ m - 3 ∧ u.2.1 % 3 = 1 := by
    simp only [rungs, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨⟨k, i⟩, hx, hu⟩
      have hx' := Finset.mem_product.mp hx
      have hk := Finset.mem_Icc.mp hx'.1
      have hi := Finset.mem_Icc.mp hx'.2
      rw [← hu]
      simp only [fRung]
      exact ⟨hi.1, by omega, by omega, by omega⟩
    · rintro ⟨hi2, hj4, hjm, hmod⟩
      have hin : u.1.1 ≤ n - 1 := by have := u.1.2; omega
      have hmem : (u.2.1 / 3, u.1.1) ∈ idx :=
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          Finset.mem_Icc.mpr ⟨hi2, hin⟩⟩
      refine ⟨(u.2.1 / 3, u.1.1), hmem, ?_⟩
      simp only [fRung]
      exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp only; omega))
  have heq : fujieD1 n m = c1 ∪ c2 ∪ r1 ∪ rungs := by
    ext u
    simp only [Finset.mem_union, mem_fujieD1, hc1_mem, hc2_mem, hr1_mem, hrungs_mem]
    tauto
  have hd12 : Disjoint c1 c2 :=
    Finset.disjoint_left.mpr fun u h1 h2 ↦ by
      rw [hc1_mem] at h1; rw [hc2_mem] at h2; omega
  have hd123 : Disjoint (c1 ∪ c2) r1 :=
    Finset.disjoint_left.mpr fun u h12 h3 ↦ by
      simp only [Finset.mem_union, hc1_mem, hc2_mem] at h12
      rw [hr1_mem] at h3
      omega
  have hd1234 : Disjoint (c1 ∪ c2 ∪ r1) rungs :=
    Finset.disjoint_left.mpr fun u h123 h4 ↦ by
      simp only [Finset.mem_union, hc1_mem, hc2_mem, hr1_mem] at h123
      rw [hrungs_mem] at h4
      omega
  have hc1_card : c1.card = n := by
    rw [Finset.card_image_of_injective _ fun a b h ↦ (Prod.ext_iff.mp h).1,
      Finset.card_univ, Fintype.card_fin]
  have hc2_card : c2.card = n := by
    rw [Finset.card_image_of_injective _ fun a b h ↦ (Prod.ext_iff.mp h).1,
      Finset.card_univ, Fintype.card_fin]
  have hr1_card : r1.card = m - 4 := by
    rw [Finset.card_image_of_injective _
        fun a b h ↦ Subtype.ext (Fin.val_eq_of_eq (Prod.ext_iff.mp h).2),
      Finset.card_attach, Nat.card_Icc]
    omega
  have hrungs_card : rungs.card = ((m - 4) / 3) * (n - 2) := by
    have hinj : Function.Injective fRung := fun a b h ↦ by
      have h1 : a.1.2 = b.1.2 := congrArg (fun p : Fin n × Fin m ↦ p.1.1) h
      have h2 : 3 * a.1.1 + 1 = 3 * b.1.1 + 1 := congrArg (fun p : Fin n × Fin m ↦ p.2.1) h
      exact Subtype.ext (Prod.ext (by omega) h1)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, Finset.card_product,
      Nat.card_Icc, Nat.card_Icc]
    congr 1
  rw [heq, Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd123,
    Finset.card_union_of_disjoint hd12, hc1_card, hc2_card, hr1_card, hrungs_card]
  omega

theorem card_fujieD2_eq_card_fujieD1 (n m : ℕ) : (fujieD2 n m).card = (fujieD1 m n).card := by
  rw [fujieD2_eq_map_fujieD1, Finset.card_map]

/-- Exact cardinality of `fujieD2 n m` for `4 ≤ n, 4 ≤ m`. -/
theorem card_fujieD2 {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m) :
    (fujieD2 n m).card = 2 * m + (n - 4) + ((n - 4) / 3) * (m - 2) := by
  rw [card_fujieD2_eq_card_fujieD1, card_fujieD1 hm hn]

lemma card_fujieD1_seven_eleven : (fujieD1 7 11).card = 31 := by
  rw [card_fujieD1 (by omega) (by omega)]

lemma card_fujieD2_seven_eleven : (fujieD2 7 11).card = 34 := by
  rw [card_fujieD2 (by omega) (by omega)]

end FujieConstructions

/-! ### 2. Connected Domination of $D_1$ and $D_2$ and Eq. (1) -/

section ConnectedDomination

/-- `fujieD1 n m` is a dominating set of `rectGridGraph n m` for `4 ≤ n, 4 ≤ m`. -/
theorem fujieD1_isDominatingSet {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m) :
    (rectGridGraph n m).IsDominatingSet (fujieD1 n m : Set (Fin n × Fin m)) := by
  intro u hu
  simp only [Finset.mem_coe, mem_fujieD1] at hu
  have hu1 : u.2.1 ≠ 1 := fun h ↦ hu (Or.inl h)
  have hum2 : u.2.1 ≠ m - 2 := fun h ↦ hu (Or.inr (Or.inl h))
  have hi : u.1.1 < n := u.1.2
  have hj : u.2.1 < m := u.2.2
  by_cases hj0 : u.2.1 = 0
  · refine ⟨(u.1, ⟨1, by omega⟩), by simp, ?_⟩
    rw [rectGridGraph_adj, rectGridDist_def]; dsimp only; omega
  · by_cases hjm1 : u.2.1 = m - 1
    · refine ⟨(u.1, ⟨m - 2, by omega⟩), by simp, ?_⟩
      rw [rectGridGraph_adj, rectGridDist_def]; dsimp only; omega
    · have hj_mid : 2 ≤ u.2.1 ∧ u.2.1 ≤ m - 3 := by omega
      by_cases hi0 : u.1.1 = 0
      · refine ⟨(⟨1, by omega⟩, u.2), ?_, ?_⟩
        · simp only [Finset.mem_coe, mem_fujieD1]
          exact Or.inr (Or.inr (Or.inl ⟨trivial, hj_mid⟩))
        · rw [rectGridGraph_adj, rectGridDist_def]; dsimp only; omega
      · have hui1 : u.1.1 ≠ 1 := fun h ↦ hu (Or.inr (Or.inr (Or.inl ⟨h, hj_mid⟩)))
        have hi2 : 2 ≤ u.1.1 := by omega
        have hmod : u.2.1 % 3 = 0 ∨ u.2.1 % 3 = 1 ∨ u.2.1 % 3 = 2 := by omega
        rcases hmod with h0 | h1 | h2
        · refine ⟨(u.1, ⟨u.2.1 + 1, by omega⟩), ?_, ?_⟩
          · simp only [Finset.mem_coe, mem_fujieD1]
            by_cases hlast : u.2.1 + 1 = m - 2
            · exact Or.inr (Or.inl hlast)
            · exact Or.inr (Or.inr (Or.inr ⟨hi2, by omega, by omega, by omega⟩))
          · rw [rectGridGraph_adj, rectGridDist_def]; dsimp only; omega
        · exfalso; exact hu (Or.inr (Or.inr (Or.inr ⟨hi2, by omega, hj_mid.2, h1⟩)))
        · refine ⟨(u.1, ⟨u.2.1 - 1, by omega⟩), ?_, ?_⟩
          · simp only [Finset.mem_coe, mem_fujieD1]
            by_cases hfirst : u.2.1 - 1 = 1
            · exact Or.inl hfirst
            · exact Or.inr (Or.inr (Or.inr ⟨hi2, by omega, by omega, by omega⟩))
          · rw [rectGridGraph_adj, rectGridDist_def]; dsimp only; omega

/-- `fujieD1 n m` induces a connected subgraph of `rectGridGraph n m` for `4 ≤ n, 4 ≤ m`. -/
theorem connected_induce_fujieD1 {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m) :
    ((rectGridGraph n m).induce (fujieD1 n m : Set (Fin n × Fin m))).Connected := by
  let D : Set (Fin n × Fin m) := (fujieD1 n m : Set (Fin n × Fin m))
  let H := (rectGridGraph n m).induce D
  have hrow_mem : ∀ (j : ℕ) (_ : 1 ≤ j) (hjm : j ≤ m - 2),
      (⟨1, by omega⟩, ⟨j, by omega⟩) ∈ D := by
    intro j hj1 hjm
    simp only [D, Finset.mem_coe, mem_fujieD1]
    by_cases hj_one : j = 1
    · exact Or.inl hj_one
    · by_cases hj_last : j = m - 2
      · exact Or.inr (Or.inl hj_last)
      · exact Or.inr (Or.inr (Or.inl ⟨trivial, by omega, by omega⟩))
  let root : D := ⟨(⟨1, by omega⟩, ⟨1, by omega⟩), hrow_mem 1 (by omega) (by omega)⟩
  have hrow_walk : ∀ (t : ℕ) (ht : 1 + t ≤ m - 2),
      H.Reachable root ⟨(⟨1, by omega⟩, ⟨1 + t, by omega⟩), hrow_mem (1 + t) (by omega) ht⟩ := by
    intro t
    induction t with
    | zero =>
      intro ht
      exact Reachable.refl root
    | succ t ih =>
      intro ht
      have ht' : 1 + t ≤ m - 2 := by omega
      have hadj_grid : (rectGridGraph n m).Adj
          (⟨1, by omega⟩, ⟨1 + t, by omega⟩) (⟨1, by omega⟩, ⟨1 + (t + 1), by omega⟩) := by
        rw [rectGridGraph_adj, rectGridDist_def]
        dsimp only
        omega
      have hadj : H.Adj
          ⟨(⟨1, by omega⟩, ⟨1 + t, by omega⟩), hrow_mem (1 + t) (by omega) ht'⟩
          ⟨(⟨1, by omega⟩, ⟨1 + (t + 1), by omega⟩), hrow_mem (1 + (t + 1)) (by omega) ht⟩ :=
        hadj_grid
      exact (ih ht').trans (Adj.reachable hadj)
  have hrow_reach : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjm : j ≤ m - 2),
      H.Reachable root ⟨(⟨1, by omega⟩, ⟨j, by omega⟩), hrow_mem j hj1 hjm⟩ := by
    intro j hj1 hjm
    have h := hrow_walk (j - 1) (by omega)
    have hsub : (⟨(⟨1, by omega⟩, ⟨1 + (j - 1), by omega⟩),
        hrow_mem (1 + (j - 1)) (by omega) (by omega)⟩ : D) =
        ⟨(⟨1, by omega⟩, ⟨j, by omega⟩), hrow_mem j hj1 hjm⟩ :=
      Subtype.ext (Prod.ext rfl (Fin.ext (by dsimp only; omega)))
    exact hsub ▸ h
  have hreach : ∀ u : D, H.Reachable root u := by
    intro ⟨u, hu⟩
    have hu_mem : u ∈ fujieD1 n m := hu
    rw [mem_fujieD1] at hu_mem
    have hj1 : 1 ≤ u.2.1 := by omega
    have hjm : u.2.1 ≤ m - 2 := by have := u.2.2; omega
    let anchor : D := ⟨(⟨1, by omega⟩, u.2), hrow_mem u.2.1 hj1 hjm⟩
    have hbase : H.Reachable root anchor := by
      have ha := hrow_reach u.2.1 hj1 hjm
      have heq : (⟨(⟨1, by omega⟩, ⟨u.2.1, by omega⟩), hrow_mem u.2.1 hj1 hjm⟩ : D) =
          anchor :=
        Subtype.ext (Prod.ext rfl (Fin.ext rfl))
      exact heq ▸ ha
    by_cases hi0 : u.1.1 = 0
    · have hadj_grid : (rectGridGraph n m).Adj (⟨1, by omega⟩, u.2) u := by
        rw [rectGridGraph_adj, rectGridDist_def]
        dsimp only
        omega
      have hadj : H.Adj anchor ⟨u, hu⟩ := hadj_grid
      exact hbase.trans (Adj.reachable hadj)
    · by_cases hi1 : u.1.1 = 1
      · have heq : anchor = ⟨u, hu⟩ :=
          Subtype.ext (Prod.ext (Fin.ext (by dsimp only [anchor]; omega)) rfl)
        exact heq ▸ hbase
      · have hi2 : 2 ≤ u.1.1 := by omega
        have hj_rung : u.2.1 = 1 ∨ u.2.1 = m - 2 ∨
            (4 ≤ u.2.1 ∧ u.2.1 ≤ m - 3 ∧ u.2.1 % 3 = 1) := by omega
        have hcol_mem : ∀ (i : ℕ) (_ : 1 ≤ i) (hi_le : i ≤ u.1.1),
            (⟨i, by have := u.1.2; omega⟩, u.2) ∈ D := by
          intro i hi_ge hi_le
          simp only [D, Finset.mem_coe, mem_fujieD1]
          rcases hj_rung with h_one | h_last | ⟨h4, hm3, hmod⟩
          · exact Or.inl h_one
          · exact Or.inr (Or.inl h_last)
          · by_cases hi1' : i = 1
            · exact Or.inr (Or.inr (Or.inl ⟨hi1', by omega, hm3⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨by omega, h4, hm3, hmod⟩))
        have hcol_walk : ∀ (d : ℕ) (hd : 1 + d ≤ u.1.1),
            H.Reachable anchor ⟨(⟨1 + d, by have := u.1.2; omega⟩, u.2),
              hcol_mem (1 + d) (by omega) hd⟩ := by
          intro d
          induction d with
          | zero =>
            intro hd
            exact Reachable.refl anchor
          | succ d ih =>
            intro hd
            have hd' : 1 + d ≤ u.1.1 := by omega
            have hadj_grid : (rectGridGraph n m).Adj
                (⟨1 + d, by have := u.1.2; omega⟩, u.2)
                (⟨1 + (d + 1), by have := u.1.2; omega⟩, u.2) := by
              rw [rectGridGraph_adj, rectGridDist_def]
              dsimp only
              omega
            have hadj : H.Adj
                ⟨(⟨1 + d, by have := u.1.2; omega⟩, u.2), hcol_mem (1 + d) (by omega) hd'⟩
                ⟨(⟨1 + (d + 1), by have := u.1.2; omega⟩, u.2),
                  hcol_mem (1 + (d + 1)) (by omega) hd⟩ :=
              hadj_grid
            exact (ih hd').trans (Adj.reachable hadj)
        have hdown := hcol_walk (u.1.1 - 1) (by omega)
        have heq : (⟨(⟨1 + (u.1.1 - 1), by have := u.1.2; omega⟩, u.2),
            hcol_mem (1 + (u.1.1 - 1)) (by omega) (by omega)⟩ : D) = ⟨u, hu⟩ :=
          Subtype.ext (Prod.ext (Fin.ext (by dsimp only; omega)) rfl)
        exact hbase.trans (heq ▸ hdown)
  exact (SimpleGraph.connected_iff H).mpr
    ⟨fun a b ↦ (hreach a).symm.trans (hreach b), ⟨root⟩⟩

/-- `fujieD1 n m` is a connected dominating set of `rectGridGraph n m` for `4 ≤ n, 4 ≤ m`. -/
theorem fujieD1_isConnectedDominatingSet {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m) :
    (rectGridGraph n m).IsConnectedDominatingSet (fujieD1 n m : Set (Fin n × Fin m)) :=
  ⟨connected_induce_fujieD1 hn hm, fujieD1_isDominatingSet hn hm⟩

/-- `fujieD2 n m` is a connected dominating set of `rectGridGraph n m` for `4 ≤ n, 4 ≤ m`. -/
theorem fujieD2_isConnectedDominatingSet {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m) :
    (rectGridGraph n m).IsConnectedDominatingSet (fujieD2 n m : Set (Fin n × Fin m)) := by
  rw [coe_fujieD2, (rectGridSwapIso m n).isConnectedDominatingSet_image_iff]
  exact fujieD1_isConnectedDominatingSet hm hn

/-- **Eq. (1) (, `paper.tex:84-86`)**: Fujie's upper bound on the extended
connected domination number of `rectGridGraph n m` for `4 ≤ n, 4 ≤ m`. -/
theorem connectedDominationNumber_rectGridGraph_le_fujie {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m) :
    (rectGridGraph n m).connectedDominationNumber ≤
      ((min (2 * n + (m - 4) + ((m - 4) / 3) * (n - 2))
        (2 * m + (n - 4) + ((n - 4) / 3) * (m - 2)) : ℕ) : ℕ∞) := by
  rcases le_total (2 * n + (m - 4) + ((m - 4) / 3) * (n - 2))
      (2 * m + (n - 4) + ((n - 4) / 3) * (m - 2)) with hle | hle
  · rw [min_eq_left hle, ← card_fujieD1 hn hm]
    exact (fujieD1_isConnectedDominatingSet hn hm).connectedDominationNumber_le_card
  · rw [min_eq_right hle, ← card_fujieD2 hn hm]
    exact (fujieD2_isConnectedDominatingSet hn hm).connectedDominationNumber_le_card

/-- Natural-number form of Eq. (1) (, `paper.tex:84-86`). -/
theorem toNat_connectedDominationNumber_rectGridGraph_le_fujie {n m : ℕ}
    (hn : 4 ≤ n) (hm : 4 ≤ m) :
    (rectGridGraph n m).connectedDominationNumber.toNat ≤
      min (2 * n + (m - 4) + ((m - 4) / 3) * (n - 2))
        (2 * m + (n - 4) + ((n - 4) / 3) * (m - 2)) := by
  refine le_min ?_ ?_
  · rw [← card_fujieD1 hn hm]
    exact (fujieD1_isConnectedDominatingSet hn hm).toNat_connectedDominationNumber_le
  · rw [← card_fujieD2 hn hm]
    exact (fujieD2_isConnectedDominatingSet hn hm).toNat_connectedDominationNumber_le

/-- Case 1 errata counterexample for the literal `paper.tex:80` specification of $D_2$: for
every `4 ≤ m < n`, replacing `(n - 2, 2)` by `(m - 2, 2)` (`u.1.1 ≤ m - 3`) yields a vertex set
`S` that fails `(rectGridGraph n m).IsConnectedDominatingSet` (row `1` and row `n - 2` lie in
different components of the induced subgraph) and has cardinality strictly below
`2 * m + (n - 4) + ((n - 4) / 3) * (m - 2)`. -/
theorem errata_fujieD2_counterexample_of_lt {n m : ℕ} (hm : 4 ≤ m) (hmn : m < n) :
    ∃ S : Finset (Fin n × Fin m),
      S = Finset.univ.filter (fun u : Fin n × Fin m ↦
        u.1.1 = 1 ∨ u.1.1 = n - 2 ∨
          (u.2.1 = 1 ∧ 2 ≤ u.1.1 ∧ u.1.1 ≤ m - 3) ∨
          (2 ≤ u.2.1 ∧ 4 ≤ u.1.1 ∧ u.1.1 ≤ n - 3 ∧ u.1.1 % 3 = 1)) ∧
      ¬ (rectGridGraph n m).IsConnectedDominatingSet (S : Set (Fin n × Fin m)) ∧
      S.card ≠ 2 * m + (n - 4) + ((n - 4) / 3) * (m - 2) ∧
      S.card < 2 * m + (n - 4) + ((n - 4) / 3) * (m - 2) := by
  let S : Finset (Fin n × Fin m) :=
    Finset.univ.filter fun u : Fin n × Fin m ↦
      u.1.1 = 1 ∨ u.1.1 = n - 2 ∨
        (u.2.1 = 1 ∧ 2 ≤ u.1.1 ∧ u.1.1 ≤ m - 3) ∨
        (2 ≤ u.2.1 ∧ 4 ≤ u.1.1 ∧ u.1.1 ≤ n - 3 ∧ u.1.1 % 3 = 1)
  have hn : 4 ≤ n := by omega
  have hmem : ∀ {u : Fin n × Fin m}, u ∈ S ↔
      u.1.1 = 1 ∨ u.1.1 = n - 2 ∨
        (u.2.1 = 1 ∧ 2 ≤ u.1.1 ∧ u.1.1 ≤ m - 3) ∨
        (2 ≤ u.2.1 ∧ 4 ≤ u.1.1 ∧ u.1.1 ≤ n - 3 ∧ u.1.1 % 3 = 1) := by
    intro u; simp [S]
  have hsub : S ⊂ fujieD2 n m := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun u hu ↦ ?_, fun heq ↦ ?_⟩
    · rw [hmem] at hu; rw [mem_fujieD2]; omega
    · let w : Fin n × Fin m := (⟨n - 3, by omega⟩, ⟨1, by omega⟩)
      have hw2 : w ∈ fujieD2 n m := by rw [mem_fujieD2]; dsimp [w]; omega
      rw [← heq, hmem] at hw2
      dsimp [w] at hw2
      omega
  have hlt : S.card < 2 * m + (n - 4) + ((n - 4) / 3) * (m - 2) := by
    calc S.card < (fujieD2 n m).card := Finset.card_lt_card hsub
      _ = 2 * m + (n - 4) + ((n - 4) / 3) * (m - 2) := card_fujieD2 hn hm
  have hnot_cds : ¬ (rectGridGraph n m).IsConnectedDominatingSet (S : Set (Fin n × Fin m)) := by
    intro hcds
    have hstep : ∀ {x y : (S : Set (Fin n × Fin m))},
        ((rectGridGraph n m).induce (S : Set (Fin n × Fin m))).Adj x y →
        x.1.1.1 ≤ m - 3 → y.1.1.1 ≤ m - 3 := by
      intro x y hadj hx
      by_contra hy
      have hadj' : (rectGridGraph n m).Adj x.1 y.1 := hadj
      rw [rectGridGraph_adj, rectGridDist_def] at hadj'
      have hx' : x.1.1.1 = m - 3 := by omega
      have hy' : y.1.1.1 = m - 2 := by omega
      have hcol : x.1.2.1 = y.1.2.1 := by omega
      have hy_mem := hmem.mp y.2
      have hy4 : 2 ≤ y.1.2.1 ∧ 4 ≤ m - 2 ∧ (m - 2) % 3 = 1 := by omega
      have hx_mem := hmem.mp x.2
      omega
    have hwalk : ∀ {x y : (S : Set (Fin n × Fin m))},
        ((rectGridGraph n m).induce (S : Set (Fin n × Fin m))).Walk x y →
        x.1.1.1 ≤ m - 3 → y.1.1.1 ≤ m - 3 := by
      intro x y p
      induction p with
      | nil => exact id
      | cons hadj _ ih => intro hx; exact ih (hstep hadj hx)
    let a : (S : Set (Fin n × Fin m)) :=
      ⟨(⟨1, by omega⟩, ⟨1, by omega⟩), hmem.mpr (Or.inl rfl)⟩
    let b : (S : Set (Fin n × Fin m)) :=
      ⟨(⟨n - 2, by omega⟩, ⟨1, by omega⟩), hmem.mpr (Or.inr (Or.inl rfl))⟩
    obtain ⟨p⟩ := hcds.1.preconnected a b
    have hb : b.1.1.1 ≤ m - 3 := hwalk p (by dsimp [a]; omega)
    dsimp [b] at hb
    omega
  exact ⟨S, rfl, hnot_cds, by omega, hlt⟩

/-- Concrete Case 1 errata counterexample for the literal `paper.tex:80` specification of $D_2$
on `rectGridGraph 8 5` (`4 ≤ 8`, `4 ≤ 5`). -/
theorem errata_fujieD2_counterexample :
    ∃ S : Finset (Fin 8 × Fin 5),
      S = Finset.univ.filter (fun u : Fin 8 × Fin 5 ↦
        u.1.1 = 1 ∨ u.1.1 = 8 - 2 ∨
          (u.2.1 = 1 ∧ 2 ≤ u.1.1 ∧ u.1.1 ≤ 5 - 3) ∨
          (2 ≤ u.2.1 ∧ 4 ≤ u.1.1 ∧ u.1.1 ≤ 8 - 3 ∧ u.1.1 % 3 = 1)) ∧
      ¬ (rectGridGraph 8 5).IsConnectedDominatingSet (S : Set (Fin 8 × Fin 5)) ∧
      S.card ≠ 2 * 5 + (8 - 4) + ((8 - 4) / 3) * (5 - 2) ∧
      S.card < 2 * 5 + (8 - 4) + ((8 - 4) / 3) * (5 - 2) :=
  errata_fujieD2_counterexample_of_lt (by omega) (by omega)

end ConnectedDomination

/-! ### 3. Section 2.3 Gap Tables and Asymptotic Comparison -/

section GapAnalysis

/-- The Section 2.3 approximate lower bound $L = mn / 3 + 2m / 9$ (`paper.tex:408`). -/
def paperApproxLower (n m : ℕ) : ℚ := (m * n : ℚ) / 3 + 2 * (m : ℚ) / 9

lemma paperApproxLower_def (n m : ℕ) :
    paperApproxLower n m = (m * n : ℚ) / 3 + 2 * (m : ℚ) / 9 := by
  unfold paperApproxLower; rfl

private lemma cast_card_fujieD1_eq {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m) :
    ((fujieD1 n m).card : ℚ) =
      2 * (n : ℚ) + ((m : ℚ) - 4) + (((m - 4) / 3 : ℕ) : ℚ) * ((n : ℚ) - 2) := by
  rw [card_fujieD1 hn hm]
  have hn2 : 2 ≤ n := by omega
  push_cast [hm, hn2]
  rfl

/-- Table 1 (`m % 3 = 0`): exact cardinality formula for $D_1$ (`paper.tex:416`). -/
theorem cast_card_fujieD1_of_mod_three_eq_zero {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    (hm3 : m % 3 = 0) :
    ((fujieD1 n m).card : ℚ) = (m * n : ℚ) / 3 + (m : ℚ) / 3 := by
  rw [cast_card_fujieD1_eq hn hm]
  have hk : m = 3 * ((m - 4) / 3) + 6 := by omega
  have hk_rat : (((m - 4) / 3 : ℕ) : ℚ) = ((m : ℚ) - 6) / 3 := by
    have hq : (m : ℚ) = 3 * (((m - 4) / 3 : ℕ) : ℚ) + 6 := by exact_mod_cast hk
    linarith
  rw [hk_rat]
  ring

/-- Table 1 (`m % 3 = 1`): exact cardinality formula for $D_1$ (`paper.tex:418`). -/
theorem cast_card_fujieD1_of_mod_three_eq_one {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    (hm3 : m % 3 = 1) :
    ((fujieD1 n m).card : ℚ) = (m * n : ℚ) / 3 + (m : ℚ) / 3 + 2 * (n : ℚ) / 3 - 4 / 3 := by
  rw [cast_card_fujieD1_eq hn hm]
  have hk : m = 3 * ((m - 4) / 3) + 4 := by omega
  have hk_rat : (((m - 4) / 3 : ℕ) : ℚ) = ((m : ℚ) - 4) / 3 := by
    have hq : (m : ℚ) = 3 * (((m - 4) / 3 : ℕ) : ℚ) + 4 := by exact_mod_cast hk
    linarith
  rw [hk_rat]
  ring

/-- Table 1 (`m % 3 = 2`): exact cardinality formula for $D_1$ (`paper.tex:420`). -/
theorem cast_card_fujieD1_of_mod_three_eq_two {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    (hm3 : m % 3 = 2) :
    ((fujieD1 n m).card : ℚ) = (m * n : ℚ) / 3 + (m : ℚ) / 3 + (n : ℚ) / 3 - 2 / 3 := by
  rw [cast_card_fujieD1_eq hn hm]
  have hk : m = 3 * ((m - 4) / 3) + 5 := by omega
  have hk_rat : (((m - 4) / 3 : ℕ) : ℚ) = ((m : ℚ) - 5) / 3 := by
    have hq : (m : ℚ) = 3 * (((m - 4) / 3 : ℕ) : ℚ) + 5 := by exact_mod_cast hk
    linarith
  rw [hk_rat]
  ring

/-- Table 1 (`m % 3 = 0`): $|D_1| - mn / 3 = m / 3$ (`paper.tex:416`). -/
theorem cast_card_fujieD1_sub_div_three_of_mod_three_eq_zero {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    (hm3 : m % 3 = 0) :
    ((fujieD1 n m).card : ℚ) - (m * n : ℚ) / 3 = (m : ℚ) / 3 := by
  rw [cast_card_fujieD1_of_mod_three_eq_zero hn hm hm3]; ring

/-- Table 1 (`m % 3 = 1`): $|D_1| - mn / 3 = m / 3 + 2n / 3 - 4 / 3$ (`paper.tex:418`). -/
theorem cast_card_fujieD1_sub_div_three_of_mod_three_eq_one {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    (hm3 : m % 3 = 1) :
    ((fujieD1 n m).card : ℚ) - (m * n : ℚ) / 3 = (m : ℚ) / 3 + 2 * (n : ℚ) / 3 - 4 / 3 := by
  rw [cast_card_fujieD1_of_mod_three_eq_one hn hm hm3]; ring

/-- Table 1 (`m % 3 = 2`): $|D_1| - mn / 3 = m / 3 + n / 3 - 2 / 3$ (`paper.tex:420`). -/
theorem cast_card_fujieD1_sub_div_three_of_mod_three_eq_two {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    (hm3 : m % 3 = 2) :
    ((fujieD1 n m).card : ℚ) - (m * n : ℚ) / 3 = (m : ℚ) / 3 + (n : ℚ) / 3 - 2 / 3 := by
  rw [cast_card_fujieD1_of_mod_three_eq_two hn hm hm3]; ring

/-- Table 1 (`m % 3 = 0`): $|D_1| - L = m / 9$ (`paper.tex:416`). -/
theorem cast_card_fujieD1_sub_paperApproxLower_of_mod_three_eq_zero {n m : ℕ} (hn : 4 ≤ n)
    (hm : 4 ≤ m) (hm3 : m % 3 = 0) :
    ((fujieD1 n m).card : ℚ) - paperApproxLower n m = (m : ℚ) / 9 := by
  rw [cast_card_fujieD1_of_mod_three_eq_zero hn hm hm3, paperApproxLower_def]; ring

/-- Table 1 (`m % 3 = 1`): $|D_1| - L = m / 9 + 2n / 3 - 4 / 3$ (`paper.tex:418`). -/
theorem cast_card_fujieD1_sub_paperApproxLower_of_mod_three_eq_one {n m : ℕ} (hn : 4 ≤ n)
    (hm : 4 ≤ m) (hm3 : m % 3 = 1) :
    ((fujieD1 n m).card : ℚ) - paperApproxLower n m = (m : ℚ) / 9 + 2 * (n : ℚ) / 3 - 4 / 3 := by
  rw [cast_card_fujieD1_of_mod_three_eq_one hn hm hm3, paperApproxLower_def]; ring

/-- Table 1 (`m % 3 = 2`): $|D_1| - L = m / 9 + n / 3 - 2 / 3$ (`paper.tex:420`). -/
theorem cast_card_fujieD1_sub_paperApproxLower_of_mod_three_eq_two {n m : ℕ} (hn : 4 ≤ n)
    (hm : 4 ≤ m) (hm3 : m % 3 = 2) :
    ((fujieD1 n m).card : ℚ) - paperApproxLower n m = (m : ℚ) / 9 + (n : ℚ) / 3 - 2 / 3 := by
  rw [cast_card_fujieD1_of_mod_three_eq_two hn hm hm3, paperApproxLower_def]; ring

/-- Table 2 (`n % 3 = 0`): exact cardinality formula for $D_2$ (`paper.tex:432`). -/
theorem cast_card_fujieD2_of_mod_three_eq_zero {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    (hn3 : n % 3 = 0) :
    ((fujieD2 n m).card : ℚ) = (m * n : ℚ) / 3 + (n : ℚ) / 3 := by
  rw [card_fujieD2_eq_card_fujieD1, cast_card_fujieD1_of_mod_three_eq_zero hm hn hn3]; ring

/-- Table 2 (`n % 3 = 1`): exact cardinality formula for $D_2$ (`paper.tex:434`). -/
theorem cast_card_fujieD2_of_mod_three_eq_one {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    (hn3 : n % 3 = 1) :
    ((fujieD2 n m).card : ℚ) = (m * n : ℚ) / 3 + (n : ℚ) / 3 + 2 * (m : ℚ) / 3 - 4 / 3 := by
  rw [card_fujieD2_eq_card_fujieD1, cast_card_fujieD1_of_mod_three_eq_one hm hn hn3]; ring

/-- Table 2 (`n % 3 = 2`): exact cardinality formula for $D_2$ (`paper.tex:436`). -/
theorem cast_card_fujieD2_of_mod_three_eq_two {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    (hn3 : n % 3 = 2) :
    ((fujieD2 n m).card : ℚ) = (m * n : ℚ) / 3 + (m : ℚ) / 3 + (n : ℚ) / 3 - 2 / 3 := by
  rw [card_fujieD2_eq_card_fujieD1, cast_card_fujieD1_of_mod_three_eq_two hm hn hn3]; ring

/-- Table 2 (`n % 3 = 0`): $|D_2| - mn / 3 = n / 3$ (`paper.tex:432`). -/
theorem cast_card_fujieD2_sub_div_three_of_mod_three_eq_zero {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    (hn3 : n % 3 = 0) :
    ((fujieD2 n m).card : ℚ) - (m * n : ℚ) / 3 = (n : ℚ) / 3 := by
  rw [cast_card_fujieD2_of_mod_three_eq_zero hn hm hn3]; ring

/-- Table 2 (`n % 3 = 1`): $|D_2| - mn / 3 = n / 3 + 2m / 3 - 4 / 3$ (`paper.tex:434`). -/
theorem cast_card_fujieD2_sub_div_three_of_mod_three_eq_one {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    (hn3 : n % 3 = 1) :
    ((fujieD2 n m).card : ℚ) - (m * n : ℚ) / 3 = (n : ℚ) / 3 + 2 * (m : ℚ) / 3 - 4 / 3 := by
  rw [cast_card_fujieD2_of_mod_three_eq_one hn hm hn3]; ring

/-- Table 2 (`n % 3 = 2`): $|D_2| - mn / 3 = m / 3 + n / 3 - 2 / 3$ (`paper.tex:436`). -/
theorem cast_card_fujieD2_sub_div_three_of_mod_three_eq_two {n m : ℕ} (hn : 4 ≤ n) (hm : 4 ≤ m)
    (hn3 : n % 3 = 2) :
    ((fujieD2 n m).card : ℚ) - (m * n : ℚ) / 3 = (m : ℚ) / 3 + (n : ℚ) / 3 - 2 / 3 := by
  rw [cast_card_fujieD2_of_mod_three_eq_two hn hm hn3]; ring

/-- Table 2 (`n % 3 = 0`): $|D_2| - L = n / 3 - 2m / 9$ (`paper.tex:432`). -/
theorem cast_card_fujieD2_sub_paperApproxLower_of_mod_three_eq_zero {n m : ℕ} (hn : 4 ≤ n)
    (hm : 4 ≤ m) (hn3 : n % 3 = 0) :
    ((fujieD2 n m).card : ℚ) - paperApproxLower n m = (n : ℚ) / 3 - 2 * (m : ℚ) / 9 := by
  rw [cast_card_fujieD2_of_mod_three_eq_zero hn hm hn3, paperApproxLower_def]; ring

/-- Table 2 (`n % 3 = 1`): $|D_2| - L = n / 3 + 4m / 9 - 4 / 3$ (`paper.tex:434`). -/
theorem cast_card_fujieD2_sub_paperApproxLower_of_mod_three_eq_one {n m : ℕ} (hn : 4 ≤ n)
    (hm : 4 ≤ m) (hn3 : n % 3 = 1) :
    ((fujieD2 n m).card : ℚ) - paperApproxLower n m = (n : ℚ) / 3 + 4 * (m : ℚ) / 9 - 4 / 3 := by
  rw [cast_card_fujieD2_of_mod_three_eq_one hn hm hn3, paperApproxLower_def]; ring

/-- Table 2 (`n % 3 = 2`): $|D_2| - L = m / 9 + n / 3 - 2 / 3$ (`paper.tex:436`). -/
theorem cast_card_fujieD2_sub_paperApproxLower_of_mod_three_eq_two {n m : ℕ} (hn : 4 ≤ n)
    (hm : 4 ≤ m) (hn3 : n % 3 = 2) :
    ((fujieD2 n m).card : ℚ) - paperApproxLower n m = (m : ℚ) / 9 + (n : ℚ) / 3 - 2 / 3 := by
  rw [cast_card_fujieD2_of_mod_three_eq_two hn hm hn3, paperApproxLower_def]; ring

/-- Section 2.3 prose comparison (`paper.tex:408`): if `4 ≤ m ≤ n` and $3 \mid m$, then
$|D_1| \le |D_2|$. -/
theorem card_fujieD1_le_card_fujieD2_of_dvd_three {n m : ℕ} (hm : 4 ≤ m) (hmn : m ≤ n)
    (hm3 : m % 3 = 0) : (fujieD1 n m).card ≤ (fujieD2 n m).card := by
  rw [← Nat.cast_le (α := ℚ)]
  have hn : 4 ≤ n := hm.trans hmn
  have hm_q : (4 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hmn_q : (m : ℚ) ≤ (n : ℚ) := by exact_mod_cast hmn
  have h1 := cast_card_fujieD1_of_mod_three_eq_zero hn hm hm3
  have hn3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hn3 with h0 | h1n | h2n
  · have h2 := cast_card_fujieD2_of_mod_three_eq_zero hn hm h0
    linarith
  · have h2 := cast_card_fujieD2_of_mod_three_eq_one hn hm h1n
    linarith
  · have h2 := cast_card_fujieD2_of_mod_three_eq_two hn hm h2n
    linarith

/-- Section 2.3 prose comparison (`paper.tex:408`): if `4 ≤ m ≤ n`, $3 \nmid m$, and $3 \mid n$,
then $|D_2| \le |D_1|$. -/
theorem card_fujieD2_le_card_fujieD1_of_not_dvd_three_of_dvd_three {n m : ℕ} (hm : 4 ≤ m)
    (hmn : m ≤ n) (hm3 : m % 3 ≠ 0) (hn3 : n % 3 = 0) :
    (fujieD2 n m).card ≤ (fujieD1 n m).card := by
  rw [← Nat.cast_le (α := ℚ)]
  have hn : 4 ≤ n := hm.trans hmn
  have hm_q : (4 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hmn_q : (m : ℚ) ≤ (n : ℚ) := by exact_mod_cast hmn
  have h2 := cast_card_fujieD2_of_mod_three_eq_zero hn hm hn3
  have hm_cases : m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hm_cases with h1m | h2m
  · have h1 := cast_card_fujieD1_of_mod_three_eq_one hn hm h1m
    linarith
  · have h1 := cast_card_fujieD1_of_mod_three_eq_two hn hm h2m
    linarith

/-- Section 2.3 ceiling removal lower bound (`paper.tex:408`): for `m ≤ n`,
$L = mn / 3 + 2m / 9 \le (mn + 2 \lceil \min(m, n) / 3 \rceil) / 3$. -/
theorem paperApproxLower_le_mainLower_div {n m : ℕ} (hmn : m ≤ n) :
    paperApproxLower n m ≤ ((m * n : ℚ) + 2 * (Nat.ceil ((min m n : ℚ) / 3) : ℚ)) / 3 := by
  have hmin : (min m n : ℚ) = (m : ℚ) := by simp [hmn]
  rw [paperApproxLower_def, hmin]
  have hceil : (m : ℚ) / 3 ≤ (Nat.ceil ((m : ℚ) / 3) : ℚ) := Nat.le_ceil _
  linarith

/-- Section 2.3 ceiling removal lower bound (`paper.tex:408`): for `m ≤ n`,
$L \le \lceil (mn + 2 \lceil \min(m, n) / 3 \rceil) / 3 \rceil$. -/
theorem paperApproxLower_le_mainLower {n m : ℕ} (hmn : m ≤ n) :
    paperApproxLower n m ≤
      (Nat.ceil (((m * n : ℚ) + 2 * (Nat.ceil ((min m n : ℚ) / 3) : ℚ)) / 3) : ℚ) :=
  (paperApproxLower_le_mainLower_div hmn).trans (Nat.le_ceil _)

/-- Section 2.3 ceiling removal upper bound (`paper.tex:408`): for `m ≤ n`, omitting the ceiling
functions in Theorem `mainthm` decreases $L$ by strictly less than `2`. -/
theorem mainLower_lt_paperApproxLower_add_two {n m : ℕ} (hmn : m ≤ n) :
    (Nat.ceil (((m * n : ℚ) + 2 * (Nat.ceil ((min m n : ℚ) / 3) : ℚ)) / 3) : ℚ) <
      paperApproxLower n m + 2 := by
  have hmin : (min m n : ℚ) = (m : ℚ) := by simp [hmn]
  rw [paperApproxLower_def, hmin]
  have hm0 : (0 : ℚ) ≤ (m : ℚ) / 3 := by positivity
  have h1 : (Nat.ceil ((m : ℚ) / 3) : ℚ) < (m : ℚ) / 3 + 1 := Nat.ceil_lt_add_one hm0
  have h0 : (0 : ℚ) ≤ ((m * n : ℚ) + 2 * (Nat.ceil ((m : ℚ) / 3) : ℚ)) / 3 := by positivity
  have h2 : (Nat.ceil (((m * n : ℚ) + 2 * (Nat.ceil ((m : ℚ) / 3) : ℚ)) / 3) : ℚ) <
      ((m * n : ℚ) + 2 * (Nat.ceil ((m : ℚ) / 3) : ℚ)) / 3 + 1 :=
    Nat.ceil_lt_add_one h0
  linarith

end GapAnalysis

end Papers.arxiv_2011_11328
