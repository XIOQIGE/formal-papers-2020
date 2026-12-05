module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Dankelmann, Alex Alochukwu, "Wiener
   index in graphs with given minimum degree and maximum degree", arXiv:2011.13970,
   https://arxiv.org/abs/2011.13970, DOI: https://doi.org/10.46298/dmtcs.6956. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_13970.C4FreeSharpness
public import Papers.arxiv_2011_13970.MaxDegree
public import Papers.arxiv_2011_13970.MaxDegreeSharpness
public import Papers.arxiv_2011_13970.TriangleFreeSharpness

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Repaired Statements for Source Discrepancies

This module formalizes under standard Lean axioms concrete counterexamples on canonical graph
carriers (satisfying the paper's standing assumptions) for the four mathematical statement and
proof discrepancies identified in `7375_Final_updated.tex`
(`arXiv:2011.13970`), together with verification of the repaired statements:

1. **Lemma 1 equality (, line 275)**:
   the equality condition omits `∑ v, c v = N` (and `1 < ∑ v, c v` from Section 3);
   counterexample on `pathGraph 2` with `k = 1`, `N = 3`, and `c ≡ 1`, repaired by
   `lemma1_weightedMeanDist_eq_iff`.
2. **Theorem 1 sharpness construction at `Δ = δ` (, lines 458–469, 629)**:
   for `sharpnessGraph1 δ δ ℓ` (`3 ≤ δ`, `2 ≤ ℓ`), `minDegree ≤ δ - 1 < δ` and
   `δ + 1 ≤ maxDegree`, and line 629 fails for `n = 7, Δ = δ = 3, ℓ = 2`; repaired for
   `δ + 1 ≤ Δ` by `theo1_maxDegree_sharpness`.
3. **Theorem 2 sharpness construction at `Δ = δ` (,
   lines 825–839)**: for `sharpnessGraph2 δ δ ℓ` (`3 ≤ δ`, `2 ≤ ℓ`), both `v₁ ∈ G₁` and
   `u_ℓ ∈ G_ℓ` have degree `δ + 1 > Δ`; concrete counterexample at `δ = Δ = 3, n = 12, ℓ = 2`,
   repaired for `δ + 1 ≤ Δ` by `theo2_triangleFree_sharpness`.
4. **Theorem 4 proof inequality at `k = 1` (, line 1182)**:
   `(n - θ_Δ + θ_δ)(n + θ_δ) ≤ (n - 1)n` fails for every `k = 1` instance (such as `δ = 3`,
   `q = 4`, `Δ = 6`, `ℓ = 2`, `n = 41`), while Theorem 4 itself remains true via
   `theo4_c4Free_sharpness`.

## Main declarations

* `Papers.arxiv_2011_13970.erratum1_lemma1_equality_counterexample`,
  `Papers.arxiv_2011_13970.erratum1_repaired_witness`.
* `Papers.arxiv_2011_13970.erratum2_sharpnessGraph1_eq_delta`,
  `Papers.arxiv_2011_13970.erratum2_sharpnessGraph1_3_3_2`,
  `Papers.arxiv_2011_13970.erratum2_line629_counterexample`.
* `Papers.arxiv_2011_13970.erratum3_sharpnessGraph2_eq_delta`,
  `Papers.arxiv_2011_13970.erratum3_sharpnessGraph2_3_3_2`.
* `Papers.arxiv_2011_13970.erratum4_line1182_k1_counterexample`,
  `Papers.arxiv_2011_13970.erratum4_line1182_concrete_witness`,
  `Papers.arxiv_2011_13970.erratum4_theo4_holds_at_k1`.
-/

@[expose] public section

namespace Papers.arxiv_2011_13970

open SimpleGraph

/-! ### 1. Erratum 1: Missing Total-Weight Equality in Lemma 1 -/

section Erratum1

/-- Counterexample to the unguarded equality characterization in Section 3
(, line 275): on `pathGraph 2` with `k = 1`, `N = 3`,
and constant weights `c ≡ 1`, every hypothesis of the lemma (including `1 < ∑ v, c v`) holds,
`G` is a path and `c ≡ k`, yet `G.weightedMeanDist c = 1 < 4 / 3`. -/
theorem erratum1_lemma1_equality_counterexample :
    let c : Fin 2 → ℝ := fun _ ↦ 1
    (pathGraph 2).Connected ∧ 0 < 1 ∧ 0 < 3 ∧ 1 ∣ 3 ∧
      (∀ v : Fin 2, (1 : ℝ) ≤ c v) ∧ ∑ v : Fin 2, c v ≤ (3 : ℝ) ∧ 1 < ∑ v : Fin 2, c v ∧
      Nonempty (pathGraph 2 ≃g pathGraph (Fintype.card (Fin 2))) ∧ (∀ v : Fin 2, c v = 1) ∧
      (pathGraph 2).weightedMeanDist c <
        ((3 : ℝ) - 1) / ((3 : ℝ) - 1) * (((3 : ℝ) + 1) / (3 * 1)) ∧
      (pathGraph 2).weightedMeanDist c ≠
        ((3 : ℝ) - 1) / ((3 : ℝ) - 1) * (((3 : ℝ) + 1) / (3 * 1)) := by
  intro c
  have hw := weightedMeanDist_pathGraph_two_strict_sum_witness
  dsimp only at hw
  exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1.le,
    hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.1,
    hw.2.2.2.2.2.2.2.2.2.2, hw.2.2.2.2.2.2.2.2.2.2.ne⟩

/-- Positive equality witness for the repaired Lemma 1 (`lemma1_weightedMeanDist_eq_iff`) on
`pathGraph 2` with `k = 1`, `N = 2`, and `c ≡ 1`. -/
theorem erratum1_repaired_witness :
    let c : Fin 2 → ℝ := fun _ ↦ 1
    (pathGraph 2).weightedMeanDist c =
      ((2 : ℝ) - 1) / ((2 : ℝ) - 1) * (((2 : ℝ) + 1) / (3 * 1)) := by
  intro c
  have hiff := lemma1_weightedMeanDist_eq_iff (connected_pathGraph_add_one 1) Nat.one_pos
    (by decide : 0 < 2) (one_dvd 2) (c := c) (fun _ ↦ by norm_num [c])
    (by norm_num [c]) (by norm_num [c])
  have h := hiff.mpr ⟨⟨by rw [Fintype.card_fin]⟩, fun _ ↦ by norm_num [c], by norm_num [c]⟩
  simpa using h

end Erratum1

/-! ### 2. Erratum 2: Sharpness Construction for General Graphs at `Δ = δ` -/

section Erratum2

private lemma sharpnessGraph1_eq_delta_connected {δ ℓ : ℕ} (hδ : 3 ≤ δ) (hℓ : 2 ≤ ℓ) :
    (sharpnessGraph1 δ δ ℓ).Connected := by
  let G := sharpnessGraph1 δ δ ℓ
  let v₁ : Fin δ := ⟨1, by omega⟩
  have hreach_in_block : ∀ (j : Fin (ℓ - 1)) (x y : Fin (δ + 1)),
      G.Reachable (.inr (j, x)) (.inr (j, y)) := fun j x y ↦ by
    let z₂ : Fin (δ + 1) := ⟨2, by omega⟩
    have hz : ∀ t : Fin (δ + 1), G.Reachable (.inr (j, t)) (.inr (j, z₂)) := fun t ↦ by
      by_cases ht : t = z₂
      · subst ht; exact Reachable.refl _
      · exact Adj.reachable ((sharpnessGraph1_adj_inr_inr _ _).mpr
          (Or.inl ⟨rfl, ht, by dsimp [z₂]; omega⟩))
    exact (hz x).trans (hz y).symm
  have hreach_chain : ∀ m (hm : m < ℓ - 1),
      G.Reachable (.inl v₁) (.inr (⟨m, hm⟩, ⟨0, by omega⟩)) := fun m ↦ by
    induction m with
    | zero =>
      intro hm
      exact Adj.reachable ((sharpnessGraph1_adj_inl_inr _ _).mpr ⟨rfl, rfl, rfl⟩)
    | succ r ih =>
      intro hm
      have hr : r < ℓ - 1 := by omega
      have h3 : G.Adj (.inr (⟨r, hr⟩, ⟨1, by omega⟩)) (.inr (⟨r + 1, hm⟩, ⟨0, by omega⟩)) :=
        (sharpnessGraph1_adj_inr_inr _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      exact (ih hr).trans ((hreach_in_block ⟨r, hr⟩ ⟨0, by omega⟩ ⟨1, by omega⟩).trans h3.reachable)
  have hto : ∀ u, G.Reachable (.inl v₁) u := fun u ↦ by
    cases u with
    | inl a =>
      by_cases ha : a = v₁
      · subst ha; exact Reachable.refl _
      · exact Adj.reachable ((sharpnessGraph1_adj_inl_inl _ _).mpr (Ne.symm ha))
    | inr p =>
      exact (hreach_chain p.1.val p.1.isLt).trans (hreach_in_block p.1 ⟨0, by omega⟩ p.2)
  exact (connected_iff_exists_forall_reachable G).mpr ⟨.inl v₁, hto⟩

private lemma sharpnessGraph1_eq_delta_degree_inl_zero {δ ℓ : ℕ} (hδ : 3 ≤ δ) :
    (sharpnessGraph1 δ δ ℓ).degree (.inl ⟨0, by omega⟩) = δ - 1 := by
  let G := sharpnessGraph1 δ δ ℓ
  let z0 : Fin δ := ⟨0, by omega⟩
  rw [← G.card_neighborFinset_eq_degree, show G.neighborFinset (.inl z0) =
      (Finset.univ.erase z0).image Sum.inl by
    ext w; simp only [mem_neighborFinset, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
      and_true]
    cases w with
    | inl b =>
      simp only [G, sharpnessGraph1_adj_inl_inl, Sum.inl.injEq]
      exact ⟨fun h ↦ ⟨b, h.symm, rfl⟩, fun ⟨c, hc, hcb⟩ ↦ hcb ▸ hc.symm⟩
    | inr p =>
      simp only [G, sharpnessGraph1_adj_inl_inr, reduceCtorEq, and_false, exists_false, iff_false]
      intro h; simp at h,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_fin]

private lemma sharpnessGraph1_eq_delta_degree_u_last {δ ℓ : ℕ} (hδ : 3 ≤ δ) (hℓ : 2 ≤ ℓ) :
    (sharpnessGraph1 δ δ ℓ).degree (.inr (⟨ℓ - 2, by omega⟩, ⟨0, by omega⟩)) = δ + 1 := by
  let G := sharpnessGraph1 δ δ ℓ
  let V := Fin δ ⊕ (Fin (ℓ - 1) × Fin (δ + 1))
  let jLast : Fin (ℓ - 1) := ⟨ℓ - 2, by omega⟩
  let z0 : Fin (δ + 1) := ⟨0, by omega⟩
  let uLast : V := .inr (jLast, z0)
  let inBlock : Finset V :=
    (Finset.univ.erase z0).image (fun y : Fin (δ + 1) ↦ (.inr (jLast, y) : V))
  let bridge : V := if h2 : ℓ = 2 then .inl ⟨1, by omega⟩
    else .inr (⟨ℓ - 3, by omega⟩, ⟨1, by omega⟩)
  have hinBlock_card : inBlock.card = δ := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
      Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_fin]; omega
  have hbridge_nmem : bridge ∉ inBlock := by
    simp only [inBlock, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, bridge]
    split_ifs with h2
    · rintro ⟨y, _, hy⟩; cases hy
    · rintro ⟨y, _, hy⟩; injection hy with hy'; simp [Prod.ext_iff, Fin.ext_iff, jLast] at hy'
      omega
  have hnbh : G.neighborFinset uLast = insert bridge inBlock := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_insert, inBlock, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true]
    cases w with
    | inl a =>
      simp only [G, uLast, sharpnessGraph1_adj_inr_inl]
      constructor
      · rintro ⟨hj0, _, ha1⟩
        have h2 : ℓ = 2 := by dsimp only [jLast] at hj0; omega
        left; simp only [bridge, h2, ↓reduceDIte, Sum.inl.injEq]; ext; exact ha1
      · rintro (hw | ⟨y, _, hy⟩)
        · by_cases h2 : ℓ = 2 <;> simp only [bridge, h2, ↓reduceDIte] at hw
          · cases hw; refine ⟨?_, rfl, rfl⟩; dsimp only [jLast]; omega
          · cases hw
        · cases hy
    | inr p =>
      rcases p with ⟨k, y⟩
      simp only [G, uLast, sharpnessGraph1_adj_inr_inr]
      constructor
      · intro h
        rcases h with ⟨hjk, hyz, _⟩ | ⟨hjk1, _⟩ | ⟨hkj1, hy1, _⟩
        · right; exact ⟨y, hyz.symm, by rw [← hjk]⟩
        · exfalso; dsimp only [jLast] at hjk1; have := k.isLt; omega
        · have h3 : ℓ ≠ 2 := by dsimp only [jLast] at hkj1; omega
          left; simp only [bridge, h3, ↓reduceDIte, Sum.inr.injEq, Prod.ext_iff, Fin.ext_iff]
          exact ⟨by dsimp only [jLast] at hkj1; omega, hy1⟩
      · rintro (hw | ⟨y', hy', hyEq⟩)
        · by_cases h2 : ℓ = 2 <;> simp only [bridge, h2, ↓reduceDIte] at hw
          · cases hw
          · cases hw; refine Or.inr (Or.inr ⟨?_, rfl, rfl⟩); dsimp only [jLast]; omega
        · cases hyEq; left
          refine ⟨rfl, hy'.symm, ?_⟩; dsimp only [jLast]; omega
  rw [← G.card_neighborFinset_eq_degree, hnbh, Finset.card_insert_of_notMem hbridge_nmem,
    hinBlock_card]

/-- Counterexample to the Theorem 1 sharpness construction (,
lines 458–469) at the boundary `Δ = δ`: for every `δ ≥ 3` and `ℓ ≥ 2`, `sharpnessGraph1 δ δ ℓ`
is connected on `δ + (ℓ - 1) * (δ + 1)` vertices, yet fails both `minDegree = δ` and
`maxDegree = Δ = δ` (having `minDegree ≤ δ - 1` and `δ + 1 ≤ maxDegree`). -/
theorem erratum2_sharpnessGraph1_eq_delta {δ ℓ : ℕ} (hδ : 3 ≤ δ) (hℓ : 2 ≤ ℓ) :
    (sharpnessGraph1 δ δ ℓ).Connected ∧
      (sharpnessGraph1 δ δ ℓ).degree (.inl ⟨0, by omega⟩) = δ - 1 ∧
      (sharpnessGraph1 δ δ ℓ).degree (.inr (⟨ℓ - 2, by omega⟩, ⟨0, by omega⟩)) = δ + 1 ∧
      (sharpnessGraph1 δ δ ℓ).minDegree < δ ∧
      δ < (sharpnessGraph1 δ δ ℓ).maxDegree := by
  let G := sharpnessGraph1 δ δ ℓ
  have hconn := sharpnessGraph1_eq_delta_connected hδ hℓ
  have hdeg0 := sharpnessGraph1_eq_delta_degree_inl_zero (ℓ := ℓ) hδ
  have hdegu := sharpnessGraph1_eq_delta_degree_u_last hδ hℓ
  have hmin : G.minDegree < δ := by
    have hle := G.minDegree_le_degree (.inl ⟨0, by omega⟩)
    rw [hdeg0] at hle; omega
  have hmax : δ < G.maxDegree := by
    have hle := G.degree_le_maxDegree (.inr (⟨ℓ - 2, by omega⟩, ⟨0, by omega⟩))
    rw [hdegu] at hle; omega
  exact ⟨hconn, hdeg0, hdegu, hmin, hmax⟩

/-- Explicit `Fin 7` counterexample to the Theorem 1 sharpness construction at
`δ = 3`, `Δ = 3`, `n = 7`, `ℓ = 2`: `sharpnessGraph1 3 3 2` satisfies all arithmetic assumptions
(`Δ ≥ δ`, `n ≥ Δ + δ + 1`, `(δ + 1) ∣ (n - Δ)`), is connected of order `7`, and has
`minDegree = 2 < 3` and `maxDegree = 4 > 3`. -/
theorem erratum2_sharpnessGraph1_3_3_2 :
    Fintype.card (Fin 3 ⊕ (Fin (2 - 1) × Fin (3 + 1))) = 7 ∧
      (sharpnessGraph1 3 3 2).Connected ∧
      (sharpnessGraph1 3 3 2).minDegree = 2 ∧
      (sharpnessGraph1 3 3 2).maxDegree = 4 := by
  have hcard : Fintype.card (Fin 3 ⊕ (Fin (2 - 1) × Fin (3 + 1))) = 7 := by decide
  have hbase := erratum2_sharpnessGraph1_eq_delta (δ := 3) (ℓ := 2) (by decide) (by decide)
  have hmin_ge : 2 ≤ (sharpnessGraph1 3 3 2).minDegree := by
    have : Nonempty (Fin 3 ⊕ (Fin (2 - 1) × Fin (3 + 1))) := ⟨.inl 0⟩
    refine le_minDegree_of_forall_le_degree (sharpnessGraph1 3 3 2) 2 fun v ↦ ?_
    rcases v with a | ⟨j, x⟩
    · fin_cases a <;> decide
    · fin_cases j; fin_cases x <;> decide
  have hmax_le : (sharpnessGraph1 3 3 2).maxDegree ≤ 4 := by
    refine maxDegree_le_of_forall_degree_le (sharpnessGraph1 3 3 2) 4 fun v ↦ ?_
    rcases v with a | ⟨j, x⟩
    · fin_cases a <;> decide
    · fin_cases j; fin_cases x <;> decide
  have hmin_le : (sharpnessGraph1 3 3 2).minDegree ≤ 2 :=
    ((sharpnessGraph1 3 3 2).minDegree_le_degree (.inl ⟨0, by decide⟩)).trans hbase.2.1.le
  have hmax_ge : 4 ≤ (sharpnessGraph1 3 3 2).maxDegree :=
    hbase.2.2.1.ge.trans
      ((sharpnessGraph1 3 3 2).degree_le_maxDegree (.inr (⟨2 - 2, by decide⟩, ⟨0, by decide⟩)))
  exact ⟨hcard, hbase.1, le_antisymm hmin_le hmin_ge, le_antisymm hmax_le hmax_ge⟩

/-- Counterexample to line 629 of `7375_Final_updated.tex`: when `δ = Δ = 3`, `n = 7`, `N = 7`,
we have `308 = (7 / 2) * (N + 1) * (n + δ + 1) > 7 * n * (n - 1) = 294`. -/
theorem erratum2_line629_counterexample :
    let n : ℝ := 7
    let δ : ℝ := 3
    let Δ : ℝ := 3
    let N : ℝ := n - Δ + δ
    (7 : ℝ) * n * (n - 1) < (7 / 2 : ℝ) * (N + 1) * (n + δ + 1) := by
  norm_num

end Erratum2

/-! ### 3. Erratum 3: Sharpness Construction for Triangle-Free Graphs at `Δ = δ` -/

section Erratum3

/-- Counterexample to the Theorem 2 sharpness construction (,
lines 825–839) at the boundary `Δ = δ`: for every `δ ≥ 3` and `ℓ ≥ 2`, `sharpnessGraph2 δ δ ℓ`
is connected and triangle-free, yet vertex `v₁ = inl (inr 0)` has degree `δ + 1`, so
`δ < (sharpnessGraph2 δ δ ℓ).maxDegree`. -/
theorem erratum3_sharpnessGraph2_eq_delta {δ ℓ : ℕ} (hδ : 3 ≤ δ) (hℓ : 2 ≤ ℓ) :
    (sharpnessGraph2 δ δ ℓ).Connected ∧
      (sharpnessGraph2 δ δ ℓ).CliqueFree 3 ∧
      (sharpnessGraph2 δ δ ℓ).degree (Sum.inl (Sum.inr ⟨0, by omega⟩)) = δ + 1 ∧
      δ < (sharpnessGraph2 δ δ ℓ).maxDegree := by
  have hconn := sharpnessGraph2_connected (Δ := δ) (ℓ := ℓ) hδ (by omega)
  have htf := sharpnessGraph2_cliqueFree_three δ δ ℓ
  have hdeg := sharpnessGraph2_degree_inl_inr (Δ := δ) (δ := δ) (by omega) hℓ ⟨0, by omega⟩
  simp only [↓reduceIte] at hdeg
  have hmax : δ < (sharpnessGraph2 δ δ ℓ).maxDegree := by
    have hle := (sharpnessGraph2 δ δ ℓ).degree_le_maxDegree (Sum.inl (Sum.inr ⟨0, by omega⟩))
    omega
  exact ⟨hconn, htf, hdeg, hmax⟩

/-- Explicit `Fin 12` counterexample to the Theorem 2 sharpness construction at
`δ = 3`, `Δ = 3`, `n = 12`, `ℓ = 2`: `sharpnessGraph2 3 3 2` satisfies `Δ ≥ δ`,
`n ≥ Δ + 3 * δ`, `(2 * δ) ∣ (n - Δ - δ)`, is connected and triangle-free on `12` vertices
with `minDegree = 3`, yet has `maxDegree = 4 ≠ 3 = Δ`. -/
theorem erratum3_sharpnessGraph2_3_3_2 :
    Fintype.card ((Fin 3 ⊕ Fin 3) ⊕ (Fin (2 - 1) × (Fin 3 ⊕ Fin 3))) = 12 ∧
      (sharpnessGraph2 3 3 2).Connected ∧
      (sharpnessGraph2 3 3 2).CliqueFree 3 ∧
      (sharpnessGraph2 3 3 2).minDegree = 3 ∧
      (sharpnessGraph2 3 3 2).maxDegree = 4 := by
  let V := (Fin 3 ⊕ Fin 3) ⊕ (Fin (2 - 1) × (Fin 3 ⊕ Fin 3))
  have hcard : Fintype.card V = 12 := by decide
  have hbase := erratum3_sharpnessGraph2_eq_delta (δ := 3) (ℓ := 2) (by decide) (by decide)
  have hmin_ge : 3 ≤ (sharpnessGraph2 3 3 2).minDegree := by
    have : Nonempty V := ⟨Sum.inl (Sum.inl 0)⟩
    refine le_minDegree_of_forall_le_degree (sharpnessGraph2 3 3 2) 3 fun v ↦ ?_
    rcases v with (a | b) | ⟨j, x⟩
    · rw [sharpnessGraph2_degree_inl_inl]
    · rw [sharpnessGraph2_degree_inl_inr (by decide) (by decide)]; omega
    · exact (sharpnessGraph2_degree_inr_bounds (by decide) (by decide) (by decide) j x).1
  have hmin_le : (sharpnessGraph2 3 3 2).minDegree ≤ 3 := by
    have h := (sharpnessGraph2 3 3 2).minDegree_le_degree (Sum.inl (Sum.inl 0))
    rwa [sharpnessGraph2_degree_inl_inl] at h
  have hmax_le : (sharpnessGraph2 3 3 2).maxDegree ≤ 4 := by
    refine maxDegree_le_of_forall_degree_le (sharpnessGraph2 3 3 2) 4 fun v ↦ ?_
    rcases v with (a | b) | ⟨j, x⟩
    · rw [sharpnessGraph2_degree_inl_inl]; omega
    · rw [sharpnessGraph2_degree_inl_inr (by decide) (by decide)]; split_ifs <;> omega
    · exact (sharpnessGraph2_degree_inr_bounds (by decide) (by decide) (by decide) j x).2
  have hmax_ge : 4 ≤ (sharpnessGraph2 3 3 2).maxDegree :=
    hbase.2.2.1.ge.trans
      ((sharpnessGraph2 3 3 2).degree_le_maxDegree (Sum.inl (Sum.inr ⟨0, by decide⟩)))
  exact ⟨hcard, hbase.1, hbase.2.1, le_antisymm hmin_le hmin_ge, le_antisymm hmax_le hmax_ge⟩

end Erratum3

/-! ### 4. Erratum 4: Proof Inequality in Theorem 4 at `k = 1` -/

section Erratum4

/-- Counterexample to the intermediate inequality `(n - θ_Δ + θ_δ)(n + θ_δ) ≤ (n - 1)n` in the
proof of Theorem 4 (, line 1182) for every `k = 1` instance:
when `Δ = δ + 3` (`k = 1`) and `n = ℓ * (δ + 1) * (δ + 2) + 1` with `ℓ ≥ 2` and `δ ≥ 3`,
`θ_Δ = θ_δ + 1`, so `(n - θ_Δ + θ_δ)(n + θ_δ) = (n - 1)(n + θ_δ) > (n - 1)n`. -/
theorem erratum4_line1182_k1_counterexample {δ ℓ : ℕ} (hδ : 3 ≤ δ) (hℓ : 2 ≤ ℓ) :
    let Δ : ℕ := δ + 3
    let θδ : ℕ := (δ + 2) * (δ + 1)
    let θΔ : ℕ := (Δ - 1) * (δ + 1) + 1
    let n : ℕ := ℓ * θδ + 1
    0 < Δ - 1 ∧ (δ + 2) ∣ (Δ - 1) ∧
      0 < n - (Δ - 1) * (δ + 1) - 1 ∧
      (δ + 1) * (δ + 2) ∣ (n - (Δ - 1) * (δ + 1) - 1) ∧
      (n - 1) * n < (n - θΔ + θδ) * (n + θδ) ∧
      (13 / 2 : ℝ) * ((n : ℝ) - 1) * (n : ℝ) <
        (13 / 2 : ℝ) * ((n : ℝ) - (θΔ : ℝ) + (θδ : ℝ)) * ((n : ℝ) + (θδ : ℝ)) := by
  intro Δ θδ θΔ n
  have hΔ_eq : Δ - 1 = δ + 2 := rfl
  have hθΔ_eq : θΔ = θδ + 1 := by dsimp [θΔ, θδ]; rw [hΔ_eq]
  have hsub_eq : n - (Δ - 1) * (δ + 1) - 1 = (ℓ - 1) * θδ := by
    have hmul : ℓ * θδ = (ℓ - 1) * θδ + θδ := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ ℓ)]
    dsimp [n, θδ] at hmul ⊢
    rw [hΔ_eq, hmul]; omega
  have hθδ_pos : 0 < θδ := by dsimp [θδ]; positivity
  have hn_ge : θΔ ≤ n := by
    have : θδ * 2 ≤ θδ * ℓ := Nat.mul_le_mul_left θδ hℓ
    dsimp [n]; rw [hθΔ_eq]; nlinarith
  have hn_lt : (n - 1) * n < (n - θΔ + θδ) * (n + θδ) := by
    have h1 : n - θΔ + θδ = n - 1 := by omega
    rw [h1]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by nlinarith)
  have hreal : (13 / 2 : ℝ) * ((n : ℝ) - 1) * (n : ℝ) <
      (13 / 2 : ℝ) * ((n : ℝ) - (θΔ : ℝ) + (θδ : ℝ)) * ((n : ℝ) + (θδ : ℝ)) := by
    have hθΔ_r : (θΔ : ℝ) = (θδ : ℝ) + 1 := by exact_mod_cast hθΔ_eq
    have hn_r : (2 : ℝ) ≤ (n : ℝ) := by
      have : (20 : ℕ) ≤ θδ := by dsimp [θδ]; nlinarith
      exact_mod_cast (by dsimp [n]; nlinarith : 2 ≤ n)
    have hθδ_r : (0 : ℝ) < (θδ : ℝ) := by exact_mod_cast hθδ_pos
    rw [hθΔ_r]; nlinarith
  refine ⟨by omega, hΔ_eq ▸ dvd_refl _, ?_, ?_, hn_lt, hreal⟩
  · rw [hsub_eq]; exact Nat.mul_pos (by omega) hθδ_pos
  · rw [hsub_eq]; refine dvd_mul_of_dvd_right ?_ _; dsimp [θδ]; rw [mul_comm]

/-- Concrete prime-power witness (`δ = 3`, `q = 4`, `Δ = 6`, `k = 1`, `ℓ = 2`, `n = 41`) where
line 1182 fails (`2440 > 1640`, and `15860 > 10660` after multiplying by `13 / 2`). -/
theorem erratum4_line1182_concrete_witness :
    let δ : ℕ := 3
    let Δ : ℕ := 6
    let n : ℕ := 41
    let θΔ : ℕ := (Δ - 1) * (δ + 1) + 1
    let θδ : ℕ := (δ + 2) * (δ + 1)
    IsPrimePow (δ + 1) ∧ θΔ = 21 ∧ θδ = 20 ∧
      (n - 1) * n = 1640 ∧ (n - θΔ + θδ) * (n + θδ) = 2440 ∧
      (13 / 2 : ℝ) * ((n : ℝ) - 1) * (n : ℝ) <
        (13 / 2 : ℝ) * ((n : ℝ) - (θΔ : ℝ) + (θδ : ℝ)) * ((n : ℝ) + (θδ : ℝ)) := by
  refine ⟨⟨2, 2, Nat.prime_two.prime, by decide, rfl⟩, rfl, rfl, by decide, by decide, by norm_num⟩

/-- Verification that the statement of Theorem 4 itself holds
at the `k = 1` concrete prime-power witness `δ = 3`, `Δ = 6`, `n = 41` (`theo4_c4Free_sharpness`
bypasses line 1182 directly). -/
theorem erratum4_theo4_holds_at_k1 :
    ∃ (G : SimpleGraph (Fin 41)) (_ : DecidableRel G.Adj),
      G.Connected ∧ (cycleGraph 4).Free G ∧ G.maxDegree = 6 ∧ 3 ≤ G.minDegree ∧
      let θΔ : ℝ := (6 - 1) * (3 + 1) + 1
      let θδ : ℝ := (3 + 2) * (3 + 1)
      let M : ℝ := 41 - θΔ + θδ
      (5 / 3 : ℝ) * (M * (M - 1) / (41 * (41 - 1))) * ((41 + 2 * θΔ) / θδ) - 13 < G.meanDist := by
  have hq : IsPrimePow (3 + 1) := ⟨2, 2, Nat.prime_two.prime, by decide, rfl⟩
  simpa using theo4_c4Free_sharpness (δ := 3) (Δ := 6) (n := 41) (by decide) hq
    (by decide) (by decide) (by decide) (by decide)

end Erratum4

end Papers.arxiv_2011_13970
