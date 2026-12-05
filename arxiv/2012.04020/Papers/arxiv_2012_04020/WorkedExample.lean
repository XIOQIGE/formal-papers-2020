/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xandru Mifsud, "λ–Core distance
   partitions", arXiv:2012.04020, https://arxiv.org/abs/2012.04020, DOI:
   https://doi.org/10.1016/j.laa.2020.12.012. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04020.EntropyBounds
public import Papers.arxiv_2012_04020.OrbitStructure

/-!
# Twelve-Vertex Cubic Graph Worked Example

Formalization of the 12-vertex cubic graph worked example across Figure 1, Section 2.1,
Section 2.2.1, and Section 3.2 of `main.tex`:

1. **Graph construction and structural properties**: `cubicExampleGraph` on `Fin 12`
   (0-indexed vertices `0..11` corresponding to 1-indexed `1..12`), `3`-regularity
   (`cubicExampleGraph_degree`), connectedness
   (`connected_cubicExampleGraph`), and exact neighbor lists
   (`cubicExampleGraph_neighborFinset`).
2. **Automorphism group and orbital partition**: explicit involutions
   `cubicFlipPair` and `cubicReflect`, invariant-based separation of all
   non-orbit pairs, and exact characterization of
   `orbitFinpartition_parts_cubicExampleGraph` as
   `{{0, 2, 3, 5}, {1, 4}, {6, 8}, {7}, {9, 11}, {10}}`.
3. **1-CDP, equitable divisor matrix, and 2-CDP reconstruction**: `1`-eigenvector and `1`-core
   vertices `coreVertices_cubicExampleGraph_one` (`{0, 1, 2, 3, 4, 5}`), layers
   $V_{1,0} = \{0,1,2,3,4,5\}$, $V_{1,1} = \{6,7,8\}$, $V_{1,2} = \{9,10,11\}$, equitable divisor
   matrix `cubicExampleDivisor` with characteristic polynomial `(X - 3)(X - 2)(X + 1)`,
   multiplicity matching $m_{\mathbf{A}}(2) = 1 = m_{\mathbf{B}}(2)$, and `eqCVThm`
   reconstruction of `2`-core vertices $\{0,1,2,3,4,5,9,10,11\}$ and the `2`-CDP.
4. **Entropy comparison**: exact values $I_1 = \frac{3}{2} \log 2$ and
   $I_2 = -\frac{3}{4} \log \frac{3}{4} - \frac{1}{4} \log \frac{1}{4}$, together with the
   constructive comparison $I_1 \le I_2 + W_2(\log 2, \log 1)$.

## Main declarations

- **Graph & basics**: `cubicExampleGraph`,
  `cubicExampleGraph_neighborFinset`, `cubicExampleGraph_degree`,
  `connected_cubicExampleGraph`.
- **Automorphisms & orbits**: `cubicFlipPair`, `cubicReflect`,
  `autOrbit_cubicExampleGraph_zero`, `autOrbit_cubicExampleGraph_one`,
  `autOrbit_cubicExampleGraph_six`, `autOrbit_cubicExampleGraph_seven`,
  `autOrbit_cubicExampleGraph_nine`, `autOrbit_cubicExampleGraph_ten`,
  `orbitFinpartition_parts_cubicExampleGraph`.
- **1-CDP & divisor matrix**: `isRoot_one_adjMatrix_cubicExampleGraph`,
  `coreVertices_cubicExampleGraph_one`,
  `coreForbiddenVertices_cubicExampleGraph_one`,
  `coreDist_cubicExampleGraph_one`, `maxCoreDist_cubicExampleGraph_one`,
  `coreDistLayer_cubicExampleGraph_one_zero`,
  `coreDistLayer_cubicExampleGraph_one_one`,
  `coreDistLayer_cubicExampleGraph_one_two`, `cubicExampleDivisor`,
  `cubicExampleDivisor_def`, `cubicExampleDivisor_apply`,
  `mul_cdpCharMatrix_cubicExampleGraph_one`,
  `charpoly_cubicExampleDivisor`,
  `charpoly_cubicExampleDivisor_dvd`.
- **Multiplicity 1 at $\mu = 2$ & 2-CDP reconstruction**:
  `count_roots_two_univAdjMatrix_cubicExampleGraph`,
  `count_roots_two_adjMatrix_cubicExampleGraph`,
  `count_roots_two_cubicExampleDivisor`,
  `coreVertices_cubicExampleGraph_two`,
  `coreDist_cubicExampleGraph_two`, `maxCoreDist_cubicExampleGraph_two`,
  `coreDistLayer_cubicExampleGraph_two_zero`,
  `coreDistLayer_cubicExampleGraph_two_one`,
  `cdpFinpartition_cubicExampleGraph_one_le_two`,
  `isConstructibleFrom_cdp_cubicExampleGraph_two`.
- **Entropy values & comparison**: `cdpEntropy_cubicExampleGraph_one_sum`,
  `cdpEntropy_cubicExampleGraph_one`,
  `cdpEntropy_cubicExampleGraph_two`,
  `cdpWeightedMean_cubicExampleGraph_two`,
  `cdpEntropy_le_of_equitable_witness_cubicExampleGraph`,
  `cdpEntropy_cubicExampleGraph_one_le_two_add_weightedMean`.

## Source correspondence

Corresponds to `main.tex`:
- Figure 1 (`\label{fig:cubicExample}`, `cubicExample.tikz`,
  lines 127–134) and Section 2.1 (line 134): `cubicExampleGraph`,
  `cubicExampleGraph_degree`, `connected_cubicExampleGraph`,
  `cubicFlipPair`, `cubicReflect`,
  `orbitFinpartition_parts_cubicExampleGraph`,
  `coreVertices_cubicExampleGraph_one`,
  `coreDistLayer_cubicExampleGraph_one_zero`,
  `coreDistLayer_cubicExampleGraph_one_one`,
  `coreDistLayer_cubicExampleGraph_one_two`.
- Section 2.2.1 (`\label{workedExample}`, lines 210–229): `cubicExampleDivisor`,
  `mul_cdpCharMatrix_cubicExampleGraph_one`,
  `charpoly_cubicExampleDivisor`,
  `charpoly_cubicExampleDivisor_dvd`,
  `count_roots_two_adjMatrix_cubicExampleGraph`,
  `count_roots_two_cubicExampleDivisor`,
  `coreVertices_cubicExampleGraph_two`,
  `coreDistLayer_cubicExampleGraph_two_zero`,
  `coreDistLayer_cubicExampleGraph_two_one`,
  `cdpFinpartition_cubicExampleGraph_one_le_two`,
  `isConstructibleFrom_cdp_cubicExampleGraph_two`.
- Section 3.2 (line 282): `cdpEntropy_cubicExampleGraph_one`,
  `cdpEntropy_cubicExampleGraph_two`,
  `cdpWeightedMean_cubicExampleGraph_two`,
  `cdpEntropy_le_of_equitable_witness_cubicExampleGraph`,
  `cdpEntropy_cubicExampleGraph_one_le_two_add_weightedMean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_04020

open SimpleGraph Matrix Finpartition InformationTheory

open scoped BigOperators Matrix Polynomial


/-! ### 1. The 12-Vertex Cubic Graph and Basic Properties -/

section CubicGraph

/-- The 12-vertex 3-regular graph from Figure 1 (`cubicExample.tikz`, 0-indexed `0..11` for
1-indexed `1..12`). -/
def cubicExampleGraph : SimpleGraph (Fin 12) where
  Adj u v := s(u, v) ∈ ({
    s(0, 3), s(0, 1), s(1, 2), s(2, 5), s(5, 4), s(4, 3),
    s(0, 6), s(3, 6), s(1, 7), s(4, 7), s(2, 8), s(5, 8),
    s(6, 9), s(7, 10), s(8, 11),
    s(9, 11), s(11, 10), s(10, 9) } : Finset (Sym2 (Fin 12)))
  symm := ⟨fun _ _ h ↦ by simpa [Sym2.eq_swap] using h⟩
  loopless := ⟨fun x h ↦ by revert x; decide⟩

/-- Decidability of adjacency in `cubicExampleGraph`. -/
instance instDecidableRelCubicExampleGraphAdj : DecidableRel cubicExampleGraph.Adj := fun u v ↦ by
  dsimp only [cubicExampleGraph]
  infer_instance

/-- Exact neighbor finsets of all 12 vertices of `cubicExampleGraph`. -/
theorem cubicExampleGraph_neighborFinset (i : Fin 12) :
    cubicExampleGraph.neighborFinset i =
      match i with
      | 0 => {1, 3, 6}
      | 1 => {0, 2, 7}
      | 2 => {1, 5, 8}
      | 3 => {0, 4, 6}
      | 4 => {3, 5, 7}
      | 5 => {2, 4, 8}
      | 6 => {0, 3, 9}
      | 7 => {1, 4, 10}
      | 8 => {2, 5, 11}
      | 9 => {6, 10, 11}
      | 10 => {7, 9, 11}
      | 11 => {8, 9, 10} := by
  revert i; decide

/-- `cubicExampleGraph` is 3-regular. -/
theorem cubicExampleGraph_degree (u : Fin 12) : cubicExampleGraph.degree u = 3 := by
  rw [← card_neighborFinset_eq_degree, cubicExampleGraph_neighborFinset]
  revert u; decide

private lemma cubicExampleGraph_reachable_zero (v : Fin 12) :
    cubicExampleGraph.Reachable 0 v := by
  have h01 : cubicExampleGraph.Adj 0 1 := by decide
  have h03 : cubicExampleGraph.Adj 0 3 := by decide
  have h06 : cubicExampleGraph.Adj 0 6 := by decide
  have h12 : cubicExampleGraph.Adj 1 2 := by decide
  have h17 : cubicExampleGraph.Adj 1 7 := by decide
  have h25 : cubicExampleGraph.Adj 2 5 := by decide
  have h28 : cubicExampleGraph.Adj 2 8 := by decide
  have h34 : cubicExampleGraph.Adj 3 4 := by decide
  have h69 : cubicExampleGraph.Adj 6 9 := by decide
  have h710 : cubicExampleGraph.Adj 7 10 := by decide
  have h911 : cubicExampleGraph.Adj 9 11 := by decide
  fin_cases v
  · exact Reachable.refl 0
  · exact h01.reachable
  · exact h01.reachable.trans h12.reachable
  · exact h03.reachable
  · exact h03.reachable.trans h34.reachable
  · exact (h01.reachable.trans h12.reachable).trans h25.reachable
  · exact h06.reachable
  · exact h01.reachable.trans h17.reachable
  · exact (h01.reachable.trans h12.reachable).trans h28.reachable
  · exact h06.reachable.trans h69.reachable
  · exact (h01.reachable.trans h17.reachable).trans h710.reachable
  · exact (h06.reachable.trans h69.reachable).trans h911.reachable

/-- `cubicExampleGraph` is connected. -/
theorem connected_cubicExampleGraph : cubicExampleGraph.Connected :=
  ⟨fun u v ↦ (cubicExampleGraph_reachable_zero u).symm.trans (cubicExampleGraph_reachable_zero v)⟩

private lemma cubic_row_sum (x : Fin 12 → ℝ) (i : Fin 12) :
    ((univAdjMatrix cubicExampleGraph) 1 0 0 0 *ᵥ x) i =
      match i with
      | 0 => x 1 + x 3 + x 6
      | 1 => x 0 + x 2 + x 7
      | 2 => x 1 + x 5 + x 8
      | 3 => x 0 + x 4 + x 6
      | 4 => x 3 + x 5 + x 7
      | 5 => x 2 + x 4 + x 8
      | 6 => x 0 + x 3 + x 9
      | 7 => x 1 + x 4 + x 10
      | 8 => x 2 + x 5 + x 11
      | 9 => x 6 + x 10 + x 11
      | 10 => x 7 + x 9 + x 11
      | 11 => x 8 + x 9 + x 10 := by
  rw [univAdjMatrix_adj, adjMatrix_mulVec_apply, cubicExampleGraph_neighborFinset]
  fin_cases i <;> simp [add_assoc]

private lemma cubic_row_eq {x : Fin 12 → ℝ} {μ : ℝ}
    (hx : (univAdjMatrix cubicExampleGraph) 1 0 0 0 *ᵥ x = μ • x) (i : Fin 12) :
    (match i with
      | 0 => x 1 + x 3 + x 6
      | 1 => x 0 + x 2 + x 7
      | 2 => x 1 + x 5 + x 8
      | 3 => x 0 + x 4 + x 6
      | 4 => x 3 + x 5 + x 7
      | 5 => x 2 + x 4 + x 8
      | 6 => x 0 + x 3 + x 9
      | 7 => x 1 + x 4 + x 10
      | 8 => x 2 + x 5 + x 11
      | 9 => x 6 + x 10 + x 11
      | 10 => x 7 + x 9 + x 11
      | 11 => x 8 + x 9 + x 10) = μ * x i := by
  simpa [cubic_row_sum] using congrFun hx i

private lemma cubic_row_eqs {x : Fin 12 → ℝ} {μ : ℝ}
    (hx : (univAdjMatrix cubicExampleGraph) 1 0 0 0 *ᵥ x = μ • x) :
    x 1 + x 3 + x 6 = μ * x 0 ∧
    x 0 + x 2 + x 7 = μ * x 1 ∧
    x 1 + x 5 + x 8 = μ * x 2 ∧
    x 0 + x 4 + x 6 = μ * x 3 ∧
    x 3 + x 5 + x 7 = μ * x 4 ∧
    x 2 + x 4 + x 8 = μ * x 5 ∧
    x 0 + x 3 + x 9 = μ * x 6 ∧
    x 1 + x 4 + x 10 = μ * x 7 ∧
    x 2 + x 5 + x 11 = μ * x 8 ∧
    x 6 + x 10 + x 11 = μ * x 9 ∧
    x 7 + x 9 + x 11 = μ * x 10 ∧
    x 8 + x 9 + x 10 = μ * x 11 :=
  ⟨cubic_row_eq hx 0, cubic_row_eq hx 1, cubic_row_eq hx 2, cubic_row_eq hx 3,
   cubic_row_eq hx 4, cubic_row_eq hx 5, cubic_row_eq hx 6, cubic_row_eq hx 7,
   cubic_row_eq hx 8, cubic_row_eq hx 9, cubic_row_eq hx 10, cubic_row_eq hx 11⟩

end CubicGraph

/-! ### 2. Automorphism Group and Orbital Partition -/

section CubicOrbits

/-- Automorphism swapping `{0↔3, 1↔4, 2↔5}` and fixing `{6, 7, 8, 9, 10, 11}`. -/
def cubicFlipPair : cubicExampleGraph ≃g cubicExampleGraph where
  toFun i := match i with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2 | i => i
  invFun i := match i with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 0 | 4 => 1 | 5 => 2 | i => i
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by decide

/-- Automorphism swapping `{0↔2, 3↔5, 6↔8, 9↔11}` and fixing `{1, 4, 7, 10}`. -/
def cubicReflect : cubicExampleGraph ≃g cubicExampleGraph where
  toFun i :=
    match i with | 0 => 2 | 2 => 0 | 3 => 5 | 5 => 3 | 6 => 8 | 8 => 6 | 9 => 11 | 11 => 9 | i => i
  invFun i :=
    match i with | 0 => 2 | 2 => 0 | 3 => 5 | 5 => 3 | 6 => 8 | 8 => 6 | 9 => 11 | 11 => 9 | i => i
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by decide

private def inTriangle (v : Fin 12) : Prop :=
  ∃ a b : Fin 12,
    cubicExampleGraph.Adj v a ∧ cubicExampleGraph.Adj v b ∧ cubicExampleGraph.Adj a b

private instance : DecidablePred inTriangle := fun v ↦
  inferInstanceAs (Decidable (∃ a b : Fin 12,
    cubicExampleGraph.Adj v a ∧ cubicExampleGraph.Adj v b ∧ cubicExampleGraph.Adj a b))

private lemma inTriangle_map_aut (σ : cubicExampleGraph ≃g cubicExampleGraph) (v : Fin 12) :
    inTriangle (σ v) ↔ inTriangle v := by
  constructor
  · rintro ⟨a, b, hva, hvb, hab⟩
    refine ⟨σ.symm a, σ.symm b, ?_, ?_, ?_⟩
    · simpa using σ.symm.map_rel_iff.mpr hva
    · simpa using σ.symm.map_rel_iff.mpr hvb
    · exact σ.symm.map_rel_iff.mpr hab
  · rintro ⟨a, b, hva, hvb, hab⟩
    exact ⟨σ a, σ b, σ.map_rel_iff.mpr hva, σ.map_rel_iff.mpr hvb, σ.map_rel_iff.mpr hab⟩

private def triDeg (v : Fin 12) : ℕ :=
  ((cubicExampleGraph.neighborFinset v).filter inTriangle).card

private lemma triDeg_map_aut (σ : cubicExampleGraph ≃g cubicExampleGraph) (v : Fin 12) :
    triDeg (σ v) = triDeg v := by
  rw [triDeg, triDeg]
  refine (Finset.card_bij (fun w _ ↦ σ w) ?_ ?_ ?_).symm
  · intro w hw
    simp only [Finset.mem_filter, mem_neighborFinset] at hw ⊢
    exact ⟨σ.map_rel_iff.mpr hw.1, (inTriangle_map_aut σ w).mpr hw.2⟩
  · intro a _ b _ hab
    exact σ.injective hab
  · intro u hu
    simp only [Finset.mem_filter, mem_neighborFinset] at hu
    refine ⟨σ.symm u, Finset.mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr ?_, ?_⟩,
      σ.apply_symm_apply u⟩
    · simpa using σ.symm.map_rel_iff.mpr hu.1
    · exact (inTriangle_map_aut σ (σ.symm u)).mp (by simpa using hu.2)

private lemma aut_fix_seven (σ : cubicExampleGraph ≃g cubicExampleGraph) : σ 7 = 7 := by
  have hnt : ¬ inTriangle (σ 7) := (inTriangle_map_aut σ 7).not.mpr (by decide)
  have htd : triDeg (σ 7) = 1 := (triDeg_map_aut σ 7).trans (by decide)
  have h7 : ∀ u : Fin 12, ¬ inTriangle u → triDeg u = 1 → u = 7 := by decide
  exact h7 (σ 7) hnt htd

private lemma aut_fix_ten (σ : cubicExampleGraph ≃g cubicExampleGraph) : σ 10 = 10 := by
  have hadj : cubicExampleGraph.Adj 7 (σ 10) := by
    rw [← aut_fix_seven σ]
    exact σ.map_rel_iff.mpr (by decide)
  have htri : inTriangle (σ 10) := (inTriangle_map_aut σ 10).mpr (by decide)
  have h10 : ∀ u : Fin 12, cubicExampleGraph.Adj 7 u → inTriangle u → u = 10 := by decide
  exact h10 (σ 10) hadj htri

/-- Automorphism orbit of `7` in `cubicExampleGraph` is `{7}`. -/
theorem autOrbit_cubicExampleGraph_seven :
    (autOrbit cubicExampleGraph) 7 = ({7} : Set (Fin 12)) := by
  ext v
  simp only [mem_autOrbit_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨σ, hσ⟩ ↦ hσ ▸ aut_fix_seven σ, fun hv ↦ ⟨Iso.refl, hv.symm⟩⟩

/-- Automorphism orbit of `10` in `cubicExampleGraph` is `{10}`. -/
theorem autOrbit_cubicExampleGraph_ten :
    (autOrbit cubicExampleGraph) 10 = ({10} : Set (Fin 12)) := by
  ext v
  simp only [mem_autOrbit_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨σ, hσ⟩ ↦ hσ ▸ aut_fix_ten σ, fun hv ↦ ⟨Iso.refl, hv.symm⟩⟩

/-- Automorphism orbit of `1` in `cubicExampleGraph` is `{1, 4}`. -/
theorem autOrbit_cubicExampleGraph_one :
    (autOrbit cubicExampleGraph) 1 = ({1, 4} : Set (Fin 12)) := by
  ext v
  simp only [mem_autOrbit_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨σ, rfl⟩
    have hnt : ¬ inTriangle (σ 1) := (inTriangle_map_aut σ 1).not.mpr (by decide)
    have htd : triDeg (σ 1) = 2 := (triDeg_map_aut σ 1).trans (by decide)
    have h14 : ∀ u : Fin 12, ¬ inTriangle u → triDeg u = 2 → u = 1 ∨ u = 4 := by decide
    exact h14 (σ 1) hnt htd
  · rintro (rfl | rfl)
    · exact ⟨Iso.refl, rfl⟩
    · exact ⟨cubicFlipPair, rfl⟩

/-- Automorphism orbit of `6` in `cubicExampleGraph` is `{6, 8}`. -/
theorem autOrbit_cubicExampleGraph_six :
    (autOrbit cubicExampleGraph) 6 = ({6, 8} : Set (Fin 12)) := by
  ext v
  simp only [mem_autOrbit_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨σ, rfl⟩
    have hna : ¬ cubicExampleGraph.Adj 10 (σ 6) := by
      rw [← aut_fix_ten σ, σ.map_rel_iff]
      decide
    have htd : triDeg (σ 6) = 3 := (triDeg_map_aut σ 6).trans (by decide)
    have h68 : ∀ u : Fin 12, ¬ cubicExampleGraph.Adj 10 u → triDeg u = 3 → u = 6 ∨ u = 8 := by
      decide
    exact h68 (σ 6) hna htd
  · rintro (rfl | rfl)
    · exact ⟨Iso.refl, rfl⟩
    · exact ⟨cubicReflect, rfl⟩

/-- Automorphism orbit of `9` in `cubicExampleGraph` is `{9, 11}`. -/
theorem autOrbit_cubicExampleGraph_nine :
    (autOrbit cubicExampleGraph) 9 = ({9, 11} : Set (Fin 12)) := by
  ext v
  simp only [mem_autOrbit_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨σ, rfl⟩
    have hadj : cubicExampleGraph.Adj 10 (σ 9) := by
      rw [← aut_fix_ten σ]
      exact σ.map_rel_iff.mpr (by decide)
    have htd : triDeg (σ 9) = 3 := (triDeg_map_aut σ 9).trans (by decide)
    have h911 : ∀ u : Fin 12, cubicExampleGraph.Adj 10 u → triDeg u = 3 → u = 9 ∨ u = 11 := by
      decide
    exact h911 (σ 9) hadj htd
  · rintro (rfl | rfl)
    · exact ⟨Iso.refl, rfl⟩
    · exact ⟨cubicReflect, rfl⟩

/-- Automorphism orbit of `0` in `cubicExampleGraph` is `{0, 2, 3, 5}`. -/
theorem autOrbit_cubicExampleGraph_zero :
    (autOrbit cubicExampleGraph) 0 = ({0, 2, 3, 5} : Set (Fin 12)) := by
  ext v
  simp only [mem_autOrbit_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨σ, rfl⟩
    have htri : inTriangle (σ 0) := (inTriangle_map_aut σ 0).mpr (by decide)
    have htd : triDeg (σ 0) = 2 := (triDeg_map_aut σ 0).trans (by decide)
    have hne : σ 0 ≠ 10 := by
      intro h10
      have h0 : (0 : Fin 12) = 10 := σ.injective (h10.trans (aut_fix_ten σ).symm)
      omega
    have h0235 : ∀ u : Fin 12,
        inTriangle u → triDeg u = 2 → u ≠ 10 → u = 0 ∨ u = 2 ∨ u = 3 ∨ u = 5 := by
      decide
    exact h0235 (σ 0) htri htd hne
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨Iso.refl, rfl⟩
    · exact ⟨cubicReflect, rfl⟩
    · exact ⟨cubicFlipPair, rfl⟩
    · exact ⟨cubicReflect.trans cubicFlipPair, rfl⟩

/-- Exact characterization of the orbital partition `cubicExampleGraph.orbitFinpartition.parts` as
the six orbits `{{0, 2, 3, 5}, {1, 4}, {6, 8}, {7}, {9, 11}, {10}}`. -/
theorem orbitFinpartition_parts_cubicExampleGraph :
    (orbitFinpartition cubicExampleGraph).parts =
      { ({0, 2, 3, 5} : Finset (Fin 12)), {1, 4}, {6, 8}, {7}, {9, 11}, {10} } := by
  have h2 : (autOrbit cubicExampleGraph) 2 = (autOrbit cubicExampleGraph) 0 := by
    rw [show (2 : Fin 12) = cubicReflect 0 from rfl, autOrbit_map_aut]
  have h3 : (autOrbit cubicExampleGraph) 3 = (autOrbit cubicExampleGraph) 0 := by
    rw [show (3 : Fin 12) = cubicFlipPair 0 from rfl, autOrbit_map_aut]
  have h5 : (autOrbit cubicExampleGraph) 5 = (autOrbit cubicExampleGraph) 0 := by
    rw [show (5 : Fin 12) = (cubicReflect.trans cubicFlipPair) 0 from rfl, autOrbit_map_aut]
  have h4 : (autOrbit cubicExampleGraph) 4 = (autOrbit cubicExampleGraph) 1 := by
    rw [show (4 : Fin 12) = cubicFlipPair 1 from rfl, autOrbit_map_aut]
  have h8 : (autOrbit cubicExampleGraph) 8 = (autOrbit cubicExampleGraph) 6 := by
    rw [show (8 : Fin 12) = cubicReflect 6 from rfl, autOrbit_map_aut]
  have h11 : (autOrbit cubicExampleGraph) 11 = (autOrbit cubicExampleGraph) 9 := by
    rw [show (11 : Fin 12) = cubicReflect 9 from rfl, autOrbit_map_aut]
  ext p
  rw [mem_orbitFinpartition_parts_iff_coe]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨v, hv⟩
    have hv_cases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨
        v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 ∨ v = 10 ∨ v = 11 := by omega
    rcases hv_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · left; exact Finset.coe_injective (by simpa [autOrbit_cubicExampleGraph_zero] using hv)
    · right; left; exact Finset.coe_injective (by simpa [autOrbit_cubicExampleGraph_one] using hv)
    · left; exact Finset.coe_injective (by simpa [h2, autOrbit_cubicExampleGraph_zero] using hv)
    · left; exact Finset.coe_injective (by simpa [h3, autOrbit_cubicExampleGraph_zero] using hv)
    · right; left
      exact Finset.coe_injective (by simpa [h4, autOrbit_cubicExampleGraph_one] using hv)
    · left; exact Finset.coe_injective (by simpa [h5, autOrbit_cubicExampleGraph_zero] using hv)
    · right; right; left
      exact Finset.coe_injective (by simpa [autOrbit_cubicExampleGraph_six] using hv)
    · right; right; right; left
      exact Finset.coe_injective (by simpa [autOrbit_cubicExampleGraph_seven] using hv)
    · right; right; left
      exact Finset.coe_injective (by simpa [h8, autOrbit_cubicExampleGraph_six] using hv)
    · right; right; right; right; left
      exact Finset.coe_injective (by simpa [autOrbit_cubicExampleGraph_nine] using hv)
    · right; right; right; right; right
      exact Finset.coe_injective (by simpa [autOrbit_cubicExampleGraph_ten] using hv)
    · right; right; right; right; left
      exact Finset.coe_injective (by simpa [h11, autOrbit_cubicExampleGraph_nine] using hv)
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, by simp [autOrbit_cubicExampleGraph_zero]⟩
    · exact ⟨1, by simp [autOrbit_cubicExampleGraph_one]⟩
    · exact ⟨6, by simp [autOrbit_cubicExampleGraph_six]⟩
    · exact ⟨7, by simp [autOrbit_cubicExampleGraph_seven]⟩
    · exact ⟨9, by simp [autOrbit_cubicExampleGraph_nine]⟩
    · exact ⟨10, by simp [autOrbit_cubicExampleGraph_ten]⟩

end CubicOrbits

/-! ### 3. The 1-CDP, Equitable Divisor Matrix, and 2-CDP Reconstruction -/

section OneCDPAndDivisor

private lemma cubicExampleGraph_eigenvector_one :
    (univAdjMatrix cubicExampleGraph) 1 0 0 0 *ᵥ
        (![1, 2, 1, -1, -2, -1, 0, 0, 0, 0, 0, 0] : Fin 12 → ℝ) =
      (1 : ℝ) • ![1, 2, 1, -1, -2, -1, 0, 0, 0, 0, 0, 0] := by
  ext i
  rw [cubic_row_sum]
  fin_cases i <;> norm_num

private lemma isRoot_one_univAdjMatrix_cubicExampleGraph :
    ((univAdjMatrix cubicExampleGraph) 1 0 0 0).charpoly.IsRoot 1 := by
  rw [charpoly_univAdjMatrix_isRoot_iff_exists_mulVec_eq]
  refine ⟨![1, 2, 1, -1, -2, -1, 0, 0, 0, 0, 0, 0], ?_, cubicExampleGraph_eigenvector_one⟩
  intro h
  have h0 := congrFun h 0
  norm_num at h0

/-- `1` is an eigenvalue of the adjacency matrix of `cubicExampleGraph`. -/
theorem isRoot_one_adjMatrix_cubicExampleGraph :
    (cubicExampleGraph.adjMatrix ℝ).charpoly.IsRoot 1 := by
  rw [← (univAdjMatrix_adj cubicExampleGraph)]
  exact isRoot_one_univAdjMatrix_cubicExampleGraph

/-- The `1`-core vertex set of `cubicExampleGraph` for `A` is `{0, 1, 2, 3, 4, 5}`. -/
theorem coreVertices_cubicExampleGraph_one :
    (coreVertices cubicExampleGraph) 1 0 0 0 1 = ({0, 1, 2, 3, 4, 5} : Set (Fin 12)) := by
  ext v
  simp only [mem_coreVertices_iff, isCoreVertex_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, hxv⟩
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := cubic_row_eqs hx
    have hx6 : x 6 = 0 := by linarith
    have hx7 : x 7 = 0 := by linarith
    have hx8 : x 8 = 0 := by linarith
    have hx9 : x 9 = 0 := by linarith
    have hx10 : x 10 = 0 := by linarith
    have hx11 : x 11 = 0 := by linarith
    fin_cases v <;> simp_all
  · intro hv
    refine ⟨![1, 2, 1, -1, -2, -1, 0, 0, 0, 0, 0, 0], cubicExampleGraph_eigenvector_one, ?_⟩
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- The `1`-core-forbidden vertex set of `cubicExampleGraph` for `A` is `{6, 7, 8, 9, 10, 11}`. -/
theorem coreForbiddenVertices_cubicExampleGraph_one :
    (coreForbiddenVertices cubicExampleGraph) 1 0 0 0 1 =
      ({6, 7, 8, 9, 10, 11} : Set (Fin 12)) := by
  rw [← compl_coreVertices_eq, coreVertices_cubicExampleGraph_one]
  ext v
  fin_cases v <;> simp

private lemma cubic_one_coreDist_one_of_adj {v u : Fin 12}
    (hadj : cubicExampleGraph.Adj v u) (hu : u.val < 6) (hv : ¬ v.val < 6) :
    (coreDist cubicExampleGraph) 1 0 0 0 1 v = 1 := by
  have hconn := connected_cubicExampleGraph
  have hlam := isRoot_one_univAdjMatrix_cubicExampleGraph
  have hdu0 : (coreDist cubicExampleGraph) 1 0 0 0 1 u = 0 := by
    rw [(coreDist_eq_zero_iff cubicExampleGraph) 1 0 0 0 1 hconn hlam u,
      coreVertices_cubicExampleGraph_one]
    fin_cases u <;> simp_all
  have hle : (coreDist cubicExampleGraph) 1 0 0 0 1 v ≤ 1 := by
    simpa [hdu0] using (coreDist_le_add_one_of_adj cubicExampleGraph) 1 0 0 0 1 hconn hlam hadj
  have hne : (coreDist cubicExampleGraph) 1 0 0 0 1 v ≠ 0 := by
    intro h0
    rw [(coreDist_eq_zero_iff cubicExampleGraph) 1 0 0 0 1 hconn hlam v,
      coreVertices_cubicExampleGraph_one] at h0
    fin_cases v <;> simp_all
  omega

private lemma cubic_one_coreDist_two {v u : Fin 12}
    (hadj : cubicExampleGraph.Adj v u) (hu : (coreDist cubicExampleGraph) 1 0 0 0 1 u = 1)
    (hv_ge : 9 ≤ v.val) :
    (coreDist cubicExampleGraph) 1 0 0 0 1 v = 2 := by
  have hconn := connected_cubicExampleGraph
  have hlam := isRoot_one_univAdjMatrix_cubicExampleGraph
  have hle : (coreDist cubicExampleGraph) 1 0 0 0 1 v ≤ 2 := by
    simpa [hu] using (coreDist_le_add_one_of_adj cubicExampleGraph) 1 0 0 0 1 hconn hlam hadj
  have hne0 : (coreDist cubicExampleGraph) 1 0 0 0 1 v ≠ 0 := by
    intro h0
    rw [(coreDist_eq_zero_iff cubicExampleGraph) 1 0 0 0 1 hconn hlam v,
      coreVertices_cubicExampleGraph_one] at h0
    fin_cases v <;> simp_all
  have hne1 : (coreDist cubicExampleGraph) 1 0 0 0 1 v ≠ 1 := by
    intro h1
    obtain ⟨w, hvw, hw1⟩ := (exists_adj_coreDist_pred_of_pos cubicExampleGraph) 1 0 0 0 1 hconn hlam
      (by omega : 0 < (coreDist cubicExampleGraph) 1 0 0 0 1 v)
    have hw0 : (coreDist cubicExampleGraph) 1 0 0 0 1 w = 0 := by omega
    rw [(coreDist_eq_zero_iff cubicExampleGraph) 1 0 0 0 1 hconn hlam w,
      coreVertices_cubicExampleGraph_one] at hw0
    have hno : ∀ a b : Fin 12,
        9 ≤ a.val → b.val < 6 → ¬ cubicExampleGraph.Adj a b := by decide
    have hwb : w.val < 6 := by
      rcases hw0 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact hno v w hv_ge hwb hvw
  omega

/-- Exact `1`-core distance `d₁(v)` on `cubicExampleGraph`: `0` on `{0..5}`, `1` on `{6..8}`,
and `2` on `{9..11}`. -/
theorem coreDist_cubicExampleGraph_one (v : Fin 12) :
    (coreDist cubicExampleGraph) 1 0 0 0 1 v =
      if v.val < 6 then 0 else if v.val < 9 then 1 else 2 := by
  have hconn := connected_cubicExampleGraph
  have hlam := isRoot_one_univAdjMatrix_cubicExampleGraph
  have h6 : (coreDist cubicExampleGraph) 1 0 0 0 1 6 = 1 :=
    cubic_one_coreDist_one_of_adj (by decide : cubicExampleGraph.Adj 6 0) (by decide) (by decide)
  have h7 : (coreDist cubicExampleGraph) 1 0 0 0 1 7 = 1 :=
    cubic_one_coreDist_one_of_adj (by decide : cubicExampleGraph.Adj 7 1) (by decide) (by decide)
  have h8 : (coreDist cubicExampleGraph) 1 0 0 0 1 8 = 1 :=
    cubic_one_coreDist_one_of_adj (by decide : cubicExampleGraph.Adj 8 2) (by decide) (by decide)
  have h9 : (coreDist cubicExampleGraph) 1 0 0 0 1 9 = 2 :=
    cubic_one_coreDist_two (by decide : cubicExampleGraph.Adj 9 6) h6 (by decide)
  have h10 : (coreDist cubicExampleGraph) 1 0 0 0 1 10 = 2 :=
    cubic_one_coreDist_two (by decide : cubicExampleGraph.Adj 10 7) h7 (by decide)
  have h11 : (coreDist cubicExampleGraph) 1 0 0 0 1 11 = 2 :=
    cubic_one_coreDist_two (by decide : cubicExampleGraph.Adj 11 8) h8 (by decide)
  have h05 : ∀ w ∈ ({0, 1, 2, 3, 4, 5} : Set (Fin 12)),
      (coreDist cubicExampleGraph) 1 0 0 0 1 w = 0 := fun w hw ↦
    ((coreDist_eq_zero_iff cubicExampleGraph) 1 0 0 0 1 hconn hlam w).mpr
      (by rw [coreVertices_cubicExampleGraph_one]; exact hw)
  fin_cases v <;> simp [h05, h6, h7, h8, h9, h10, h11]

/-- The maximum `1`-core distance of `cubicExampleGraph` for `A` is `2`. -/
theorem maxCoreDist_cubicExampleGraph_one : (maxCoreDist cubicExampleGraph) 1 0 0 0 1 = 2 := by
  rw [maxCoreDist_def]
  apply le_antisymm
  · refine Finset.sup_le fun v _ ↦ ?_
    rw [coreDist_cubicExampleGraph_one]
    split_ifs <;> omega
  · simpa [coreDist_cubicExampleGraph_one] using
      Finset.le_sup (f := (coreDist cubicExampleGraph) 1 0 0 0 1) (Finset.mem_univ 9)

/-- Layer `V_{1, 0}` of the `1`-CDP of `cubicExampleGraph` is `{0, 1, 2, 3, 4, 5}`. -/
theorem coreDistLayer_cubicExampleGraph_one_zero :
    (coreDistLayer cubicExampleGraph) 1 0 0 0 1 0 = ({0, 1, 2, 3, 4, 5} : Set (Fin 12)) := by
  rw [coreDistLayer_zero_eq _ _ _ _ _ _ connected_cubicExampleGraph
    isRoot_one_univAdjMatrix_cubicExampleGraph, coreVertices_cubicExampleGraph_one]

/-- Layer `V_{1, 1}` of the `1`-CDP of `cubicExampleGraph` is `{6, 7, 8}`. -/
theorem coreDistLayer_cubicExampleGraph_one_one :
    (coreDistLayer cubicExampleGraph) 1 0 0 0 1 1 = ({6, 7, 8} : Set (Fin 12)) := by
  ext v
  rw [mem_coreDistLayer_iff, coreDist_cubicExampleGraph_one]
  fin_cases v <;> simp

/-- Layer `V_{1, 2}` of the `1`-CDP of `cubicExampleGraph` is `{9, 10, 11}`. -/
theorem coreDistLayer_cubicExampleGraph_one_two :
    (coreDistLayer cubicExampleGraph) 1 0 0 0 1 2 = ({9, 10, 11} : Set (Fin 12)) := by
  ext v
  rw [mem_coreDistLayer_iff, coreDist_cubicExampleGraph_one]
  fin_cases v <;> simp

private lemma cdpLayerFinset_cubicExampleGraph_one_eq
    (i : Fin ((maxCoreDist cubicExampleGraph) 1 0 0 0 1 + 1)) :
    (cdpLayerFinset cubicExampleGraph) 1 0 0 0 1 i =
      if i.val = 0 then {0, 1, 2, 3, 4, 5}
      else if i.val = 1 then {6, 7, 8}
      else {9, 10, 11} := by
  have hlt : i.val < 3 := Nat.lt_of_lt_of_eq i.isLt (by rw [maxCoreDist_cubicExampleGraph_one])
  ext v
  rw [mem_cdpLayerFinset_iff, coreDist_cubicExampleGraph_one]
  rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2) with hi | hi | hi <;>
    fin_cases v <;> simp [hi]

/-- Equitable divisor matrix `[[2, 1, 0], [2, 0, 1], [0, 1, 2]]` of the `1`-CDP of
`cubicExampleGraph` for `A`. -/
noncomputable def cubicExampleDivisor :
    Matrix (Fin ((maxCoreDist cubicExampleGraph) 1 0 0 0 1 + 1))
      (Fin ((maxCoreDist cubicExampleGraph) 1 0 0 0 1 + 1)) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 2 | 0, 1 => 1 | 0, 2 => 0
    | 1, 0 => 2 | 1, 1 => 0 | 1, 2 => 1
    | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 2
    | _, _ => 0

/-- Definitional expansion of `cubicExampleDivisor`. -/
theorem cubicExampleDivisor_def :
    cubicExampleDivisor =
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 0 => 2 | 0, 1 => 1 | 0, 2 => 0
        | 1, 0 => 2 | 1, 1 => 0 | 1, 2 => 1
        | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 2
        | _, _ => 0 := rfl

/-- Entrywise evaluation of `cubicExampleDivisor`. -/
@[simp, grind =]
theorem cubicExampleDivisor_apply (i j : Fin ((maxCoreDist cubicExampleGraph) 1 0 0 0 1 + 1)) :
    cubicExampleDivisor i j =
      match i.val, j.val with
      | 0, 0 => 2 | 0, 1 => 1 | 0, 2 => 0
      | 1, 0 => 2 | 1, 1 => 0 | 1, 2 => 1
      | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 2
      | _, _ => 0 := rfl

private lemma sum_adjMatrix_over_finset (v : Fin 12) (L : Finset (Fin 12)) :
    ∑ w ∈ L, cubicExampleGraph.adjMatrix ℝ v w =
      ((cubicExampleGraph.neighborFinset v ∩ L).card : ℝ) := by
  have h1 : ∀ w ∈ L, cubicExampleGraph.adjMatrix ℝ v w =
      if cubicExampleGraph.Adj v w then (1 : ℝ) else 0 := fun w _ ↦ by
    simp [adjMatrix_apply]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 2
  ext w
  simp [Finset.mem_inter, mem_neighborFinset, and_comm]

/-- The `1`-CDP of `cubicExampleGraph` is equitable with divisor matrix `cubicExampleDivisor`. -/
theorem mul_cdpCharMatrix_cubicExampleGraph_one :
    (univAdjMatrix cubicExampleGraph) 1 0 0 0 * (cdpCharMatrix cubicExampleGraph) 1 0 0 0 1 =
      (cdpCharMatrix cubicExampleGraph) 1 0 0 0 1 * cubicExampleDivisor := by
  rw [mul_cdpCharMatrix_eq_iff_isEquitablePartition, Matrix.isEquitablePartition_iff]
  intro v b
  have hb_lt : b.val < 3 :=
    Nat.lt_of_lt_of_eq b.isLt (by rw [maxCoreDist_cubicExampleGraph_one])
  have hfilt : Finset.univ.filter (fun w ↦ (cdpIndex cubicExampleGraph) 1 0 0 0 1 w = b) =
      (cdpLayerFinset cubicExampleGraph) 1 0 0 0 1 b := by
    ext w
    simp [Fin.ext_iff, cdpIndex_val, mem_cdpLayerFinset_iff]
  rw [hfilt, univAdjMatrix_adj, sum_adjMatrix_over_finset, cubicExampleDivisor_apply, cdpIndex_val,
    cdpLayerFinset_cubicExampleGraph_one_eq b, coreDist_cubicExampleGraph_one]
  rcases (by omega : b.val = 0 ∨ b.val = 1 ∨ b.val = 2) with hb0 | hb1 | hb2
  · fin_cases v <;> simp only [hb0, ↓reduceIte] <;> norm_num <;> norm_cast
  · fin_cases v <;> simp only [hb1, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega] <;> norm_num <;>
      norm_cast
  · fin_cases v <;> simp only [hb2, ↓reduceIte, show (2 : ℕ) ≠ 0 by omega,
      show (2 : ℕ) ≠ 1 by omega] <;> norm_num <;> norm_cast

/-- The characteristic polynomial of `cubicExampleDivisor` is `(X - 3) * (X - 2) * (X + 1)`. -/
theorem charpoly_cubicExampleDivisor :
    cubicExampleDivisor.charpoly =
      (Polynomial.X - Polynomial.C 3) * (Polynomial.X - Polynomial.C 2) *
        (Polynomial.X + Polynomial.C 1) := by
  let e : Fin ((maxCoreDist cubicExampleGraph) 1 0 0 0 1 + 1) ≃ Fin 3 :=
    finCongr (by rw [maxCoreDist_cubicExampleGraph_one])
  rw [← Matrix.charpoly_reindex e cubicExampleDivisor, Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq, Matrix.reindex_apply,
    Matrix.submatrix_apply, cubicExampleDivisor_apply, e, finCongr_symm_apply, Fin.val_cast,
    Fin.val_zero, Fin.val_one, Fin.val_two, zero_ne_one, not_false_eq_true, one_ne_zero,
    Fin.reduceEq, map_zero, sub_zero, map_ofNat, map_one]
  ring

/-- Characteristic polynomial divisibility on `cubicExampleGraph`:
`cubicExampleDivisor.charpoly` divides `(cubicExampleGraph.adjMatrix ℝ).charpoly`. -/
theorem charpoly_cubicExampleDivisor_dvd :
    cubicExampleDivisor.charpoly ∣ (cubicExampleGraph.adjMatrix ℝ).charpoly := by
  rw [← (univAdjMatrix_adj cubicExampleGraph)]
  exact (charpoly_dvd_univAdjMatrix_of_mul_cdpCharMatrix_eq cubicExampleGraph) 1 0 0 0 1
    isRoot_one_univAdjMatrix_cubicExampleGraph mul_cdpCharMatrix_cubicExampleGraph_one

end OneCDPAndDivisor

/-! ### 4. Multiplicity at `μ = 2` and `2`-CDP Reconstruction -/

section TwoCDPReconstruction

private lemma isRoot_two_cubicExampleDivisor : cubicExampleDivisor.charpoly.IsRoot 2 := by
  rw [Polynomial.IsRoot.def, charpoly_cubicExampleDivisor]
  simp

private lemma roots_cubicExampleDivisor :
    cubicExampleDivisor.charpoly.roots = {3, 2, -1} := by
  have hfac :
      cubicExampleDivisor.charpoly =
        (Polynomial.X - Polynomial.C 3) *
          ((Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C (-1))) := by
    rw [charpoly_cubicExampleDivisor, map_neg, sub_neg_eq_add]
    ring
  have hne1 : Polynomial.X - Polynomial.C (3 : ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero 3
  have hne2 : Polynomial.X - Polynomial.C (2 : ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero 2
  have hne3 : Polynomial.X - Polynomial.C (-1 : ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero (-1)
  rw [hfac, Polynomial.roots_mul (mul_ne_zero hne1 (mul_ne_zero hne2 hne3)),
    Polynomial.roots_mul (mul_ne_zero hne2 hne3),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

/-- The multiplicity of `2` as an eigenvalue of `cubicExampleDivisor` is `1`. -/
theorem count_roots_two_cubicExampleDivisor :
    cubicExampleDivisor.charpoly.roots.count 2 = 1 := by
  rw [roots_cubicExampleDivisor]
  simp [Multiset.count_cons_of_ne]
  norm_num

private lemma cubicExampleGraph_eigenvector_two :
    (univAdjMatrix cubicExampleGraph) 1 0 0 0 *ᵥ
        (![-1, -1, -1, -1, -1, -1, 0, 0, 0, 2, 2, 2] : Fin 12 → ℝ) =
      (2 : ℝ) • ![-1, -1, -1, -1, -1, -1, 0, 0, 0, 2, 2, 2] := by
  ext i
  rw [cubic_row_sum]
  fin_cases i <;> norm_num

/-- The `2`-eigenspace of `cubicExampleGraph.univAdjMatrix 1 0 0 0` is spanned by
`![-1, -1, -1, -1, -1, -1, 0, 0, 0, 2, 2, 2]`, so `m_A(2) = 1`. -/
theorem count_roots_two_univAdjMatrix_cubicExampleGraph :
    ((univAdjMatrix cubicExampleGraph) 1 0 0 0).charpoly.roots.count 2 = 1 := by
  let w : Fin 12 → ℝ := fun i ↦ if i.val < 6 then -1 else if i.val < 9 then 0 else 2
  have hw_eq : w = ![-1, -1, -1, -1, -1, -1, 0, 0, 0, 2, 2, 2] := by
    ext i; fin_cases i <;> norm_num [w]
  have hw_mem : w ∈ (univEigenspace cubicExampleGraph) 1 0 0 0 2 := by
    rw [hw_eq, mem_univEigenspace_iff]
    exact cubicExampleGraph_eigenvector_two
  have hw_ne : w ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num [w] at h0
  have heig : (univEigenspace cubicExampleGraph) 1 0 0 0 2 = Submodule.span ℝ {w} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw_mem))
    intro x hx
    rw [mem_univEigenspace_iff] at hx
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := cubic_row_eqs hx
    have hx_eq : x = (-x 0) • w := by
      ext i
      fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul, w] <;> norm_num <;> linarith
    rw [hx_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton w))
  rw [← (finrank_univEigenspace_eq_count_roots cubicExampleGraph) 1 0 0 0 2, heig,
    finrank_span_singleton hw_ne]

/-- The multiplicity of `2` as an eigenvalue of `cubicExampleGraph.adjMatrix ℝ` is `1`. -/
theorem count_roots_two_adjMatrix_cubicExampleGraph :
    (cubicExampleGraph.adjMatrix ℝ).charpoly.roots.count 2 = 1 := by
  rw [← (univAdjMatrix_adj cubicExampleGraph)]
  exact count_roots_two_univAdjMatrix_cubicExampleGraph

private lemma eqActiveBlocks_cubicExampleDivisor_two :
    eqActiveBlocks cubicExampleDivisor 2 =
      { ⟨0, by rw [maxCoreDist_cubicExampleGraph_one]; omega⟩,
        ⟨2, by rw [maxCoreDist_cubicExampleGraph_one]; omega⟩ } := by
  let e : Fin ((maxCoreDist cubicExampleGraph) 1 0 0 0 1 + 1) ≃ Fin 3 :=
    finCongr (by rw [maxCoreDist_cubicExampleGraph_one])
  let i0 : Fin ((maxCoreDist cubicExampleGraph) 1 0 0 0 1 + 1) := e.symm 0
  let i1 : Fin ((maxCoreDist cubicExampleGraph) 1 0 0 0 1 + 1) := e.symm 1
  let i2 : Fin ((maxCoreDist cubicExampleGraph) 1 0 0 0 1 + 1) := e.symm 2
  have hi0_val : i0.val = 0 := rfl
  have hi1_val : i1.val = 1 := rfl
  have hi2_val : i2.val = 2 := rfl
  have hsum : ∀ f : Fin ((maxCoreDist cubicExampleGraph) 1 0 0 0 1 + 1) → ℝ,
      ∑ k, f k = f i0 + f i1 + f i2 := fun f ↦ by
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_three]
  let b0 : Fin ((maxCoreDist cubicExampleGraph) 1 0 0 0 1 + 1) → ℝ :=
    fun j ↦ if j.val = 0 then -1 else if j.val = 1 then 0 else 2
  have hb0 : cubicExampleDivisor *ᵥ b0 = (2 : ℝ) • b0 := by
    ext j
    have hlt : j.val < 3 := Nat.lt_of_lt_of_eq j.isLt (by rw [maxCoreDist_cubicExampleGraph_one])
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hsum,
      cubicExampleDivisor_apply, b0, hi0_val, hi1_val, hi2_val]
    rcases (by omega : j.val = 0 ∨ j.val = 1 ∨ j.val = 2) with hj | hj | hj <;> simp [hj]
  ext i
  have hlt : i.val < 3 := Nat.lt_of_lt_of_eq i.isLt (by rw [maxCoreDist_cubicExampleGraph_one])
  simp only [mem_eqActiveBlocks_iff, Finset.mem_insert, Finset.mem_singleton]
  rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2) with hi | hi | hi
  · constructor
    · intro _; left; exact Fin.ext hi
    · intro _; refine ⟨b0, hb0, ?_⟩; simp only [b0, hi, ↓reduceIte]; norm_num
  · constructor
    · rintro ⟨b, hb, hbi⟩
      exfalso
      have row0 := congrFun hb i0
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hsum,
        cubicExampleDivisor_apply, hi0_val, hi1_val, hi2_val] at row0
      have hi_eq : i = i1 := Fin.ext hi
      rw [hi_eq] at hbi
      norm_num at row0
      exact hbi (by linarith)
    · rintro (rfl | rfl) <;> dsimp only at hi <;> omega
  · constructor
    · intro _; right; exact Fin.ext hi
    · intro _; refine ⟨b0, hb0, ?_⟩; simp only [b0, hi, show (2 : ℕ) ≠ 0 by omega,
        show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]; norm_num

/-- By `eqCVThm`, the `2`-core vertex set of `cubicExampleGraph` for `A` is
`{0, 1, 2, 3, 4, 5, 9, 10, 11}`. -/
theorem coreVertices_cubicExampleGraph_two :
    (coreVertices cubicExampleGraph) 1 0 0 0 2 =
      ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Set (Fin 12)) := by
  have hm : ((univAdjMatrix cubicExampleGraph) 1 0 0 0).charpoly.roots.count 2 =
      cubicExampleDivisor.charpoly.roots.count 2 := by
    rw [count_roots_two_univAdjMatrix_cubicExampleGraph, count_roots_two_cubicExampleDivisor]
  rw [← (eqCVThm_eq_coreVertices cubicExampleGraph) 1 0 0 0 1 2 connected_cubicExampleGraph
    isRoot_one_univAdjMatrix_cubicExampleGraph mul_cdpCharMatrix_cubicExampleGraph_one
    isRoot_two_cubicExampleDivisor hm, eqActiveBlocks_cubicExampleDivisor_two]
  ext v
  simp only [Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton, Finset.mem_coe,
    mem_cdpLayerFinset_iff, coreDist_cubicExampleGraph_one, exists_prop]
  fin_cases v <;> simp

private lemma isRoot_two_univAdjMatrix_cubicExampleGraph :
    ((univAdjMatrix cubicExampleGraph) 1 0 0 0).charpoly.IsRoot 2 :=
  (isRoot_univAdjMatrix_of_mul_cdpCharMatrix_eq cubicExampleGraph) 1 0 0 0 1
    isRoot_one_univAdjMatrix_cubicExampleGraph mul_cdpCharMatrix_cubicExampleGraph_one
    isRoot_two_cubicExampleDivisor

/-- Exact `2`-core distance `d₂(v)` on `cubicExampleGraph`: `1` on `{6, 7, 8}` and `0` elsewhere.
-/
theorem coreDist_cubicExampleGraph_two (v : Fin 12) :
    (coreDist cubicExampleGraph) 1 0 0 0 2 v =
      if v.val = 6 ∨ v.val = 7 ∨ v.val = 8 then 1 else 0 := by
  have hconn := connected_cubicExampleGraph
  have hlam := isRoot_two_univAdjMatrix_cubicExampleGraph
  have h0_mem : ∀ w ∈ ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Set (Fin 12)),
      (coreDist cubicExampleGraph) 1 0 0 0 2 w = 0 := fun w hw ↦
    ((coreDist_eq_zero_iff cubicExampleGraph) 1 0 0 0 2 hconn hlam w).mpr
      (by rw [coreVertices_cubicExampleGraph_two]; exact hw)
  have h1_mem : ∀ {w u : Fin 12}, cubicExampleGraph.Adj w u →
      u ∈ ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Set (Fin 12)) →
      w ∉ ({0, 1, 2, 3, 4, 5, 9, 10, 11} : Set (Fin 12)) →
      (coreDist cubicExampleGraph) 1 0 0 0 2 w = 1 := fun {w u} hadj hu hw ↦ by
    have hle : (coreDist cubicExampleGraph) 1 0 0 0 2 w ≤ 1 := by
      simpa [h0_mem _ hu] using (coreDist_le_add_one_of_adj cubicExampleGraph) 1 0 0 0 2 hconn hlam
        hadj
    have hne : (coreDist cubicExampleGraph) 1 0 0 0 2 w ≠ 0 := by
      intro h0
      rw [(coreDist_eq_zero_iff cubicExampleGraph) 1 0 0 0 2 hconn hlam _,
        coreVertices_cubicExampleGraph_two] at h0
      exact hw h0
    omega
  have h6 : (coreDist cubicExampleGraph) 1 0 0 0 2 6 = 1 :=
    h1_mem (by decide : cubicExampleGraph.Adj 6 0) (by simp) (by simp)
  have h7 : (coreDist cubicExampleGraph) 1 0 0 0 2 7 = 1 :=
    h1_mem (by decide : cubicExampleGraph.Adj 7 1) (by simp) (by simp)
  have h8 : (coreDist cubicExampleGraph) 1 0 0 0 2 8 = 1 :=
    h1_mem (by decide : cubicExampleGraph.Adj 8 2) (by simp) (by simp)
  fin_cases v <;> simp [h0_mem, h6, h7, h8]

/-- The maximum `2`-core distance of `cubicExampleGraph` for `A` is `1`. -/
theorem maxCoreDist_cubicExampleGraph_two : (maxCoreDist cubicExampleGraph) 1 0 0 0 2 = 1 := by
  rw [maxCoreDist_def]
  apply le_antisymm
  · refine Finset.sup_le fun v _ ↦ ?_
    rw [coreDist_cubicExampleGraph_two]
    split_ifs <;> omega
  · simpa [coreDist_cubicExampleGraph_two] using
      Finset.le_sup (f := (coreDist cubicExampleGraph) 1 0 0 0 2) (Finset.mem_univ 6)

/-- Layer `V_{2, 0}` of the `2`-CDP equals `V_{1, 0} ∪ V_{1, 2}`. -/
theorem coreDistLayer_cubicExampleGraph_two_zero :
    (coreDistLayer cubicExampleGraph) 1 0 0 0 2 0 =
      (coreDistLayer cubicExampleGraph) 1 0 0 0 1 0 ∪
        (coreDistLayer cubicExampleGraph) 1 0 0 0 1 2 := by
  rw [coreDistLayer_cubicExampleGraph_one_zero, coreDistLayer_cubicExampleGraph_one_two,
    coreDistLayer_zero_eq _ _ _ _ _ _ connected_cubicExampleGraph
      isRoot_two_univAdjMatrix_cubicExampleGraph, coreVertices_cubicExampleGraph_two]
  ext v
  fin_cases v <;> simp

/-- Layer `V_{2, 1}` of the `2`-CDP equals `V_{1, 1}`. -/
theorem coreDistLayer_cubicExampleGraph_two_one :
    (coreDistLayer cubicExampleGraph) 1 0 0 0 2 1 =
      (coreDistLayer cubicExampleGraph) 1 0 0 0 1 1 := by
  rw [coreDistLayer_cubicExampleGraph_one_one]
  ext v
  rw [mem_coreDistLayer_iff, coreDist_cubicExampleGraph_two]
  fin_cases v <;> simp

private lemma cdpLayerFinset_cubicExampleGraph_two_eq
    (i : Fin ((maxCoreDist cubicExampleGraph) 1 0 0 0 2 + 1)) :
    (cdpLayerFinset cubicExampleGraph) 1 0 0 0 2 i =
      if i.val = 0 then {0, 1, 2, 3, 4, 5, 9, 10, 11} else {6, 7, 8} := by
  have hlt : i.val < 2 := Nat.lt_of_lt_of_eq i.isLt (by rw [maxCoreDist_cubicExampleGraph_two])
  ext v
  rw [mem_cdpLayerFinset_iff, coreDist_cubicExampleGraph_two]
  rcases (by omega : i.val = 0 ∨ i.val = 1) with hi | hi <;> fin_cases v <;> simp [hi]

/-- By `eqCVThm`, the `1`-CDP of `cubicExampleGraph` refines the `2`-CDP. -/
theorem cdpFinpartition_cubicExampleGraph_one_le_two :
    (cdpFinpartition cubicExampleGraph) 1 0 0 0 1 ≤
      (cdpFinpartition cubicExampleGraph) 1 0 0 0 2 := by
  have hm : ((univAdjMatrix cubicExampleGraph) 1 0 0 0).charpoly.roots.count 2 =
      cubicExampleDivisor.charpoly.roots.count 2 := by
    rw [count_roots_two_univAdjMatrix_cubicExampleGraph, count_roots_two_cubicExampleDivisor]
  obtain ⟨S, -, -, -, -, hrec⟩ := (eqCVThm cubicExampleGraph) 1 0 0 0 1 2
    connected_cubicExampleGraph (by norm_num) isRoot_one_univAdjMatrix_cubicExampleGraph
    mul_cdpCharMatrix_cubicExampleGraph_one isRoot_two_cubicExampleDivisor
  exact (hrec hm).2.1

/-- By `eqCVThm`, the `2`-CDP of `cubicExampleGraph` is constructible from the
`1`-CDP. -/
theorem isConstructibleFrom_cdp_cubicExampleGraph_two :
    (IsConstructibleFrom ((cdpFinpartition cubicExampleGraph) 1 0 0 0 2))
      ((cdpFinpartition cubicExampleGraph) 1 0 0 0 1) :=
  isConstructibleFrom_iff_le.mpr cdpFinpartition_cubicExampleGraph_one_le_two

end TwoCDPReconstruction

/-! ### 5. Entropy Values and Comparison -/

section EntropyComparison

/-- Sum form of the `1`-CDP entropy of `cubicExampleGraph`:
`-(1 / 2) * log (1 / 2) - (1 / 4) * log (1 / 4) - (1 / 4) * log (1 / 4)`. -/
theorem cdpEntropy_cubicExampleGraph_one_sum :
    (cdpEntropy cubicExampleGraph) 1 0 0 0 1 =
      -(1 / 2 : ℝ) * Real.log (1 / 2) - (1 / 4 : ℝ) * Real.log (1 / 4) -
        (1 / 4 : ℝ) * Real.log (1 / 4) := by
  let e : Fin ((maxCoreDist cubicExampleGraph) 1 0 0 0 1 + 1) ≃ Fin 3 :=
    finCongr (by rw [maxCoreDist_cubicExampleGraph_one])
  rw [cdpEntropy_def, ← Equiv.sum_comp e.symm, Fin.sum_univ_three]
  have he0 : (e.symm 0).val = 0 := rfl
  have he1 : (e.symm 1).val = 1 := rfl
  have he2 : (e.symm 2).val = 2 := rfl
  rw [cdpLayerFinset_cubicExampleGraph_one_eq (e.symm 0),
    cdpLayerFinset_cubicExampleGraph_one_eq (e.symm 1),
    cdpLayerFinset_cubicExampleGraph_one_eq (e.symm 2), he0, he1, he2]
  norm_num [Real.negMulLog, Fintype.card_fin]
  ring

/-- Simplified exact value of the `1`-CDP entropy of `cubicExampleGraph`:
`I₁ = (3 / 2) * log 2`. -/
theorem cdpEntropy_cubicExampleGraph_one :
    (cdpEntropy cubicExampleGraph) 1 0 0 0 1 = (3 / 2 : ℝ) * Real.log 2 := by
  rw [cdpEntropy_cubicExampleGraph_one_sum]
  have h12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  have h14 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    ring
  rw [h12, h14]
  ring

/-- Exact value of the `2`-CDP entropy of `cubicExampleGraph`:
`I₂ = -(3 / 4) * log (3 / 4) - (1 / 4) * log (1 / 4)`. -/
theorem cdpEntropy_cubicExampleGraph_two :
    (cdpEntropy cubicExampleGraph) 1 0 0 0 2 =
      -(3 / 4 : ℝ) * Real.log (3 / 4) - (1 / 4 : ℝ) * Real.log (1 / 4) := by
  let e : Fin ((maxCoreDist cubicExampleGraph) 1 0 0 0 2 + 1) ≃ Fin 2 :=
    finCongr (by rw [maxCoreDist_cubicExampleGraph_two])
  rw [cdpEntropy_def, ← Equiv.sum_comp e.symm, Fin.sum_univ_two]
  have he0 : (e.symm 0).val = 0 := rfl
  have he1 : (e.symm 1).val = 1 := rfl
  rw [cdpLayerFinset_cubicExampleGraph_two_eq (e.symm 0),
    cdpLayerFinset_cubicExampleGraph_two_eq (e.symm 1), he0, he1]
  norm_num [Real.negMulLog, Fintype.card_fin]
  ring

/-- Weighted mean `W₂(log 2, log 1) = (3 / 4) * log 2` on `cubicExampleGraph`. -/
theorem cdpWeightedMean_cubicExampleGraph_two :
    (cdpWeightedMean cubicExampleGraph) 1 0 0 0 2
        (fun i ↦ Real.log (if i.val = 0 then (2 : ℝ) else 1)) =
      (3 / 4 : ℝ) * Real.log 2 := by
  let e : Fin ((maxCoreDist cubicExampleGraph) 1 0 0 0 2 + 1) ≃ Fin 2 :=
    finCongr (by rw [maxCoreDist_cubicExampleGraph_two])
  rw [cdpWeightedMean_def, ← Equiv.sum_comp e.symm, Fin.sum_univ_two]
  have he0 : (e.symm 0).val = 0 := rfl
  have he1 : (e.symm 1).val = 1 := rfl
  rw [cdpLayerFinset_cubicExampleGraph_two_eq (e.symm 0),
    cdpLayerFinset_cubicExampleGraph_two_eq (e.symm 1), he0, he1]
  norm_num [Fintype.card_fin]
  ring

/-- Existential equitable entropy comparison on `cubicExampleGraph` via
`cdpEntropy_le_of_equitable`. -/
theorem cdpEntropy_le_of_equitable_witness_cubicExampleGraph :
    ∃ k : Fin ((maxCoreDist cubicExampleGraph) 1 0 0 0 2 + 1) → ℕ,
      (∀ i, 0 < k i) ∧
        (cdpEntropy cubicExampleGraph) 1 0 0 0 1 ≤
          (cdpEntropy cubicExampleGraph) 1 0 0 0 2 +
            (cdpWeightedMean cubicExampleGraph) 1 0 0 0 2 (fun i ↦ Real.log (k i)) := by
  have hm : ((univAdjMatrix cubicExampleGraph) 1 0 0 0).charpoly.roots.count 2 =
      cubicExampleDivisor.charpoly.roots.count 2 := by
    rw [count_roots_two_univAdjMatrix_cubicExampleGraph, count_roots_two_cubicExampleDivisor]
  exact (cdpEntropy_le_of_equitable cubicExampleGraph) 1 0 0 0 1 2 connected_cubicExampleGraph
    (by norm_num) isRoot_one_univAdjMatrix_cubicExampleGraph mul_cdpCharMatrix_cubicExampleGraph_one
    isRoot_two_cubicExampleDivisor hm

/-- Explicit entropy inequality `I₁ ≤ I₂ + W₂(log 2, log 1)` on `cubicExampleGraph`,
reflecting that `V_{2, 0}` combines `k₀ = 2` blocks of the `1`-CDP (`V_{1, 0}` and `V_{1, 2}`)
while `V_{2, 1}` is `k₁ = 1` block (`V_{1, 1}`). -/
theorem cdpEntropy_cubicExampleGraph_one_le_two_add_weightedMean :
    (cdpEntropy cubicExampleGraph) 1 0 0 0 1 ≤
      (cdpEntropy cubicExampleGraph) 1 0 0 0 2 +
        (cdpWeightedMean cubicExampleGraph) 1 0 0 0 2
          (fun i ↦ Real.log (if i.val = 0 then (2 : ℝ) else 1)) := by
  have hconn := connected_cubicExampleGraph
  have hlam1 := isRoot_one_univAdjMatrix_cubicExampleGraph
  have hlam2 := isRoot_two_univAdjMatrix_cubicExampleGraph
  let P := (cdpFinpartition cubicExampleGraph) 1 0 0 0 1
  let L0 := (cdpLayerFinset cubicExampleGraph) 1 0 0 0 1
    ⟨0, by rw [maxCoreDist_cubicExampleGraph_one]; omega⟩
  let L1 := (cdpLayerFinset cubicExampleGraph) 1 0 0 0 1
    ⟨1, by rw [maxCoreDist_cubicExampleGraph_one]; omega⟩
  let L2 := (cdpLayerFinset cubicExampleGraph) 1 0 0 0 1
    ⟨2, by rw [maxCoreDist_cubicExampleGraph_one]; omega⟩
  let S : Fin ((maxCoreDist cubicExampleGraph) 1 0 0 0 2 + 1) → Finset (Finset (Fin 12)) :=
    fun i ↦ if i.val = 0 then {L0, L2} else {L1}
  have hSP : ∀ i, S i ⊆ P.parts := fun i ↦ by
    have hL0 : L0 ∈ P.parts :=
      ((mem_cdpFinpartition_parts_iff cubicExampleGraph) 1 0 0 0 1 hconn hlam1 _).mpr ⟨_, rfl⟩
    have hL1 : L1 ∈ P.parts :=
      ((mem_cdpFinpartition_parts_iff cubicExampleGraph) 1 0 0 0 1 hconn hlam1 _).mpr ⟨_, rfl⟩
    have hL2 : L2 ∈ P.parts :=
      ((mem_cdpFinpartition_parts_iff cubicExampleGraph) 1 0 0 0 1 hconn hlam1 _).mpr ⟨_, rfl⟩
    dsimp only [S]
    split_ifs <;> intro p hp <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    · rcases hp with rfl | rfl <;> assumption
    · rcases hp with rfl; exact hL1
  have hSne : ∀ i, (S i).Nonempty := fun i ↦ by
    dsimp only [S]
    split_ifs <;> simp
  have hS_eq : ∀ i, (cdpLayerFinset cubicExampleGraph) 1 0 0 0 2 i = (S i).biUnion id := fun i ↦ by
    have hlt : i.val < 2 := Nat.lt_of_lt_of_eq i.isLt (by rw [maxCoreDist_cubicExampleGraph_two])
    rw [cdpLayerFinset_cubicExampleGraph_two_eq i]
    rcases (by omega : i.val = 0 ∨ i.val = 1) with hi0 | hi1
    · dsimp only [S]
      simp only [hi0, ↓reduceIte, Finset.biUnion_insert, Finset.singleton_biUnion, id_eq]
      dsimp only [L0, L2]
      rw [cdpLayerFinset_cubicExampleGraph_one_eq _, cdpLayerFinset_cubicExampleGraph_one_eq _]
      norm_num
      decide
    · dsimp only [S]
      simp only [hi1, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, Finset.singleton_biUnion, id_eq]
      dsimp only [L1]
      rw [cdpLayerFinset_cubicExampleGraph_one_eq _]
      norm_num
  have hbound := (entropy_le_cdpEntropy_add_cdpWeightedMean_of_biUnion P) cubicExampleGraph
    1 0 0 0 2 hconn hlam2 S hSP hSne hS_eq
  rw [← (cdpEntropy_eq_finpartitionEntropy cubicExampleGraph) 1 0 0 0 1 hconn hlam1] at hbound
  have hlog :
      (fun i ↦ Real.log ((S i).card : ℝ)) =
        fun i ↦ Real.log (if i.val = 0 then (2 : ℝ) else 1) := by
    ext i
    have hne : L0 ≠ L2 := by
      intro heq
      have hL0 : L0 = {0, 1, 2, 3, 4, 5} := by
        dsimp only [L0]
        rw [cdpLayerFinset_cubicExampleGraph_one_eq _]
        norm_num
      have hL2 : L2 = {9, 10, 11} := by
        dsimp only [L2]
        rw [cdpLayerFinset_cubicExampleGraph_one_eq _]
        norm_num
      rw [hL0, hL2] at heq
      revert heq; decide
    dsimp only [S]
    split_ifs with h
    · rw [Finset.card_pair hne]; norm_num
    · rw [Finset.card_singleton]; norm_num
  rwa [hlog] at hbound

end EntropyComparison


end Papers.arxiv_2012_04020
