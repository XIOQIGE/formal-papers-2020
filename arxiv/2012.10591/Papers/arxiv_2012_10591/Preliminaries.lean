module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Santana, Jonathan Mousley, David
   Brown, Leroy Beasley, "(2,3) Cordial Trees and Paths", arXiv:2012.10591v1,
   https://arxiv.org/abs/2012.10591v1. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Loop.Basic
public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries on Balanced, Quasigroup, and $(2,3)$-Cordial Graph Labelings

This module formalizes under standard Lean axioms the foundational definitions, algebraic bridges,
symmetry identities, and monochromatic-edge orientability criteria for $(2,3)$-cordial digraphs and
$(2,3)$-orientable simple graphs:

1. **Balanced labelings**: surjectivity together with fiber finiteness and pairwise
   fiber-cardinality bounds `≤ 1`, invariance under domain and codomain equivalences, automatic
   surjectivity on finite types when `Fintype.card Y ≤ Fintype.card X`, and finite cardinality
   obstructions and witnesses.
2. **Abelian group $A$-cordial graphs**: induced edge-sum labelings `inducedEdgeSum` on
   `SimpleGraph`, `IsACordial`, graph-isomorphism invariance, and a concrete witness on
   `SimpleGraph.pathGraph 4` over `ZMod 2`.
3. **Quasigroup and subset-quasigroup cordiality**: `quasigroupArcLabeling`,
   `IsQuasigroupCordial`, `subQuasigroupArcLabeling`, `IsSubQuasigroupCordial`, and the
   subtraction quasigroup `ZMod3Sub` ($\mathbb{Z}_3^-$) with binary subset `zmod3BinarySubset`.
4. **Friendly vertex labelings**: `IsFriendly` on binary vertex labelings `V → Fin 2`, automatic
   domain finiteness `IsFriendly.finite` and infinite-domain obstructions, fiber-sum identity
   `ncard_preimage_zero_add_ncard_preimage_one`, floor/ceiling characterizations, existence for
   `2 ≤ Fintype.card V`, and exact division identities `natCeil_div_two`, `natFloor_div_two`,
   `natCeil_div_three`, and `natFloor_div_three`.
5. **$(2,3)$-cordial digraphs and arc-count symmetries**: `inducedArcLabeling`, `arcOneCount`,
   `arcNegOneCount`, `arcZeroCount`, `gammaTriple`, `IsTwoThreeCordialLabeling`,
   `IsTwoThreeCordialDigraph`, equivalence with $(\mathbb{Z}_2, \mathbb{Z}_3^-)$-cordiality for
   `3 ≤ D.arcCount`, complementary vertex labelings `complLabeling`, and arc-reversal /
   complementation symmetries.
6. **$(2,3)$-orientable graphs, monochromatic edge counts, and degree parity**:
   `IsTwoThreeOrientable` (including non-orientability on infinite vertex types),
   `IsMonochromaticEdge`, `monochromaticEdgeCount`, orientation invariance of the zero-labeled arc
   count, the monochromatic-edge characterization of $(2,3)$-orientability, and evenness of
   `monochromaticEdgeCount` on odd-degree graphs with odd edge count and an odd number of
   `1`-labeled vertices.

## Main declarations

- `Papers.arxiv_2012_10591.IsBalanced`,
  `Papers.arxiv_2012_10591.IsBalanced.finite_preimage`,
  `Papers.arxiv_2012_10591.isBalanced_iff_surjective_and_forall`,
  `Papers.arxiv_2012_10591.isBalanced_iff_forall_abs_sub_le_one`,
  `Papers.arxiv_2012_10591.not_isBalanced_of_card_lt`
- `Papers.arxiv_2012_10591.inducedEdgeSum`, `Papers.arxiv_2012_10591.IsACordial`,
  `Papers.arxiv_2012_10591.isACordial_iff_of_iso`,
  `Papers.arxiv_2012_10591.isACordial_pathGraph_four_zmod2`
- `Papers.arxiv_2012_10591.quasigroupArcLabeling`,
  `Papers.arxiv_2012_10591.IsQuasigroupCordial`,
  `Papers.arxiv_2012_10591.subQuasigroupArcLabeling`,
  `Papers.arxiv_2012_10591.IsSubQuasigroupCordial`,
  `Papers.arxiv_2012_10591.ZMod3Sub`, `Papers.arxiv_2012_10591.zmod3BinarySubset`
- `Papers.arxiv_2012_10591.IsFriendly`,
  `Papers.arxiv_2012_10591.IsFriendly.finite`,
  `Papers.arxiv_2012_10591.not_isFriendly_of_infinite`,
  `Papers.arxiv_2012_10591.not_isFriendly_nat_zero_indicator`,
  `Papers.arxiv_2012_10591.ncard_preimage_zero_add_ncard_preimage_one`,
  `Papers.arxiv_2012_10591.isFriendly_iff_abs_sub_le_one`,
  `Papers.arxiv_2012_10591.IsFriendly.ncard_preimage_cases`,
  `Papers.arxiv_2012_10591.exists_isFriendly`,
  `Papers.arxiv_2012_10591.natCeil_div_two`, `Papers.arxiv_2012_10591.natFloor_div_two`,
  `Papers.arxiv_2012_10591.natCeil_div_three`, `Papers.arxiv_2012_10591.natFloor_div_three`
- `Papers.arxiv_2012_10591.inducedArcLabeling`, `Papers.arxiv_2012_10591.gammaTriple`,
  `Papers.arxiv_2012_10591.IsTwoThreeCordialLabeling`,
  `Papers.arxiv_2012_10591.IsTwoThreeCordialDigraph`,
  `Papers.arxiv_2012_10591.isSubQuasigroupCordial_zmod3Sub_iff_isTwoThreeCordialDigraph`,
  `Papers.arxiv_2012_10591.complLabeling`, `Papers.arxiv_2012_10591.gammaTriple_reverse`,
  `Papers.arxiv_2012_10591.gammaTriple_complLabeling`,
  `Papers.arxiv_2012_10591.gammaTriple_reverse_complLabeling`
- `Papers.arxiv_2012_10591.IsTwoThreeOrientable`,
  `Papers.arxiv_2012_10591.not_isTwoThreeOrientable_of_infinite`,
  `Papers.arxiv_2012_10591.monochromaticEdgeCount`,
  `Papers.arxiv_2012_10591.arcZeroCount_eq_monochromaticEdgeCount`,
  `Papers.arxiv_2012_10591.isTwoThreeOrientable_iff`,
  `Papers.arxiv_2012_10591.even_monochromaticEdgeCount_of_forall_odd_degree`

## Source correspondence

- `ConjectureResolution.tex`:
  - Section 2, Definition 2.1 (lines 124–126): `IsBalanced` and equivalence / cardinality API.
  - Section 2, Definition 2.2 (lines 128–130): `inducedEdgeSum`, `IsACordial`.
  - Section 2, Definitions 2.3–2.4 (, lines 132–140): `quasigroupArcLabeling`,
    `IsQuasigroupCordial`, `subQuasigroupArcLabeling`, `IsSubQuasigroupCordial`, `ZMod3Sub`,
    `zmod3BinarySubset`, `isSubQuasigroupCordial_zmod3Sub_iff_isTwoThreeCordialDigraph`.
  - Section 2, Definition 2.5 (lines 142–143): `IsFriendly`,
    `ncard_preimage_zero_add_ncard_preimage_one`, and finite fiber lemmas.
  - Section 2, Definitions 2.6–2.8 and Lemma 2.1 (, lines 151–163):
    `inducedArcLabeling`, `arcOneCount`, `arcNegOneCount`, `arcZeroCount`, `gammaTriple`,
    `IsTwoThreeCordialLabeling`, `IsTwoThreeCordialDigraph`, `complLabeling`,
    `gammaTriple_reverse`, `gammaTriple_complLabeling`, `gammaTriple_reverse_complLabeling`.
  - Section 2, Definitions 2.9–2.10 (lines 166–170): `IsTwoThreeOrientable`.
  - Section 3, Theorem 3.1 (, lines 387–392): `IsMonochromaticEdge`,
    `monochromaticEdgeCount`, `arcZeroCount_eq_monochromaticEdgeCount`, `isTwoThreeOrientable_iff`,
    and `even_monochromaticEdgeCount_of_forall_odd_degree`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2012_10591

/-! ### Floor and Ceiling Division Identities -/

/-- For every natural number `m`, `⌈(m : ℝ) / 2⌉₊ = (m + 1) / 2`. -/
theorem natCeil_div_two (m : ℕ) : ⌈(m : ℝ) / 2⌉₊ = (m + 1) / 2 := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hcast : ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) := by push_cast; ring
    rw [hcast, Nat.ceil_natCast]; omega
  · have hceil : ⌈((2 * k + 1 : ℕ) : ℝ) / 2⌉₊ = k + 1 := by
      rw [Nat.ceil_eq_iff (by omega)]; constructor <;> push_cast <;> linarith
    omega

/-- For every natural number `m`, `⌊(m : ℝ) / 2⌋₊ = m / 2`. -/
theorem natFloor_div_two (m : ℕ) : ⌊(m : ℝ) / 2⌋₊ = m / 2 := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · have hcast : ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) := by push_cast; ring
    rw [hcast, Nat.floor_natCast]; omega
  · have hfloor : ⌊((2 * k + 1 : ℕ) : ℝ) / 2⌋₊ = k := by
      rw [Nat.floor_eq_iff (by positivity)]; constructor <;> push_cast <;> linarith
    omega

/-- For every natural number `m`, `⌈(m : ℝ) / 3⌉₊ = (m + 2) / 3`. -/
theorem natCeil_div_three (m : ℕ) : ⌈(m : ℝ) / 3⌉₊ = (m + 2) / 3 := by
  have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  set k := m / 3
  have hm : m = 3 * k + m % 3 := (Nat.div_add_mod m 3).symm
  rcases hmod with h0 | h1 | h2
  · have hm' : m = 3 * k := by omega
    rw [hm']; have hcast : ((3 * k : ℕ) : ℝ) / 3 = (k : ℝ) := by push_cast; ring
    rw [hcast, Nat.ceil_natCast]; omega
  · have hm' : m = 3 * k + 1 := by omega
    rw [hm']
    have hceil : ⌈((3 * k + 1 : ℕ) : ℝ) / 3⌉₊ = k + 1 := by
      rw [Nat.ceil_eq_iff (by omega)]; constructor <;> push_cast <;> linarith
    omega
  · have hm' : m = 3 * k + 2 := by omega
    rw [hm']
    have hceil : ⌈((3 * k + 2 : ℕ) : ℝ) / 3⌉₊ = k + 1 := by
      rw [Nat.ceil_eq_iff (by omega)]; constructor <;> push_cast <;> linarith
    omega

/-- For every natural number `m`, `⌊(m : ℝ) / 3⌋₊ = m / 3`. -/
theorem natFloor_div_three (m : ℕ) : ⌊(m : ℝ) / 3⌋₊ = m / 3 := by
  have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  set k := m / 3
  have hm : m = 3 * k + m % 3 := (Nat.div_add_mod m 3).symm
  rcases hmod with h0 | h1 | h2
  · have hm' : m = 3 * k := by omega
    rw [hm']; have hcast : ((3 * k : ℕ) : ℝ) / 3 = (k : ℝ) := by push_cast; ring
    rw [hcast, Nat.floor_natCast]
  · have hm' : m = 3 * k + 1 := by omega
    rw [hm', Nat.floor_eq_iff (by positivity)]
    constructor <;> push_cast <;> linarith
  · have hm' : m = 3 * k + 2 := by omega
    rw [hm', Nat.floor_eq_iff (by positivity)]
    constructor <;> push_cast <;> linarith

/-! ### 1. Balanced Labelings -/

private lemma ncard_preimage_comp_equiv {X X' Y : Type*} (f : X → Y) (e : X' ≃ X) (y : Y) :
    ((f ∘ e) ⁻¹' {y}).ncard = (f ⁻¹' {y}).ncard := by
  have heq : (f ∘ e) ⁻¹' {y} = e.symm '' (f ⁻¹' {y}) := by ext x; simp
  rw [heq, Set.ncard_image_of_injective _ e.symm.injective]

private lemma ncard_preimage_equiv_comp {X Y Y' : Type*} (f : X → Y) (e : Y ≃ Y') (y' : Y') :
    ((e ∘ f) ⁻¹' {y'}).ncard = (f ⁻¹' {e.symm y'}).ncard := by
  congr 1; ext x; simp [← e.eq_symm_apply]

private lemma ncard_preimage_singleton_eq_card_filter {X Y : Type*} [Fintype X] (f : X → Y)
    (y : Y) [DecidablePred fun x ↦ f x = y] :
    (f ⁻¹' {y}).ncard = #(Finset.univ.filter fun x ↦ f x = y) := by
  rw [← Set.ncard_coe_finset]; congr 1; ext x; simp

private lemma sum_ncard_preimage_eq_card {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y) :
    ∑ y : Y, (f ⁻¹' {y}).ncard = Fintype.card X := by
  classical
  simp_rw [ncard_preimage_singleton_eq_card_filter]
  simpa using (Finset.card_eq_sum_card_fiberwise
    (f := f) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    #(s.filter p) + #(s.filter fun x ↦ ¬ p x) = #s := by
  classical
  have hdisj : Disjoint (s.filter p) (s.filter fun x ↦ ¬ p x) :=
    Finset.disjoint_filter.mpr fun _ _ hp hnp ↦ hnp hp
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

/-- A labeling `f : X → Y` is balanced if it is surjective, every fiber over its range is finite,
and the cardinalities of any two fibers over elements in its range differ by at most `1`. -/
def IsBalanced {X Y : Type*} (f : X → Y) : Prop :=
  Function.Surjective f ∧ (∀ a ∈ Set.range f, (f ⁻¹' {a}).Finite) ∧
    ∀ a ∈ Set.range f, ∀ b ∈ Set.range f,
      |((f ⁻¹' {a}).ncard : ℤ) - ((f ⁻¹' {b}).ncard : ℤ)| ≤ 1
/-- Definitional unfolding of `IsBalanced`. -/
lemma isBalanced_def {X Y : Type*} (f : X → Y) :
    IsBalanced f = (Function.Surjective f ∧ (∀ a ∈ Set.range f, (f ⁻¹' {a}).Finite) ∧
      ∀ a ∈ Set.range f, ∀ b ∈ Set.range f,
        |((f ⁻¹' {a}).ncard : ℤ) - ((f ⁻¹' {b}).ncard : ℤ)| ≤ 1) := rfl
/-- Every balanced labeling is surjective. -/
theorem IsBalanced.surjective {X Y : Type*} {f : X → Y} (hf : IsBalanced f) :
    Function.Surjective f := hf.1

/-- Every fiber of a balanced labeling is finite. -/
theorem IsBalanced.finite_preimage {X Y : Type*} {f : X → Y} (hf : IsBalanced f) (a : Y) :
    (f ⁻¹' {a}).Finite :=
  hf.2.1 a (hf.1 a)

/-- Since a balanced labeling is surjective, fiber finiteness and the fiber-difference bound hold
over all codomain elements. -/
theorem isBalanced_iff_surjective_and_forall {X Y : Type*} {f : X → Y} :
    IsBalanced f ↔ Function.Surjective f ∧ (∀ a : Y, (f ⁻¹' {a}).Finite) ∧
      ∀ a b : Y, |((f ⁻¹' {a}).ncard : ℤ) - ((f ⁻¹' {b}).ncard : ℤ)| ≤ 1 :=
  ⟨fun ⟨hsurj, hfin, hfib⟩ ↦ ⟨hsurj, fun a ↦ hfin a (hsurj a),
    fun a b ↦ hfib a (hsurj a) b (hsurj b)⟩,
    fun ⟨hsurj, hfin, hfib⟩ ↦ ⟨hsurj, fun a _ ↦ hfin a, fun a _ b _ ↦ hfib a b⟩⟩

/-- Fiber cardinalities of a balanced labeling differ by at most `1` on all pairs in `Y`. -/
theorem IsBalanced.abs_ncard_preimage_sub_le_one {X Y : Type*} {f : X → Y} (hf : IsBalanced f)
    (a b : Y) : |((f ⁻¹' {a}).ncard : ℤ) - ((f ⁻¹' {b}).ncard : ℤ)| ≤ 1 :=
  (isBalanced_iff_surjective_and_forall.mp hf).2.2 a b

/-- Precomposing a balanced labeling with an equivalence preserves balance. -/
theorem IsBalanced.comp_equiv {X X' Y : Type*} {f : X → Y} (hf : IsBalanced f) (e : X' ≃ X) :
    IsBalanced (f ∘ e) := by
  rw [isBalanced_iff_surjective_and_forall] at hf ⊢
  refine ⟨hf.1.comp e.surjective, fun a ↦ ?_, fun a b ↦ ?_⟩
  · have heq : (f ∘ e) ⁻¹' {a} = e.symm '' (f ⁻¹' {a}) := by ext x; simp
    rw [heq]; exact (hf.2.1 a).image e.symm
  · rw [ncard_preimage_comp_equiv, ncard_preimage_comp_equiv]; exact hf.2.2 a b
/-- Precomposing with an equivalence preserves and reflects `IsBalanced`. -/
@[simp] theorem isBalanced_comp_equiv_iff {X X' Y : Type*} (f : X → Y) (e : X' ≃ X) :
    IsBalanced (f ∘ e) ↔ IsBalanced f :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_equiv e.symm, fun h ↦ h.comp_equiv e⟩

/-- Postcomposing a balanced labeling with an equivalence preserves balance. -/
theorem IsBalanced.equiv_comp {X Y Y' : Type*} {f : X → Y} (hf : IsBalanced f) (e : Y ≃ Y') :
    IsBalanced (e ∘ f) := by
  rw [isBalanced_iff_surjective_and_forall] at hf ⊢
  refine ⟨e.surjective.comp hf.1, fun a ↦ ?_, fun a b ↦ ?_⟩
  · have heq : (e ∘ f) ⁻¹' {a} = f ⁻¹' {e.symm a} := by ext x; simp [← e.eq_symm_apply]
    rw [heq]; exact hf.2.1 (e.symm a)
  · rw [ncard_preimage_equiv_comp, ncard_preimage_equiv_comp]
    exact hf.2.2 (e.symm a) (e.symm b)
/-- Postcomposing with an equivalence preserves and reflects `IsBalanced`. -/
@[simp] theorem isBalanced_equiv_comp_iff {X Y Y' : Type*} (f : X → Y) (e : Y ≃ Y') :
    IsBalanced (e ∘ f) ↔ IsBalanced f :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.equiv_comp e.symm, fun h ↦ h.equiv_comp e⟩

/-- On finite types with nonempty codomain and `Fintype.card Y ≤ Fintype.card X`, pairwise fiber
differences at most `1` automatically imply surjectivity and hence `IsBalanced`. -/
theorem isBalanced_iff_forall_abs_sub_le_one {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty Y]
    (hcard : Fintype.card Y ≤ Fintype.card X) {f : X → Y} :
    IsBalanced f ↔ ∀ a b : Y, |((f ⁻¹' {a}).ncard : ℤ) - ((f ⁻¹' {b}).ncard : ℤ)| ≤ 1 := by
  rw [isBalanced_iff_surjective_and_forall]
  refine ⟨fun h ↦ h.2.2, fun hfib ↦ ⟨?_, fun _ ↦ Set.toFinite _, hfib⟩⟩
  classical
  by_contra hnsurj
  unfold Function.Surjective at hnsurj; push Not at hnsurj
  obtain ⟨y₀, hy₀⟩ := hnsurj
  have hempty : f ⁻¹' {y₀} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hy₀ x hx
  have hy₀_ncard : (f ⁻¹' {y₀}).ncard = 0 := by simp [hempty]
  have hle_one : ∀ y : Y, (f ⁻¹' {y}).ncard ≤ 1 := fun y ↦ by
    have h := hfib y y₀; rw [hy₀_ncard, abs_le] at h; omega
  have hcardY : 0 < Fintype.card Y := Fintype.card_pos
  have hsum : Fintype.card X < Fintype.card Y := calc
    Fintype.card X = ∑ y : Y, (f ⁻¹' {y}).ncard := (sum_ncard_preimage_eq_card f).symm
    _ = (f ⁻¹' {y₀}).ncard + ∑ y ∈ Finset.univ.erase y₀, (f ⁻¹' {y}).ncard := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y₀)]
    _ ≤ 0 + ∑ _y ∈ Finset.univ.erase y₀, 1 := by
          rw [hy₀_ncard]; exact Nat.add_le_add_left (Finset.sum_le_sum fun y _ ↦ hle_one y) 0
    _ = Fintype.card Y - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ y₀)]
    _ < Fintype.card Y := by omega
  omega

/-- No labeling can be balanced when the domain has strictly fewer elements than the codomain. -/
theorem not_isBalanced_of_card_lt {X Y : Type*} [Fintype X] [Fintype Y]
    (hcard : Fintype.card X < Fintype.card Y) {f : X → Y} : ¬ IsBalanced f := fun hf ↦ by
  have hle : Fintype.card Y ≤ Fintype.card X := Fintype.card_le_of_surjective f hf.surjective
  omega

/-- Concrete balanced labeling witness from `Fin 4` onto `Fin 2`. -/
theorem isBalanced_fin4_alternating : IsBalanced (![0, 1, 0, 1] : Fin 4 → Fin 2) := by
  rw [isBalanced_iff_forall_abs_sub_le_one (by decide)]
  intro a b; simp_rw [ncard_preimage_singleton_eq_card_filter]
  fin_cases a <;> fin_cases b <;> decide

/-! ### 2. Abelian Group $A$-Cordial Graphs -/

/-- The edge labeling induced by a vertex labeling `f : V → A` into an abelian group `A`, assigning
`f u + f v` to an undirected edge `s(u, v)`. -/
def inducedEdgeSum {V A : Type*} [AddCommGroup A] (G : SimpleGraph V) (f : V → A)
    (e : G.edgeSet) : A :=
  Sym2.lift ⟨fun u v ↦ f u + f v, fun u v ↦ add_comm (f u) (f v)⟩ e.1
/-- Definitional unfolding of `inducedEdgeSum`. -/
lemma inducedEdgeSum_def {V A : Type*} [AddCommGroup A] (G : SimpleGraph V) (f : V → A)
    (e : G.edgeSet) : inducedEdgeSum G f e =
      Sym2.lift ⟨fun u v ↦ f u + f v, fun u v ↦ add_comm (f u) (f v)⟩ e.1 := rfl
/-- Evaluating `inducedEdgeSum` on `⟨s(u, v), h⟩` yields `f u + f v`. -/
@[simp, grind =] theorem inducedEdgeSum_mk {V A : Type*} [AddCommGroup A] (G : SimpleGraph V)
    (f : V → A) (u v : V) (h : s(u, v) ∈ G.edgeSet) :
    inducedEdgeSum G f ⟨s(u, v), h⟩ = f u + f v := rfl

/-- A simple graph `G` is $A$-cordial for an abelian group `A` if it admits a balanced vertex
labeling `f : V → A` whose induced edge-sum labeling `inducedEdgeSum G f` is also balanced. -/
def IsACordial {V : Type*} (G : SimpleGraph V) (A : Type*) [AddCommGroup A] : Prop :=
  ∃ f : V → A, IsBalanced f ∧ IsBalanced (inducedEdgeSum G f)
/-- Definitional unfolding of `IsACordial`. -/
lemma isACordial_def {V : Type*} (G : SimpleGraph V) (A : Type*) [AddCommGroup A] :
    IsACordial G A = ∃ f : V → A, IsBalanced f ∧ IsBalanced (inducedEdgeSum G f) := rfl
/-- Unfolding equivalence for `IsACordial`. -/
@[grind =] theorem isACordial_iff {V : Type*} {G : SimpleGraph V} {A : Type*} [AddCommGroup A] :
    IsACordial G A ↔ ∃ f : V → A, IsBalanced f ∧ IsBalanced (inducedEdgeSum G f) := .rfl

private def edgeSetEquivOfIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (φ : G₁ ≃g G₂) : G₁.edgeSet ≃ G₂.edgeSet where
  toFun e := ⟨Sym2.map φ e.1, by
    rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
      exact (G₂.mem_edgeSet).mpr (φ.map_adj_iff.mpr ((G₁.mem_edgeSet).mp he))⟩
  invFun e := ⟨Sym2.map φ.symm e.1, by
    rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
      exact (G₁.mem_edgeSet).mpr (φ.symm.map_adj_iff.mpr ((G₂.mem_edgeSet).mp he))⟩
  left_inv e := by ext1; simp [Sym2.map_map]
  right_inv e := by ext1; simp [Sym2.map_map]

private theorem IsACordial.of_iso {V₁ V₂ A : Type*} [AddCommGroup A] {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) (h : IsACordial G₂ A) : IsACordial G₁ A := by
  rcases h with ⟨f, hfV, hfE⟩
  refine ⟨f ∘ φ.toEquiv, hfV.comp_equiv φ.toEquiv, ?_⟩
  have heq : inducedEdgeSum G₁ (f ∘ φ.toEquiv) = inducedEdgeSum G₂ f ∘ edgeSetEquivOfIso φ := by
    ext ⟨e, he⟩; induction e using Sym2.ind with | _ u v => rfl
  rw [heq]; exact hfE.comp_equiv (edgeSetEquivOfIso φ)

/-- Graph isomorphisms preserve and reflect $A$-cordiality. -/
theorem isACordial_iff_of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {A : Type*} [AddCommGroup A] (φ : G₁ ≃g G₂) :
    IsACordial G₁ A ↔ IsACordial G₂ A :=
  ⟨IsACordial.of_iso φ.symm, IsACordial.of_iso φ⟩

/-- The four-vertex path graph `SimpleGraph.pathGraph 4` is `(ZMod 2)`-cordial, witnessed by the
vertex labeling `![0, 1, 1, 0]`. -/
theorem isACordial_pathGraph_four_zmod2 :
    IsACordial (SimpleGraph.pathGraph 4) (ZMod 2) := by
  let f : Fin 4 → ZMod 2 := ![0, 1, 1, 0]
  refine ⟨f, ?_, ?_⟩
  · rw [isBalanced_iff_forall_abs_sub_le_one (by decide)]
    intro a b; simp_rw [ncard_preimage_singleton_eq_card_filter]
    fin_cases a <;> fin_cases b <;> decide
  · have hedge_card : Fintype.card (ZMod 2) ≤ Fintype.card (SimpleGraph.pathGraph 4).edgeSet := by
      decide
    rw [isBalanced_iff_forall_abs_sub_le_one hedge_card]
    intro a b; simp_rw [ncard_preimage_singleton_eq_card_filter]
    fin_cases a <;> fin_cases b <;> decide

/-! ### 3. Quasigroup Cordiality and Subset-Quasigroup Cordiality -/

/-- The arc labeling of a digraph `D` induced by a vertex labeling `f : V → Q` into a quasigroup
`Q`, assigning `f v * f u` (`head * tail`) to each directed arc `(u, v)`. -/
def quasigroupArcLabeling {V Q : Type*} [Quasigroup Q] (D : Digraph V) (f : V → Q)
    (e : D.arcSet) : Q := f e.1.2 * f e.1.1
/-- Definitional unfolding of `quasigroupArcLabeling`. -/
lemma quasigroupArcLabeling_def {V Q : Type*} [Quasigroup Q] (D : Digraph V) (f : V → Q)
    (e : D.arcSet) : quasigroupArcLabeling D f e = f e.1.2 * f e.1.1 := rfl
/-- Evaluating `quasigroupArcLabeling` on an arc `⟨(u, v), h⟩` yields `f v * f u`. -/
@[simp, grind =] theorem quasigroupArcLabeling_mk {V Q : Type*} [Quasigroup Q] (D : Digraph V)
    (f : V → Q) (u v : V) (h : (u, v) ∈ D.arcSet) :
    quasigroupArcLabeling D f ⟨(u, v), h⟩ = f v * f u := rfl

/-- A digraph `D` is $Q$-cordial for a quasigroup `Q` if there exists a balanced vertex labeling
`f : V → Q` whose induced arc labeling `quasigroupArcLabeling D f` is also balanced. -/
def IsQuasigroupCordial {V : Type*} (D : Digraph V) (Q : Type*) [Quasigroup Q] : Prop :=
  ∃ f : V → Q, IsBalanced f ∧ IsBalanced (quasigroupArcLabeling D f)
/-- Definitional unfolding of `IsQuasigroupCordial`. -/
lemma isQuasigroupCordial_def {V : Type*} (D : Digraph V) (Q : Type*) [Quasigroup Q] :
    IsQuasigroupCordial D Q =
      ∃ f : V → Q, IsBalanced f ∧ IsBalanced (quasigroupArcLabeling D f) := rfl
/-- Unfolding equivalence for `IsQuasigroupCordial`. -/
@[grind =] theorem isQuasigroupCordial_iff {V : Type*} {D : Digraph V} {Q : Type*}
    [Quasigroup Q] : IsQuasigroupCordial D Q ↔
      ∃ f : V → Q, IsBalanced f ∧ IsBalanced (quasigroupArcLabeling D f) := .rfl

/-- The `Q`-valued arc labeling of a digraph `D` induced by a subset-valued vertex labeling
`f : V → S` for `S : Set Q`, assigning `(f v : Q) * (f u : Q)` to each directed arc `(u, v)`. -/
def subQuasigroupArcLabeling {V Q : Type*} [Quasigroup Q] (S : Set Q) (D : Digraph V) (f : V → S)
    (e : D.arcSet) : Q := (f e.1.2 : Q) * (f e.1.1 : Q)
/-- Definitional unfolding of `subQuasigroupArcLabeling`. -/
lemma subQuasigroupArcLabeling_def {V Q : Type*} [Quasigroup Q] (S : Set Q) (D : Digraph V)
    (f : V → S) (e : D.arcSet) :
    subQuasigroupArcLabeling S D f e = (f e.1.2 : Q) * (f e.1.1 : Q) := rfl
/-- Evaluating `subQuasigroupArcLabeling` on an arc `⟨(u, v), h⟩` yields `(f v : Q) * (f u : Q)`. -/
@[simp, grind =] theorem subQuasigroupArcLabeling_mk {V Q : Type*} [Quasigroup Q] (S : Set Q)
    (D : Digraph V) (f : V → S) (u v : V) (h : (u, v) ∈ D.arcSet) :
    subQuasigroupArcLabeling S D f ⟨(u, v), h⟩ = (f v : Q) * (f u : Q) := rfl

/-- A digraph `D` is $(S, Q)$-cordial for a quasigroup `Q` and subset `S : Set Q` if there exists a
balanced vertex labeling `f : V → S` whose induced `Q`-valued arc labeling
`subQuasigroupArcLabeling S D f` is balanced. -/
def IsSubQuasigroupCordial {V Q : Type*} [Quasigroup Q] (D : Digraph V) (S : Set Q) : Prop :=
  ∃ f : V → S, IsBalanced f ∧ IsBalanced (subQuasigroupArcLabeling S D f)
/-- Definitional unfolding of `IsSubQuasigroupCordial`. -/
lemma isSubQuasigroupCordial_def {V Q : Type*} [Quasigroup Q] (D : Digraph V) (S : Set Q) :
    IsSubQuasigroupCordial D S =
      ∃ f : V → S, IsBalanced f ∧ IsBalanced (subQuasigroupArcLabeling S D f) := rfl
/-- Unfolding equivalence for `IsSubQuasigroupCordial`. -/
@[grind =] theorem isSubQuasigroupCordial_iff {V Q : Type*} [Quasigroup Q] {D : Digraph V}
    {S : Set Q} : IsSubQuasigroupCordial D S ↔
      ∃ f : V → S, IsBalanced f ∧ IsBalanced (subQuasigroupArcLabeling S D f) := .rfl

/-- The three-element subtraction quasigroup $\mathbb{Z}_3^-$ on `ZMod 3`, with binary operation
`x * y = x - y`. -/
@[ext]
structure ZMod3Sub where
  /-- Underlying residue class in `ZMod 3`. -/
  val : ZMod 3
  deriving DecidableEq

/-- Canonical equivalence between `ZMod3Sub` and `ZMod 3`. -/
def ZMod3Sub.equivZMod3 : ZMod3Sub ≃ ZMod 3 where
  toFun := ZMod3Sub.val
  invFun := ZMod3Sub.mk
  left_inv := by intro _; rfl
  right_inv := by intro _; rfl

instance instFintypeZMod3Sub : Fintype ZMod3Sub :=
  Fintype.ofEquiv (ZMod 3) ZMod3Sub.equivZMod3.symm
instance instNonemptyZMod3Sub : Nonempty ZMod3Sub := ⟨⟨0⟩⟩

/-- `ZMod3Sub` has cardinality `3`. -/
@[simp] theorem card_zmod3Sub : Fintype.card ZMod3Sub = 3 := by
  rw [Fintype.card_congr ZMod3Sub.equivZMod3, ZMod.card]

instance instMulZMod3Sub : Mul ZMod3Sub where mul x y := ⟨x.val - y.val⟩
/-- Multiplication in `ZMod3Sub` subtracts underlying `ZMod 3` residues. -/
@[simp] theorem ZMod3Sub.val_mul (x y : ZMod3Sub) : (x * y).val = x.val - y.val := rfl

/-- Quasigroup structure on `ZMod3Sub` ($\mathbb{Z}_3^-$) with `x * y = x - y`, left division
`ldiv x y = x - y`, and right division `rdiv x y = x + y`. -/
instance instQuasigroupZMod3Sub : Quasigroup ZMod3Sub where
  toMul := instMulZMod3Sub
  ldiv x y := ⟨x.val - y.val⟩
  rdiv x y := ⟨x.val + y.val⟩
  mul_ldiv_cancel x y := by ext; simp
  ldiv_mul_cancel x y := by ext; simp
  rdiv_mul_cancel x y := by ext; simp
  mul_rdiv_cancel x y := by ext; simp

/-- The binary subset `{0, 1}` inside `ZMod3Sub`, modeling $\mathbb{Z}_2 \subseteq \mathbb{Z}_3^-$.
-/
def zmod3BinarySubset : Set ZMod3Sub := {⟨0⟩, ⟨1⟩}
/-- Definitional unfolding of `zmod3BinarySubset`. -/
lemma zmod3BinarySubset_def : zmod3BinarySubset = ({⟨0⟩, ⟨1⟩} : Set ZMod3Sub) := rfl
/-- Membership characterization for `zmod3BinarySubset`. -/
@[simp] theorem mem_zmod3BinarySubset_iff {x : ZMod3Sub} :
    x ∈ zmod3BinarySubset ↔ x = ⟨0⟩ ∨ x = ⟨1⟩ := .rfl

/-! ### 4. Friendly Vertex Labelings -/

/-- A binary vertex labeling `f : V → Fin 2` is friendly if it is balanced. -/
def IsFriendly {V : Type*} (f : V → Fin 2) : Prop := IsBalanced f
/-- Definitional unfolding of `IsFriendly`. -/
lemma isFriendly_def {V : Type*} (f : V → Fin 2) : IsFriendly f = IsBalanced f := rfl
/-- Unfolding equivalence between `IsFriendly` and `IsBalanced`. -/
@[grind =] theorem isFriendly_iff_isBalanced {V : Type*} {f : V → Fin 2} :
    IsFriendly f ↔ IsBalanced f := .rfl

/-- Any vertex type admitting a friendly binary labeling is finite. -/
theorem IsFriendly.finite {V : Type*} {f : V → Fin 2} (hf : IsFriendly f) : Finite V := by
  rw [← Set.finite_univ_iff]
  have huniv : (Set.univ : Set V) = f ⁻¹' {0} ∪ f ⁻¹' {1} := by
    ext v
    simp only [Set.mem_univ, Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff, true_iff]
    generalize f v = a; fin_cases a <;> simp
  rw [huniv]
  exact (IsBalanced.finite_preimage hf 0).union (IsBalanced.finite_preimage hf 1)

/-- No binary vertex labeling on an infinite vertex type is friendly. -/
theorem not_isFriendly_of_infinite {V : Type*} [Infinite V] (f : V → Fin 2) :
    ¬ IsFriendly f := fun hf ↦ by
  have := hf.finite
  exact not_finite V

/-- Concrete infinite-fiber benchmark: the indicator of `0` on `ℕ` is not friendly. -/
theorem not_isFriendly_nat_zero_indicator :
    ¬ IsFriendly (fun n : ℕ ↦ if n = 0 then (0 : Fin 2) else 1) :=
  not_isFriendly_of_infinite _

/-- On a finite vertex type `V`, the `0`-fiber and `1`-fiber cardinalities of `f : V → Fin 2` sum
to `Fintype.card V`. -/
theorem ncard_preimage_zero_add_ncard_preimage_one {V : Type*} [Fintype V] (f : V → Fin 2) :
    (f ⁻¹' {0}).ncard + (f ⁻¹' {1}).ncard = Fintype.card V := by
  simpa [Fin.sum_univ_two] using sum_ncard_preimage_eq_card f

/-- On a finite vertex type `V` with `2 ≤ Fintype.card V`, `f : V → Fin 2` is friendly if and only
if the `0`-fiber and `1`-fiber cardinalities differ by at most `1`. -/
theorem isFriendly_iff_abs_sub_le_one {V : Type*} [Fintype V] (hV : 2 ≤ Fintype.card V)
    (f : V → Fin 2) :
    IsFriendly f ↔ |((f ⁻¹' {0}).ncard : ℤ) - ((f ⁻¹' {1}).ncard : ℤ)| ≤ 1 := by
  have hcard : Fintype.card (Fin 2) ≤ Fintype.card V := by simpa using hV
  rw [isFriendly_iff_isBalanced, isBalanced_iff_forall_abs_sub_le_one hcard]
  refine ⟨fun h ↦ h 0 1, fun h a b ↦ ?_⟩
  fin_cases a <;> fin_cases b
  · simp
  · exact h
  · rwa [abs_sub_comm]
  · simp

/-- Any finite type admitting a friendly vertex labeling has at least `2` vertices. -/
theorem IsFriendly.two_le_card {V : Type*} [Fintype V] {f : V → Fin 2} (hf : IsFriendly f) :
    2 ≤ Fintype.card V := by
  by_contra! hlt
  exact not_isBalanced_of_card_lt (by simpa using hlt) hf

/-- On a finite vertex type of even cardinality `2 * k`, any friendly labeling assigns `0` to
exactly `k` vertices and `1` to exactly `k` vertices. -/
theorem IsFriendly.ncard_preimage_eq_of_even {V : Type*} [Fintype V] {f : V → Fin 2}
    (hf : IsFriendly f) {k : ℕ} (hcard : Fintype.card V = 2 * k) :
    (f ⁻¹' {0}).ncard = k ∧ (f ⁻¹' {1}).ncard = k := by
  have hsum := ncard_preimage_zero_add_ncard_preimage_one f
  have hdiff := (isFriendly_iff_abs_sub_le_one hf.two_le_card f).mp hf
  rw [abs_le] at hdiff; omega

/-- Under any friendly vertex labeling of a finite type `V`, the fiber cardinalities of `0` and `1`
are `{⌈|V| / 2⌉₊, ⌊|V| / 2⌋₊}` in one of the two orders. -/
theorem IsFriendly.ncard_preimage_cases {V : Type*} [Fintype V] {f : V → Fin 2}
    (hf : IsFriendly f) :
    ((f ⁻¹' {0}).ncard = ⌈(Fintype.card V : ℝ) / 2⌉₊ ∧
        (f ⁻¹' {1}).ncard = ⌊(Fintype.card V : ℝ) / 2⌋₊) ∨
      ((f ⁻¹' {0}).ncard = ⌊(Fintype.card V : ℝ) / 2⌋₊ ∧
        (f ⁻¹' {1}).ncard = ⌈(Fintype.card V : ℝ) / 2⌉₊) := by
  rw [natCeil_div_two, natFloor_div_two]
  have hsum := ncard_preimage_zero_add_ncard_preimage_one f
  have hdiff := (isFriendly_iff_abs_sub_le_one hf.two_le_card f).mp hf
  rw [abs_le] at hdiff; omega

/-- Every finite type with at least `2` vertices admits a friendly vertex labeling. -/
theorem exists_isFriendly {V : Type*} [Fintype V] (hV : 2 ≤ Fintype.card V) :
    ∃ f : V → Fin 2, IsFriendly f := by
  classical
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (Nat.div_le_self (Fintype.card V) 2)
  let f : V → Fin 2 := fun v ↦ if v ∈ S then 1 else 0
  refine ⟨f, (isFriendly_iff_abs_sub_le_one hV f).mpr ?_⟩
  have h1 : (f ⁻¹' {1}).ncard = Fintype.card V / 2 := by
    rw [ncard_preimage_singleton_eq_card_filter]
    have hfilter : (Finset.univ.filter fun v ↦ f v = 1) = S := by ext v; simp [f]
    rw [hfilter, hScard]
  have hsum := ncard_preimage_zero_add_ncard_preimage_one f
  rw [abs_le]; omega

/-! ### 5. $(2,3)$-Cordial Digraphs, $\Gamma_{f,g}(D)$, and Complementary Labelings -/

/-- The signed arc labeling `g : D.arcSet → ℤ` induced by a binary vertex labeling `f : V → Fin 2`,
assigning `(f v : ℤ) - (f u : ℤ)` to each directed arc `(u, v)`. -/
def inducedArcLabeling {V : Type*} (D : Digraph V) (f : V → Fin 2) (e : D.arcSet) : ℤ :=
  (f e.1.2 : ℤ) - (f e.1.1 : ℤ)
/-- Definitional unfolding of `inducedArcLabeling`. -/
lemma inducedArcLabeling_def {V : Type*} (D : Digraph V) (f : V → Fin 2) (e : D.arcSet) :
    inducedArcLabeling D f e = (f e.1.2 : ℤ) - (f e.1.1 : ℤ) := rfl
/-- Evaluating `inducedArcLabeling` on an arc `⟨(u, v), h⟩` yields `(f v : ℤ) - (f u : ℤ)`. -/
@[simp, grind =] theorem inducedArcLabeling_mk {V : Type*} (D : Digraph V) (f : V → Fin 2)
    (u v : V) (h : (u, v) ∈ D.arcSet) :
    inducedArcLabeling D f ⟨(u, v), h⟩ = (f v : ℤ) - (f u : ℤ) := rfl

/-- Every arc label under `inducedArcLabeling` lies in `{-1, 0, 1}`. -/
theorem inducedArcLabeling_mem_three {V : Type*} (D : Digraph V) (f : V → Fin 2) (e : D.arcSet) :
    inducedArcLabeling D f e ∈ ({-1, 0, 1} : Set ℤ) := by
  have h1 := (f e.1.1).isLt; have h2 := (f e.1.2).isLt
  simp only [inducedArcLabeling_def, Set.mem_insert_iff, Set.mem_singleton_iff]; omega

private lemma inducedArcLabeling_eq_one_iff {V : Type*} {D : Digraph V} {f : V → Fin 2}
    {e : D.arcSet} : inducedArcLabeling D f e = 1 ↔ f e.1.1 = 0 ∧ f e.1.2 = 1 := by
  have h1 := (f e.1.1).isLt; have h2 := (f e.1.2).isLt
  simp only [inducedArcLabeling_def, Fin.ext_iff, Fin.val_zero, Fin.val_one]; omega

private lemma inducedArcLabeling_eq_zero_iff {V : Type*} {D : Digraph V} {f : V → Fin 2}
    {e : D.arcSet} : inducedArcLabeling D f e = 0 ↔ f e.1.1 = f e.1.2 := by
  simp only [inducedArcLabeling_def, sub_eq_zero, Nat.cast_inj, Fin.ext_iff]; exact eq_comm

/-- Number of arcs $\alpha = |g^{-1}(1)|$ on a finite vertex type `V` receiving label `1` under
`inducedArcLabeling D f`. -/
noncomputable def arcOneCount {V : Type*} [Finite V] (D : Digraph V) (f : V → Fin 2) : ℕ :=
  (Set.toFinite (inducedArcLabeling D f ⁻¹' {1})).toFinset.card
/-- Number of arcs $\beta = |g^{-1}(-1)|$ on a finite vertex type `V` receiving label `-1` under
`inducedArcLabeling D f`. -/
noncomputable def arcNegOneCount {V : Type*} [Finite V] (D : Digraph V) (f : V → Fin 2) : ℕ :=
  (Set.toFinite (inducedArcLabeling D f ⁻¹' {-1})).toFinset.card
/-- Number of arcs $\gamma = |g^{-1}(0)|$ on a finite vertex type `V` receiving label `0` under
`inducedArcLabeling D f`. -/
noncomputable def arcZeroCount {V : Type*} [Finite V] (D : Digraph V) (f : V → Fin 2) : ℕ :=
  (Set.toFinite (inducedArcLabeling D f ⁻¹' {0})).toFinset.card

/-- Evaluation of `arcOneCount` as the `Set.ncard` of the `1`-arc fiber. -/
lemma arcOneCount_def {V : Type*} [Finite V] (D : Digraph V) (f : V → Fin 2) :
    arcOneCount D f = (inducedArcLabeling D f ⁻¹' {1}).ncard :=
  (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm
/-- Evaluation of `arcNegOneCount` as the `Set.ncard` of the `(-1)`-arc fiber. -/
lemma arcNegOneCount_def {V : Type*} [Finite V] (D : Digraph V) (f : V → Fin 2) :
    arcNegOneCount D f = (inducedArcLabeling D f ⁻¹' {-1}).ncard :=
  (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm
/-- Evaluation of `arcZeroCount` as the `Set.ncard` of the `0`-arc fiber. -/
lemma arcZeroCount_def {V : Type*} [Finite V] (D : Digraph V) (f : V → Fin 2) :
    arcZeroCount D f = (inducedArcLabeling D f ⁻¹' {0}).ncard :=
  (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm

/-- The real triple $\Gamma_{f,g}(D) = (\alpha, \beta, \gamma)$ of arc label counts `(1, -1, 0)` on
a finite vertex type `V`. -/
noncomputable def gammaTriple {V : Type*} [Finite V] (D : Digraph V) (f : V → Fin 2) :
    ℝ × ℝ × ℝ :=
  ((arcOneCount D f : ℝ), (arcNegOneCount D f : ℝ), (arcZeroCount D f : ℝ))
/-- Definitional unfolding of `gammaTriple`. -/
lemma gammaTriple_def {V : Type*} [Finite V] (D : Digraph V) (f : V → Fin 2) :
    gammaTriple D f =
      ((arcOneCount D f : ℝ), (arcNegOneCount D f : ℝ), (arcZeroCount D f : ℝ)) := rfl

private lemma arcLabelCount_eq_card_filter {V : Type*} [Fintype V] (D : Digraph V)
    [DecidableRel D.Adj] (f : V → Fin 2) (k : ℤ) :
    (inducedArcLabeling D f ⁻¹' {k}).ncard =
      #((Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2).filter
        fun p ↦ (f p.2 : ℤ) - (f p.1 : ℤ) = k) := by
  classical
  rw [ncard_preimage_singleton_eq_card_filter]
  refine Finset.card_bij (fun e _ ↦ e.1)
    (fun e he ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact ⟨e.2, he⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨⟨p, hp.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2⟩, rfl⟩)

private lemma arcFilter_partition {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (f : V → Fin 2) :
    let A := Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2
    let A₁ := A.filter fun p ↦ (f p.2 : ℤ) - (f p.1 : ℤ) = 1
    let A₂ := A.filter fun p ↦ (f p.2 : ℤ) - (f p.1 : ℤ) = -1
    let A₀ := A.filter fun p ↦ (f p.2 : ℤ) - (f p.1 : ℤ) = 0
    Disjoint A₁ A₂ ∧ Disjoint (A₁ ∪ A₂) A₀ ∧ A = (A₁ ∪ A₂) ∪ A₀ := by
  intro A A₁ A₂ A₀
  refine ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega,
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_filter.mpr fun _ _ h1 h0 ↦ by omega,
        Finset.disjoint_filter.mpr fun _ _ h2 h0 ↦ by omega⟩, ?_⟩
  ext p; simp only [A₁, A₂, A₀, Finset.mem_union, Finset.mem_filter]
  refine ⟨fun hp ↦ ?_, by rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp⟩
  have h1 := (f p.1).isLt; have h2 := (f p.2).isLt
  have hval : (f p.2 : ℤ) - (f p.1 : ℤ) = 1 ∨
      (f p.2 : ℤ) - (f p.1 : ℤ) = -1 ∨ (f p.2 : ℤ) - (f p.1 : ℤ) = 0 := by omega
  rcases hval with h | h | h
  · exact .inl (.inl ⟨hp, h⟩)
  · exact .inl (.inr ⟨hp, h⟩)
  · exact .inr ⟨hp, h⟩

/-- On a finite vertex type, the counts of arcs labeled `1`, `-1`, and `0` sum to `D.arcCount`. -/
theorem arcOneCount_add_arcNegOneCount_add_arcZeroCount {V : Type*} [Fintype V] (D : Digraph V)
    (f : V → Fin 2) :
    arcOneCount D f + arcNegOneCount D f + arcZeroCount D f = D.arcCount := by
  classical
  rw [arcOneCount_def, arcNegOneCount_def, arcZeroCount_def,
    arcLabelCount_eq_card_filter, arcLabelCount_eq_card_filter, arcLabelCount_eq_card_filter,
    Digraph.arcCount_eq_card_filter]
  obtain ⟨hd12, hd120, hunion⟩ := arcFilter_partition D f
  rw [← Finset.card_union_of_disjoint hd12, ← Finset.card_union_of_disjoint hd120, ← hunion]

/-- The signed difference `arcOneCount D f - arcNegOneCount D f` equals the sum of `(f v - f u)`
over all directed arcs `(u, v)` of `D`. -/
theorem arcOneCount_sub_arcNegOneCount_eq_sum {V : Type*} [Fintype V] (D : Digraph V)
    [DecidableRel D.Adj] (f : V → Fin 2) :
    (arcOneCount D f : ℤ) - (arcNegOneCount D f : ℤ) =
      ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ D.Adj p.1 p.2), ((f p.2 : ℤ) - (f p.1 : ℤ)) := by
  classical
  rw [arcOneCount_def, arcNegOneCount_def, arcLabelCount_eq_card_filter,
    arcLabelCount_eq_card_filter]
  obtain ⟨hd12, hd120, hunion⟩ := arcFilter_partition D f
  conv_rhs => rw [hunion]
  rw [Finset.sum_union hd120, Finset.sum_union hd12]
  have hs (k : ℤ) :
      ∑ p ∈ (Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2).filter
          (fun p ↦ (f p.2 : ℤ) - (f p.1 : ℤ) = k), ((f p.2 : ℤ) - (f p.1 : ℤ)) =
        (#((Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2).filter
          fun p ↦ (f p.2 : ℤ) - (f p.1 : ℤ) = k) : ℤ) * k := by
    calc
      _ = ∑ _p ∈ _, k := Finset.sum_congr rfl fun _ hp ↦ (Finset.mem_filter.mp hp).2
      _ = _ := by simp
  rw [hs 1, hs (-1), hs 0]; ring

/-- A binary vertex labeling `f : V → Fin 2` of a digraph `D` is a $(2,3)$-cordial labeling if `f`
is friendly and the arc fiber cardinalities for labels in `{-1, 0, 1}` pairwise differ by at most
`1`. -/
def IsTwoThreeCordialLabeling {V : Type*} (D : Digraph V) (f : V → Fin 2) : Prop :=
  IsFriendly f ∧
    ∀ i ∈ ({-1, 0, 1} : Set ℤ), ∀ j ∈ ({-1, 0, 1} : Set ℤ),
      -1 ≤ ((inducedArcLabeling D f ⁻¹' {i}).ncard : ℤ) -
          ((inducedArcLabeling D f ⁻¹' {j}).ncard : ℤ) ∧
        ((inducedArcLabeling D f ⁻¹' {i}).ncard : ℤ) -
          ((inducedArcLabeling D f ⁻¹' {j}).ncard : ℤ) ≤ 1
/-- Definitional unfolding of `IsTwoThreeCordialLabeling`. -/
lemma isTwoThreeCordialLabeling_def {V : Type*} (D : Digraph V) (f : V → Fin 2) :
    IsTwoThreeCordialLabeling D f = (IsFriendly f ∧
      ∀ i ∈ ({-1, 0, 1} : Set ℤ), ∀ j ∈ ({-1, 0, 1} : Set ℤ),
        -1 ≤ ((inducedArcLabeling D f ⁻¹' {i}).ncard : ℤ) -
            ((inducedArcLabeling D f ⁻¹' {j}).ncard : ℤ) ∧
          ((inducedArcLabeling D f ⁻¹' {i}).ncard : ℤ) -
            ((inducedArcLabeling D f ⁻¹' {j}).ncard : ℤ) ≤ 1) := rfl

/-- On a finite vertex type `V`, characterization of `IsTwoThreeCordialLabeling` in terms of
`arcOneCount`, `arcNegOneCount`, and `arcZeroCount`. -/
theorem isTwoThreeCordialLabeling_iff_counts {V : Type*} [Finite V] {D : Digraph V}
    {f : V → Fin 2} :
    IsTwoThreeCordialLabeling D f ↔
      IsFriendly f ∧
        |(arcOneCount D f : ℤ) - (arcNegOneCount D f : ℤ)| ≤ 1 ∧
        |(arcOneCount D f : ℤ) - (arcZeroCount D f : ℤ)| ≤ 1 ∧
        |(arcNegOneCount D f : ℤ) - (arcZeroCount D f : ℤ)| ≤ 1 := by
  rw [isTwoThreeCordialLabeling_def]
  refine and_congr_right fun _ ↦ ?_
  simp only [arcOneCount_def, arcNegOneCount_def, arcZeroCount_def, abs_le]
  refine ⟨fun h ↦ ⟨h 1 (by simp) (-1) (by simp), h 1 (by simp) 0 (by simp),
    h (-1) (by simp) 0 (by simp)⟩, ?_⟩
  rintro ⟨h12, h10, h20⟩ i hi j hj
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> omega

/-- When `D.arcCount = 3 * k`, any $(2,3)$-cordial labeling of `D` has exactly `k` arcs of each
label `1`, `-1`, and `0`. -/
theorem IsTwoThreeCordialLabeling.counts_eq_of_arcCount_eq_three_mul {V : Type*} [Fintype V]
    {D : Digraph V} {f : V → Fin 2} (hf : IsTwoThreeCordialLabeling D f) {k : ℕ}
    (harc : D.arcCount = 3 * k) :
    arcOneCount D f = k ∧ arcNegOneCount D f = k ∧ arcZeroCount D f = k := by
  have hsum := arcOneCount_add_arcNegOneCount_add_arcZeroCount D f
  obtain ⟨_, h12, h10, h20⟩ := isTwoThreeCordialLabeling_iff_counts.mp hf
  rw [abs_le] at h12 h10 h20; omega

/-- A digraph `D` is $(2,3)$-cordial if it admits a $(2,3)$-cordial vertex labeling. -/
def IsTwoThreeCordialDigraph {V : Type*} (D : Digraph V) : Prop :=
  ∃ f : V → Fin 2, IsTwoThreeCordialLabeling D f
/-- Definitional unfolding of `IsTwoThreeCordialDigraph`. -/
lemma isTwoThreeCordialDigraph_def {V : Type*} (D : Digraph V) :
    IsTwoThreeCordialDigraph D = ∃ f : V → Fin 2, IsTwoThreeCordialLabeling D f := rfl
/-- Unfolding equivalence for `IsTwoThreeCordialDigraph`. -/
@[grind =] theorem isTwoThreeCordialDigraph_iff {V : Type*} {D : Digraph V} :
    IsTwoThreeCordialDigraph D ↔ ∃ f : V → Fin 2, IsTwoThreeCordialLabeling D f := .rfl

private def fin2EquivZMod3BinarySubset : Fin 2 ≃ zmod3BinarySubset where
  toFun i := if i = 0 then ⟨⟨0⟩, by simp⟩ else ⟨⟨1⟩, by simp⟩
  invFun x := if x.1 = ⟨0⟩ then 0 else 1
  left_inv i := by fin_cases i <;> decide
  right_inv := by
    rintro ⟨⟨x⟩, hx⟩
    rw [mem_zmod3BinarySubset_iff] at hx
    rcases hx with hx | hx
    · cases hx; rfl
    · cases hx; rfl

private lemma coe_fin2EquivZMod3BinarySubset_zero :
    (fin2EquivZMod3BinarySubset 0 : ZMod3Sub) = ⟨0⟩ := rfl
private lemma coe_fin2EquivZMod3BinarySubset_one :
    (fin2EquivZMod3BinarySubset 1 : ZMod3Sub) = ⟨1⟩ := rfl

private lemma zmod3Sub_cases (z : ZMod3Sub) : z = ⟨0⟩ ∨ z = ⟨1⟩ ∨ z = ⟨2⟩ := by
  rcases z with ⟨x⟩; fin_cases x
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

/-- For a finite digraph `D` with at least `3` arcs, $(\mathbb{Z}_2, \mathbb{Z}_3^-)$-cordiality
coincides with $(2,3)$-cordiality. -/
theorem isSubQuasigroupCordial_zmod3Sub_iff_isTwoThreeCordialDigraph {V : Type*} [Fintype V]
    {D : Digraph V} (hA : 3 ≤ D.arcCount) :
    IsSubQuasigroupCordial D zmod3BinarySubset ↔ IsTwoThreeCordialDigraph D := by
  classical
  have harc_card : Fintype.card ZMod3Sub ≤ Fintype.card D.arcSet := by
    rw [card_zmod3Sub, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← Digraph.arcCount_def]
    exact hA
  have fiber_eq (f : V → Fin 2) :
      let f' : V → zmod3BinarySubset := fin2EquivZMod3BinarySubset ∘ f
      (subQuasigroupArcLabeling zmod3BinarySubset D f' ⁻¹' {⟨0⟩}).ncard = arcZeroCount D f ∧
      (subQuasigroupArcLabeling zmod3BinarySubset D f' ⁻¹' {⟨1⟩}).ncard = arcOneCount D f ∧
      (subQuasigroupArcLabeling zmod3BinarySubset D f' ⁻¹' {⟨2⟩}).ncard = arcNegOneCount D f := by
    intro f'
    rw [arcZeroCount_def, arcOneCount_def, arcNegOneCount_def]
    have hpair (z : ZMod3Sub) (k : ℤ)
        (hzk : ∀ a b : Fin 2,
          (fin2EquivZMod3BinarySubset b : ZMod3Sub) * (fin2EquivZMod3BinarySubset a : ZMod3Sub) = z
            ↔ (b : ℤ) - (a : ℤ) = k) :
        (subQuasigroupArcLabeling zmod3BinarySubset D f' ⁻¹' {z}).ncard =
          (inducedArcLabeling D f ⁻¹' {k}).ncard := by
      congr 1; ext ⟨⟨u, v⟩, _⟩; exact hzk (f u) (f v)
    refine ⟨hpair ⟨0⟩ 0 ?_, hpair ⟨1⟩ 1 ?_, hpair ⟨2⟩ (-1) ?_⟩ <;>
      (intro a b; fin_cases a <;> fin_cases b <;>
        simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, coe_fin2EquivZMod3BinarySubset_zero,
          coe_fin2EquivZMod3BinarySubset_one, ZMod3Sub.ext_iff, ZMod3Sub.val_mul] <;> decide)
  constructor
  · rintro ⟨f', hf'V, hf'A⟩
    let f : V → Fin 2 := fin2EquivZMod3BinarySubset.symm ∘ f'
    have hf' : fin2EquivZMod3BinarySubset ∘ f = f' :=
      funext fun v ↦ fin2EquivZMod3BinarySubset.apply_symm_apply (f' v)
    obtain ⟨hc0, hc1, hc2⟩ := fiber_eq f
    rw [hf'] at hc0 hc1 hc2
    have hfib := (isBalanced_iff_forall_abs_sub_le_one harc_card).mp hf'A
    refine ⟨f, isTwoThreeCordialLabeling_iff_counts.mpr ⟨hf'V.equiv_comp _, ?_, ?_, ?_⟩⟩
    · simpa [hc1, hc2] using hfib ⟨1⟩ ⟨2⟩
    · simpa [hc1, hc0] using hfib ⟨1⟩ ⟨0⟩
    · simpa [hc2, hc0] using hfib ⟨2⟩ ⟨0⟩
  · rintro ⟨f, hf⟩
    obtain ⟨hfV, h12, h10, h20⟩ := isTwoThreeCordialLabeling_iff_counts.mp hf
    obtain ⟨hc0, hc1, hc2⟩ := fiber_eq f
    refine ⟨fin2EquivZMod3BinarySubset ∘ f, hfV.equiv_comp fin2EquivZMod3BinarySubset,
      (isBalanced_iff_forall_abs_sub_le_one harc_card).mpr fun a b ↦ ?_⟩
    rcases zmod3Sub_cases a with rfl | rfl | rfl <;>
      rcases zmod3Sub_cases b with rfl | rfl | rfl <;>
      simp only [sub_self, abs_zero, zero_le_one, hc0, hc1, hc2]
    exacts [abs_sub_comm (arcOneCount D f : ℤ) _ ▸ h10,
      abs_sub_comm (arcNegOneCount D f : ℤ) _ ▸ h20, h10, h12, h20,
      abs_sub_comm (arcOneCount D f : ℤ) _ ▸ h12]

/-- Complementary binary vertex labeling $\overline{f}(v) = 1 - f(v)$, swapping `0` and `1`. -/
def complLabeling {V : Type*} (f : V → Fin 2) : V → Fin 2 := fun v ↦ 1 - f v
/-- Definitional unfolding of `complLabeling`. -/
lemma complLabeling_def {V : Type*} (f : V → Fin 2) : complLabeling f = fun v ↦ 1 - f v := rfl
/-- Pointwise evaluation of `complLabeling`. -/
theorem complLabeling_apply {V : Type*} (f : V → Fin 2) (v : V) :
    complLabeling f v = 1 - f v := rfl

/-- `complLabeling f v = 0` holds if and only if `f v = 1`. -/
@[simp] theorem complLabeling_eq_zero_iff {V : Type*} {f : V → Fin 2} {v : V} :
    complLabeling f v = 0 ↔ f v = 1 := by
  rw [complLabeling_apply]; generalize f v = a; fin_cases a <;> decide
/-- `complLabeling f v = 1` holds if and only if `f v = 0`. -/
@[simp] theorem complLabeling_eq_one_iff {V : Type*} {f : V → Fin 2} {v : V} :
    complLabeling f v = 1 ↔ f v = 0 := by
  rw [complLabeling_apply]; generalize f v = a; fin_cases a <;> decide
/-- Complementary labeling is an involution. -/
@[simp] theorem complLabeling_complLabeling {V : Type*} (f : V → Fin 2) :
    complLabeling (complLabeling f) = f := by
  ext v; rw [complLabeling_apply, complLabeling_apply]; generalize f v = a; fin_cases a <;> decide
/-- Casting `complLabeling f v` to `ℤ` yields `1 - (f v : ℤ)`. -/
@[simp] theorem coe_complLabeling_int {V : Type*} (f : V → Fin 2) (v : V) :
    (complLabeling f v : ℤ) = 1 - (f v : ℤ) := by
  rw [complLabeling_apply]; generalize f v = a; fin_cases a <;> decide

/-- Complementary labeling preserves and reflects friendliness. -/
@[simp] theorem isFriendly_complLabeling_iff {V : Type*} {f : V → Fin 2} :
    IsFriendly (complLabeling f) ↔ IsFriendly f := by
  have heq : complLabeling f = Equiv.swap (0 : Fin 2) 1 ∘ f := by
    ext v; rw [complLabeling_apply, Function.comp_apply]
    generalize f v = a; fin_cases a <;> decide
  rw [isFriendly_iff_isBalanced, isFriendly_iff_isBalanced, heq, isBalanced_equiv_comp_iff]

/-- Complementing the vertex labeling negates every induced arc label. -/
@[simp] theorem inducedArcLabeling_complLabeling {V : Type*} (D : Digraph V) (f : V → Fin 2)
    (e : D.arcSet) :
    inducedArcLabeling D (complLabeling f) e = -inducedArcLabeling D f e := by
  simp only [inducedArcLabeling_def, coe_complLabeling_int]; ring

private def arcSetReverseEquiv {V : Type*} (D : Digraph V) : D.reverse.arcSet ≃ D.arcSet where
  toFun e := ⟨e.1.swap, e.2⟩
  invFun e := ⟨e.1.swap, e.2⟩
  left_inv := by intro _; rfl
  right_inv := by intro _; rfl

private lemma ncard_arc_reverse_fiber {V : Type*} (D : Digraph V) (f : V → Fin 2) (k : ℤ) :
    (inducedArcLabeling D.reverse f ⁻¹' {k}).ncard =
      (inducedArcLabeling D f ⁻¹' {-k}).ncard := by
  have heq : inducedArcLabeling D.reverse f ⁻¹' {k} =
      (arcSetReverseEquiv D).symm '' (inducedArcLabeling D f ⁻¹' {-k}) := by
    ext e
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image, arcSetReverseEquiv,
      Equiv.coe_fn_symm_mk, Subtype.exists]
    refine ⟨fun hk ↦ ⟨e.1.swap, e.2, ?_, rfl⟩, fun ⟨p, hp, hpk, he⟩ ↦ ?_⟩
    · simp only [inducedArcLabeling_def, Prod.fst_swap, Prod.snd_swap] at hk ⊢; omega
    · rw [← he]; simp only [inducedArcLabeling_def, Prod.fst_swap, Prod.snd_swap] at hpk ⊢; omega
  rw [heq, Set.ncard_image_of_injective _ (arcSetReverseEquiv D).symm.injective]

/-- Reversing all arcs of `D` turns `1`-arcs into `(-1)`-arcs, so `arcOneCount D.reverse f` equals
`arcNegOneCount D f`. -/
@[simp] theorem arcOneCount_reverse {V : Type*} [Finite V] (D : Digraph V) (f : V → Fin 2) :
    arcOneCount D.reverse f = arcNegOneCount D f := by
  rw [arcOneCount_def, arcNegOneCount_def]; exact ncard_arc_reverse_fiber D f 1
/-- Reversing all arcs of `D` turns `(-1)`-arcs into `1`-arcs, so `arcNegOneCount D.reverse f`
equals `arcOneCount D f`. -/
@[simp] theorem arcNegOneCount_reverse {V : Type*} [Finite V] (D : Digraph V) (f : V → Fin 2) :
    arcNegOneCount D.reverse f = arcOneCount D f := by
  rw [arcNegOneCount_def, arcOneCount_def]; simpa using ncard_arc_reverse_fiber D f (-1)
/-- Reversing all arcs of `D` preserves the count of `0`-labeled arcs. -/
@[simp] theorem arcZeroCount_reverse {V : Type*} [Finite V] (D : Digraph V) (f : V → Fin 2) :
    arcZeroCount D.reverse f = arcZeroCount D f := by
  rw [arcZeroCount_def, arcZeroCount_def]; simpa using ncard_arc_reverse_fiber D f 0
/-- Reversing all arcs of `D` swaps the first two coordinates of `gammaTriple D f`. -/
theorem gammaTriple_reverse {V : Type*} [Finite V] (D : Digraph V) (f : V → Fin 2) :
    gammaTriple D.reverse f =
      ((gammaTriple D f).2.1, (gammaTriple D f).1, (gammaTriple D f).2.2) := by
  simp [gammaTriple_def]

/-- Complementing the vertex labeling swaps `arcOneCount` with `arcNegOneCount`. -/
@[simp] theorem arcOneCount_complLabeling {V : Type*} [Finite V] (D : Digraph V) (f : V → Fin 2) :
    arcOneCount D (complLabeling f) = arcNegOneCount D f := by
  rw [arcOneCount_def, arcNegOneCount_def]; congr 1; ext e
  simp only [Set.mem_preimage, Set.mem_singleton_iff, inducedArcLabeling_complLabeling]; omega
/-- Complementing the vertex labeling swaps `arcNegOneCount` with `arcOneCount`. -/
@[simp] theorem arcNegOneCount_complLabeling {V : Type*} [Finite V] (D : Digraph V)
    (f : V → Fin 2) :
    arcNegOneCount D (complLabeling f) = arcOneCount D f := by
  rw [arcNegOneCount_def, arcOneCount_def]; congr 1; ext e
  simp only [Set.mem_preimage, Set.mem_singleton_iff, inducedArcLabeling_complLabeling]; omega
/-- Complementing the vertex labeling preserves `arcZeroCount`. -/
@[simp] theorem arcZeroCount_complLabeling {V : Type*} [Finite V] (D : Digraph V) (f : V → Fin 2) :
    arcZeroCount D (complLabeling f) = arcZeroCount D f := by
  rw [arcZeroCount_def, arcZeroCount_def]; congr 1; ext e; simp [inducedArcLabeling_complLabeling]
/-- Complementing the vertex labeling swaps the first two coordinates of `gammaTriple D f`. -/
theorem gammaTriple_complLabeling {V : Type*} [Finite V] (D : Digraph V) (f : V → Fin 2) :
    gammaTriple D (complLabeling f) =
      ((gammaTriple D f).2.1, (gammaTriple D f).1, (gammaTriple D f).2.2) := by
  simp [gammaTriple_def]
/-- Simultaneously reversing all arcs and complementing the vertex labeling leaves `gammaTriple`
unchanged. -/
theorem gammaTriple_reverse_complLabeling {V : Type*} [Finite V] (D : Digraph V) (f : V → Fin 2) :
    gammaTriple D.reverse (complLabeling f) = gammaTriple D f := by
  simp [gammaTriple_def]

/-- Reversing all arcs preserves and reflects `IsTwoThreeCordialLabeling`. -/
@[simp] theorem isTwoThreeCordialLabeling_reverse_iff {V : Type*} {D : Digraph V}
    {f : V → Fin 2} :
    IsTwoThreeCordialLabeling D.reverse f ↔ IsTwoThreeCordialLabeling D f := by
  by_cases hfin : Finite V
  · simp only [isTwoThreeCordialLabeling_iff_counts, arcOneCount_reverse, arcNegOneCount_reverse,
      arcZeroCount_reverse, abs_sub_comm]
    tauto
  · exact iff_of_false (fun h ↦ hfin h.1.finite) (fun h ↦ hfin h.1.finite)

/-- Complementing the vertex labeling preserves and reflects `IsTwoThreeCordialLabeling`. -/
@[simp] theorem isTwoThreeCordialLabeling_complLabeling_iff {V : Type*} {D : Digraph V}
    {f : V → Fin 2} :
    IsTwoThreeCordialLabeling D (complLabeling f) ↔ IsTwoThreeCordialLabeling D f := by
  by_cases hfin : Finite V
  · simp only [isTwoThreeCordialLabeling_iff_counts, isFriendly_complLabeling_iff,
      arcOneCount_complLabeling, arcNegOneCount_complLabeling, arcZeroCount_complLabeling,
      abs_sub_comm]
    tauto
  · exact iff_of_false (fun h ↦ hfin (isFriendly_complLabeling_iff.mp h.1).finite)
      (fun h ↦ hfin h.1.finite)

/-- Reversing all arcs preserves and reflects `IsTwoThreeCordialDigraph`. -/
@[simp] theorem isTwoThreeCordialDigraph_reverse_iff {V : Type*} {D : Digraph V} :
    IsTwoThreeCordialDigraph D.reverse ↔ IsTwoThreeCordialDigraph D := by
  simp [isTwoThreeCordialDigraph_iff]

private def arcSetEquivOfIso {V₁ V₂ : Type*} {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (φ : D₁.Iso D₂) : D₁.arcSet ≃ D₂.arcSet where
  toFun e := ⟨(φ e.1.1, φ e.1.2), φ.map_rel_iff.mpr e.2⟩
  invFun e := ⟨(φ.symm e.1.1, φ.symm e.1.2), φ.symm.map_rel_iff.mpr e.2⟩
  left_inv e := by ext <;> simp
  right_inv e := by ext <;> simp

private theorem IsTwoThreeCordialDigraph.of_iso {V₁ V₂ : Type*} {D₁ : Digraph V₁}
    {D₂ : Digraph V₂} (φ : D₁.Iso D₂) (h : IsTwoThreeCordialDigraph D₂) :
    IsTwoThreeCordialDigraph D₁ := by
  rcases h with ⟨f, hf⟩
  refine ⟨f ∘ φ.toEquiv, hf.1.comp_equiv φ.toEquiv, fun i hi j hj ↦ ?_⟩
  have heq (k : ℤ) :
      (inducedArcLabeling D₁ (f ∘ φ.toEquiv) ⁻¹' {k}).ncard =
        (inducedArcLabeling D₂ f ⁻¹' {k}).ncard := by
    have hcomp : inducedArcLabeling D₁ (f ∘ φ.toEquiv) =
        inducedArcLabeling D₂ f ∘ arcSetEquivOfIso φ := rfl
    rw [hcomp, ncard_preimage_comp_equiv]
  rw [heq i, heq j]; exact hf.2 i hi j hj

/-- Digraph isomorphisms preserve and reflect $(2,3)$-cordiality. -/
theorem isTwoThreeCordialDigraph_iff_of_iso {V₁ V₂ : Type*} {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (φ : D₁.Iso D₂) : IsTwoThreeCordialDigraph D₁ ↔ IsTwoThreeCordialDigraph D₂ :=
  ⟨IsTwoThreeCordialDigraph.of_iso φ.symm, IsTwoThreeCordialDigraph.of_iso φ⟩

/-! ### 6. $(2,3)$-Orientable Graphs, Monochromatic Edge Count, and Odd-Degree Parity -/

/-- A simple graph `G` is $(2,3)$-orientable if it admits an orientation `D` that is a
$(2,3)$-cordial digraph. -/
def IsTwoThreeOrientable {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ D : Digraph V, D.IsOrientationOf G ∧ IsTwoThreeCordialDigraph D
/-- Definitional unfolding of `IsTwoThreeOrientable`. -/
lemma isTwoThreeOrientable_def {V : Type*} (G : SimpleGraph V) :
    IsTwoThreeOrientable G =
      ∃ D : Digraph V, D.IsOrientationOf G ∧ IsTwoThreeCordialDigraph D := rfl
/-- Unfolding equivalence for `IsTwoThreeOrientable`. -/
@[grind =] theorem isTwoThreeOrientable_iff_exists_orientation {V : Type*} {G : SimpleGraph V} :
    IsTwoThreeOrientable G ↔
      ∃ D : Digraph V, D.IsOrientationOf G ∧ IsTwoThreeCordialDigraph D := .rfl

private theorem IsTwoThreeOrientable.of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) (h : IsTwoThreeOrientable G₂) :
    IsTwoThreeOrientable G₁ := by
  rcases h with ⟨D₂, hD₂, hcord⟩
  let D₁ : Digraph V₁ := ⟨fun u v ↦ D₂.Adj (φ u) (φ v)⟩
  let isoD : D₁.Iso D₂ := { toEquiv := φ.toEquiv, map_rel_iff' := .rfl }
  have hD₁ : D₁.IsOrientationOf G₁ := by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse] at hD₂ ⊢
    refine ⟨?_, ?_⟩
    · ext u v
      have hbot : ¬ (D₂ ⊓ D₂.reverse).Adj (φ u) (φ v) := by rw [hD₂.1]; exact id
      exact iff_of_false hbot False.elim
    · ext u v
      have hsup := congrArg (fun E : Digraph V₂ ↦ E.Adj (φ u) (φ v)) hD₂.2
      simpa [D₁, φ.map_adj_iff] using hsup
  exact ⟨D₁, hD₁, (isTwoThreeCordialDigraph_iff_of_iso isoD).mpr hcord⟩

/-- Graph isomorphisms preserve and reflect $(2,3)$-orientability. -/
theorem isTwoThreeOrientable_iff_of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂) :
    IsTwoThreeOrientable G₁ ↔ IsTwoThreeOrientable G₂ :=
  ⟨IsTwoThreeOrientable.of_iso φ.symm, IsTwoThreeOrientable.of_iso φ⟩

/-- No simple graph on an infinite vertex type is $(2,3)$-orientable. -/
theorem not_isTwoThreeOrientable_of_infinite {V : Type*} [Infinite V] (G : SimpleGraph V) :
    ¬ IsTwoThreeOrientable G := by
  rintro ⟨_, _, f, hf, _⟩
  exact not_isFriendly_of_infinite f hf

/-- Predicate on `Sym2 V` asserting that both endpoints receive the same label under `f`. -/
def IsMonochromaticEdge {V : Type*} (f : V → Fin 2) : Sym2 V → Prop :=
  Sym2.lift ⟨fun u v ↦ f u = f v, fun _ _ ↦ propext eq_comm⟩
/-- Definitional unfolding of `IsMonochromaticEdge`. -/
lemma isMonochromaticEdge_def {V : Type*} (f : V → Fin 2) :
    IsMonochromaticEdge f = Sym2.lift ⟨fun u v ↦ f u = f v, fun _ _ ↦ propext eq_comm⟩ := rfl
/-- An unordered pair `s(u, v)` is monochromatic under `f` if and only if `f u = f v`. -/
@[simp, grind =] theorem isMonochromaticEdge_mk {V : Type*} (f : V → Fin 2) (u v : V) :
    IsMonochromaticEdge f s(u, v) ↔ f u = f v := .rfl

/-- Complementing the vertex labeling preserves monochromatic edges. -/
@[simp] theorem isMonochromaticEdge_complLabeling {V : Type*} (f : V → Fin 2) (e : Sym2 V) :
    IsMonochromaticEdge (complLabeling f) e ↔ IsMonochromaticEdge f e := by
  induction e using Sym2.ind with | _ u v =>
    simp only [isMonochromaticEdge_mk, complLabeling_apply]
    generalize f u = a; generalize f v = b; fin_cases a <;> fin_cases b <;> decide

/-- Monochromatic edge count $\Lambda(G)$ of a simple graph `G` on a finite vertex type `V` under
`f : V → Fin 2`, counting edges `uv ∈ G.edgeSet` with `f u = f v`. -/
noncomputable def monochromaticEdgeCount {V : Type*} [Finite V] (G : SimpleGraph V)
    (f : V → Fin 2) : ℕ :=
  (Set.toFinite {e ∈ G.edgeSet | IsMonochromaticEdge f e}).toFinset.card
/-- Evaluation of `monochromaticEdgeCount` as the `Set.ncard` of monochromatic edges of `G`. -/
lemma monochromaticEdgeCount_def {V : Type*} [Finite V] (G : SimpleGraph V) (f : V → Fin 2) :
    monochromaticEdgeCount G f = {e ∈ G.edgeSet | IsMonochromaticEdge f e}.ncard :=
  (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm
/-- Complementing the vertex labeling preserves `monochromaticEdgeCount`. -/
@[simp] theorem monochromaticEdgeCount_complLabeling {V : Type*} [Finite V] (G : SimpleGraph V)
    (f : V → Fin 2) :
    monochromaticEdgeCount G (complLabeling f) = monochromaticEdgeCount G f := by
  simp [monochromaticEdgeCount_def]

/-- On a finite vertex type, `monochromaticEdgeCount G f` is at most `G.edgeSet.ncard`. -/
theorem monochromaticEdgeCount_le_ncard_edgeSet {V : Type*} [Finite V] (G : SimpleGraph V)
    (f : V → Fin 2) : monochromaticEdgeCount G f ≤ G.edgeSet.ncard := by
  rw [monochromaticEdgeCount_def]
  exact Set.ncard_le_ncard (fun _ h ↦ h.1) (Set.toFinite _)

/-- Monochromatic edge count is monotone with respect to spanning subgraph inclusion on finite
vertex types. -/
theorem monochromaticEdgeCount_mono {V : Type*} [Finite V] {G₁ G₂ : SimpleGraph V}
    (h : G₁ ≤ G₂) (f : V → Fin 2) :
    monochromaticEdgeCount G₁ f ≤ monochromaticEdgeCount G₂ f := by
  rw [monochromaticEdgeCount_def, monochromaticEdgeCount_def]
  exact Set.ncard_le_ncard (fun _ he ↦ ⟨SimpleGraph.edgeSet_mono h he.1, he.2⟩) (Set.toFinite _)

/-- On a finite simple graph with decidable adjacency, `monochromaticEdgeCount G f` equals the
cardinality of `G.edgeFinset.filter (IsMonochromaticEdge f)`. -/
theorem monochromaticEdgeCount_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → Fin 2) [DecidablePred (IsMonochromaticEdge f)] :
    monochromaticEdgeCount G f = #(G.edgeFinset.filter (IsMonochromaticEdge f)) := by
  rw [monochromaticEdgeCount_def, ← Set.ncard_coe_finset]; congr 1; ext e; simp

private def arcToSym2 {V : Type*} (D : Digraph V) (e : D.arcSet) : Sym2 V := s(e.1.1, e.1.2)

private lemma arcToSym2_injective {V : Type*} {D : Digraph V} (hor : D.IsOriented) :
    Function.Injective (arcToSym2 D) := by
  rintro ⟨⟨u₁, v₁⟩, h₁⟩ ⟨⟨u₂, v₂⟩, h₂⟩ heq
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact (hor h₁ h₂).elim

private lemma arcToSym2_mem_edgeSet {V : Type*} {D : Digraph V} {G : SimpleGraph V}
    (hD : D.IsOrientationOf G) (e : D.arcSet) : arcToSym2 D e ∈ G.edgeSet :=
  (G.mem_edgeSet).mpr (hD.adj_of_adj e.2)

/-- For every orientation `D` of a simple graph `G` on a finite vertex type `V` and vertex labeling
`f : V → Fin 2`, the number of `0`-labeled arcs of `D` equals `monochromaticEdgeCount G f`,
independent of the orientation. -/
theorem arcZeroCount_eq_monochromaticEdgeCount {V : Type*} [Finite V] {D : Digraph V}
    {G : SimpleGraph V} (hD : D.IsOrientationOf G) (f : V → Fin 2) :
    arcZeroCount D f = monochromaticEdgeCount G f := by
  rw [arcZeroCount_def, monochromaticEdgeCount_def]
  have himg : arcToSym2 D '' (inducedArcLabeling D f ⁻¹' {0}) =
      {e ∈ G.edgeSet | IsMonochromaticEdge f e} := by
    ext e; refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, rfl⟩
      rw [Set.mem_preimage, Set.mem_singleton_iff, inducedArcLabeling_eq_zero_iff] at ha
      exact ⟨arcToSym2_mem_edgeSet hD a, ha⟩
    · induction e using Sym2.ind with | _ u v =>
        rintro ⟨he, hmono⟩
        rw [SimpleGraph.mem_edgeSet] at he; rw [isMonochromaticEdge_mk] at hmono
        rcases hD.adj_or_adj_of_adj he with huv | hvu
        · refine ⟨⟨(u, v), huv⟩, ?_, rfl⟩
          rwa [Set.mem_preimage, Set.mem_singleton_iff, inducedArcLabeling_eq_zero_iff]
        · refine ⟨⟨(v, u), hvu⟩, ?_, Sym2.eq_swap⟩
          rw [Set.mem_preimage, Set.mem_singleton_iff, inducedArcLabeling_eq_zero_iff]
          exact hmono.symm
  rw [← himg, Set.ncard_image_of_injective _ (arcToSym2_injective hD.isOriented)]

private lemma arcCount_eq_ncard_edgeSet {V : Type*} [Fintype V] {D : Digraph V}
    {G : SimpleGraph V} (hD : D.IsOrientationOf G) :
    D.arcCount = G.edgeSet.ncard := by
  classical
  rw [hD.arcCount_eq_card_edgeFinset, ← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]

/-- For every orientation `D` of a finite simple graph `G`, the number of bichromatic arcs
`arcOneCount D f + arcNegOneCount D f` equals `G.edgeSet.ncard - monochromaticEdgeCount G f`. -/
theorem arcOneCount_add_arcNegOneCount_eq_sub {V : Type*} [Finite V] {D : Digraph V}
    {G : SimpleGraph V} (hD : D.IsOrientationOf G) (f : V → Fin 2) :
    arcOneCount D f + arcNegOneCount D f = G.edgeSet.ncard - monochromaticEdgeCount G f := by
  cases nonempty_fintype V
  have hsum := arcOneCount_add_arcNegOneCount_add_arcZeroCount D f
  rw [arcZeroCount_eq_monochromaticEdgeCount hD f, arcCount_eq_ncard_edgeSet hD] at hsum; omega

/-- Monochromatic-edge criterion for $(2,3)$-orientability: a finite simple graph `G` is
$(2,3)$-orientable if and only if there exists a friendly vertex labeling `f : V → Fin 2` whose
monochromatic edge count equals `⌈|E(G)| / 3⌉₊` or `⌊|E(G)| / 3⌋₊`. -/
theorem isTwoThreeOrientable_iff {V : Type*} [Finite V] (G : SimpleGraph V) :
    IsTwoThreeOrientable G ↔
      ∃ f : V → Fin 2, IsFriendly f ∧
        (monochromaticEdgeCount G f = ⌈(G.edgeSet.ncard : ℝ) / 3⌉₊ ∨
          monochromaticEdgeCount G f = ⌊(G.edgeSet.ncard : ℝ) / 3⌋₊) := by
  cases nonempty_fintype V
  rw [natCeil_div_three, natFloor_div_three]
  constructor
  · rintro ⟨D, hD, f, hf⟩
    refine ⟨f, hf.1, ?_⟩
    have hsum := arcOneCount_add_arcNegOneCount_add_arcZeroCount D f
    rw [arcZeroCount_eq_monochromaticEdgeCount hD f, arcCount_eq_ncard_edgeSet hD] at hsum
    obtain ⟨_, h12, h10, h20⟩ := isTwoThreeCordialLabeling_iff_counts.mp hf
    rw [arcZeroCount_eq_monochromaticEdgeCount hD f] at h10 h20
    rw [abs_le] at h12 h10 h20; omega
  · rintro ⟨f, hf, hmono⟩
    classical
    let B : Finset (Sym2 V) := G.edgeFinset.filter fun e ↦ ¬ IsMonochromaticEdge f e
    obtain ⟨B₁, hB₁_sub, hB₁_card⟩ :=
      Finset.exists_subset_card_eq (s := B) (Nat.div_le_self #B 2)
    let D : Digraph V :=
      { Adj := fun u v ↦ G.Adj u v ∧
          if f u = f v then WellOrderingRel u v
          else if s(u, v) ∈ B₁ then f u = 0 ∧ f v = 1
          else f u = 1 ∧ f v = 0 }
    have hD : D.IsOrientationOf G := by
      rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
      refine ⟨?_, ?_⟩
      · ext u v
        simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and]
        rintro ⟨_, huv⟩ ⟨_, hvu⟩
        by_cases hfeq : f u = f v
        · simp only [hfeq, ↓reduceIte] at huv
          simp only [hfeq.symm, ↓reduceIte] at hvu
          exact asymm huv hvu
        · have hne' : f v ≠ f u := Ne.symm hfeq
          simp only [hfeq, ↓reduceIte] at huv
          simp only [hne', ↓reduceIte, Sym2.eq_swap] at hvu
          split_ifs at huv hvu <;> exact hfeq (huv.1.trans hvu.1.symm)
      · ext u v
        simp only [Digraph.sup_adj, Digraph.reverse_adj, SimpleGraph.toDigraph_adj]
        refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ h2.1.symm), fun hadj ↦ ?_⟩
        by_cases hfeq : f u = f v
        · rcases trichotomous_of WellOrderingRel u v with hw | rfl | hw
          · exact .inl ⟨hadj, by simp [hfeq, hw]⟩
          · exact (G.loopless.irrefl u hadj).elim
          · exact .inr ⟨hadj.symm, by simp [hfeq.symm, hw]⟩
        · have hcases : (f u = 0 ∧ f v = 1) ∨ (f u = 1 ∧ f v = 0) := by
            generalize f u = a at hfeq ⊢; generalize f v = b at hfeq ⊢
            fin_cases a <;> fin_cases b <;> simp_all
          by_cases hB₁ : s(u, v) ∈ B₁
          · rcases hcases with ⟨hu0, hv1⟩ | ⟨hu1, hv0⟩
            · exact .inl ⟨hadj, by simp [hB₁, hu0, hv1]⟩
            · exact .inr ⟨hadj.symm, by simp [Sym2.eq_swap, hB₁, hv0, hu1]⟩
          · rcases hcases with ⟨hu0, hv1⟩ | ⟨hu1, hv0⟩
            · exact .inr ⟨hadj.symm, by simp [Sym2.eq_swap, hB₁, hv1, hu0]⟩
            · exact .inl ⟨hadj, by simp [hB₁, hu1, hv0]⟩
    have hB_card : #B = G.edgeSet.ncard - monochromaticEdgeCount G f := by
      have hpart : #(G.edgeFinset.filter (IsMonochromaticEdge f)) + #B = #G.edgeFinset :=
        card_filter_add_card_filter_not G.edgeFinset (IsMonochromaticEdge f)
      have hedge : #G.edgeFinset = G.edgeSet.ncard := by
        rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
      rw [← monochromaticEdgeCount_eq_card_filter, hedge] at hpart; omega
    have harc1 : arcOneCount D f = #B₁ := by
      rw [arcOneCount_def, ← Set.ncard_coe_finset]
      have himg : arcToSym2 D '' (inducedArcLabeling D f ⁻¹' {1}) = (B₁ : Set (Sym2 V)) := by
        ext e; refine ⟨?_, ?_⟩
        · rintro ⟨⟨⟨u, v⟩, huv⟩, h1, rfl⟩
          rw [Set.mem_preimage, Set.mem_singleton_iff, inducedArcLabeling_eq_one_iff] at h1
          rcases h1 with ⟨hu0, hv1⟩
          have hne : f u ≠ f v := by rw [hu0, hv1]; decide
          have hd := huv.2
          by_contra hnB₁
          have hmem : s(u, v) ∉ B₁ := Finset.mem_coe.not.mp hnB₁
          simp only [hne, ↓reduceIte, hmem] at hd
          exact absurd hd.1 (by rw [hu0]; decide)
        · intro heB₁
          have heB₁' : e ∈ B₁ := Finset.mem_coe.mp heB₁
          obtain ⟨heG, hnotmono⟩ := Finset.mem_filter.mp (hB₁_sub heB₁')
          induction e using Sym2.ind with | _ u v =>
            rw [SimpleGraph.mem_edgeFinset] at heG; rw [isMonochromaticEdge_mk] at hnotmono
            have hcases : (f u = 0 ∧ f v = 1) ∨ (f u = 1 ∧ f v = 0) := by
              generalize f u = a at hnotmono ⊢; generalize f v = b at hnotmono ⊢
              fin_cases a <;> fin_cases b <;> simp_all
            rcases hcases with ⟨hu0, hv1⟩ | ⟨hu1, hv0⟩
            · refine ⟨⟨(u, v), heG, by simp [heB₁', hu0, hv1]⟩, ?_, rfl⟩
              rw [Set.mem_preimage, Set.mem_singleton_iff, inducedArcLabeling_eq_one_iff]
              exact ⟨hu0, hv1⟩
            · refine ⟨⟨(v, u), heG.symm, by simp [Sym2.eq_swap, heB₁', hv0, hu1]⟩, ?_, Sym2.eq_swap⟩
              rw [Set.mem_preimage, Set.mem_singleton_iff, inducedArcLabeling_eq_one_iff]
              exact ⟨hv0, hu1⟩
      rw [← himg, Set.ncard_image_of_injective _ (arcToSym2_injective hD.isOriented)]
    refine ⟨D, hD, f, isTwoThreeCordialLabeling_iff_counts.mpr ⟨hf, ?_⟩⟩
    have harc0 := arcZeroCount_eq_monochromaticEdgeCount hD f
    have harc12 := arcOneCount_add_arcNegOneCount_eq_sub hD f
    have hle_mono := monochromaticEdgeCount_le_ncard_edgeSet G f
    rw [harc0]
    rw [harc1, hB₁_card, hB_card] at harc12 ⊢
    simp only [abs_le]; omega

/-- **Odd-degree monochromatic-edge parity**: on a finite simple graph `G` in which every vertex
has odd degree, if `G` has an odd number of edges and `f : V → Fin 2` assigns label `1` to an odd
number of vertices, then `monochromaticEdgeCount G f` is even. -/
theorem even_monochromaticEdgeCount_of_forall_odd_degree {V : Type*} [Finite V]
    (G : SimpleGraph V) (f : V → Fin 2)
    (hdeg : ∀ v : V, Odd (G.neighborSet v).ncard)
    (hones : Odd (f ⁻¹' {1}).ncard)
    (hedges : Odd G.edgeSet.ncard) :
    Even (monochromaticEdgeCount G f) := by
  cases nonempty_fintype V
  classical
  obtain ⟨D, hD⟩ := SimpleGraph.exists_isOrientationOf G
  let A : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2
  let S : Finset V := Finset.univ.filter fun v : V ↦ f v = 1
  have hsum_deg : ∑ p ∈ A, ((f p.1 : ℕ) + (f p.2 : ℕ)) = ∑ v ∈ S, G.degree v := by
    have hfst : ∑ p ∈ A, (f p.1 : ℕ) = ∑ u : V, D.outDegree u * (f u : ℕ) := calc
      ∑ p ∈ A, (f p.1 : ℕ) = ∑ p : V × V, if D.Adj p.1 p.2 then (f p.1 : ℕ) else 0 := by
        rw [Finset.sum_filter]
      _ = ∑ u : V, ∑ v : V, if D.Adj u v then (f u : ℕ) else 0 := Fintype.sum_prod_type _
      _ = ∑ u : V, D.outDegree u * (f u : ℕ) := Finset.sum_congr rfl fun u _ ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Digraph.outDegree_eq_card_filter]
    have hsnd : ∑ p ∈ A, (f p.2 : ℕ) = ∑ v : V, D.inDegree v * (f v : ℕ) := calc
      ∑ p ∈ A, (f p.2 : ℕ) = ∑ p : V × V, if D.Adj p.1 p.2 then (f p.2 : ℕ) else 0 := by
        rw [Finset.sum_filter]
      _ = ∑ v : V, ∑ u : V, if D.Adj u v then (f v : ℕ) else 0 := Fintype.sum_prod_type_right _
      _ = ∑ v : V, D.inDegree v * (f v : ℕ) := Finset.sum_congr rfl fun v _ ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Digraph.inDegree_eq_card_filter]
    calc
      ∑ p ∈ A, ((f p.1 : ℕ) + (f p.2 : ℕ))
          = ∑ p ∈ A, (f p.1 : ℕ) + ∑ p ∈ A, (f p.2 : ℕ) := Finset.sum_add_distrib
      _ = ∑ v : V, (D.outDegree v * (f v : ℕ) + D.inDegree v * (f v : ℕ)) := by
            rw [hfst, hsnd, ← Finset.sum_add_distrib]
      _ = ∑ v : V, G.degree v * (f v : ℕ) := Finset.sum_congr rfl fun v _ ↦ by
            rw [← add_mul, hD.outDegree_add_inDegree v]
      _ = ∑ v ∈ S, G.degree v := by
            rw [← Finset.sum_subset (Finset.subset_univ S)]
            · exact Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
            · intro v _ hvS
              have hnot1 : f v ≠ 1 := fun h1 ↦ hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1⟩)
              have hfv : f v = 0 := by generalize f v = a at hnot1 ⊢; fin_cases a <;> simp_all
              simp [hfv]
  have hrhs_mod : (∑ v ∈ S, G.degree v) % 2 = 1 := by
    rw [Finset.sum_nat_mod]
    have hdeg_mod : ∀ v ∈ S, G.degree v % 2 = 1 := fun v _ ↦ by
      have hd : G.degree v = (G.neighborSet v).ncard := by
        rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
          SimpleGraph.coe_neighborFinset]
      obtain ⟨k, hk⟩ := hdeg v; omega
    rw [Finset.sum_congr rfl hdeg_mod, Finset.sum_const, smul_eq_mul, mul_one]
    have hScard : #S = (f ⁻¹' {1}).ncard := (ncard_preimage_singleton_eq_card_filter f 1).symm
    obtain ⟨k, hk⟩ := hones; omega
  have hlhs_mod : (∑ p ∈ A, ((f p.1 : ℕ) + (f p.2 : ℕ))) % 2 =
      (G.edgeSet.ncard - monochromaticEdgeCount G f) % 2 := by
    rw [Finset.sum_nat_mod]
    have hterm : ∀ p ∈ A, ((f p.1 : ℕ) + (f p.2 : ℕ)) % 2 =
        if ¬ ((f p.2 : ℤ) - (f p.1 : ℤ) = 0) then 1 else 0 := fun p _ ↦ by
      generalize f p.1 = a; generalize f p.2 = b; fin_cases a <;> fin_cases b <;> decide
    rw [Finset.sum_congr rfl hterm]
    set A₀ := A.filter fun p ↦ (f p.2 : ℤ) - (f p.1 : ℤ) = 0
    set A₁ := A.filter fun p ↦ ¬ ((f p.2 : ℤ) - (f p.1 : ℤ) = 0)
    have hpart : #A₀ + #A₁ = #A := card_filter_add_card_filter_not A _
    have hsum_ite : (∑ p ∈ A, if ¬ ((f p.2 : ℤ) - (f p.1 : ℤ) = 0) then 1 else 0) = #A₁ := by
      rw [← Finset.sum_filter]; simp [A₁]
    have hA_card : #A = G.edgeSet.ncard := by
      rw [← arcCount_eq_ncard_edgeSet hD, Digraph.arcCount_eq_card_filter]
    have hA0_card : #A₀ = monochromaticEdgeCount G f := by
      rw [← arcZeroCount_eq_monochromaticEdgeCount hD f, arcZeroCount_def,
        arcLabelCount_eq_card_filter]
    rw [hsum_ite]; congr 1; omega
  have hmod_eq : (G.edgeSet.ncard - monochromaticEdgeCount G f) % 2 = 1 := by
    rw [← hlhs_mod, hsum_deg, hrhs_mod]
  have hle := monochromaticEdgeCount_le_ncard_edgeSet G f
  obtain ⟨k, hk⟩ := hedges
  refine ⟨monochromaticEdgeCount G f / 2, ?_⟩; omega

end Papers.arxiv_2012_10591
