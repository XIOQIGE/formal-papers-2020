module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: R. P. Pakshirajan and M. Sreehari,
"An elementary construction of the Wiener measure", arXiv:2011.05584 (v1),
https://arxiv.org/abs/2011.05584. Original paper copyright (c) 2020 R. P. Pakshirajan and
M. Sreehari, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Irrational

/-!
# Topological Boundary Sets and Infinite-Dimensional Compactness (`arXiv:2011.05584v1`)

Formalization of the topological boundary-set preliminaries from Section 1 (and the finite-union
closure property invoked in Section 2) of R. P. Pakshirajan and M. Sreehari, *An elementary
construction of the Wiener measure* (`arXiv:2011.05584v1`), together with the Riesz-compactness
bridge showing that every compact subset of an infinite-dimensional real normed space is a boundary
set. All declarations reside in `namespace Papers.arxiv_2011_05584`.

Mathlib's topological `frontier A` is defined directly as `closure A \ interior A`, matching the
set difference $\partial A = \overline{A} \setminus \mathrm{Int}(A)$ in `main.tex` (line 135).

## Main declarations

- **Boundary sets and closure properties**:
  `IsBoundarySet`, `isBoundarySet_def`, `isBoundarySet_iff`, `IsBoundarySet.isClosed`,
  `IsBoundarySet.interior_eq_empty`, `isBoundarySet_empty`, `IsBoundarySet.of_isClosed_subset`,
  `IsBoundarySet.union`, `isBoundarySet_biUnion_finset`, `Homeomorph.isBoundarySet_image`.
- **Topological frontiers and boundary sets**:
  `isBoundarySet_frontier_iff`, `IsClosed.isBoundarySet_frontier`,
  `IsOpen.isBoundarySet_frontier`, `IsCompact.isBoundarySet_frontier`,
  `not_isBoundarySet_frontier_ratCast_range`, `exists_set_real_not_isBoundarySet_frontier`.
- **Continuous images of boundary sets**:
  `IsBoundarySet.image_of_preimage_image_subset`, `IsBoundarySet.image_of_injective`,
  `lemma13CounterexampleSet`, `lemma13CounterexampleSet_def`, `mem_lemma13CounterexampleSet_iff`,
  `isCompact_lemma13CounterexampleSet`, `isBoundarySet_lemma13CounterexampleSet`,
  `fst_image_lemma13CounterexampleSet`, `isClosed_fst_image_lemma13CounterexampleSet`,
  `not_isBoundarySet_fst_image_lemma13CounterexampleSet`,
  `exists_continuous_isBoundarySet_isClosed_image_not_isBoundarySet`.
- **Compact sets in infinite-dimensional real normed spaces**:
  `IsCompact.isBoundarySet_of_not_finiteDimensional`.

## Source correspondence

- `main.tex` (`arXiv:2011.05584v1`, Section 1, line 135):
  definition of boundary set (`IsBoundarySet`, `isBoundarySet_def`, `isBoundarySet_iff`) and
  topological boundary $\partial A = \overline{A} \setminus \mathrm{Int}(A)$ (`frontier`).
- `main.tex` (`arXiv:2011.05584v1`, Section 1, line 136):
  characterization and sufficient conditions for $\partial A$ to be a boundary set
  (`isBoundarySet_frontier_iff`, `IsClosed.isBoundarySet_frontier`,
  `IsOpen.isBoundarySet_frontier`, `IsCompact.isBoundarySet_frontier`) and counterexample on
  $\mathbb{R}$ (`not_isBoundarySet_frontier_ratCast_range`,
  `exists_set_real_not_isBoundarySet_frontier`).
- `main.tex` (`arXiv:2011.05584v1`, Section 1, Lemma 1.3, lines 137–141):
  saturated repair `IsBoundarySet.image_of_preimage_image_subset`, injective
  specialization `IsBoundarySet.image_of_injective`, and counterexample on
  $\mathbb{R}^2 \to \mathbb{R}$ (`lemma13CounterexampleSet`,
  `exists_continuous_isBoundarySet_isClosed_image_not_isBoundarySet`).
- `main.tex` (`arXiv:2011.05584v1`, Section 2, line 212):
  finite unions of boundary sets (`IsBoundarySet.union`, `isBoundarySet_biUnion_finset`).

## Formalization notes

Two statement discrepancies in Section 1 of `arXiv:2011.05584v1` are recorded with explicit
counterexamples and sharp repaired hypotheses:

1. **Topological frontier remark (`main.tex`, line 136)**: The text remarks without qualification
   that $\partial A = \overline{A} \setminus \mathrm{Int}(A)$ is a boundary set. While $\partial A$
   is always closed (`isClosed_frontier`), `isBoundarySet_frontier_iff` shows that $\partial A$ is
   a boundary set if and only if $\mathrm{Int}(\partial A) = \emptyset$. This holds whenever $A$ is
   closed (`IsClosed.isBoundarySet_frontier`), open (`IsOpen.isBoundarySet_frontier`), or compact in
   a Hausdorff space (`IsCompact.isBoundarySet_frontier`, covering $C_n = \partial K_n$ on line
   208), whereas $A = \mathbb{Q} \subset \mathbb{R}$ satisfies $\partial \mathbb{Q} = \mathbb{R}$
   (`not_isBoundarySet_frontier_ratCast_range`).
2. **Lemma 1.3 (`main.tex`, lines 137–141)**: For continuous $f : X \to Y$ and a
   boundary set $A \subseteq X$ with $f(A)$ closed, line 141 asserts that if $G \subseteq f(A)$ is
   open, then $f^{-1}(G)$ is an open subset of $A$. In general $f^{-1}(G) \subseteq f^{-1}(f(A))$,
   which need not lie in $A$ unless $A$ satisfies the saturation condition
   $f^{-1}(f(A)) \subseteq A$. Indeed, $A = [0, 1] \times \{0\} \subset \mathbb{R}^2$ is a compact
   boundary set whose image under the continuous projection
   $\mathrm{fst} : \mathbb{R}^2 \to \mathbb{R}$ is $[0, 1]$, which is closed with interior
   $(0, 1) \neq \emptyset$ (`not_isBoundarySet_fst_image_lemma13CounterexampleSet`). Imposing the
   saturation condition $f^{-1}(f(A)) \subseteq A$ yields the exact repaired statement
   `IsBoundarySet.image_of_preimage_image_subset`.
-/

public section

namespace Papers.arxiv_2011_05584

section BoundarySetBasic

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A subset `A` of a topological space `X` is a boundary set if `A` is closed and has empty
interior. -/
def IsBoundarySet (A : Set X) : Prop :=
  IsClosed A ∧ interior A = ∅

theorem isBoundarySet_def (A : Set X) :
    IsBoundarySet A ↔ IsClosed A ∧ interior A = ∅ := by
  rfl

@[simp, grind =]
theorem isBoundarySet_iff {A : Set X} :
    IsBoundarySet A ↔ IsClosed A ∧ interior A = ∅ := by
  rfl

/-- Every boundary set is closed. -/
theorem IsBoundarySet.isClosed {A : Set X} (hA : IsBoundarySet A) : IsClosed A :=
  hA.1

/-- Every boundary set has empty interior. -/
theorem IsBoundarySet.interior_eq_empty {A : Set X} (hA : IsBoundarySet A) : interior A = ∅ :=
  hA.2

/-- The empty set in any topological space is a boundary set. -/
@[simp high]
theorem isBoundarySet_empty : IsBoundarySet (∅ : Set X) :=
  ⟨isClosed_empty, interior_empty⟩

/-- Any closed subset of a boundary set is a boundary set. -/
theorem IsBoundarySet.of_isClosed_subset {A B : Set X} (hB : IsBoundarySet B) (hA : IsClosed A)
    (hAB : A ⊆ B) : IsBoundarySet A :=
  ⟨hA, Set.eq_empty_of_subset (interior_mono hAB) hB.interior_eq_empty⟩

/-- The union of two boundary sets is a boundary set. -/
theorem IsBoundarySet.union {A B : Set X} (hA : IsBoundarySet A) (hB : IsBoundarySet B) :
    IsBoundarySet (A ∪ B) := by
  refine ⟨hA.isClosed.union hB.isClosed, ?_⟩
  have hsub : interior (A ∪ B) ⊆ A := by
    simpa [hB.interior_eq_empty] using hA.isClosed.interior_union_left (t := B)
  exact Set.eq_empty_of_subset (interior_maximal hsub isOpen_interior) hA.interior_eq_empty

/-- A finite union over a `Finset` of boundary sets is a boundary set. -/
theorem isBoundarySet_biUnion_finset {u : Finset ι} {f : ι → Set X}
    (hf : ∀ i ∈ u, IsBoundarySet (f i)) : IsBoundarySet (⋃ i ∈ u, f i) := by
  induction u using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [← Finset.set_biUnion_coe, Finset.coe_cons, Set.biUnion_insert, Finset.set_biUnion_coe]
    exact (hf a (Finset.mem_cons_self a s)).union
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Homeomorphisms preserve and reflect boundary sets under direct image. -/
theorem Homeomorph.isBoundarySet_image (e : X ≃ₜ Y) {A : Set X} :
    IsBoundarySet (e '' A) ↔ IsBoundarySet A := by
  rw [isBoundarySet_iff, isBoundarySet_iff, e.isClosed_image, ← e.image_interior,
    Set.image_eq_empty]

end BoundarySetBasic

section Frontier

/-- The topological frontier of a set `A` is a boundary set if and only if its interior is
empty. -/
theorem isBoundarySet_frontier_iff {X : Type*} [TopologicalSpace X] {A : Set X} :
    IsBoundarySet (frontier A) ↔ interior (frontier A) = ∅ := by
  simp [isClosed_frontier]

/-- The frontier of any closed set is a boundary set. -/
theorem IsClosed.isBoundarySet_frontier {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsClosed A) : IsBoundarySet (frontier A) :=
  ⟨isClosed_frontier, interior_frontier hA⟩

/-- The frontier of any open set is a boundary set. -/
theorem IsOpen.isBoundarySet_frontier {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsOpen A) : IsBoundarySet (frontier A) := by
  rw [← frontier_compl]
  exact IsClosed.isBoundarySet_frontier hA.isClosed_compl

/-- In a Hausdorff space, the frontier of any compact set is a boundary set. -/
theorem IsCompact.isBoundarySet_frontier {X : Type*} [TopologicalSpace X] [T2Space X] {A : Set X}
    (hA : IsCompact A) : IsBoundarySet (frontier A) :=
  IsClosed.isBoundarySet_frontier hA.isClosed

/-- The range of `Rat.cast : ℚ → ℝ` has topological frontier equal to `Set.univ`, which is not a
boundary set in `ℝ`. -/
theorem not_isBoundarySet_frontier_ratCast_range :
    ¬ IsBoundarySet (frontier (Set.range (Rat.cast : ℚ → ℝ))) := by
  have hint : interior (Set.range (Rat.cast : ℚ → ℝ)) = ∅ :=
    interior_eq_empty_iff_dense_compl.mpr dense_irrational
  have hfr : frontier (Set.range (Rat.cast : ℚ → ℝ)) = Set.univ := by
    rw [frontier, Rat.denseRange_cast.closure_eq, hint, Set.sdiff_empty]
  rw [hfr, isBoundarySet_iff, interior_univ]
  exact fun ⟨_, huniv⟩ ↦ Set.univ_nonempty.ne_empty huniv

/-- There exists a subset of `ℝ` whose topological frontier is not a boundary set. -/
theorem exists_set_real_not_isBoundarySet_frontier :
    ∃ A : Set ℝ, ¬ IsBoundarySet (frontier A) :=
  ⟨Set.range (Rat.cast : ℚ → ℝ), not_isBoundarySet_frontier_ratCast_range⟩

end Frontier

section ContinuousImage

/-- If `f : X → Y` is continuous, `A ⊆ X` is a boundary set saturated with respect to `f`
(`f ⁻¹' (f '' A) ⊆ A`), and `f '' A` is closed in `Y`, then `f '' A` is a boundary set in `Y`. -/
theorem IsBoundarySet.image_of_preimage_image_subset {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} {A : Set X} (hf : Continuous f) (hA : IsBoundarySet A)
    (hfA : IsClosed (f '' A)) (hsat : f ⁻¹' (f '' A) ⊆ A) : IsBoundarySet (f '' A) := by
  refine ⟨hfA, Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_⟩
  obtain ⟨x, _, rfl⟩ := interior_subset hy
  have hx_open : IsOpen (f ⁻¹' interior (f '' A)) := isOpen_interior.preimage hf
  have hx_sub : f ⁻¹' interior (f '' A) ⊆ A :=
    (Set.preimage_mono interior_subset).trans hsat
  have hx_int : x ∈ interior A := interior_maximal hx_sub hx_open hy
  rw [hA.interior_eq_empty] at hx_int
  exact hx_int

/-- If `f : X → Y` is a continuous injection, `A ⊆ X` is a boundary set, and `f '' A` is closed in
`Y`, then `f '' A` is a boundary set in `Y`. -/
theorem IsBoundarySet.image_of_injective {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {A : Set X} (hf : Continuous f) (hinj : Function.Injective f)
    (hA : IsBoundarySet A) (hfA : IsClosed (f '' A)) : IsBoundarySet (f '' A) :=
  hA.image_of_preimage_image_subset hf hfA (hinj.preimage_image A).subset

/-- The horizontal unit segment `[0, 1] × {0}` in `ℝ × ℝ`, a compact boundary set whose projection
under `Prod.fst` is the closed interval `[0, 1]` with nonempty interior `(0, 1)`. -/
def lemma13CounterexampleSet : Set (ℝ × ℝ) :=
  Set.Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ)

theorem lemma13CounterexampleSet_def :
    lemma13CounterexampleSet = Set.Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) := by
  rfl

@[simp, grind =]
theorem mem_lemma13CounterexampleSet_iff {p : ℝ × ℝ} :
    p ∈ lemma13CounterexampleSet ↔ p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = 0 := by
  simp [lemma13CounterexampleSet_def]

/-- The horizontal segment `lemma13CounterexampleSet` is compact in `ℝ × ℝ`. -/
theorem isCompact_lemma13CounterexampleSet : IsCompact lemma13CounterexampleSet :=
  isCompact_Icc.prod isCompact_singleton

/-- The horizontal segment `lemma13CounterexampleSet` is a boundary set in `ℝ × ℝ`. -/
theorem isBoundarySet_lemma13CounterexampleSet : IsBoundarySet lemma13CounterexampleSet := by
  refine ⟨isCompact_lemma13CounterexampleSet.isClosed, ?_⟩
  rw [lemma13CounterexampleSet_def, interior_prod_eq, interior_singleton, Set.prod_empty]

/-- Direct image of `lemma13CounterexampleSet` under `Prod.fst` is the unit interval `[0, 1]`. -/
@[simp]
theorem fst_image_lemma13CounterexampleSet :
    Prod.fst '' lemma13CounterexampleSet = Set.Icc (0 : ℝ) 1 :=
  Set.fst_image_prod (Set.Icc (0 : ℝ) 1) (Set.singleton_nonempty 0)

/-- The image of `lemma13CounterexampleSet` under `Prod.fst` is closed in `ℝ`. -/
theorem isClosed_fst_image_lemma13CounterexampleSet :
    IsClosed (Prod.fst '' lemma13CounterexampleSet) := by
  rw [fst_image_lemma13CounterexampleSet]
  exact isClosed_Icc

/-- The image of `lemma13CounterexampleSet` under `Prod.fst` has nonempty interior and is therefore
not a boundary set in `ℝ`. -/
theorem not_isBoundarySet_fst_image_lemma13CounterexampleSet :
    ¬ IsBoundarySet (Prod.fst '' lemma13CounterexampleSet) := by
  rw [fst_image_lemma13CounterexampleSet, isBoundarySet_iff, interior_Icc]
  rintro ⟨_, h_empty⟩
  have hmem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  rw [h_empty] at hmem
  exact hmem

/-- There exists a compact boundary set `A ⊆ ℝ × ℝ` whose image under the continuous map
`Prod.fst : ℝ × ℝ → ℝ` is closed in `ℝ` yet is not a boundary set in `ℝ`. -/
theorem exists_continuous_isBoundarySet_isClosed_image_not_isBoundarySet :
    ∃ A : Set (ℝ × ℝ), IsCompact A ∧ IsBoundarySet A ∧ Continuous (Prod.fst : ℝ × ℝ → ℝ) ∧
      IsClosed (Prod.fst '' A) ∧ ¬ IsBoundarySet (Prod.fst '' A) :=
  ⟨lemma13CounterexampleSet, isCompact_lemma13CounterexampleSet,
    isBoundarySet_lemma13CounterexampleSet, continuous_fst,
    isClosed_fst_image_lemma13CounterexampleSet,
    not_isBoundarySet_fst_image_lemma13CounterexampleSet⟩

end ContinuousImage

section InfiniteDimensional

/-- In an infinite-dimensional real normed space, every compact subset has empty interior and is
therefore a boundary set. -/
theorem IsCompact.isBoundarySet_of_not_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hinf : ¬ FiniteDimensional ℝ E) {K : Set E} (hK : IsCompact K) :
    IsBoundarySet K := by
  refine ⟨hK.isClosed, Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hinf ?_⟩
  obtain ⟨r, hr_pos, hrK⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  exact FiniteDimensional.of_isCompact_closedBall ℝ hr_pos
    (hK.of_isClosed_subset Metric.isClosed_closedBall hrK)

end InfiniteDimensional

end Papers.arxiv_2011_05584
