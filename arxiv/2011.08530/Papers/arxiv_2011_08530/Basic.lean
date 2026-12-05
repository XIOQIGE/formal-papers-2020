module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Berger, Alexander Lindner, "A
   Cramér–Wold device for infinite divisibility of Zd-valued distributions", arXiv:2011.08530,
   https://arxiv.org/abs/2011.08530, DOI: https://doi.org/10.3150/21-bej1386. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.MultidimWienerAlgebra
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import TauCeti.Analysis.Normed.Module.Normalize

import Mathlib.NumberTheory.Real.Irrational

/-!
# Lattice Measures, $\mathbb{Q}$-Linear Independence, and Sphere Cones on $\mathbb{R}^d$

Foundational lattice-measure, Fourier–Wiener, rational-linear-independence, and Euclidean-sphere
infrastructure on `EuclideanSpace ℝ (Fin d)` (`namespace Papers.arxiv_2011_08530`) for Berger and
Lindner's paper *A Cramér–Wold device for infinite divisibility of $\mathbb{Z}^d$-valued
distributions* (`main.tex`, `arXiv:2011.08530`).

## Main declarations

* `natVec`, `intLattice`, `nonzeroIntLattice`, `natLattice`: embeddings and subsets for
  $\mathbb{Z}^d$, $\mathbb{Z}^d \setminus \{0\}$, and $\mathbb{N}_0^d$ in
  `EuclideanSpace ℝ (Fin d)`, together with uniform separation (`one_le_norm_intVec_sub_of_ne`),
  closedness of all sub-lattices (`isClosed_of_subset_intLattice`), and measure/signed-measure
  support equivalences.
* `intLatticeLpOne`, `eq_sum_dirac_intVec`, `charFun_eq_torusFourierEval_intLatticeLpOne`,
  `signedMeasureOfRealEll1`: bridge between finite measures supported on $\mathbb{Z}^d$, the
  convolution algebra `DiscreteConvolution.AddLpOneAlgebra (Fin d → ℤ)`,
  `DiscreteConvolution.torusFourierEval`, and finite signed measures supported on
  $\mathbb{Z}^d \setminus \{0\}$.
* `inner_intVec_injective_of_linearIndependent_rat`, `preimage_inner_inter_nonzeroIntLattice`,
  `map_inner_singleton_intVec`, `posPart_preimage_inner_singleton_intVec`,
  `negPart_preimage_inner_singleton_intVec`: $\mathbb{Q}$-linear independence injectivity on
  $\mathbb{Z}^d$ and atom recovery under 1D projections.
* `toUnitSphere`, `sphereHomeomorphOfCLE`, `nonempty_interior_closure_image_sphereHomeomorphOfCLE`,
  `exists_seq_natLattice_nonempty_interior_closure_sphere`,
  `exists_linearIndependent_rat_of_isOpen_sphere`,
  `exists_cube_subset_radial_cone_of_isOpen_sphere`: unit-sphere projection, continuous linear
  equivalence induced sphere homeomorphisms, positive-orthant $\mathbb{N}_0^d$ sphere density, Baire
  existence of $\mathbb{Q}$-linearly independent unit vectors in open sphere subsets, and
  `[0, 2π]^d` cubes inside open radial cones.
* `linearIndependent_rat_one_sqrt_two`, `not_linearIndependent_rat_one_two`: separating positive and
  negative witnesses for $\mathbb{Q}$-linear independence on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

* `main.tex`:
  * Section 2 & Section 3:
    `intLattice`, `nonzeroIntLattice`, `intLatticeLpOne`, `eq_sum_dirac_intVec`,
    `charFun_eq_torusFourierEval_intLatticeLpOne`, `signedMeasureOfRealEll1`,
    `integral_posPart_sub_negPart_signedMeasureOfRealEll1`.
  * Section 3: `inner_intVec_injective_of_linearIndependent_rat`,
    `preimage_inner_inter_nonzeroIntLattice`, `map_inner_singleton_intVec`,
    `posPart_preimage_inner_singleton_intVec`, `negPart_preimage_inner_singleton_intVec`.
  * Section 4: `natVec`, `natLattice`, `toUnitSphere`,
    `exists_seq_natLattice_nonempty_interior_closure_sphere`,
    `exists_linearIndependent_rat_of_isOpen_sphere`,
    `exists_cube_subset_radial_cone_of_isOpen_sphere`, `sphereHomeomorphOfCLE`,
    `nonempty_interior_closure_image_sphereHomeomorphOfCLE`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2011_08530

/-! ### 1. Integer and nonnegative-integer lattice embeddings and subsets -/

section Lattice

variable {d : ℕ}

@[simp, grind =]
theorem intVec_eq_zero_iff {k : Fin d → ℤ} :
    DiscreteConvolution.intVec k = 0 ↔ k = 0 :=
  ⟨fun h ↦ DiscreteConvolution.intVec_injective (h.trans DiscreteConvolution.intVec_zero.symm),
    fun h ↦ h ▸ DiscreteConvolution.intVec_zero⟩

/-- Embed a nonnegative integer lattice vector `k : Fin d → ℕ` into
`EuclideanSpace ℝ (Fin d)`. -/
def natVec (k : Fin d → ℕ) : EuclideanSpace ℝ (Fin d) :=
  DiscreteConvolution.intVec (fun i ↦ (k i : ℤ))

/-- Definitional equation for `natVec`. -/
theorem natVec_def (k : Fin d → ℕ) :
    natVec k = DiscreteConvolution.intVec (fun i ↦ (k i : ℤ)) := by rfl

@[simp, grind =]
theorem natVec_apply (k : Fin d → ℕ) (i : Fin d) : natVec k i = (k i : ℝ) := by
  rw [natVec_def, DiscreteConvolution.intVec_apply]; norm_cast

@[simp]
theorem natVec_zero : natVec (0 : Fin d → ℕ) = 0 := by ext i; simp

@[simp]
theorem natVec_add (k l : Fin d → ℕ) : natVec (k + l) = natVec k + natVec l := by ext i; simp

/-- `natVec : (Fin d → ℕ) → EuclideanSpace ℝ (Fin d)` is injective. -/
theorem natVec_injective : Function.Injective (natVec (d := d)) := fun _ _ h ↦ by
  ext i
  simpa only [natVec_apply, Nat.cast_inj] using
    congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) h

@[simp, grind =]
theorem natVec_eq_zero_iff {k : Fin d → ℕ} : natVec k = 0 ↔ k = 0 :=
  ⟨fun h ↦ natVec_injective (h.trans natVec_zero.symm), fun h ↦ h ▸ natVec_zero⟩

/-- Coordinate expansion of the Euclidean inner product `⟪natVec k, ξ⟫_ℝ`. -/
theorem inner_natVec (k : Fin d → ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    ⟪natVec k, ξ⟫_ℝ = ∑ i : Fin d, (k i : ℝ) * ξ i := by
  rw [natVec_def, DiscreteConvolution.inner_intVec]
  exact Finset.sum_congr rfl fun i _ ↦ by norm_cast

/-- The integer lattice $\mathbb{Z}^d$ inside `EuclideanSpace ℝ (Fin d)`. -/
def intLattice (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Set.range (DiscreteConvolution.intVec (d := d))

/-- Definitional equation for `intLattice`. -/
theorem intLattice_def (d : ℕ) :
    intLattice d = Set.range (DiscreteConvolution.intVec (d := d)) := by rfl

@[simp, grind =]
theorem mem_intLattice_iff {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ intLattice d ↔ ∃ k : Fin d → ℤ, DiscreteConvolution.intVec k = x := by rfl

/-- Every embedded integer vector `intVec k` belongs to `intLattice d`. -/
theorem intVec_mem_intLattice (k : Fin d → ℤ) :
    DiscreteConvolution.intVec k ∈ intLattice d := ⟨k, rfl⟩

/-- The origin belongs to `intLattice d`. -/
theorem zero_mem_intLattice : (0 : EuclideanSpace ℝ (Fin d)) ∈ intLattice d :=
  ⟨0, DiscreteConvolution.intVec_zero⟩

/-- The punctured integer lattice $\mathbb{Z}^d \setminus \{0\}$ in `EuclideanSpace ℝ (Fin d)`. -/
def nonzeroIntLattice (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  intLattice d \ {0}

/-- Definitional equation for `nonzeroIntLattice`. -/
theorem nonzeroIntLattice_def (d : ℕ) : nonzeroIntLattice d = intLattice d \ {0} := by rfl

@[simp, grind =]
theorem mem_nonzeroIntLattice_iff {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ nonzeroIntLattice d ↔ x ∈ intLattice d ∧ x ≠ 0 := by
  rw [nonzeroIntLattice_def, Set.mem_sdiff_singleton]

/-- Existential characterization of membership in `nonzeroIntLattice d`. -/
theorem mem_nonzeroIntLattice_iff_exists {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ nonzeroIntLattice d ↔
      ∃ k : Fin d → ℤ, k ≠ 0 ∧ DiscreteConvolution.intVec k = x := by
  rw [mem_nonzeroIntLattice_iff, mem_intLattice_iff]
  exact ⟨fun ⟨⟨k, hk⟩, hx0⟩ ↦ ⟨k, fun h ↦ hx0 (hk ▸ intVec_eq_zero_iff.mpr h), hk⟩,
    fun ⟨k, hk, hkx⟩ ↦ ⟨⟨k, hkx⟩, hkx ▸ intVec_eq_zero_iff.not.mpr hk⟩⟩

/-- `intVec k` belongs to `nonzeroIntLattice d` if and only if `k ≠ 0`. -/
theorem intVec_mem_nonzeroIntLattice_iff {k : Fin d → ℤ} :
    DiscreteConvolution.intVec k ∈ nonzeroIntLattice d ↔ k ≠ 0 := by
  simp [mem_nonzeroIntLattice_iff]

/-- The origin does not belong to `nonzeroIntLattice d`. -/
theorem zero_notMem_nonzeroIntLattice :
    (0 : EuclideanSpace ℝ (Fin d)) ∉ nonzeroIntLattice d := by simp [mem_nonzeroIntLattice_iff]

/-- `nonzeroIntLattice d` is contained in `intLattice d`. -/
theorem nonzeroIntLattice_subset_intLattice : nonzeroIntLattice d ⊆ intLattice d := by
  rw [nonzeroIntLattice_def]; exact Set.sdiff_subset

/-- The nonnegative integer orthant lattice $\mathbb{N}_0^d$ in `EuclideanSpace ℝ (Fin d)`. -/
def natLattice (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  Set.range (natVec (d := d))

/-- Definitional equation for `natLattice`. -/
theorem natLattice_def (d : ℕ) : natLattice d = Set.range (natVec (d := d)) := by rfl

@[simp, grind =]
theorem mem_natLattice_iff {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ natLattice d ↔ ∃ k : Fin d → ℕ, natVec k = x := by rfl

/-- Every embedded nonnegative integer vector `natVec k` belongs to `natLattice d`. -/
theorem natVec_mem_natLattice (k : Fin d → ℕ) : natVec k ∈ natLattice d := ⟨k, rfl⟩

/-- The origin belongs to `natLattice d`. -/
theorem zero_mem_natLattice : (0 : EuclideanSpace ℝ (Fin d)) ∈ natLattice d := ⟨0, natVec_zero⟩

/-- `natLattice d` is contained in `intLattice d`. -/
theorem natLattice_subset_intLattice : natLattice d ⊆ intLattice d := by
  rintro _ ⟨k, rfl⟩; exact ⟨fun i ↦ (k i : ℤ), rfl⟩

/-- Distinct integer lattice points are at Euclidean distance at least `1`. -/
theorem one_le_norm_intVec_sub_of_ne {k l : Fin d → ℤ} (h : k ≠ l) :
    1 ≤ ‖DiscreteConvolution.intVec k - DiscreteConvolution.intVec l‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  have h1 : (1 : ℤ) ≤ |k i - l i| := Int.one_le_abs (sub_ne_zero.mpr hi)
  have hcast : (1 : ℝ) ≤ ‖(DiscreteConvolution.intVec k - DiscreteConvolution.intVec l) i‖ := by
    rw [PiLp.sub_apply, DiscreteConvolution.intVec_apply, DiscreteConvolution.intVec_apply,
      Real.norm_eq_abs, ← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast h1
  exact hcast.trans
    (PiLp.norm_apply_le (DiscreteConvolution.intVec k - DiscreteConvolution.intVec l) i)

/-- Every subset of `intLattice d` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_of_subset_intLattice {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S ⊆ intLattice d) : IsClosed S := by
  refine IsSeqClosed.isClosed fun u x hu hx ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx.cauchySeq 1 zero_lt_one
  have hconst : ∀ n ≥ N, u n = u N := fun n hn ↦ by
    obtain ⟨kn, hkn⟩ := hS (hu n)
    obtain ⟨kN, hkN⟩ := hS (hu N)
    have hdist := hN n hn N le_rfl
    rw [← hkn, ← hkN, dist_eq_norm] at hdist
    have hkeq : kn = kN := by
      by_contra hne
      exact (one_le_norm_intVec_sub_of_ne hne).not_gt hdist
    rw [← hkn, ← hkN, hkeq]
  have hlim : Tendsto u atTop (𝓝 (u N)) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ (hconst n hn).symm⟩)
  exact tendsto_nhds_unique hx hlim ▸ hu N

/-- Every subset of `intLattice d` is Borel measurable in `EuclideanSpace ℝ (Fin d)`. -/
theorem measurableSet_of_subset_intLattice {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : S ⊆ intLattice d) : MeasurableSet S :=
  (isClosed_of_subset_intLattice hS).measurableSet

/-- `intLattice d` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_intLattice : IsClosed (intLattice d) :=
  isClosed_of_subset_intLattice Subset.rfl

/-- `nonzeroIntLattice d` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_nonzeroIntLattice : IsClosed (nonzeroIntLattice d) :=
  isClosed_of_subset_intLattice nonzeroIntLattice_subset_intLattice

/-- `natLattice d` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_natLattice : IsClosed (natLattice d) :=
  isClosed_of_subset_intLattice natLattice_subset_intLattice

/-- `intLattice d` is measurable in `EuclideanSpace ℝ (Fin d)`. -/
theorem measurableSet_intLattice : MeasurableSet (intLattice d) :=
  isClosed_intLattice.measurableSet

/-- `nonzeroIntLattice d` is measurable in `EuclideanSpace ℝ (Fin d)`. -/
theorem measurableSet_nonzeroIntLattice : MeasurableSet (nonzeroIntLattice d) :=
  isClosed_nonzeroIntLattice.measurableSet

/-- `natLattice d` is measurable in `EuclideanSpace ℝ (Fin d)`. -/
theorem measurableSet_natLattice : MeasurableSet (natLattice d) :=
  isClosed_natLattice.measurableSet

private theorem support_subset_closed_iff (μ : Measure (EuclideanSpace ℝ (Fin d)))
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsClosed S) :
    μ.support ⊆ S ↔ μ Sᶜ = 0 :=
  ⟨fun h ↦ measure_mono_null (Set.compl_subset_compl.mpr h) μ.measure_compl_support,
    fun h ↦ μ.support_subset_of_isClosed hS (mem_ae_iff.mpr h)⟩

/-- The topological support of `μ` lies in `intLattice d` iff `(intLattice d)ᶜ` is `μ`-null. -/
theorem support_subset_intLattice_iff (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    μ.support ⊆ intLattice d ↔ μ (intLattice d)ᶜ = 0 :=
  support_subset_closed_iff μ isClosed_intLattice

/-- The topological support of `μ` lies in `nonzeroIntLattice d` iff `(nonzeroIntLattice d)ᶜ` is
`μ`-null. -/
theorem support_subset_nonzeroIntLattice_iff (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    μ.support ⊆ nonzeroIntLattice d ↔ μ (nonzeroIntLattice d)ᶜ = 0 :=
  support_subset_closed_iff μ isClosed_nonzeroIntLattice

/-- The topological support of `μ` lies in `natLattice d` iff `(natLattice d)ᶜ` is `μ`-null. -/
theorem support_subset_natLattice_iff (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    μ.support ⊆ natLattice d ↔ μ (natLattice d)ᶜ = 0 :=
  support_subset_closed_iff μ isClosed_natLattice

/-- For a signed measure `ν`, `ν.variation.support ⊆ nonzeroIntLattice d` iff
`ν.variation (nonzeroIntLattice d)ᶜ = 0`. -/
theorem variation_support_subset_nonzeroIntLattice_iff
    (ν : SignedMeasure (EuclideanSpace ℝ (Fin d))) :
    ν.variation.support ⊆ nonzeroIntLattice d ↔ ν.variation (nonzeroIntLattice d)ᶜ = 0 :=
  support_subset_nonzeroIntLattice_iff ν.variation

/-- If `ν.variation (nonzeroIntLattice d)ᶜ = 0`, then `ν {0} = 0`. -/
theorem signedMeasure_singleton_zero_of_variation_compl_nonzeroIntLattice
    {ν : SignedMeasure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.variation (nonzeroIntLattice d)ᶜ = 0) : ν {0} = 0 := by
  apply SignedMeasure.null_of_totalVariation_zero
  rw [SignedMeasure.totalVariation_eq_variation]
  exact measure_mono_null (Set.singleton_subset_iff.mpr zero_notMem_nonzeroIntLattice) hν

/-- If `ν.variation (nonzeroIntLattice d)ᶜ = 0`, then `(nonzeroIntLattice d)ᶜ` is null for
`ν.toJordanDecomposition.posPart`. -/
theorem posPart_compl_nonzeroIntLattice_of_variation
    {ν : SignedMeasure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.variation (nonzeroIntLattice d)ᶜ = 0) :
    ν.toJordanDecomposition.posPart (nonzeroIntLattice d)ᶜ = 0 := by
  rw [← SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation,
    add_apply, add_eq_zero] at hν
  exact hν.1

/-- If `ν.variation (nonzeroIntLattice d)ᶜ = 0`, then `(nonzeroIntLattice d)ᶜ` is null for
`ν.toJordanDecomposition.negPart`. -/
theorem negPart_compl_nonzeroIntLattice_of_variation
    {ν : SignedMeasure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.variation (nonzeroIntLattice d)ᶜ = 0) :
    ν.toJordanDecomposition.negPart (nonzeroIntLattice d)ᶜ = 0 := by
  rw [← SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation,
    add_apply, add_eq_zero] at hν
  exact hν.2

/-- If `ν.variation (nonzeroIntLattice d)ᶜ = 0`, then `ν.toJordanDecomposition.posPart.support`
lies in `nonzeroIntLattice d`. -/
theorem posPart_support_subset_nonzeroIntLattice_of_variation
    {ν : SignedMeasure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.variation (nonzeroIntLattice d)ᶜ = 0) :
    ν.toJordanDecomposition.posPart.support ⊆ nonzeroIntLattice d :=
  (support_subset_nonzeroIntLattice_iff _).mpr (posPart_compl_nonzeroIntLattice_of_variation hν)

/-- If `ν.variation (nonzeroIntLattice d)ᶜ = 0`, then `ν.toJordanDecomposition.negPart.support`
lies in `nonzeroIntLattice d`. -/
theorem negPart_support_subset_nonzeroIntLattice_of_variation
    {ν : SignedMeasure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.variation (nonzeroIntLattice d)ᶜ = 0) :
    ν.toJordanDecomposition.negPart.support ⊆ nonzeroIntLattice d :=
  (support_subset_nonzeroIntLattice_iff _).mpr (negPart_compl_nonzeroIntLattice_of_variation hν)

end Lattice

/-! ### 2. $\mathbb{Z}^d$-valued distributions and `AddLpOneAlgebra (Fin d → ℤ)` bridge -/

section WienerBridge

variable {d : ℕ}

private theorem measure_eq_inter_of_compl_null {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Set α) {t : Set α} (ht : μ tᶜ = 0) : μ s = μ (s ∩ t) := by
  refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
  calc
    μ s = μ ((s ∩ t) ∪ (s ∩ tᶜ)) := by rw [Set.inter_union_compl]
    _ ≤ μ (s ∩ t) + μ (s ∩ tᶜ) := measure_union_le _ _
    _ ≤ μ (s ∩ t) + 0 := add_le_add_right (ht ▸ measure_mono Set.inter_subset_right) _
    _ = μ (s ∩ t) := add_zero _

/-- For any finite Borel measure `μ` on `EuclideanSpace ℝ (Fin d)`, the lattice atom masses
`n ↦ μ.real {intVec n}` are unconditionally summable. -/
theorem summable_measureReal_intVec (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] :
    Summable fun n : Fin d → ℤ ↦ μ.real {DiscreteConvolution.intVec n} := by
  refine summable_of_sum_le (fun _ ↦ measureReal_nonneg) (c := μ.real Set.univ) fun s ↦ ?_
  have hdisj : (s : Set (Fin d → ℤ)).PairwiseDisjoint
      (fun n : Fin d → ℤ ↦ ({DiscreteConvolution.intVec n} : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun m _ n _ hmn ↦ Set.disjoint_singleton.mpr fun h ↦
      hmn (DiscreteConvolution.intVec_injective h)
  rw [← measureReal_biUnion_finset hdisj fun _ _ ↦ measurableSet_singleton _]
  exact measureReal_mono (Set.subset_univ _)

/-- The complex-cast lattice atom masses of a finite measure belong to `lp (fun _ ↦ ℂ) 1`. -/
theorem memℓp_one_measureReal_intVec (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] :
    Memℓp (fun n : Fin d → ℤ ↦ (μ.real {DiscreteConvolution.intVec n} : ℂ)) 1 := by
  refine memℓp_gen ?_
  simpa [Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg] using
    summable_measureReal_intVec μ

/-- Map a finite measure `μ` on `EuclideanSpace ℝ (Fin d)` to `AddLpOneAlgebra (Fin d → ℤ)` with
`n`-th coefficient `(μ.real {intVec n} : ℂ)` (returning `0` if `μ` is not finite). -/
def intLatticeLpOne (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    DiscreteConvolution.AddLpOneAlgebra (Fin d → ℤ) :=
  let := Classical.propDecidable (IsFiniteMeasure μ)
  if h : IsFiniteMeasure μ then
    DiscreteConvolution.AddLpOneAlgebra.toConv
      ⟨fun n ↦ (μ.real {DiscreteConvolution.intVec n} : ℂ),
        @memℓp_one_measureReal_intVec d μ h⟩
  else 0

/-- Definitional equation for `intLatticeLpOne` under `[IsFiniteMeasure μ]`. -/
theorem intLatticeLpOne_def (μ : Measure (EuclideanSpace ℝ (Fin d))) [h : IsFiniteMeasure μ] :
    intLatticeLpOne μ =
      DiscreteConvolution.AddLpOneAlgebra.toConv
        ⟨fun n ↦ (μ.real {DiscreteConvolution.intVec n} : ℂ),
          memℓp_one_measureReal_intVec μ⟩ := by
  unfold intLatticeLpOne; exact dite_eq_left h

/-- When `μ` is not finite, `intLatticeLpOne μ` defaults to `0`. -/
theorem intLatticeLpOne_of_not_isFiniteMeasure {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (h : ¬ IsFiniteMeasure μ) : intLatticeLpOne μ = 0 := by
  unfold intLatticeLpOne; exact dite_eq_right h

@[simp, grind =]
theorem ofConv_intLatticeLpOne_apply (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] (n : Fin d → ℤ) :
    (intLatticeLpOne μ).ofConv n = (μ.real {DiscreteConvolution.intVec n} : ℂ) := by
  rw [intLatticeLpOne_def, DiscreteConvolution.AddLpOneAlgebra.ofConv_toConv]

/-- Every measure `μ` on `EuclideanSpace ℝ (Fin d)` with `μ (intLattice d)ᶜ = 0` decomposes as the
countable Dirac sum `∑ n : Fin d → ℤ, μ {intVec n} • Measure.dirac (intVec n)`. -/
theorem eq_sum_dirac_intVec {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : μ (intLattice d)ᶜ = 0) :
    μ = Measure.sum fun n : Fin d → ℤ ↦
      μ {DiscreteConvolution.intVec n} • Measure.dirac (DiscreteConvolution.intVec n) := by
  ext s hs
  rw [Measure.sum_apply _ hs, measure_eq_inter_of_compl_null s hμ]
  have hunion : s ∩ intLattice d = ⋃ n : Fin d → ℤ, s ∩ {DiscreteConvolution.intVec n} := by
    ext x; simp [mem_intLattice_iff, eq_comm]
  have hdisj : Pairwise fun m n : Fin d → ℤ ↦
      Disjoint (s ∩ {DiscreteConvolution.intVec m}) (s ∩ {DiscreteConvolution.intVec n}) :=
    fun m n hmn ↦ Disjoint.mono Set.inter_subset_right Set.inter_subset_right
      (Set.disjoint_singleton.mpr fun h ↦ hmn (DiscreteConvolution.intVec_injective h))
  rw [hunion, measure_iUnion hdisj fun _ ↦ hs.inter (measurableSet_singleton _)]
  refine tsum_congr fun n ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  by_cases hn : DiscreteConvolution.intVec n ∈ s
  · rw [Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hn),
      Set.indicator_of_mem hn, Pi.one_apply, mul_one]
  · rw [Set.inter_singleton_eq_empty.mpr hn, measure_empty, Set.indicator_of_notMem hn, mul_zero]

/-- For a finite measure `μ` concentrated on `intLattice d`, `n ↦ μ.real {intVec n}` sums
unconditionally to `μ.real Set.univ`. -/
theorem hasSum_measureReal_intVec {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure μ] (hμ : μ (intLattice d)ᶜ = 0) :
    HasSum (fun n : Fin d → ℤ ↦ μ.real {DiscreteConvolution.intVec n}) (μ.real Set.univ) := by
  have huniv : μ Set.univ = ∑' n : Fin d → ℤ, μ {DiscreteConvolution.intVec n} := by
    conv_lhs => rw [eq_sum_dirac_intVec hμ]
    rw [Measure.sum_apply _ MeasurableSet.univ]
    exact tsum_congr fun _ ↦ by simp
  have hreal : μ.real Set.univ = ∑' n : Fin d → ℤ, μ.real {DiscreteConvolution.intVec n} := by
    rw [measureReal_def, huniv, ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top μ _]; rfl
  exact hreal ▸ (summable_measureReal_intVec μ).hasSum

/-- Exact Fourier–Wiener identification: for any finite measure `μ` on `EuclideanSpace ℝ (Fin d)`
with `μ (intLattice d)ᶜ = 0`, `charFun μ` coincides everywhere with
`DiscreteConvolution.torusFourierEval (intLatticeLpOne μ)`. -/
theorem charFun_eq_torusFourierEval_intLatticeLpOne
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hμ : μ (intLattice d)ᶜ = 0) (z : EuclideanSpace ℝ (Fin d)) :
    charFun μ z = DiscreteConvolution.torusFourierEval (intLatticeLpOne μ) z := by
  rw [charFun_apply, DiscreteConvolution.torusFourierEval_def]
  conv_lhs => rw [eq_sum_dirac_intVec hμ]
  rw [integral_sum_dirac (fun n ↦ measure_ne_top μ {DiscreteConvolution.intVec n})]
  refine tsum_congr fun n ↦ ?_
  rw [ofConv_intLatticeLpOne_apply, Complex.real_smul, measureReal_def, mul_comm _ Complex.I]

private theorem summable_posWeight (c : DiscreteConvolution.AddLpOneAlgebra (Fin d → ℤ)) :
    Summable fun n : Fin d → ℤ ↦ if n = 0 then (0 : ℝ) else max (c.ofConv n).re 0 := by
  refine Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) (fun n ↦ ?_)
    c.summable_norm_ofConv
  split_ifs
  · exact norm_nonneg _
  · exact max_le (Complex.re_le_norm (c.ofConv n)) (norm_nonneg _)

private theorem summable_negWeight (c : DiscreteConvolution.AddLpOneAlgebra (Fin d → ℤ)) :
    Summable fun n : Fin d → ℤ ↦ if n = 0 then (0 : ℝ) else max (-(c.ofConv n).re) 0 := by
  refine Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity) (fun n ↦ ?_)
    c.summable_norm_ofConv
  split_ifs
  · exact norm_nonneg _
  · exact max_le ((neg_le_abs _).trans (Complex.abs_re_le_norm (c.ofConv n))) (norm_nonneg _)

/-- Positive-part lattice measure associated to `c : AddLpOneAlgebra (Fin d → ℤ)` on
`(Fin d → ℤ) \ {0}`. -/
def realEll1PosMeasure (c : DiscreteConvolution.AddLpOneAlgebra (Fin d → ℤ)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.sum fun n : Fin d → ℤ ↦
    ENNReal.ofReal (if n = 0 then 0 else max (c.ofConv n).re 0) •
      Measure.dirac (DiscreteConvolution.intVec n)

/-- Definitional equation for `realEll1PosMeasure`. -/
theorem realEll1PosMeasure_def (c : DiscreteConvolution.AddLpOneAlgebra (Fin d → ℤ)) :
    realEll1PosMeasure c =
      Measure.sum fun n : Fin d → ℤ ↦
        ENNReal.ofReal (if n = 0 then 0 else max (c.ofConv n).re 0) •
          Measure.dirac (DiscreteConvolution.intVec n) := by rfl

/-- Negative-part lattice measure associated to `c : AddLpOneAlgebra (Fin d → ℤ)` on
`(Fin d → ℤ) \ {0}`. -/
def realEll1NegMeasure (c : DiscreteConvolution.AddLpOneAlgebra (Fin d → ℤ)) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.sum fun n : Fin d → ℤ ↦
    ENNReal.ofReal (if n = 0 then 0 else max (-(c.ofConv n).re) 0) •
      Measure.dirac (DiscreteConvolution.intVec n)

/-- Definitional equation for `realEll1NegMeasure`. -/
theorem realEll1NegMeasure_def (c : DiscreteConvolution.AddLpOneAlgebra (Fin d → ℤ)) :
    realEll1NegMeasure c =
      Measure.sum fun n : Fin d → ℤ ↦
        ENNReal.ofReal (if n = 0 then 0 else max (-(c.ofConv n).re) 0) •
          Measure.dirac (DiscreteConvolution.intVec n) := by rfl

/-- `realEll1PosMeasure c` is a finite measure on `EuclideanSpace ℝ (Fin d)`. -/
instance instIsFiniteMeasureRealEll1PosMeasure
    (c : DiscreteConvolution.AddLpOneAlgebra (Fin d → ℤ)) :
    IsFiniteMeasure (realEll1PosMeasure c) where
  measure_univ_lt_top := by
    rw [realEll1PosMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by split_ifs <;> positivity)
      (summable_posWeight c)]
    exact ENNReal.ofReal_lt_top

/-- `realEll1NegMeasure c` is a finite measure on `EuclideanSpace ℝ (Fin d)`. -/
instance instIsFiniteMeasureRealEll1NegMeasure
    (c : DiscreteConvolution.AddLpOneAlgebra (Fin d → ℤ)) :
    IsFiniteMeasure (realEll1NegMeasure c) where
  measure_univ_lt_top := by
    rw [realEll1NegMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by split_ifs <;> positivity)
      (summable_negWeight c)]
    exact ENNReal.ofReal_lt_top

private theorem mutuallySingular_realEll1PosMeasure_realEll1NegMeasure
    (c : DiscreteConvolution.AddLpOneAlgebra (Fin d → ℤ)) :
    realEll1PosMeasure c ⟂ₘ realEll1NegMeasure c := by
  let P : Set (EuclideanSpace ℝ (Fin d)) :=
    {x | ∃ n : Fin d → ℤ,
      0 < (if n = 0 then (0 : ℝ) else max (c.ofConv n).re 0) ∧ DiscreteConvolution.intVec n = x}
  have hP_meas : MeasurableSet P :=
    measurableSet_of_subset_intLattice fun _ ⟨n, _, hx⟩ ↦ ⟨n, hx⟩
  refine ⟨Pᶜ, hP_meas.compl, ?_, ?_⟩
  · rw [realEll1PosMeasure_def, Measure.sum_apply _ hP_meas.compl, tsum_eq_zero_iff]
    intro n
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hP_meas.compl]
    by_cases hpos : 0 < (if n = 0 then (0 : ℝ) else max (c.ofConv n).re 0)
    · have hmem : DiscreteConvolution.intVec n ∉ Pᶜ := fun h ↦ h ⟨n, hpos, rfl⟩
      rw [Set.indicator_of_notMem hmem, mul_zero]
    · rw [ENNReal.ofReal_of_nonpos (not_lt.mp hpos), zero_mul]
  · rw [compl_compl, realEll1NegMeasure_def, Measure.sum_apply _ hP_meas, tsum_eq_zero_iff]
    intro n
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hP_meas]
    by_cases hmem : DiscreteConvolution.intVec n ∈ P
    · rcases hmem with ⟨m, hmpos, hmn⟩
      have hmeq : m = n := DiscreteConvolution.intVec_injective hmn
      subst hmeq
      have hn0 : m ≠ 0 := by rintro rfl; simp at hmpos
      rw [ite_eq_right hn0] at hmpos
      have hre : 0 < (c.ofConv m).re :=
        lt_of_not_ge fun hle ↦ hmpos.not_ge (max_eq_right hle).le
      rw [ite_eq_right hn0, max_eq_right (neg_nonpos.mpr hre.le), ENNReal.ofReal_zero, zero_mul]
    · rw [Set.indicator_of_notMem hmem, mul_zero]

/-- Canonical finite signed measure on `EuclideanSpace ℝ (Fin d)` associated to
`c : AddLpOneAlgebra (Fin d → ℤ)` by placing signed weight `(c.ofConv n).re` at `intVec n` for
every `n ≠ 0` and weight `0` at the origin. -/
def signedMeasureOfRealEll1 (c : DiscreteConvolution.AddLpOneAlgebra (Fin d → ℤ)) :
    SignedMeasure (EuclideanSpace ℝ (Fin d)) :=
  (realEll1PosMeasure c).toSignedMeasure - (realEll1NegMeasure c).toSignedMeasure

/-- Definitional equation for `signedMeasureOfRealEll1`. -/
theorem signedMeasureOfRealEll1_def (c : DiscreteConvolution.AddLpOneAlgebra (Fin d → ℤ)) :
    signedMeasureOfRealEll1 c =
      (realEll1PosMeasure c).toSignedMeasure - (realEll1NegMeasure c).toSignedMeasure := by rfl

private def realEll1JordanDecomposition (c : DiscreteConvolution.AddLpOneAlgebra (Fin d → ℤ)) :
    JordanDecomposition (EuclideanSpace ℝ (Fin d)) where
  posPart := realEll1PosMeasure c
  negPart := realEll1NegMeasure c
  mutuallySingular := mutuallySingular_realEll1PosMeasure_realEll1NegMeasure c

private theorem toJordanDecomposition_signedMeasureOfRealEll1
    (c : DiscreteConvolution.AddLpOneAlgebra (Fin d → ℤ)) :
    (signedMeasureOfRealEll1 c).toJordanDecomposition = realEll1JordanDecomposition c :=
  SignedMeasure.toJordanDecomposition_eq rfl

/-- The Jordan positive part of `signedMeasureOfRealEll1 c` equals `realEll1PosMeasure c`. -/
@[simp]
theorem posPart_signedMeasureOfRealEll1 (c : DiscreteConvolution.AddLpOneAlgebra (Fin d → ℤ)) :
    (signedMeasureOfRealEll1 c).toJordanDecomposition.posPart = realEll1PosMeasure c := by
  rw [toJordanDecomposition_signedMeasureOfRealEll1]; rfl

/-- The Jordan negative part of `signedMeasureOfRealEll1 c` equals `realEll1NegMeasure c`. -/
@[simp]
theorem negPart_signedMeasureOfRealEll1 (c : DiscreteConvolution.AddLpOneAlgebra (Fin d → ℤ)) :
    (signedMeasureOfRealEll1 c).toJordanDecomposition.negPart = realEll1NegMeasure c := by
  rw [toJordanDecomposition_signedMeasureOfRealEll1]; rfl

/-- Evaluation of `realEll1PosMeasure c` on any lattice singleton `{intVec n}`. -/
@[simp, grind =]
theorem realEll1PosMeasure_singleton_intVec
    (c : DiscreteConvolution.AddLpOneAlgebra (Fin d → ℤ)) (n : Fin d → ℤ) :
    realEll1PosMeasure c {DiscreteConvolution.intVec n} =
      ENNReal.ofReal (if n = 0 then 0 else max (c.ofConv n).re 0) := by
  rw [realEll1PosMeasure_def, Measure.sum_apply _ (measurableSet_singleton _),
    tsum_eq_single n (fun m hmn ↦ by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr fun h ↦
          hmn (DiscreteConvolution.intVec_injective h)), mul_zero])]
  simp

/-- Evaluation of `realEll1NegMeasure c` on any lattice singleton `{intVec n}`. -/
@[simp, grind =]
theorem realEll1NegMeasure_singleton_intVec
    (c : DiscreteConvolution.AddLpOneAlgebra (Fin d → ℤ)) (n : Fin d → ℤ) :
    realEll1NegMeasure c {DiscreteConvolution.intVec n} =
      ENNReal.ofReal (if n = 0 then 0 else max (-(c.ofConv n).re) 0) := by
  rw [realEll1NegMeasure_def, Measure.sum_apply _ (measurableSet_singleton _),
    tsum_eq_single n (fun m hmn ↦ by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr fun h ↦
          hmn (DiscreteConvolution.intVec_injective h)), mul_zero])]
  simp

/-- Evaluation of `signedMeasureOfRealEll1 c` on any lattice singleton `{intVec n}`. -/
@[simp, grind =]
theorem signedMeasureOfRealEll1_singleton_intVec
    (c : DiscreteConvolution.AddLpOneAlgebra (Fin d → ℤ)) (n : Fin d → ℤ) :
    signedMeasureOfRealEll1 c {DiscreteConvolution.intVec n} =
      if n = 0 then 0 else (c.ofConv n).re := by
  rw [signedMeasureOfRealEll1_def, Measure.toSignedMeasure_sub_apply (measurableSet_singleton _),
    measureReal_def, measureReal_def, realEll1PosMeasure_singleton_intVec,
    realEll1NegMeasure_singleton_intVec,
    ENNReal.toReal_ofReal (by split_ifs <;> positivity),
    ENNReal.toReal_ofReal (by split_ifs <;> positivity)]
  split_ifs
  · simp
  · exact max_zero_sub_max_neg_zero_eq_self (c.ofConv n).re

/-- When `c.ofConv 0 = 0`, `signedMeasureOfRealEll1 c` evaluates to `(c.ofConv n).re` at every
lattice point `intVec n`. -/
theorem signedMeasureOfRealEll1_singleton_intVec_of_ofConv_zero
    {c : DiscreteConvolution.AddLpOneAlgebra (Fin d → ℤ)} (hc0 : c.ofConv 0 = 0)
    (n : Fin d → ℤ) :
    signedMeasureOfRealEll1 c {DiscreteConvolution.intVec n} = (c.ofConv n).re := by
  rw [signedMeasureOfRealEll1_singleton_intVec]
  split_ifs with hn
  · simp [hn, hc0]
  · rfl

/-- The variation of `signedMeasureOfRealEll1 c` vanishes outside `nonzeroIntLattice d`. -/
@[simp]
theorem variation_signedMeasureOfRealEll1_compl_nonzeroIntLattice
    (c : DiscreteConvolution.AddLpOneAlgebra (Fin d → ℤ)) :
    (signedMeasureOfRealEll1 c).variation (nonzeroIntLattice d)ᶜ = 0 := by
  rw [← SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation,
    posPart_signedMeasureOfRealEll1, negPart_signedMeasureOfRealEll1]
  have hmeas : MeasurableSet (nonzeroIntLattice d)ᶜ := measurableSet_nonzeroIntLattice.compl
  rw [add_apply, add_eq_zero]
  constructor
  · rw [realEll1PosMeasure_def, Measure.sum_apply _ hmeas, tsum_eq_zero_iff]
    intro n
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hmeas]
    by_cases hn : n = 0
    · simp [hn]
    · rw [Set.indicator_of_notMem (by simp [hn]), mul_zero]
  · rw [realEll1NegMeasure_def, Measure.sum_apply _ hmeas, tsum_eq_zero_iff]
    intro n
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hmeas]
    by_cases hn : n = 0
    · simp [hn]
    · rw [Set.indicator_of_notMem (by simp [hn]), mul_zero]

/-- The support of `(signedMeasureOfRealEll1 c).variation` lies in `nonzeroIntLattice d`. -/
theorem support_variation_signedMeasureOfRealEll1_subset
    (c : DiscreteConvolution.AddLpOneAlgebra (Fin d → ℤ)) :
    (signedMeasureOfRealEll1 c).variation.support ⊆ nonzeroIntLattice d :=
  (variation_support_subset_nonzeroIntLattice_iff _).mpr
    (variation_signedMeasureOfRealEll1_compl_nonzeroIntLattice c)

/-- `signedMeasureOfRealEll1 c` assigns zero mass to `{0}`. -/
@[simp]
theorem signedMeasureOfRealEll1_singleton_zero
    (c : DiscreteConvolution.AddLpOneAlgebra (Fin d → ℤ)) :
    signedMeasureOfRealEll1 c {0} = 0 :=
  signedMeasure_singleton_zero_of_variation_compl_nonzeroIntLattice
    (variation_signedMeasureOfRealEll1_compl_nonzeroIntLattice c)

private theorem integral_posPart_sub_negPart_signedMeasureOfRealEll1_aux
    {c : DiscreteConvolution.AddLpOneAlgebra (Fin d → ℤ)} (him : ∀ n, (c.ofConv n).im = 0)
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hbdd : ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) :
    (∫ x, g x ∂(signedMeasureOfRealEll1 c).toJordanDecomposition.posPart) -
      (∫ x, g x ∂(signedMeasureOfRealEll1 c).toJordanDecomposition.negPart) =
      ∑' n : Fin d → ℤ, if n = 0 then 0 else c.ofConv n * g (DiscreteConvolution.intVec n) := by
  obtain ⟨C, hC⟩ := hbdd
  rw [posPart_signedMeasureOfRealEll1, negPart_signedMeasureOfRealEll1,
    realEll1PosMeasure_def, realEll1NegMeasure_def,
    integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top),
    integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)]
  have hsum_pos : Summable fun n : Fin d → ℤ ↦
      (ENNReal.ofReal (if n = 0 then 0 else max (c.ofConv n).re 0)).toReal •
        g (DiscreteConvolution.intVec n) := by
    refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_posWeight c).mul_right C)
    have hnn : 0 ≤ if n = 0 then (0 : ℝ) else max (c.ofConv n).re 0 := by split_ifs <;> positivity
    rw [ENNReal.toReal_ofReal hnn, norm_smul, Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (hC _) hnn
  have hsum_neg : Summable fun n : Fin d → ℤ ↦
      (ENNReal.ofReal (if n = 0 then 0 else max (-(c.ofConv n).re) 0)).toReal •
        g (DiscreteConvolution.intVec n) := by
    refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_negWeight c).mul_right C)
    have hnn : 0 ≤ if n = 0 then (0 : ℝ) else max (-(c.ofConv n).re) 0 := by
      split_ifs <;> positivity
    rw [ENNReal.toReal_ofReal hnn, norm_smul, Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (hC _) hnn
  rw [← hsum_pos.tsum_sub hsum_neg]
  refine tsum_congr fun n ↦ ?_
  have hnn_pos : 0 ≤ if n = 0 then (0 : ℝ) else max (c.ofConv n).re 0 := by
    split_ifs <;> positivity
  have hnn_neg : 0 ≤ if n = 0 then (0 : ℝ) else max (-(c.ofConv n).re) 0 := by
    split_ifs <;> positivity
  rw [ENNReal.toReal_ofReal hnn_pos, ENNReal.toReal_ofReal hnn_neg,
    Complex.real_smul, Complex.real_smul, ← sub_mul]
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have hdiff : max (c.ofConv n).re 0 - max (-(c.ofConv n).re) 0 = (c.ofConv n).re :=
      max_zero_sub_max_neg_zero_eq_self (c.ofConv n).re
    have hre : ((c.ofConv n).re : ℂ) = c.ofConv n := by apply Complex.ext <;> simp [him n]
    rw [← Complex.ofReal_sub, hdiff, hre]

/-- Jordan-integral expansion of `signedMeasureOfRealEll1 c` against any bounded function
`g : EuclideanSpace ℝ (Fin d) → ℂ` vanishing at `0` when all coefficients of `c` are real. -/
theorem integral_posPart_sub_negPart_signedMeasureOfRealEll1
    {c : DiscreteConvolution.AddLpOneAlgebra (Fin d → ℤ)} (him : ∀ n, (c.ofConv n).im = 0)
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hbdd : ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) (hg0 : g 0 = 0) :
    (∫ x, g x ∂(signedMeasureOfRealEll1 c).toJordanDecomposition.posPart) -
      (∫ x, g x ∂(signedMeasureOfRealEll1 c).toJordanDecomposition.negPart) =
      ∑' n : Fin d → ℤ, c.ofConv n * g (DiscreteConvolution.intVec n) := by
  rw [integral_posPart_sub_negPart_signedMeasureOfRealEll1_aux him hbdd]
  refine tsum_congr fun n ↦ ?_
  split_ifs with hn
  · simp [hn, DiscreteConvolution.intVec_zero, hg0]
  · rfl

/-- Jordan-integral expansion of `signedMeasureOfRealEll1 c` against any bounded function when
`c.ofConv 0 = 0` and all coefficients of `c` are real. -/
theorem integral_posPart_sub_negPart_signedMeasureOfRealEll1_of_ofConv_zero
    {c : DiscreteConvolution.AddLpOneAlgebra (Fin d → ℤ)}
    (hc0 : c.ofConv 0 = 0) (him : ∀ n, (c.ofConv n).im = 0)
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hbdd : ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) :
    (∫ x, g x ∂(signedMeasureOfRealEll1 c).toJordanDecomposition.posPart) -
      (∫ x, g x ∂(signedMeasureOfRealEll1 c).toJordanDecomposition.negPart) =
      ∑' n : Fin d → ℤ, c.ofConv n * g (DiscreteConvolution.intVec n) := by
  rw [integral_posPart_sub_negPart_signedMeasureOfRealEll1_aux him hbdd]
  refine tsum_congr fun n ↦ ?_
  split_ifs with hn
  · simp [hn, hc0]
  · rfl

/-- Bounded-continuous-function specialization of
`integral_posPart_sub_negPart_signedMeasureOfRealEll1`. -/
theorem integral_posPart_sub_negPart_signedMeasureOfRealEll1_bcf
    {c : DiscreteConvolution.AddLpOneAlgebra (Fin d → ℤ)} (him : ∀ n, (c.ofConv n).im = 0)
    (g : EuclideanSpace ℝ (Fin d) →ᵇ ℂ) (hg0 : g 0 = 0) :
    (∫ x, g x ∂(signedMeasureOfRealEll1 c).toJordanDecomposition.posPart) -
      (∫ x, g x ∂(signedMeasureOfRealEll1 c).toJordanDecomposition.negPart) =
      ∑' n : Fin d → ℤ, c.ofConv n * g (DiscreteConvolution.intVec n) :=
  integral_posPart_sub_negPart_signedMeasureOfRealEll1 him ⟨‖g‖, fun x ↦ g.norm_coe_le_norm x⟩ hg0

/-- Lévy–Khintchine exponential integral identity for `signedMeasureOfRealEll1 c` when all
coefficients of `c` are real. -/
theorem integral_exp_sub_one_signedMeasureOfRealEll1
    {c : DiscreteConvolution.AddLpOneAlgebra (Fin d → ℤ)}
    (him : ∀ n, (c.ofConv n).im = 0) (z : EuclideanSpace ℝ (Fin d)) :
    (∫ x, (Complex.exp (Complex.I * (⟪z, x⟫_ℝ : ℂ)) - 1)
        ∂(signedMeasureOfRealEll1 c).toJordanDecomposition.posPart) -
      (∫ x, (Complex.exp (Complex.I * (⟪z, x⟫_ℝ : ℂ)) - 1)
        ∂(signedMeasureOfRealEll1 c).toJordanDecomposition.negPart) =
      DiscreteConvolution.torusFourierEval c z - DiscreteConvolution.torusFourierEval c 0 := by
  have hbdd : ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖Complex.exp (Complex.I * (⟪z, x⟫_ℝ : ℂ)) - 1‖ ≤ C := by
    refine ⟨2, fun x ↦ ?_⟩
    calc
      ‖Complex.exp (Complex.I * (⟪z, x⟫_ℝ : ℂ)) - 1‖ ≤
          ‖Complex.exp (Complex.I * (⟪z, x⟫_ℝ : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I, norm_one]
      _ = 2 := one_add_one_eq_two
  rw [integral_posPart_sub_negPart_signedMeasureOfRealEll1 him hbdd (by simp),
    DiscreteConvolution.torusFourierEval_def, DiscreteConvolution.torusFourierEval_def]
  have h1 := DiscreteConvolution.summable_torusFourierEval_term c z
  have h2 := DiscreteConvolution.summable_torusFourierEval_term c 0
  rw [← h1.tsum_sub h2]
  refine tsum_congr fun n ↦ ?_
  rw [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    real_inner_comm z, mul_sub, mul_one]

end WienerBridge

/-! ### 3. $\mathbb{Q}$-linear independence and signed-measure atom recovery -/

section LinearIndependentRat

variable {d : ℕ}

/-- If `a : EuclideanSpace ℝ (Fin d)` has $\mathbb{Q}$-linearly independent coordinates, then
`⟪a, intVec n⟫_ℝ = 0` iff `n = 0`. -/
theorem inner_intVec_eq_zero_iff_of_linearIndependent_rat
    {a : EuclideanSpace ℝ (Fin d)} (ha : LinearIndependent ℚ (fun i : Fin d ↦ a i))
    {n : Fin d → ℤ} :
    ⟪a, DiscreteConvolution.intVec n⟫_ℝ = 0 ↔ n = 0 := by
  constructor
  · intro h0
    rw [real_inner_comm, DiscreteConvolution.inner_intVec] at h0
    have hq : ∑ i : Fin d, (n i : ℚ) • a i = 0 := by
      simpa only [Rat.smul_def, Rat.cast_intCast] using h0
    ext i
    exact_mod_cast Fintype.linearIndependent_iff.mp ha (fun j ↦ (n j : ℚ)) hq i
  · rintro rfl; simp

/-- If `a : EuclideanSpace ℝ (Fin d)` has $\mathbb{Q}$-linearly independent coordinates, then
`⟪a, intVec n⟫_ℝ ≠ 0` for every nonzero `n : Fin d → ℤ`. -/
theorem inner_intVec_ne_zero_of_linearIndependent_rat
    {a : EuclideanSpace ℝ (Fin d)} (ha : LinearIndependent ℚ (fun i : Fin d ↦ a i))
    {n : Fin d → ℤ} (hn : n ≠ 0) :
    ⟪a, DiscreteConvolution.intVec n⟫_ℝ ≠ 0 :=
  (inner_intVec_eq_zero_iff_of_linearIndependent_rat ha).not.mpr hn

/-- If `a : EuclideanSpace ℝ (Fin d)` has $\mathbb{Q}$-linearly independent coordinates, then the
linear projection `n ↦ ⟪a, intVec n⟫_ℝ` is injective on `Fin d → ℤ`. -/
theorem inner_intVec_injective_of_linearIndependent_rat
    {a : EuclideanSpace ℝ (Fin d)} (ha : LinearIndependent ℚ (fun i : Fin d ↦ a i)) :
    Function.Injective (fun n : Fin d → ℤ ↦ ⟪a, DiscreteConvolution.intVec n⟫_ℝ) := by
  intro m n hmn
  have hsub : ⟪a, DiscreteConvolution.intVec (m - n)⟫_ℝ = 0 := by
    rw [DiscreteConvolution.intVec_sub, inner_sub_right, sub_eq_zero]; exact hmn
  exact sub_eq_zero.mp ((inner_intVec_eq_zero_iff_of_linearIndependent_rat ha).mp hsub)

/-- Under $\mathbb{Q}$-linear independence of `a`, the fiber of `x ↦ ⟪a, x⟫_ℝ` over
`⟪a, intVec n⟫_ℝ` intersects `intLattice d` solely at `{intVec n}`. -/
theorem preimage_inner_inter_intLattice
    {a : EuclideanSpace ℝ (Fin d)} (ha : LinearIndependent ℚ (fun i : Fin d ↦ a i))
    (n : Fin d → ℤ) :
    ((fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪a, x⟫_ℝ) ⁻¹' {⟪a, DiscreteConvolution.intVec n⟫_ℝ}) ∩
      intLattice d = {DiscreteConvolution.intVec n} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, mem_intLattice_iff]
  constructor
  · rintro ⟨hx, ⟨m, rfl⟩⟩
    rw [inner_intVec_injective_of_linearIndependent_rat ha hx]
  · rintro rfl
    exact ⟨rfl, ⟨n, rfl⟩⟩

/-- Under $\mathbb{Q}$-linear independence of `a`, for every `n ≠ 0`, the fiber of `x ↦ ⟪a, x⟫_ℝ`
over `⟪a, intVec n⟫_ℝ` intersects `nonzeroIntLattice d` solely at `{intVec n}`. -/
theorem preimage_inner_inter_nonzeroIntLattice
    {a : EuclideanSpace ℝ (Fin d)} (ha : LinearIndependent ℚ (fun i : Fin d ↦ a i))
    {n : Fin d → ℤ} (hn : n ≠ 0) :
    ((fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪a, x⟫_ℝ) ⁻¹' {⟪a, DiscreteConvolution.intVec n⟫_ℝ}) ∩
      nonzeroIntLattice d = {DiscreteConvolution.intVec n} := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
    mem_nonzeroIntLattice_iff, mem_intLattice_iff]
  constructor
  · rintro ⟨hx, ⟨⟨m, rfl⟩, _⟩⟩
    rw [inner_intVec_injective_of_linearIndependent_rat ha hx]
  · rintro rfl
    exact ⟨rfl, ⟨⟨n, rfl⟩, intVec_eq_zero_iff.not.mpr hn⟩⟩

/-- For any measure `μ` with `μ (nonzeroIntLattice d)ᶜ = 0` and any `a` with $\mathbb{Q}$-linearly
independent coordinates, the preimage of `{⟪a, intVec n⟫_ℝ}` (`n ≠ 0`) under `x ↦ ⟪a, x⟫_ℝ` has the
same `μ`-measure as `{intVec n}`. -/
theorem measure_preimage_inner_singleton_intVec
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ (nonzeroIntLattice d)ᶜ = 0)
    {a : EuclideanSpace ℝ (Fin d)} (ha : LinearIndependent ℚ (fun i : Fin d ↦ a i))
    {n : Fin d → ℤ} (hn : n ≠ 0) :
    μ ((fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪a, x⟫_ℝ) ⁻¹'
      {⟪a, DiscreteConvolution.intVec n⟫_ℝ}) = μ {DiscreteConvolution.intVec n} := by
  rw [measure_eq_inter_of_compl_null _ hμ, preimage_inner_inter_nonzeroIntLattice ha hn]

/-- Pushforward atom recovery: if `μ (nonzeroIntLattice d)ᶜ = 0` and `a` has $\mathbb{Q}$-linearly
independent coordinates, then `(μ.map (fun x ↦ ⟪a, x⟫_ℝ)) {⟪a, intVec n⟫_ℝ} = μ {intVec n}` for
every `n ≠ 0`. -/
theorem map_inner_singleton_intVec
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : μ (nonzeroIntLattice d)ᶜ = 0)
    {a : EuclideanSpace ℝ (Fin d)} (ha : LinearIndependent ℚ (fun i : Fin d ↦ a i))
    {n : Fin d → ℤ} (hn : n ≠ 0) :
    (μ.map (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪a, x⟫_ℝ))
      {⟪a, DiscreteConvolution.intVec n⟫_ℝ} = μ {DiscreteConvolution.intVec n} := by
  have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪a, x⟫_ℝ) :=
    (continuous_const.inner continuous_id).measurable
  rw [Measure.map_apply hmeas (measurableSet_singleton _),
    measure_preimage_inner_singleton_intVec hμ ha hn]

/-- Jordan positive-part atom recovery under 1D projection along a $\mathbb{Q}$-linearly
independent vector `a`. -/
theorem posPart_preimage_inner_singleton_intVec
    {ν : SignedMeasure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.variation (nonzeroIntLattice d)ᶜ = 0)
    {a : EuclideanSpace ℝ (Fin d)} (ha : LinearIndependent ℚ (fun i : Fin d ↦ a i))
    {n : Fin d → ℤ} (hn : n ≠ 0) :
    ν.toJordanDecomposition.posPart
      ((fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪a, x⟫_ℝ) ⁻¹'
        {⟪a, DiscreteConvolution.intVec n⟫_ℝ}) =
      ν.toJordanDecomposition.posPart {DiscreteConvolution.intVec n} :=
  measure_preimage_inner_singleton_intVec
    (posPart_compl_nonzeroIntLattice_of_variation hν) ha hn

/-- Jordan negative-part atom recovery under 1D projection along a $\mathbb{Q}$-linearly
independent vector `a`. -/
theorem negPart_preimage_inner_singleton_intVec
    {ν : SignedMeasure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.variation (nonzeroIntLattice d)ᶜ = 0)
    {a : EuclideanSpace ℝ (Fin d)} (ha : LinearIndependent ℚ (fun i : Fin d ↦ a i))
    {n : Fin d → ℤ} (hn : n ≠ 0) :
    ν.toJordanDecomposition.negPart
      ((fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪a, x⟫_ℝ) ⁻¹'
        {⟪a, DiscreteConvolution.intVec n⟫_ℝ}) =
      ν.toJordanDecomposition.negPart {DiscreteConvolution.intVec n} :=
  measure_preimage_inner_singleton_intVec
    (negPart_compl_nonzeroIntLattice_of_variation hν) ha hn

/-- Signed-measure atom recovery under 1D projection along a $\mathbb{Q}$-linearly independent
vector `a`. -/
theorem signedMeasure_preimage_inner_singleton_intVec
    {ν : SignedMeasure (EuclideanSpace ℝ (Fin d))}
    (hν : ν.variation (nonzeroIntLattice d)ᶜ = 0)
    {a : EuclideanSpace ℝ (Fin d)} (ha : LinearIndependent ℚ (fun i : Fin d ↦ a i))
    {n : Fin d → ℤ} (hn : n ≠ 0) :
    ν ((fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪a, x⟫_ℝ) ⁻¹'
        {⟪a, DiscreteConvolution.intVec n⟫_ℝ}) =
      ν {DiscreteConvolution.intVec n} := by
  have hmeas_pre : MeasurableSet
      ((fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪a, x⟫_ℝ) ⁻¹'
        {⟪a, DiscreteConvolution.intVec n⟫_ℝ}) :=
    (measurableSet_singleton _).preimage (continuous_const.inner continuous_id).measurable
  rw [ν.apply_eq_posPart_real_sub_negPart_real hmeas_pre,
    ν.apply_eq_posPart_real_sub_negPart_real (measurableSet_singleton _),
    measureReal_def, measureReal_def, measureReal_def, measureReal_def,
    posPart_preimage_inner_singleton_intVec hν ha hn,
    negPart_preimage_inner_singleton_intVec hν ha hn]

end LinearIndependentRat

/-! ### 4. Normed-space unit sphere homeomorphisms, $S^{d-1}$ density & radial cones -/

section UnitSphere

open NormedSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Radial projection of a nonzero vector `x : E` onto `Metric.sphere (0 : E) 1`. -/
def toUnitSphere (x : E) (hx : x ≠ 0) : Metric.sphere (0 : E) 1 :=
  ⟨normalize x, mem_sphere_zero_iff_norm.mpr (norm_normalize hx)⟩

/-- Definitional equation for `toUnitSphere`. -/
theorem toUnitSphere_def (x : E) (hx : x ≠ 0) :
    toUnitSphere x hx =
      ⟨normalize x, mem_sphere_zero_iff_norm.mpr (norm_normalize hx)⟩ := by rfl

@[simp, grind =]
theorem coe_toUnitSphere (x : E) (hx : x ≠ 0) :
    (toUnitSphere x hx : E) = normalize x := by rfl

@[simp]
theorem toUnitSphere_coe (u : Metric.sphere (0 : E) 1)
    (hu : (u : E) ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp u.2]; norm_num)) :
    toUnitSphere (u : E) hu = u := by
  ext
  exact normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp u.2)

/-- Positive scalar multiples of a nonzero vector project to the same point on the unit sphere. -/
theorem toUnitSphere_smul_pos {r : ℝ} (hr : 0 < r) {x : E} (hx : x ≠ 0)
    (hrx : r • x ≠ 0 := smul_ne_zero hr.ne' hx) :
    toUnitSphere (r • x) hrx = toUnitSphere x hx := by
  ext; exact normalize_smul_of_pos hr x

private theorem cle_apply_sphere_ne_zero (L : E ≃L[ℝ] F) (u : Metric.sphere (0 : E) 1) :
    L (u : E) ≠ 0 :=
  L.map_ne_zero_iff.mpr (ne_zero_of_mem_sphere one_ne_zero u)

private theorem continuous_toUnitSphere_comp_cle (L : E ≃L[ℝ] F) :
    Continuous (fun u : Metric.sphere (0 : E) 1 ↦
      toUnitSphere (L (u : E)) (cle_apply_sphere_ne_zero L u)) := by
  let g := TauCeti.normalizeToSphere (fun u : Metric.sphere (0 : E) 1 ↦ L (u : E))
    (L.continuous.comp continuous_subtype_val) (cle_apply_sphere_ne_zero L)
  exact g.continuous.congr fun u ↦ Subtype.ext (by simp [g])

/-- Radial normalization homeomorphism `Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : F) 1`
induced by a continuous linear equivalence `L : E ≃L[ℝ] F` (`u ↦ normalize (L u)`). -/
def sphereHomeomorphOfCLE (L : E ≃L[ℝ] F) :
    Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : F) 1 where
  toFun u := toUnitSphere (L (u : E)) (cle_apply_sphere_ne_zero L u)
  invFun v := toUnitSphere (L.symm (v : F)) (cle_apply_sphere_ne_zero L.symm v)
  left_inv u := by
    ext
    simp only [coe_toUnitSphere]
    have hpos : 0 < ‖L (u : E)‖ := norm_pos_iff.mpr (cle_apply_sphere_ne_zero L u)
    have hsymm : ‖L (u : E)‖ • L.symm (normalize (L (u : E))) = (u : E) := by
      rw [← map_smul, norm_smul_normalize, L.symm_apply_apply]
    rw [← normalize_smul_of_pos hpos, hsymm,
      normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp u.2)]
  right_inv v := by
    ext
    simp only [coe_toUnitSphere]
    have hpos : 0 < ‖L.symm (v : F)‖ := norm_pos_iff.mpr (cle_apply_sphere_ne_zero L.symm v)
    have happly : ‖L.symm (v : F)‖ • L (normalize (L.symm (v : F))) = (v : F) := by
      rw [← map_smul, norm_smul_normalize, L.apply_symm_apply]
    rw [← normalize_smul_of_pos hpos, happly,
      normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp v.2)]
  continuous_toFun := continuous_toUnitSphere_comp_cle L
  continuous_invFun := continuous_toUnitSphere_comp_cle L.symm

/-- Definitional characterization of `sphereHomeomorphOfCLE` on elements. -/
theorem sphereHomeomorphOfCLE_def (L : E ≃L[ℝ] F) (u : Metric.sphere (0 : E) 1) :
    (sphereHomeomorphOfCLE L u : F) = normalize (L (u : E)) := by rfl

@[simp, grind =]
theorem coe_sphereHomeomorphOfCLE_apply (L : E ≃L[ℝ] F) (u : Metric.sphere (0 : E) 1) :
    (sphereHomeomorphOfCLE L u : F) = normalize (L (u : E)) := by rfl

@[simp]
theorem sphereHomeomorphOfCLE_apply (L : E ≃L[ℝ] F) (u : Metric.sphere (0 : E) 1)
    (hLu : L (u : E) ≠ 0 := L.map_ne_zero_iff.mpr (ne_zero_of_mem_sphere one_ne_zero u)) :
    sphereHomeomorphOfCLE L u = toUnitSphere (L (u : E)) hLu := by ext; rfl

@[simp]
theorem sphereHomeomorphOfCLE_symm (L : E ≃L[ℝ] F) :
    (sphereHomeomorphOfCLE L).symm = sphereHomeomorphOfCLE L.symm := by ext; rfl

@[simp]
theorem sphereHomeomorphOfCLE_refl :
    sphereHomeomorphOfCLE (ContinuousLinearEquiv.refl ℝ E) = Homeomorph.refl _ := by
  ext u
  exact normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp u.2)

/-- Composition law for `sphereHomeomorphOfCLE`. -/
theorem sphereHomeomorphOfCLE_trans {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L₁ : E ≃L[ℝ] F) (L₂ : F ≃L[ℝ] G) :
    sphereHomeomorphOfCLE (L₁.trans L₂) =
      (sphereHomeomorphOfCLE L₁).trans (sphereHomeomorphOfCLE L₂) := by
  ext u
  simp only [Homeomorph.trans_apply, coe_sphereHomeomorphOfCLE_apply,
    ContinuousLinearEquiv.trans_apply]
  have hpos : 0 < ‖L₁ (u : E)‖ := norm_pos_iff.mpr (cle_apply_sphere_ne_zero L₁ u)
  have hmap : ‖L₁ (u : E)‖ • L₂ (normalize (L₁ (u : E))) = L₂ (L₁ (u : E)) := by
    rw [← map_smul, norm_smul_normalize]
  rw [← hmap, normalize_smul_of_pos hpos]

/-- `sphereHomeomorphOfCLE` preserves nonempty interior of the closure of any sphere subset. -/
theorem nonempty_interior_closure_image_sphereHomeomorphOfCLE (L : E ≃L[ℝ] F)
    {S : Set (Metric.sphere (0 : E) 1)} (hS : (interior (closure S)).Nonempty) :
    (interior (closure (sphereHomeomorphOfCLE L '' S))).Nonempty := by
  rw [← (sphereHomeomorphOfCLE L).image_closure, ← (sphereHomeomorphOfCLE L).image_interior]
  exact hS.image (sphereHomeomorphOfCLE L)

end UnitSphere

section EuclideanSphere

private theorem tendsto_piLp_of_forall_coord {d : ℕ} {v : ℕ → EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin d)} (h : ∀ i : Fin d, Tendsto (fun m ↦ v m i) atTop (𝓝 (y i))) :
    Tendsto v atTop (𝓝 y) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsum_zero : ∀ s : Finset (Fin d),
      Tendsto (fun m ↦ ∑ i ∈ s, ‖(v m - y) i‖ ^ 2) atTop (𝓝 0) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have hi0 : Tendsto (fun m ↦ ‖(v m - y) i‖ ^ 2) atTop (𝓝 0) := by
        simpa [PiLp.sub_apply] using (tendsto_iff_norm_sub_tendsto_zero.mp (h i)).pow 2
      have hadd := hi0.add ih
      rw [add_zero] at hadd
      exact hadd.congr fun m ↦ (Finset.sum_insert hi).symm
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp (hsum_zero Finset.univ)
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun m ↦ (PiLp.norm_eq_of_L2 (v m - y)).symm

/-- When `d ≥ 1`, there exists a sequence of nonzero vectors `a : ℕ → Fin d → ℕ` in $\mathbb{N}_0^d$
whose radial projections onto `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` have closure with
nonempty interior in the relative sphere topology. -/
theorem exists_seq_natLattice_nonempty_interior_closure_sphere (d : ℕ) [NeZero d] :
    ∃ (a : ℕ → Fin d → ℕ) (ha : ∀ k, a k ≠ 0),
      (interior (closure (Set.range fun k : ℕ ↦
        toUnitSphere (natVec (a k))
          (natVec_eq_zero_iff.not.mpr (ha k))))).Nonempty := by
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  have hones_ne : (fun _ : Fin d ↦ (1 : ℕ)) ≠ 0 := fun h ↦ by
    have := congrArg (fun f : Fin d → ℕ ↦ f i₀) h; simp at this
  have : Nonempty {b : Fin d → ℕ // b ≠ 0} := ⟨⟨fun _ ↦ 1, hones_ne⟩⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat {b : Fin d → ℕ // b ≠ 0}
  let a : ℕ → Fin d → ℕ := fun k ↦ (f k).1
  have ha : ∀ k, a k ≠ 0 := fun k ↦ (f k).2
  refine ⟨a, ha, ?_⟩
  let S : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    Set.range fun k : ℕ ↦
      toUnitSphere (natVec (a k)) (natVec_eq_zero_iff.not.mpr (ha k))
  let P : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    {u | ∀ i : Fin d, 0 < (u : EuclideanSpace ℝ (Fin d)) i}
  have hP_open : IsOpen P := by
    have hP_eq : P = ⋂ i : Fin d, {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        0 < (u : EuclideanSpace ℝ (Fin d)) i} := by ext u; simp [P]
    rw [hP_eq]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val)
  have hP_ne : P.Nonempty := by
    refine ⟨toUnitSphere (natVec (fun _ : Fin d ↦ 1))
      (natVec_eq_zero_iff.not.mpr hones_ne), fun i ↦ ?_⟩
    rw [coe_toUnitSphere]
    have hmul : ‖natVec (fun _ : Fin d ↦ 1)‖ *
        (NormedSpace.normalize (natVec (fun _ : Fin d ↦ 1))) i = 1 := by
      simpa only [PiLp.smul_apply, smul_eq_mul, natVec_apply, Nat.cast_one] using
        congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i)
          (NormedSpace.norm_smul_normalize (natVec (fun _ : Fin d ↦ 1)))
    have hnorm_pos : 0 < ‖natVec (fun _ : Fin d ↦ 1)‖ :=
      norm_pos_iff.mpr (natVec_eq_zero_iff.not.mpr hones_ne)
    exact pos_of_mul_pos_right (hmul.symm ▸ one_pos) hnorm_pos.le
  have hP_sub : P ⊆ closure S := fun u hu ↦ by
    let b : ℕ → Fin d → ℕ :=
      fun m i ↦ ⌊((m : ℝ) + 1) * (u : EuclideanSpace ℝ (Fin d)) i⌋₊ + 1
    have hb_ne : ∀ m, b m ≠ 0 := fun m h ↦ by
      have := congrArg (fun g : Fin d → ℕ ↦ g i₀) h; simp [b] at this
    let seq : ℕ → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      fun m ↦ toUnitSphere (natVec (b m)) (natVec_eq_zero_iff.not.mpr (hb_ne m))
    have hseq_mem : ∀ m, seq m ∈ S := fun m ↦ by
      obtain ⟨k, hk⟩ := hf ⟨b m, hb_ne m⟩
      refine ⟨k, ?_⟩
      ext
      have hbk : a k = b m := congrArg Subtype.val hk
      simp [seq, hbk]
    have hlim_vec : Tendsto (fun m : ℕ ↦ (((m : ℝ) + 1)⁻¹ • natVec (b m))) atTop
        (𝓝 (u : EuclideanSpace ℝ (Fin d))) := by
      refine tendsto_piLp_of_forall_coord fun i ↦ ?_
      have hlo : ∀ m : ℕ, (u : EuclideanSpace ℝ (Fin d)) i ≤
          (((m : ℝ) + 1)⁻¹ • natVec (b m)) i := fun m ↦ by
        have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        rw [PiLp.smul_apply, natVec_apply, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hmpos, mul_comm]
        dsimp only [b]
        exact_mod_cast (Nat.lt_floor_add_one
          (((m : ℝ) + 1) * (u : EuclideanSpace ℝ (Fin d)) i)).le
      have hhi : ∀ m : ℕ, (((m : ℝ) + 1)⁻¹ • natVec (b m)) i ≤
          (u : EuclideanSpace ℝ (Fin d)) i + 1 / ((m : ℝ) + 1) := fun m ↦ by
        have hmpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        rw [PiLp.smul_apply, natVec_apply, smul_eq_mul, inv_mul_eq_div, add_div' _ _ _ hmpos.ne',
          div_le_div_iff_of_pos_right hmpos, mul_comm ((u : EuclideanSpace ℝ (Fin d)) i)]
        have hfl := Nat.floor_le (mul_nonneg hmpos.le (hu i).le)
        dsimp only [b]
        push_cast
        linarith
      have htop : Tendsto (fun m : ℕ ↦ (u : EuclideanSpace ℝ (Fin d)) i + 1 / ((m : ℝ) + 1))
          atTop (𝓝 ((u : EuclideanSpace ℝ (Fin d)) i)) := by
        have hadd := tendsto_const_nhds (x := (u : EuclideanSpace ℝ (Fin d)) i).add
          tendsto_one_div_add_atTop_nhds_zero_nat
        rwa [add_zero] at hadd
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop hlo hhi
    have hu_ne : (u : EuclideanSpace ℝ (Fin d)) ≠ 0 := by
      rw [← norm_ne_zero_iff, mem_sphere_zero_iff_norm.mp u.2]; exact one_ne_zero
    have hlim_norm : Tendsto (fun m : ℕ ↦ (seq m : EuclideanSpace ℝ (Fin d))) atTop
        (𝓝 (u : EuclideanSpace ℝ (Fin d))) := by
      have h1 := hlim_vec.normalize hu_ne
      rw [NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp u.2)] at h1
      refine h1.congr fun m ↦ ?_
      have hmpos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
      exact NormedSpace.normalize_smul_of_pos hmpos _
    exact mem_closure_of_tendsto (tendsto_subtype_rng.mpr hlim_norm)
      (Eventually.of_forall hseq_mem)
  exact hP_ne.mono (hP_open.subset_interior_iff.mpr hP_sub)

/-- Every nonempty open subset `U` of `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` contains a
vector with $\mathbb{Q}$-linearly independent coordinates. -/
theorem exists_linearIndependent_rat_of_isOpen_sphere {d : ℕ}
    {U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ u ∈ U, LinearIndependent ℚ (fun i : Fin d ↦ (u : EuclideanSpace ℝ (Fin d)) i) := by
  let proj := TauCeti.normalizeToSphere
    (fun x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d))) ↦ x.1)
    continuous_subtype_val (fun x ↦ Set.mem_compl_singleton_iff.mp x.2)
  obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp (hU.preimage proj.continuous)
  let W : Set (EuclideanSpace ℝ (Fin d)) := V ∩ {0}ᶜ
  have hW_open : IsOpen W := hV_open.inter isOpen_compl_singleton
  obtain ⟨u₀, hu₀⟩ := hne
  have hu₀_ne : (u₀ : EuclideanSpace ℝ (Fin d)) ≠ 0 := by
    rw [← norm_ne_zero_iff, mem_sphere_zero_iff_norm.mp u₀.2]; exact one_ne_zero
  have hW_ne : W.Nonempty := by
    refine ⟨u₀.1, ?_, Set.mem_compl_singleton_iff.mpr hu₀_ne⟩
    have hproj_u₀ : proj ⟨u₀.1, Set.mem_compl_singleton_iff.mpr hu₀_ne⟩ = u₀ := by
      ext
      simp [proj, NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp u₀.2)]
    have hmem : (⟨u₀.1, Set.mem_compl_singleton_iff.mpr hu₀_ne⟩ :
        ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d)))) ∈ proj ⁻¹' U := by
      simpa only [Set.mem_preimage, hproj_u₀] using hu₀
    rwa [← hV_eq] at hmem
  let H : {q : Fin d → ℚ // q ≠ 0} → Set (EuclideanSpace ℝ (Fin d)) :=
    fun q ↦ {x | ∑ i : Fin d, (q.1 i : ℝ) * x i ≠ 0}
  have hH_open : ∀ q, IsOpen (H q) := fun _ ↦ isOpen_ne_fun (by fun_prop) continuous_const
  have hH_dense : ∀ q, Dense (H q) := fun q x ↦ by
    rw [Metric.mem_closure_iff]
    intro ε hε
    by_cases hx : x ∈ H q
    · exact ⟨x, hx, by simpa using hε⟩
    · simp only [H, Set.mem_ofPred_eq, not_not] at hx
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp q.2
      let e : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Pi.single i₀ (ε / 2))
      refine ⟨x + e, ?_, ?_⟩
      · simp only [H, Set.mem_ofPred_eq, PiLp.add_apply, mul_add, Finset.sum_add_distrib, hx,
          zero_add]
        have hsum : ∑ i : Fin d, (q.1 i : ℝ) * e i = (q.1 i₀ : ℝ) * (ε / 2) := by
          rw [Finset.sum_eq_single i₀ (fun j _ hji ↦ by simp [e, Pi.single_eq_of_ne hji])
            (fun h ↦ (h (Finset.mem_univ i₀)).elim)]
          simp [e]
        rw [hsum]
        exact mul_ne_zero (Rat.cast_ne_zero.mpr hi₀) (by linarith)
      · rw [dist_eq_norm, show x - (x + e) = -e by abel, norm_neg]
        have hnorm : ‖e‖ = ε / 2 := by
          rw [PiLp.norm_eq_of_L2, Finset.sum_eq_single i₀
            (fun j _ hji ↦ by simp [e, Pi.single_eq_of_ne hji])
            (fun h ↦ (h (Finset.mem_univ i₀)).elim)]
          simp only [e, Pi.single_eq_same, Real.norm_eq_abs, abs_div, abs_of_pos hε,
            Nat.abs_ofNat, Real.sqrt_sq (by linarith : 0 ≤ ε / 2)]
        linarith
  have hdense : Dense (⋂ q : {q : Fin d → ℚ // q ≠ 0}, H q) :=
    dense_iInter_of_isOpen hH_open hH_dense
  obtain ⟨x, ⟨hxV, hx0_mem⟩, hxH⟩ := hdense.inter_open_nonempty W hW_open hW_ne
  have hx0 : x ≠ 0 := Set.mem_compl_singleton_iff.mp hx0_mem
  have hxU : toUnitSphere x hx0 ∈ U := by
    have hmem : (⟨x, hx0_mem⟩ : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin d)))) ∈ Subtype.val ⁻¹' V := hxV
    rw [hV_eq] at hmem
    have heq : toUnitSphere x hx0 = proj ⟨x, hx0_mem⟩ := by
      ext; simp [proj]
    rwa [heq]
  refine ⟨toUnitSphere x hx0, hxU, Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_⟩
  by_contra hg_ne
  have hg_ne' : g ≠ 0 := fun h ↦ hg_ne fun i ↦ congrFun h i
  apply Set.mem_iInter.mp hxH ⟨g, hg_ne'⟩
  have hscale : ∑ i : Fin d, (g i : ℝ) * x i =
      ‖x‖ * ∑ i : Fin d, g i • (toUnitSphere x hx0 : EuclideanSpace ℝ (Fin d)) i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hxi : x i = ‖x‖ * (NormedSpace.normalize x) i := by
      simpa only [PiLp.smul_apply, smul_eq_mul] using
        congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i)
          (NormedSpace.norm_smul_normalize x).symm
    rw [coe_toUnitSphere, hxi, Rat.smul_def]
    ring
  rw [hg, mul_zero] at hscale
  exact hscale

/-- For every nonempty open subset `U` of `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1` and
every threshold `R : ℝ`, the open radial cone `{r • c | r > max R 0, c ∈ U}` contains a full
`[0, 2π]^d` cube `v + [0, 2π]^d`. -/
theorem exists_cube_subset_radial_cone_of_isOpen_sphere {d : ℕ}
    {U : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)}
    (hU : IsOpen U) (hne : U.Nonempty) (R : ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin d),
      ∀ z : EuclideanSpace ℝ (Fin d),
        (∀ i : Fin d, z i ∈ Set.Icc (v i) (v i + 2 * Real.pi)) →
          ∃ r : ℝ, ∃ c ∈ U, R < r ∧ 0 < r ∧ z = r • (c : EuclideanSpace ℝ (Fin d)) := by
  obtain ⟨u₀, hu₀⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU u₀ hu₀
  let c₀ : EuclideanSpace ℝ (Fin d) := u₀.1
  have hc₀_norm : ‖c₀‖ = 1 := mem_sphere_zero_iff_norm.mp u₀.2
  let M : ℝ := (d : ℝ) * (2 * Real.pi) + 1
  have hM_pos : 0 < M := by positivity
  let t : ℝ := max R 1 + M + 2 * M / ε + 1
  have ht_pos : 0 < t := by
    have : 0 < 2 * M / ε := by positivity
    have : 1 ≤ max R 1 := le_max_right R 1
    linarith
  refine ⟨t • c₀, fun z hz ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin d) := z - t • c₀
  have hw_norm : ‖w‖ < M := by
    have hw_sq : ∑ i : Fin d, ‖w i‖ ^ 2 ≤ (d : ℝ) * (2 * Real.pi) ^ 2 := by
      calc
        ∑ i : Fin d, ‖w i‖ ^ 2 ≤ ∑ _ : Fin d, (2 * Real.pi) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hzi := hz i
          rw [PiLp.smul_apply, smul_eq_mul] at hzi
          have hw_lo : 0 ≤ w i := by simpa [w] using sub_nonneg.mpr hzi.1
          have hw_hi : w i ≤ 2 * Real.pi := by simpa [w] using sub_le_iff_le_add'.mpr hzi.2
          rw [Real.norm_of_nonneg hw_lo]
          nlinarith [Real.pi_pos]
        _ = (d : ℝ) * (2 * Real.pi) ^ 2 := by simp
    have hd_le_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        nlinarith
    have hlt_sq : ∑ i : Fin d, ‖w i‖ ^ 2 < M ^ 2 := by
      dsimp only [M]; nlinarith [Real.pi_pos]
    rw [PiLp.norm_eq_of_L2]
    exact (Real.sqrt_lt' hM_pos).mpr hlt_sq
  have hz_lower : t - M < ‖z‖ := by
    have htri : ‖t • c₀‖ ≤ ‖z‖ + ‖t • c₀ - z‖ := norm_le_insert' (t • c₀) z
    rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hc₀_norm, mul_one, norm_sub_rev] at htri
    linarith
  have hr_gt_max : max R 1 < ‖z‖ := by
    have : 0 < 2 * M / ε := by positivity
    dsimp only [t] at hz_lower
    linarith
  have hr_gt_R : R < ‖z‖ := (le_max_left R 1).trans_lt hr_gt_max
  have hr_pos : 0 < ‖z‖ := zero_lt_one.trans ((le_max_right R 1).trans_lt hr_gt_max)
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hr_pos.ne'
  refine ⟨‖z‖, toUnitSphere z hz_ne, ?_, hr_gt_R, hr_pos, ?_⟩
  · apply hball
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, coe_toUnitSphere]
    have hdecomp : ‖z‖ • (NormedSpace.normalize z - c₀) = w + (t - ‖z‖) • c₀ := by
      dsimp only [w]
      rw [smul_sub, NormedSpace.norm_smul_normalize, sub_smul]
      abel
    have habs : |t - ‖z‖| < M := by
      have h1 : |‖t • c₀‖ - ‖z‖| ≤ ‖t • c₀ - z‖ := abs_norm_sub_norm_le (t • c₀) z
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hc₀_norm, mul_one, norm_sub_rev] at h1
      exact h1.trans_lt hw_norm
    have hsum_lt : ‖w + (t - ‖z‖) • c₀‖ < 2 * M := by
      calc
        ‖w + (t - ‖z‖) • c₀‖ ≤ ‖w‖ + ‖(t - ‖z‖) • c₀‖ := norm_add_le _ _
        _ = ‖w‖ + |t - ‖z‖| := by rw [norm_smul, Real.norm_eq_abs, hc₀_norm, mul_one]
        _ < M + M := add_lt_add hw_norm habs
        _ = 2 * M := by ring
    have hmul_norm : ‖z‖ * ‖NormedSpace.normalize z - c₀‖ < 2 * M := by
      have hlhs : ‖‖z‖ • (NormedSpace.normalize z - c₀)‖ =
          ‖z‖ * ‖NormedSpace.normalize z - c₀‖ := by
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
      rwa [← hlhs, hdecomp]
    have h2M : 2 * M < ε * ‖z‖ := by
      have hlt : 2 * M / ε < ‖z‖ := by
        have : 1 ≤ max R 1 := le_max_right R 1
        dsimp only [t] at hz_lower
        linarith
      rw [div_lt_iff₀ hε] at hlt
      linarith
    have hprod := hmul_norm.trans h2M
    rw [mul_comm ε] at hprod
    exact lt_of_mul_lt_mul_left hprod hr_pos.le
  · rw [coe_toUnitSphere, NormedSpace.norm_smul_normalize]

end EuclideanSphere

/-! ### 5. Nontrivial positive and negative witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Positive witness: `(1, √2)` in `EuclideanSpace ℝ (Fin 2)` has $\mathbb{Q}$-linearly independent
coordinates. -/
theorem linearIndependent_rat_one_sqrt_two :
    LinearIndependent ℚ
      (fun i : Fin 2 ↦ (WithLp.toLp 2 ![1, Real.sqrt 2] : EuclideanSpace ℝ (Fin 2)) i) := by
  refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
  rw [Fin.sum_univ_two] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Rat.smul_def, mul_one] at hg
  have hg1 : g 1 = 0 := by
    by_contra h1
    apply irrational_sqrt_two
    refine ⟨-g 0 / g 1, ?_⟩
    have h1' : (g 1 : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr h1
    push_cast
    rw [div_eq_iff h1']; linarith
  have hg0 : g 0 = 0 := by
    rw [hg1, Rat.cast_zero, zero_mul, add_zero] at hg
    exact Rat.cast_eq_zero.mp hg
  intro i
  fin_cases i
  · exact hg0
  · exact hg1

/-- Negative witness: `(1, 2)` in `EuclideanSpace ℝ (Fin 2)` does not have $\mathbb{Q}$-linearly
independent coordinates. -/
theorem not_linearIndependent_rat_one_two :
    ¬ LinearIndependent ℚ
      (fun i : Fin 2 ↦ (WithLp.toLp 2 ![(1 : ℝ), 2] : EuclideanSpace ℝ (Fin 2)) i) := by
  rw [Fintype.linearIndependent_iff]
  push Not
  refine ⟨![(2 : ℚ), -1], ?_, 0, by norm_num⟩
  rw [Fin.sum_univ_two]
  simp [Rat.smul_def]

/-- Non-vacuity witness: the Dirac measure at `intVec ![1, 0]` is concentrated on
`nonzeroIntLattice 2`. -/
theorem dirac_intVec_compl_nonzeroIntLattice_two :
    (Measure.dirac (DiscreteConvolution.intVec ![(1 : ℤ), 0]))
      (nonzeroIntLattice 2)ᶜ = 0 := by
  have hne : (![(1 : ℤ), 0] : Fin 2 → ℤ) ≠ 0 := fun h ↦ by
    have := congrArg (fun f : Fin 2 → ℤ ↦ f 0) h; simp at this
  have hnot : DiscreteConvolution.intVec ![(1 : ℤ), 0] ∉ (nonzeroIntLattice 2)ᶜ := by simp [hne]
  rw [Measure.dirac_apply' _ measurableSet_nonzeroIntLattice.compl, Set.indicator_of_notMem hnot]

/-- Negative witness for lattice concentration: the Dirac measure at `(1/2, 0)` does not have
support contained in `intLattice 2`. -/
theorem not_support_dirac_half_subset_intLattice_two :
    ¬ (Measure.dirac (WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))).support ⊆
      intLattice 2 := by
  rw [support_subset_intLattice_iff]
  have hnot : (WithLp.toLp 2 ![(1 / 2 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∉ intLattice 2 := by
    rintro ⟨k, hk⟩
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hk
    simp only [DiscreteConvolution.intVec_apply, Matrix.cons_val_zero] at h0
    have hk_le : k 0 < 1 := by exact_mod_cast (by linarith : (k 0 : ℝ) < 1)
    have hk_ge : 0 < k 0 := by exact_mod_cast (by linarith : (0 : ℝ) < (k 0 : ℝ))
    omega
  rw [Measure.dirac_apply' _ measurableSet_intLattice.compl,
    Set.indicator_of_mem (Set.mem_compl hnot)]
  exact one_ne_zero

end Witnesses

end Papers.arxiv_2011_08530

end
