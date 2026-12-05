module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Silwal, "A Concentration Inequality
   for the Facility Location Problem", arXiv:2012.04488 (v2), https://arxiv.org/abs/2012.04488.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Facility Location Objective (`\label{eq:objective}`)

Formalization of the facility location objective on arbitrary domains $D \subseteq \mathbb{R}^d$
and its specialization to $[0, 1]^2 \subseteq \mathbb{R}^2$ from Section 1 (`\label{eq:objective}`)
of Sandeep Silwal, *A Concentration Inequality for the Facility Location Problem*
(`arXiv:2012.04488v2`, lines 146–149):

1. **The Unit Square $[0, 1]^2$**: `unitSquare`, `isClosed_unitSquare`, `isCompact_unitSquare`,
   `dist_le_sqrt_two_of_mem_unitSquare`.
2. **Admissible Facility Sets and Objective**: `infDist_le_infDist_of_subset`,
   `IsAdmissibleFacilitySetIn` / `IsAdmissibleFacilitySet`, `indexedFacilityCost`,
   `facilitySetCost`, `facilityCost`, `indexedFacilityLocationCostIn` /
   `indexedFacilityLocationCost`, `facilityLocationSetCostIn` / `facilityLocationSetCost`,
   `facilityLocationCostIn` / `facilityLocationCost`, and optimality existence
   (`exists_isOptimalIndexedFacilitySetIn`, `exists_isOptimalFacilitySetIn`,
   `exists_isOptimalTupleFacilitySetIn`, and unit-square specializations).

## Main declarations

* `unitSquare`, `IsAdmissibleFacilitySetIn`, `IsAdmissibleFacilitySet`
* `indexedFacilityCost`, `indexedFacilityLocationCostIn`, `indexedFacilityLocationCost`
* `facilitySetCost`, `facilityLocationSetCostIn`, `facilityLocationSetCost`
* `facilityCost`, `facilityLocationCostIn`, `facilityLocationCost`
* `IsOptimalIndexedFacilitySetIn`, `IsOptimalFacilitySetIn`, `IsOptimalTupleFacilitySetIn`,
  `IsOptimalIndexedFacilitySet`, `IsOptimalFacilitySet`, `IsOptimalTupleFacilitySet`
* `exists_isOptimalIndexedFacilitySetIn`, `exists_isOptimalFacilitySetIn`,
  `exists_isOptimalTupleFacilitySetIn`, `exists_isOptimalIndexedFacilitySet`,
  `exists_isOptimalFacilitySet`, `exists_isOptimalTupleFacilitySet`

## Formalization Notes

None.
-/

public section

open Finset
open scoped NNReal

namespace Papers.arxiv_2012_04488

/-! ### 1. The Unit Square $[0, 1]^2 \subseteq \mathbb{R}^2$ -/

/-- The two-dimensional unit square $[0, 1]^2$ in the Euclidean plane
`EuclideanSpace ℝ (Fin 2)`. -/
def unitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∀ i : Fin 2, p i ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional unfolding of `unitSquare`. -/
theorem unitSquare_def :
    unitSquare = {p : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, p i ∈ Set.Icc (0 : ℝ) 1} := by
  rfl

/-- Membership characterization for `unitSquare`. -/
@[simp, grind =]
theorem mem_unitSquare_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ unitSquare ↔ ∀ i : Fin 2, 0 ≤ p i ∧ p i ≤ 1 := by
  rfl

/-- The origin `0` belongs to `unitSquare`. -/
theorem zero_mem_unitSquare : (0 : EuclideanSpace ℝ (Fin 2)) ∈ unitSquare :=
  fun _ ↦ ⟨le_rfl, zero_le_one⟩

/-- The unit square `unitSquare` is nonempty. -/
theorem unitSquare_nonempty : unitSquare.Nonempty :=
  ⟨0, zero_mem_unitSquare⟩

/-- The unit square is the preimage of `Set.univ.pi (fun _ ↦ Set.Icc 0 1)` under the homeomorphism
`EuclideanSpace.equiv (Fin 2) ℝ`. -/
theorem unitSquare_eq_preimage :
    unitSquare =
      (EuclideanSpace.equiv (Fin 2) ℝ) ⁻¹' (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
  ext p
  simp only [unitSquare, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
    forall_true_left]
  rfl

/-- The unit square `unitSquare` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_unitSquare : IsClosed unitSquare := by
  rw [unitSquare_eq_preimage]
  exact (isClosed_set_pi fun _ _ ↦ isClosed_Icc).preimage
    (EuclideanSpace.equiv (Fin 2) ℝ).continuous

/-- The unit square `unitSquare` is compact in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompact_unitSquare : IsCompact unitSquare := by
  have hEq : unitSquare =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ''
        (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
    ext p
    simp only [unitSquare, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ,
      forall_true_left]
    exact ⟨fun hp ↦ ⟨EuclideanSpace.equiv (Fin 2) ℝ p, hp, by simp⟩,
      by rintro ⟨q, hq, rfl⟩; exact hq⟩
  rw [hEq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous

/-- Any two points in `unitSquare` have Euclidean distance at most `√2`. -/
theorem dist_le_sqrt_two_of_mem_unitSquare {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ unitSquare) (hy : y ∈ unitSquare) :
    ‖x - y‖ ≤ Real.sqrt 2 := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_two]
  have hcoord : ∀ i : Fin 2, ‖(x - y) i‖ ^ 2 ≤ 1 := fun i ↦ by
    have hxi : 0 ≤ x i ∧ x i ≤ 1 := hx i
    have hyi : 0 ≤ y i ∧ y i ≤ 1 := hy i
    simp only [PiLp.sub_apply, Real.norm_eq_abs]
    have habs : |x i - y i| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hxi.1, hyi.2], by linarith [hxi.2, hyi.1]⟩
    nlinarith [abs_nonneg (x i - y i)]
  linarith [hcoord 0, hcoord 1]

/-! ### 2. Admissible Facility Sets and Facility Location Objective -/

/-- For nonempty finite `F`, `Metric.infDist x F` equals `F.inf' hF (fun f ↦ ‖x - f‖)`. -/
theorem infDist_coe_eq_inf' {d : ℕ} {F : Finset (EuclideanSpace ℝ (Fin d))} (hF : F.Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) :
    Metric.infDist x (↑F : Set (EuclideanSpace ℝ (Fin d))) = F.inf' hF (fun f ↦ ‖x - f‖) := by
  obtain ⟨f₀, hf₀, hmin⟩ := Finset.exists_min_image F (fun f ↦ ‖x - f‖) hF
  have hinf' : F.inf' hF (fun f ↦ ‖x - f‖) = ‖x - f₀‖ :=
    le_antisymm (Finset.inf'_le _ hf₀) (Finset.le_inf' hF _ fun f hf ↦ hmin f hf)
  rw [hinf']
  refine le_antisymm ?_ ?_
  · rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem (Finset.mem_coe.mpr hf₀)
  · rw [Metric.infDist_eq_iInf]
    have : Nonempty (↑F : Set (EuclideanSpace ℝ (Fin d))) :=
      (Finset.coe_nonempty.mpr hF).to_subtype
    refine le_ciInf fun f ↦ ?_
    rw [dist_eq_norm]
    exact hmin f.1 f.2

/-- For nonempty finite `F` and any `x`, there exists `f ∈ F` attaining `Metric.infDist x F`. -/
theorem exists_mem_norm_sub_eq_infDist {d : ℕ} {F : Finset (EuclideanSpace ℝ (Fin d))}
    (hF : F.Nonempty) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ f ∈ F, ‖x - f‖ = Metric.infDist x (↑F : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [infDist_coe_eq_inf' hF x]
  obtain ⟨f, hf, hmin⟩ := Finset.exists_min_image F (fun f ↦ ‖x - f‖) hF
  exact ⟨f, hf, le_antisymm (Finset.le_inf' hF _ fun g hg ↦ hmin g hg) (Finset.inf'_le _ hf)⟩

/-- For `f ∈ F`, `Metric.infDist x F ≤ ‖x - f‖`. -/
theorem infDist_le_norm_sub_of_mem {d : ℕ} {F : Finset (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d)} (hf : f ∈ F) (x : EuclideanSpace ℝ (Fin d)) :
    Metric.infDist x (↑F : Set (EuclideanSpace ℝ (Fin d))) ≤ ‖x - f‖ := by
  rw [← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem (Finset.mem_coe.mpr hf)

/-- Monotonicity of `Metric.infDist x F` as the nonempty finite facility set `F` grows. -/
theorem infDist_le_infDist_of_subset {d : ℕ} {F G : Finset (EuclideanSpace ℝ (Fin d))}
    (hF : F.Nonempty) (hFG : F ⊆ G) (x : EuclideanSpace ℝ (Fin d)) :
    Metric.infDist x (↑G : Set (EuclideanSpace ℝ (Fin d))) ≤
      Metric.infDist x (↑F : Set (EuclideanSpace ℝ (Fin d))) :=
  Metric.infDist_le_infDist_of_subset (Finset.coe_subset.mpr hFG) (Finset.coe_nonempty.mpr hF)

/-- `F` is an admissible facility set in `D` if it is nonempty and contained in `D`. -/
def IsAdmissibleFacilitySetIn {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (F : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  F.Nonempty ∧ (↑F : Set (EuclideanSpace ℝ (Fin d))) ⊆ D

/-- Definitional unfolding of `IsAdmissibleFacilitySetIn`. -/
theorem isAdmissibleFacilitySetIn_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (F : Finset (EuclideanSpace ℝ (Fin d))) :
    IsAdmissibleFacilitySetIn D F ↔
      F.Nonempty ∧ (↑F : Set (EuclideanSpace ℝ (Fin d))) ⊆ D := Iff.rfl

/-- Characterization of `IsAdmissibleFacilitySetIn`. -/
@[simp, grind =]
theorem isAdmissibleFacilitySetIn_iff {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {F : Finset (EuclideanSpace ℝ (Fin d))} :
    IsAdmissibleFacilitySetIn D F ↔
      F.Nonempty ∧ (↑F : Set (EuclideanSpace ℝ (Fin d))) ⊆ D := Iff.rfl

/-- For any point `p ∈ D`, `{p}` is an admissible facility set in `D`. -/
theorem isAdmissibleFacilitySetIn_singleton {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ D) :
    IsAdmissibleFacilitySetIn D ({p} : Finset (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨Finset.singleton_nonempty p, fun q hq ↦ ?_⟩
  simp only [Finset.mem_coe, Finset.mem_singleton] at hq
  rwa [hq]

/-- Adding a point `p ∈ D` to an admissible facility set in `D` preserves admissibility. -/
theorem IsAdmissibleFacilitySetIn.insert {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {F : Finset (EuclideanSpace ℝ (Fin d))} (hF : IsAdmissibleFacilitySetIn D F)
    {p : EuclideanSpace ℝ (Fin d)} (hp : p ∈ D) :
    IsAdmissibleFacilitySetIn D (insert p F) := by
  classical
  refine ⟨Finset.insert_nonempty p F, ?_⟩
  rw [Finset.coe_insert]
  exact Set.insert_subset hp hF.2

/-- `F` is an admissible facility set if it is nonempty and contained in `unitSquare`. -/
def IsAdmissibleFacilitySet (F : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  IsAdmissibleFacilitySetIn unitSquare F

/-- Definitional unfolding of `IsAdmissibleFacilitySet`. -/
theorem isAdmissibleFacilitySet_def (F : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsAdmissibleFacilitySet F ↔
      F.Nonempty ∧ (↑F : Set (EuclideanSpace ℝ (Fin 2))) ⊆ unitSquare := Iff.rfl

/-- Characterization of `IsAdmissibleFacilitySet`. -/
@[simp, grind =]
theorem isAdmissibleFacilitySet_iff {F : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsAdmissibleFacilitySet F ↔
      F.Nonempty ∧ (↑F : Set (EuclideanSpace ℝ (Fin 2))) ⊆ unitSquare := Iff.rfl

/-- For any point `p ∈ unitSquare`, `{p}` is an admissible facility set. -/
theorem isAdmissibleFacilitySet_singleton {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ unitSquare) :
    IsAdmissibleFacilitySet ({p} : Finset (EuclideanSpace ℝ (Fin 2))) :=
  isAdmissibleFacilitySetIn_singleton hp

/-- The singleton `{0}` is an admissible facility set. -/
theorem isAdmissibleFacilitySet_singleton_zero :
    IsAdmissibleFacilitySet ({0} : Finset (EuclideanSpace ℝ (Fin 2))) :=
  isAdmissibleFacilitySet_singleton zero_mem_unitSquare

/-- Adding a point `p ∈ unitSquare` to an admissible facility set preserves admissibility. -/
theorem IsAdmissibleFacilitySet.insert {F : Finset (EuclideanSpace ℝ (Fin 2))}
    (hF : IsAdmissibleFacilitySet F) {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ unitSquare) :
    IsAdmissibleFacilitySet (insert p F) :=
  IsAdmissibleFacilitySetIn.insert hF hp

section IndexedObjective

variable {d : ℕ} {ι : Type*}

/-- Objective cost $|F| + \sum_{i \in I} \min_{f \in F} \|X_i - f\|$ for `(I, X)` and `F`. -/
noncomputable def indexedFacilityCost (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d))
    (F : Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  (F.card : ℝ) + ∑ i ∈ I, Metric.infDist (X i) (↑F : Set (EuclideanSpace ℝ (Fin d)))

/-- Definitional unfolding of `indexedFacilityCost`. -/
theorem indexedFacilityCost_def (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d))
    (F : Finset (EuclideanSpace ℝ (Fin d))) :
    indexedFacilityCost I X F =
      (F.card : ℝ) + ∑ i ∈ I, Metric.infDist (X i) (↑F : Set (EuclideanSpace ℝ (Fin d))) := by rfl

/-- Every facility set has nonnegative `indexedFacilityCost`. -/
theorem indexedFacilityCost_nonneg (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d))
    (F : Finset (EuclideanSpace ℝ (Fin d))) : 0 ≤ indexedFacilityCost I X F :=
  add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ Metric.infDist_nonneg)

/-- Every nonempty facility set has `indexedFacilityCost` at least `1`. -/
theorem one_le_indexedFacilityCost (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d))
    {F : Finset (EuclideanSpace ℝ (Fin d))} (hF : F.Nonempty) :
    1 ≤ indexedFacilityCost I X F := by
  have hcard : (1 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hF.card_pos
  have hsum : 0 ≤ ∑ i ∈ I, Metric.infDist (X i) (↑F : Set (EuclideanSpace ℝ (Fin d))) :=
    Finset.sum_nonneg fun _ _ ↦ Metric.infDist_nonneg
  linarith [indexedFacilityCost_def I X F]

/-- Optimal cost $\inf_{\emptyset \neq F \subseteq D} (|F| + \sum_{i \in I} \min_{f \in F}
\|X_i - f\|)$ over `D ⊆ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def indexedFacilityLocationCostIn (D : Set (EuclideanSpace ℝ (Fin d)))
    (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf (indexedFacilityCost I X '' {F | IsAdmissibleFacilitySetIn D F})

/-- Definitional unfolding of `indexedFacilityLocationCostIn`. -/
theorem indexedFacilityLocationCostIn_def (D : Set (EuclideanSpace ℝ (Fin d)))
    (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d)) :
    indexedFacilityLocationCostIn D I X =
      sInf (indexedFacilityCost I X '' {F | IsAdmissibleFacilitySetIn D F}) := by rfl

/-- Predicate stating that `F` is an optimal admissible facility set in `D` for `(I, X)`. -/
def IsOptimalIndexedFacilitySetIn (D : Set (EuclideanSpace ℝ (Fin d)))
    (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d))
    (F : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsAdmissibleFacilitySetIn D F ∧ indexedFacilityCost I X F = indexedFacilityLocationCostIn D I X

/-- Definitional unfolding of `IsOptimalIndexedFacilitySetIn`. -/
theorem isOptimalIndexedFacilitySetIn_def (D : Set (EuclideanSpace ℝ (Fin d)))
    (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d))
    (F : Finset (EuclideanSpace ℝ (Fin d))) :
    IsOptimalIndexedFacilitySetIn D I X F ↔
      IsAdmissibleFacilitySetIn D F ∧
        indexedFacilityCost I X F = indexedFacilityLocationCostIn D I X := Iff.rfl

/-- Characterization of `IsOptimalIndexedFacilitySetIn`. -/
@[simp, grind =]
theorem isOptimalIndexedFacilitySetIn_iff {D : Set (EuclideanSpace ℝ (Fin d))}
    {I : Finset ι} {X : ι → EuclideanSpace ℝ (Fin d)}
    {F : Finset (EuclideanSpace ℝ (Fin d))} :
    IsOptimalIndexedFacilitySetIn D I X F ↔
      IsAdmissibleFacilitySetIn D F ∧
        indexedFacilityCost I X F = indexedFacilityLocationCostIn D I X := Iff.rfl

private lemma bddBelow_indexedFacilityCost_image_in (D : Set (EuclideanSpace ℝ (Fin d)))
    (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d)) :
    BddBelow (indexedFacilityCost I X '' {F | IsAdmissibleFacilitySetIn D F}) :=
  ⟨1, by rintro _ ⟨F, hF, rfl⟩; exact one_le_indexedFacilityCost I X hF.1⟩

private lemma nonempty_indexedFacilityCost_image_in {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : D.Nonempty) (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d)) :
    (indexedFacilityCost I X '' {F | IsAdmissibleFacilitySetIn D F}).Nonempty :=
  let ⟨p, hp⟩ := hD
  ⟨indexedFacilityCost I X {p}, {p}, isAdmissibleFacilitySetIn_singleton hp, rfl⟩

/-- `indexedFacilityLocationCostIn D I X` is at most the cost of any admissible `F` in `D`. -/
theorem indexedFacilityLocationCostIn_le_of_isAdmissible (D : Set (EuclideanSpace ℝ (Fin d)))
    (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d))
    {F : Finset (EuclideanSpace ℝ (Fin d))} (hF : IsAdmissibleFacilitySetIn D F) :
    indexedFacilityLocationCostIn D I X ≤ indexedFacilityCost I X F :=
  csInf_le (bddBelow_indexedFacilityCost_image_in D I X) ⟨F, hF, rfl⟩

/-- When `D` is nonempty, `indexedFacilityLocationCostIn D I X` is at least `1`. -/
theorem one_le_indexedFacilityLocationCostIn {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : D.Nonempty) (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d)) :
    1 ≤ indexedFacilityLocationCostIn D I X :=
  le_csInf (nonempty_indexedFacilityCost_image_in hD I X) fun _ ⟨_, hF, hEq⟩ ↦
    hEq ▸ one_le_indexedFacilityCost I X hF.1

/-- `indexedFacilityLocationCostIn D I X` is nonnegative for every domain `D`. -/
theorem indexedFacilityLocationCostIn_nonneg (D : Set (EuclideanSpace ℝ (Fin d)))
    (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d)) :
    0 ≤ indexedFacilityLocationCostIn D I X := by
  by_cases hD : D.Nonempty
  · exact zero_le_one.trans (one_le_indexedFacilityLocationCostIn hD I X)
  · have hEmpty : indexedFacilityCost I X '' {F | IsAdmissibleFacilitySetIn D F} = ∅ := by
      ext c
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and]
      intro F hF _
      obtain ⟨p, hp⟩ := hF.1
      exact hD ⟨p, hF.2 (Finset.mem_coe.mpr hp)⟩
    rw [indexedFacilityLocationCostIn_def, hEmpty, Real.sInf_empty]

/-- Monotonicity of `indexedFacilityLocationCostIn` in `I` when `D` is nonempty. -/
theorem indexedFacilityLocationCostIn_mono {D : Set (EuclideanSpace ℝ (Fin d))} (hD : D.Nonempty)
    {I J : Finset ι} (hIJ : I ⊆ J) (X : ι → EuclideanSpace ℝ (Fin d)) :
    indexedFacilityLocationCostIn D I X ≤ indexedFacilityLocationCostIn D J X := by
  refine le_csInf (nonempty_indexedFacilityCost_image_in hD J X) ?_
  rintro _ ⟨F, hF, rfl⟩
  refine (indexedFacilityLocationCostIn_le_of_isAdmissible D I X hF).trans ?_
  rw [indexedFacilityCost_def, indexedFacilityCost_def]
  exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg hIJ
    fun _ _ _ ↦ Metric.infDist_nonneg) _

private lemma exists_subset_card_le_indexedFacilityCost_le
    {D : Set (EuclideanSpace ℝ (Fin d))} {I : Finset ι} (hI : I.Nonempty)
    (X : ι → EuclideanSpace ℝ (Fin d)) {F : Finset (EuclideanSpace ℝ (Fin d))}
    (hF : IsAdmissibleFacilitySetIn D F) :
    ∃ F' ⊆ F, IsAdmissibleFacilitySetIn D F' ∧ F'.card ≤ I.card ∧
      indexedFacilityCost I X F' ≤ indexedFacilityCost I X F ∧
      ∀ f ∈ F', ∃ i ∈ I, ‖X i - f‖ ≤ indexedFacilityCost I X F := by
  classical
  choose π hπ_mem hπ_dist using fun i : ι ↦ exists_mem_norm_sub_eq_infDist hF.1 (X i)
  let F' := I.image π
  have hF'_sub : F' ⊆ F := Finset.image_subset_iff.mpr fun i _ ↦ hπ_mem i
  have hF'_adm : IsAdmissibleFacilitySetIn D F' :=
    ⟨hI.image π, Set.Subset.trans (Finset.coe_subset.mpr hF'_sub) hF.2⟩
  refine ⟨F', hF'_sub, hF'_adm, Finset.card_image_le, ?_, ?_⟩
  · rw [indexedFacilityCost_def, indexedFacilityCost_def]
    have hcard : (F'.card : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast Finset.card_le_card hF'_sub
    have hsum : ∑ i ∈ I, Metric.infDist (X i) (↑F' : Set (EuclideanSpace ℝ (Fin d))) ≤
        ∑ i ∈ I, Metric.infDist (X i) (↑F : Set (EuclideanSpace ℝ (Fin d))) :=
      Finset.sum_le_sum fun i hi ↦ (hπ_dist i) ▸
        infDist_le_norm_sub_of_mem (Finset.mem_image_of_mem π hi) (X i)
    linarith
  · intro f hf
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hf
    refine ⟨i, hi, ?_⟩
    rw [hπ_dist i, indexedFacilityCost_def]
    have hle_sum := Finset.single_le_sum (f := fun j ↦
      Metric.infDist (X j) (↑F : Set (EuclideanSpace ℝ (Fin d))))
      (fun _ _ ↦ Metric.infDist_nonneg) hi
    linarith [show (0 : ℝ) ≤ (F.card : ℝ) from Nat.cast_nonneg _]

/-- Attainment of `indexedFacilityLocationCostIn D I X` for nonempty closed `D`. -/
theorem exists_isOptimalIndexedFacilitySetIn {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : D.Nonempty) (hDc : IsClosed D) (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin d)) :
    ∃ F : Finset (EuclideanSpace ℝ (Fin d)), IsOptimalIndexedFacilitySetIn D I X F := by
  classical
  obtain ⟨p₀, hp₀⟩ := hD
  by_cases hI : I.Nonempty
  · let m := I.card
    let M : ℝ := indexedFacilityCost I X {p₀}
    let R : ℝ := ‖p₀‖ + M + ∑ i ∈ I, ‖X i‖
    let K : Set (EuclideanSpace ℝ (Fin d)) := D ∩ Metric.closedBall 0 R
    have hK_compact : IsCompact K :=
      (ProperSpace.isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).of_isClosed_subset
        (hDc.inter Metric.isClosed_closedBall) Set.inter_subset_right
    have hp₀_K : p₀ ∈ K := ⟨hp₀, Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]
      linarith [indexedFacilityCost_nonneg I X {p₀},
        Finset.sum_nonneg (s := I) (fun i _ ↦ norm_nonneg (X i))])⟩
    let tupleCost : ∀ k : ℕ, (Fin (k + 1) → EuclideanSpace ℝ (Fin d)) → ℝ := fun k Φ ↦
      ((k + 1 : ℕ) : ℝ) +
        ∑ i ∈ I, Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (k + 1) ↦ ‖X i - Φ j‖)
    have hcont : ∀ k : ℕ, Continuous (tupleCost k) := fun k ↦ by
      dsimp only [tupleCost]
      exact continuous_const.add (by fun_prop)
    have hKpi : ∀ k : ℕ, IsCompact (Set.univ.pi fun _ : Fin (k + 1) ↦ K) :=
      fun _ ↦ isCompact_univ_pi fun _ ↦ hK_compact
    have hKne : ∀ k : ℕ, (Set.univ.pi fun _ : Fin (k + 1) ↦ K).Nonempty :=
      fun _ ↦ ⟨fun _ ↦ p₀, fun _ _ ↦ hp₀_K⟩
    choose Φ hΦ_mem hΦ_min using fun k : ℕ ↦
      (hKpi k).exists_isMinOn (hKne k) (hcont k).continuousOn
    obtain ⟨kstar, _, hkstar_min⟩ :=
      Finset.exists_min_image (Finset.range m) (fun k ↦ tupleCost k (Φ k))
        (Finset.nonempty_range_iff.mpr hI.card_pos.ne')
    let Fstar : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image (Φ kstar)
    have hFstar_adm : IsAdmissibleFacilitySetIn D Fstar := by
      refine ⟨Finset.univ_nonempty.image (Φ kstar), fun p hp ↦ ?_⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
      exact (hΦ_mem kstar j (Set.mem_univ j)).1
    have hFstar_le_tuple : ∀ k : ℕ, ∀ Ψ ∈ (Set.univ.pi fun _ : Fin (k + 1) ↦ K),
        indexedFacilityCost I X (Finset.univ.image Ψ) ≤ tupleCost k Ψ := fun k Ψ _ ↦ by
      rw [indexedFacilityCost_def]
      have hcard : ((Finset.univ.image Ψ).card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_image_le.trans_eq (Fintype.card_fin (k + 1))
      have hsum : ∑ i ∈ I, Metric.infDist (X i) (↑(Finset.univ.image Ψ) : Set _) =
          ∑ i ∈ I, Finset.univ.inf' Finset.univ_nonempty (fun j : Fin (k + 1) ↦ ‖X i - Ψ j‖) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [infDist_coe_eq_inf' (Finset.univ_nonempty.image Ψ), Finset.inf'_image]; rfl
      dsimp only [tupleCost]; linarith
    have hle_all : ∀ F : Finset (EuclideanSpace ℝ (Fin d)), IsAdmissibleFacilitySetIn D F →
        indexedFacilityCost I X Fstar ≤ indexedFacilityCost I X F := fun F hF ↦ by
      have hred : ∃ F' : Finset (EuclideanSpace ℝ (Fin d)),
          IsAdmissibleFacilitySetIn K F' ∧ F'.card ≤ m ∧
            indexedFacilityCost I X F' ≤ indexedFacilityCost I X F := by
        by_cases hFM : indexedFacilityCost I X F ≤ M
        · obtain ⟨F', _, hF'_adm, hF'_card, hF'_cost, hF'_bound⟩ :=
            exists_subset_card_le_indexedFacilityCost_le hI X hF
          refine ⟨F', ⟨hF'_adm.1, fun f hf ↦ ?_⟩, hF'_card, hF'_cost⟩
          refine ⟨hF'_adm.2 hf, Metric.mem_closedBall.mpr ?_⟩
          obtain ⟨i, hi, hdist⟩ := hF'_bound f (Finset.mem_coe.mp hf)
          have hXi := Finset.single_le_sum (f := fun j ↦ ‖X j‖)
            (fun j _ ↦ norm_nonneg (X j)) hi
          have htri : ‖f‖ ≤ ‖X i‖ + ‖X i - f‖ := by
            calc ‖f‖ = ‖X i - (X i - f)‖ := by simp
              _ ≤ ‖X i‖ + ‖X i - f‖ := norm_sub_le _ _
          rw [dist_zero_right]; linarith [norm_nonneg p₀]
        · refine ⟨{p₀}, isAdmissibleFacilitySetIn_singleton hp₀_K,
            (Finset.card_singleton p₀).trans_le hI.card_pos, le_of_lt (not_le.mp hFM)⟩
      obtain ⟨F', hF'_adm, hF'_card, hF'_cost⟩ := hred
      let k := F'.card - 1
      have hk_succ : k + 1 = F'.card := Nat.sub_add_cancel hF'_adm.1.card_pos
      have hk_mem : k ∈ Finset.range m := Finset.mem_range.mpr (by omega)
      let e : Fin (k + 1) ≃ F' := Fintype.equivOfCardEq (by simp [Fintype.card_coe, hk_succ])
      let Ψ : Fin (k + 1) → EuclideanSpace ℝ (Fin d) := fun j ↦ (e j).1
      have hΨ_mem : Ψ ∈ Set.univ.pi (fun _ : Fin (k + 1) ↦ K) := fun j _ ↦ hF'_adm.2 (e j).2
      have hΨ_cost : tupleCost k Ψ = indexedFacilityCost I X F' := by
        dsimp only [tupleCost]; rw [indexedFacilityCost_def]
        congr 1
        · exact_mod_cast hk_succ
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [infDist_coe_eq_inf' hF'_adm.1]
          refine le_antisymm (Finset.le_inf' hF'_adm.1 _ fun f hf ↦ ?_)
            (Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ Finset.inf'_le _ (e j).2)
          have hle := Finset.inf'_le (s := Finset.univ)
            (f := fun j : Fin (k + 1) ↦ ‖X i - Ψ j‖) (Finset.mem_univ (e.symm ⟨f, hf⟩))
          simpa only [Ψ, Equiv.apply_symm_apply] using hle
      calc indexedFacilityCost I X Fstar
          ≤ tupleCost kstar (Φ kstar) := hFstar_le_tuple kstar (Φ kstar) (hΦ_mem kstar)
        _ ≤ tupleCost k (Φ k) := hkstar_min k hk_mem
        _ ≤ tupleCost k Ψ := isMinOn_iff.mp (hΦ_min k) Ψ hΨ_mem
        _ = indexedFacilityCost I X F' := hΨ_cost
        _ ≤ indexedFacilityCost I X F := hF'_cost
    refine ⟨Fstar, hFstar_adm, le_antisymm
      (le_csInf (nonempty_indexedFacilityCost_image_in ⟨p₀, hp₀⟩ I X) fun _ ⟨F, hF, hEq⟩ ↦
        hEq ▸ hle_all F hF)
      (indexedFacilityLocationCostIn_le_of_isAdmissible D I X hFstar_adm)⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hI; subst hI
    refine ⟨{p₀}, isAdmissibleFacilitySetIn_singleton hp₀, le_antisymm ?_
      (indexedFacilityLocationCostIn_le_of_isAdmissible D ∅ X
        (isAdmissibleFacilitySetIn_singleton hp₀))⟩
    simpa [indexedFacilityCost_def] using one_le_indexedFacilityLocationCostIn ⟨p₀, hp₀⟩ ∅ X

/-- Optimal facility location cost over `unitSquare` for an indexed family `(I, X)`. -/
noncomputable def indexedFacilityLocationCost (I : Finset ι)
    (X : ι → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  indexedFacilityLocationCostIn unitSquare I X

/-- Definitional unfolding of `indexedFacilityLocationCost`. -/
theorem indexedFacilityLocationCost_def (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin 2)) :
    indexedFacilityLocationCost I X =
      sInf (indexedFacilityCost I X '' {F | IsAdmissibleFacilitySet F}) := by rfl

/-- Bridge `indexedFacilityLocationCost I X = indexedFacilityLocationCostIn unitSquare I X`. -/
theorem indexedFacilityLocationCost_eq_in (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin 2)) :
    indexedFacilityLocationCost I X = indexedFacilityLocationCostIn unitSquare I X := by rfl

/-- Predicate stating that `F` is an optimal admissible facility set for `(I, X)`. -/
def IsOptimalIndexedFacilitySet (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin 2))
    (F : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  IsOptimalIndexedFacilitySetIn unitSquare I X F

/-- Definitional unfolding of `IsOptimalIndexedFacilitySet`. -/
theorem isOptimalIndexedFacilitySet_def (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin 2))
    (F : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsOptimalIndexedFacilitySet I X F ↔
      IsAdmissibleFacilitySet F ∧ indexedFacilityCost I X F = indexedFacilityLocationCost I X :=
  Iff.rfl

/-- Characterization of `IsOptimalIndexedFacilitySet`. -/
@[simp, grind =]
theorem isOptimalIndexedFacilitySet_iff {I : Finset ι} {X : ι → EuclideanSpace ℝ (Fin 2)}
    {F : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsOptimalIndexedFacilitySet I X F ↔
      IsAdmissibleFacilitySet F ∧ indexedFacilityCost I X F = indexedFacilityLocationCost I X :=
  Iff.rfl

/-- `indexedFacilityLocationCost I X` is at most the cost of any admissible `F`. -/
theorem indexedFacilityLocationCost_le_of_isAdmissible (I : Finset ι)
    (X : ι → EuclideanSpace ℝ (Fin 2)) {F : Finset (EuclideanSpace ℝ (Fin 2))}
    (hF : IsAdmissibleFacilitySet F) :
    indexedFacilityLocationCost I X ≤ indexedFacilityCost I X F :=
  indexedFacilityLocationCostIn_le_of_isAdmissible unitSquare I X hF

/-- The optimal cost `indexedFacilityLocationCost I X` is at least `1`. -/
theorem one_le_indexedFacilityLocationCost (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin 2)) :
    1 ≤ indexedFacilityLocationCost I X :=
  one_le_indexedFacilityLocationCostIn unitSquare_nonempty I X

/-- The optimal cost `indexedFacilityLocationCost I X` is nonnegative. -/
theorem indexedFacilityLocationCost_nonneg (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ indexedFacilityLocationCost I X :=
  indexedFacilityLocationCostIn_nonneg unitSquare I X

/-- Monotonicity of `indexedFacilityLocationCost` in the index set `I`. -/
theorem indexedFacilityLocationCost_mono {I J : Finset ι} (hIJ : I ⊆ J)
    (X : ι → EuclideanSpace ℝ (Fin 2)) :
    indexedFacilityLocationCost I X ≤ indexedFacilityLocationCost J X :=
  indexedFacilityLocationCostIn_mono unitSquare_nonempty hIJ X

/-- Every `(I, X)` has an optimal admissible facility set `F ⊆ unitSquare`. -/
theorem exists_isOptimalIndexedFacilitySet (I : Finset ι) (X : ι → EuclideanSpace ℝ (Fin 2)) :
    ∃ F : Finset (EuclideanSpace ℝ (Fin 2)), IsOptimalIndexedFacilitySet I X F :=
  exists_isOptimalIndexedFacilitySetIn unitSquare_nonempty isClosed_unitSquare I X

end IndexedObjective

/-! ### 3. Set and Tuple Specializations of the Facility Location Objective -/

/-- Facility location cost $|F| + \sum_{x \in X} \min_{f \in F} \|x - f\|$ for finite `X, F`. -/
noncomputable def facilitySetCost {d : ℕ} (X F : Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  indexedFacilityCost X id F

/-- Definitional unfolding of `facilitySetCost`. -/
theorem facilitySetCost_def {d : ℕ} (X F : Finset (EuclideanSpace ℝ (Fin d))) :
    facilitySetCost X F =
      (F.card : ℝ) + ∑ x ∈ X, Metric.infDist x (↑F : Set (EuclideanSpace ℝ (Fin d))) := by rfl

/-- Bridge equality `facilitySetCost X F = indexedFacilityCost X id F`. -/
theorem facilitySetCost_eq_indexed {d : ℕ} (X F : Finset (EuclideanSpace ℝ (Fin d))) :
    facilitySetCost X F = indexedFacilityCost X id F := by rfl

/-- Optimal facility location cost over `D` for a finite point set `X`. -/
noncomputable def facilityLocationSetCostIn {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  indexedFacilityLocationCostIn D X id

/-- Definitional unfolding of `facilityLocationSetCostIn`. -/
theorem facilityLocationSetCostIn_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d))) :
    facilityLocationSetCostIn D X =
      sInf (facilitySetCost X '' {F | IsAdmissibleFacilitySetIn D F}) := by rfl

/-- Bridge equality `facilityLocationSetCostIn D X = indexedFacilityLocationCostIn D X id`. -/
theorem facilityLocationSetCostIn_eq_indexed {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (X : Finset (EuclideanSpace ℝ (Fin d))) :
    facilityLocationSetCostIn D X = indexedFacilityLocationCostIn D X id := by rfl

/-- Predicate stating that `F` is an optimal admissible facility set in `D` for `X`. -/
def IsOptimalFacilitySetIn {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (X F : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsOptimalIndexedFacilitySetIn D X id F

/-- Definitional unfolding of `IsOptimalFacilitySetIn`. -/
theorem isOptimalFacilitySetIn_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (X F : Finset (EuclideanSpace ℝ (Fin d))) :
    IsOptimalFacilitySetIn D X F ↔
      IsAdmissibleFacilitySetIn D F ∧ facilitySetCost X F = facilityLocationSetCostIn D X :=
  Iff.rfl

/-- Characterization of `IsOptimalFacilitySetIn`. -/
@[simp, grind =]
theorem isOptimalFacilitySetIn_iff {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {X F : Finset (EuclideanSpace ℝ (Fin d))} :
    IsOptimalFacilitySetIn D X F ↔
      IsAdmissibleFacilitySetIn D F ∧ facilitySetCost X F = facilityLocationSetCostIn D X :=
  Iff.rfl

/-- Bridge equivalence `IsOptimalFacilitySetIn D X F ↔ IsOptimalIndexedFacilitySetIn D X id F`. -/
theorem isOptimalFacilitySetIn_iff_indexed {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (X F : Finset (EuclideanSpace ℝ (Fin d))) :
    IsOptimalFacilitySetIn D X F ↔ IsOptimalIndexedFacilitySetIn D X id F := Iff.rfl

/-- Attainment of `facilityLocationSetCostIn D X` for nonempty closed `D`. -/
theorem exists_isOptimalFacilitySetIn {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : D.Nonempty) (hDc : IsClosed D) (X : Finset (EuclideanSpace ℝ (Fin d))) :
    ∃ F : Finset (EuclideanSpace ℝ (Fin d)), IsOptimalFacilitySetIn D X F :=
  exists_isOptimalIndexedFacilitySetIn hD hDc X id

/-- Optimal facility location cost over `unitSquare` for a finite point set `X`. -/
noncomputable def facilityLocationSetCost (X : Finset (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  facilityLocationSetCostIn unitSquare X

/-- Definitional unfolding of `facilityLocationSetCost`. -/
theorem facilityLocationSetCost_def (X : Finset (EuclideanSpace ℝ (Fin 2))) :
    facilityLocationSetCost X =
      sInf (facilitySetCost X '' {F | IsAdmissibleFacilitySet F}) := by rfl

/-- Bridge equality `facilityLocationSetCost X = indexedFacilityLocationCost X id`. -/
theorem facilityLocationSetCost_eq_indexed (X : Finset (EuclideanSpace ℝ (Fin 2))) :
    facilityLocationSetCost X = indexedFacilityLocationCost X id := by rfl

/-- Bridge equality `facilityLocationSetCost X = facilityLocationSetCostIn unitSquare X`. -/
theorem facilityLocationSetCost_eq_in (X : Finset (EuclideanSpace ℝ (Fin 2))) :
    facilityLocationSetCost X = facilityLocationSetCostIn unitSquare X := by rfl

/-- Predicate stating that `F` is an optimal admissible facility set for `X`. -/
def IsOptimalFacilitySet (X F : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  IsOptimalFacilitySetIn unitSquare X F

/-- Definitional unfolding of `IsOptimalFacilitySet`. -/
theorem isOptimalFacilitySet_def (X F : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsOptimalFacilitySet X F ↔
      IsAdmissibleFacilitySet F ∧ facilitySetCost X F = facilityLocationSetCost X := Iff.rfl

/-- Characterization of `IsOptimalFacilitySet`. -/
@[simp, grind =]
theorem isOptimalFacilitySet_iff {X F : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsOptimalFacilitySet X F ↔
      IsAdmissibleFacilitySet F ∧ facilitySetCost X F = facilityLocationSetCost X := Iff.rfl

/-- Bridge equivalence `IsOptimalFacilitySet X F ↔ IsOptimalIndexedFacilitySet X id F`. -/
theorem isOptimalFacilitySet_iff_indexed (X F : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsOptimalFacilitySet X F ↔ IsOptimalIndexedFacilitySet X id F := Iff.rfl

/-- Every finite point set `X` has an optimal admissible facility set `F ⊆ unitSquare`. -/
theorem exists_isOptimalFacilitySet (X : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ F : Finset (EuclideanSpace ℝ (Fin 2)), IsOptimalFacilitySet X F :=
  exists_isOptimalFacilitySetIn unitSquare_nonempty isClosed_unitSquare X

/-- Facility location cost $|F| + \sum_{i=1}^n \min_{f \in F} \|X_i - f\|$ for an $n$-tuple `X`. -/
noncomputable def facilityCost {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Finset (EuclideanSpace ℝ (Fin d))) : ℝ :=
  indexedFacilityCost Finset.univ X F

/-- Definitional unfolding of `facilityCost`. -/
theorem facilityCost_def {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (F : Finset (EuclideanSpace ℝ (Fin d))) :
    facilityCost X F =
      (F.card : ℝ) + ∑ i : Fin n, Metric.infDist (X i) (↑F : Set (EuclideanSpace ℝ (Fin d))) := by
  rfl

/-- Optimal facility location cost over `D` for an $n$-tuple of points `X`. -/
noncomputable def facilityLocationCostIn {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) : ℝ :=
  indexedFacilityLocationCostIn D Finset.univ X

/-- Definitional unfolding of `facilityLocationCostIn`. -/
theorem facilityLocationCostIn_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    facilityLocationCostIn D X =
      sInf (facilityCost X '' {F | IsAdmissibleFacilitySetIn D F}) := by rfl

/-- Bridge equality `facilityLocationCostIn D X = indexedFacilityLocationCostIn D univ X`. -/
theorem facilityLocationCostIn_eq_indexed {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    facilityLocationCostIn D X = indexedFacilityLocationCostIn D Finset.univ X := by rfl

/-- `facilityLocationCostIn D X` is at most `facilityCost X F` for admissible `F` in `D`. -/
theorem facilityLocationCostIn_le_of_isAdmissible {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) {F : Finset (EuclideanSpace ℝ (Fin d))}
    (hF : IsAdmissibleFacilitySetIn D F) :
    facilityLocationCostIn D X ≤ facilityCost X F :=
  indexedFacilityLocationCostIn_le_of_isAdmissible D Finset.univ X hF

/-- `facilityLocationCostIn D X` is nonnegative for every domain `D`. -/
theorem facilityLocationCostIn_nonneg {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) : 0 ≤ facilityLocationCostIn D X :=
  indexedFacilityLocationCostIn_nonneg D Finset.univ X

/-- Predicate stating that `F` is an optimal admissible facility set in `D` for $n$-tuple `X`. -/
def IsOptimalTupleFacilitySetIn {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (F : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsOptimalIndexedFacilitySetIn D Finset.univ X F

/-- Definitional unfolding of `IsOptimalTupleFacilitySetIn`. -/
theorem isOptimalTupleFacilitySetIn_def {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (F : Finset (EuclideanSpace ℝ (Fin d))) :
    IsOptimalTupleFacilitySetIn D X F ↔
      IsAdmissibleFacilitySetIn D F ∧ facilityCost X F = facilityLocationCostIn D X := Iff.rfl

/-- Characterization of `IsOptimalTupleFacilitySetIn`. -/
@[simp, grind =]
theorem isOptimalTupleFacilitySetIn_iff {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {F : Finset (EuclideanSpace ℝ (Fin d))} :
    IsOptimalTupleFacilitySetIn D X F ↔
      IsAdmissibleFacilitySetIn D F ∧ facilityCost X F = facilityLocationCostIn D X := Iff.rfl

/-- Bridge `IsOptimalTupleFacilitySetIn D X F ↔ IsOptimalIndexedFacilitySetIn D univ X F`. -/
theorem isOptimalTupleFacilitySetIn_iff_indexed {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) (F : Finset (EuclideanSpace ℝ (Fin d))) :
    IsOptimalTupleFacilitySetIn D X F ↔ IsOptimalIndexedFacilitySetIn D Finset.univ X F :=
  Iff.rfl

/-- Attainment of `facilityLocationCostIn D X` for nonempty closed `D`. -/
theorem exists_isOptimalTupleFacilitySetIn {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : D.Nonempty) (hDc : IsClosed D) {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∃ F : Finset (EuclideanSpace ℝ (Fin d)), IsOptimalTupleFacilitySetIn D X F :=
  exists_isOptimalIndexedFacilitySetIn hD hDc Finset.univ X

/-- Optimal facility location cost over `unitSquare` for an $n$-tuple of points `X`. -/
noncomputable def facilityLocationCost {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  facilityLocationCostIn unitSquare X

/-- Definitional unfolding of `facilityLocationCost`. -/
theorem facilityLocationCost_def {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin 2)) :
    facilityLocationCost X =
      sInf (facilityCost X '' {F | IsAdmissibleFacilitySet F}) := by rfl

/-- Bridge equality `facilityLocationCost X = indexedFacilityLocationCost Finset.univ X`. -/
theorem facilityLocationCost_eq_indexed {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin 2)) :
    facilityLocationCost X = indexedFacilityLocationCost Finset.univ X := by rfl

/-- Bridge equality `facilityLocationCost X = facilityLocationCostIn unitSquare X`. -/
theorem facilityLocationCost_eq_in {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin 2)) :
    facilityLocationCost X = facilityLocationCostIn unitSquare X := by rfl

/-- Predicate stating that `F` is an optimal admissible facility set for the $n$-tuple `X`. -/
def IsOptimalTupleFacilitySet {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin 2))
    (F : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  IsOptimalTupleFacilitySetIn unitSquare X F

/-- Definitional unfolding of `IsOptimalTupleFacilitySet`. -/
theorem isOptimalTupleFacilitySet_def {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin 2))
    (F : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsOptimalTupleFacilitySet X F ↔
      IsAdmissibleFacilitySet F ∧ facilityCost X F = facilityLocationCost X := Iff.rfl

/-- Characterization of `IsOptimalTupleFacilitySet`. -/
@[simp, grind =]
theorem isOptimalTupleFacilitySet_iff {n : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin 2)}
    {F : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsOptimalTupleFacilitySet X F ↔
      IsAdmissibleFacilitySet F ∧ facilityCost X F = facilityLocationCost X := Iff.rfl

/-- Bridge `IsOptimalTupleFacilitySet X F ↔ IsOptimalIndexedFacilitySet Finset.univ X F`. -/
theorem isOptimalTupleFacilitySet_iff_indexed {n : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin 2)) (F : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsOptimalTupleFacilitySet X F ↔ IsOptimalIndexedFacilitySet Finset.univ X F := Iff.rfl

/-- Every $n$-tuple `X` has an optimal admissible facility set `F ⊆ unitSquare`. -/
theorem exists_isOptimalTupleFacilitySet {n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin 2)) :
    ∃ F : Finset (EuclideanSpace ℝ (Fin 2)), IsOptimalTupleFacilitySet X F :=
  exists_isOptimalTupleFacilitySetIn unitSquare_nonempty isClosed_unitSquare X

/-- When `X` has distinct points, `facilityCost X F = facilitySetCost (Finset.univ.image X) F`. -/
theorem facilityCost_eq_facilitySetCost_image {d n : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    (hX : Function.Injective X) (F : Finset (EuclideanSpace ℝ (Fin d))) :
    facilityCost X F = facilitySetCost (Finset.univ.image X) F := by
  classical
  rw [facilityCost_def, facilitySetCost_def, Finset.sum_image fun _ _ _ _ h ↦ hX h]

/-- When `X` has distinct points, `facilityLocationCostIn D X` coincides with
`facilityLocationSetCostIn D (Finset.univ.image X)`. -/
theorem facilityLocationCostIn_eq_facilityLocationSetCostIn_image {d : ℕ}
    (D : Set (EuclideanSpace ℝ (Fin d))) {n : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    (hX : Function.Injective X) :
    facilityLocationCostIn D X = facilityLocationSetCostIn D (Finset.univ.image X) := by
  classical
  rw [facilityLocationCostIn_def, facilityLocationSetCostIn_def]
  congr 1
  ext c
  simp [facilityCost_eq_facilitySetCost_image hX]

/-- When `X` has distinct points, `facilityLocationCost X` coincides with
`facilityLocationSetCost (Finset.univ.image X)`. -/
theorem facilityLocationCost_eq_facilityLocationSetCost_image {n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin 2)} (hX : Function.Injective X) :
    facilityLocationCost X = facilityLocationSetCost (Finset.univ.image X) :=
  facilityLocationCostIn_eq_facilityLocationSetCostIn_image unitSquare hX

end Papers.arxiv_2012_04488
