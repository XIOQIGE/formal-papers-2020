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

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2012_04488.Approximation

/-!
# Uniform-Grid Bounds, Continuity, Measurability, and Uniform Square Measure

This module provides the deterministic uniform-grid upper bounds on $[0, 1]^2$, Lipschitz
continuity and Borel measurability of `facilityLocationCostIn` / `facilityLocationCost` and
`pointRadius` in arbitrary Euclidean dimension `EuclideanSpace ℝ (Fin d)`, and the uniform
probability measures on $[0, 1]^2$ and $([0, 1]^2)^n$ needed for Section 2
(`\label{thm:expectation}`) and Section 3 (`\label{thm:weak}`, `\label{thm:strong}`) of Sandeep
Silwal, *A Concentration Inequality for the Facility Location Problem* (`arXiv:2012.04488v2`):

1. **Deterministic Uniform-Grid Bounds (Section 2 & Theorem 3.2)**:
   - `gridCenter`, `gridFacilitySet`: $m \times m$ grid cell centers in $[0, 1]^2$.
   - `facilityLocationCost_le_grid_bound` ($C_n(X) \le m^2 + n / m$),
     `facilityLocationCost_le_five_mul_rpow_two_thirds` ($C_n(X) \le 5 n^{2/3}$),
     `sum_pointRadius_le_fifteen_mul_rpow_two_thirds` ($\sum_{i=1}^n r_{X_i} \le 15 n^{2/3}$).
2. **Lipschitz Continuity and Borel Measurability**:
   - `facilityLocationCostIn_le_add_sum_norm`, `abs_facilityLocationCostIn_sub_le_sum_norm`,
     `lipschitzWith_facilityLocationCostIn`, `continuous_facilityLocationCostIn`,
     `measurable_facilityLocationCostIn` (for arbitrary nonempty $D \subseteq \mathbb{R}^d$),
     and unit-square specializations (`abs_facilityLocationCost_sub_le_sum_norm`,
     `lipschitzWith_facilityLocationCost`, `continuous_facilityLocationCost`,
     `measurable_facilityLocationCost`).
   - `lt_indexedPointRadius_iff`, `measurable_pointRadius_eval`, `measurable_pointRadius_cons`
     (in `EuclideanSpace ℝ (Fin d)`).
3. **Uniform Measure on $[0, 1]^2$ and Ball-Measure Bounds**:
   - `uniformSquareMeasure`, `uniformSampleMeasure`.
   - `uniformSquareMeasure_closedBall_le`, `le_uniformSquareMeasure_closedBall`.

## Main declarations

* `Papers.«arxiv-2012.04488».gridCenter`, `Papers.«arxiv-2012.04488».gridFacilitySet`
* `Papers.«arxiv-2012.04488».facilityLocationCost_le_grid_bound`
* `Papers.«arxiv-2012.04488».facilityLocationCost_le_five_mul_rpow_two_thirds`
* `Papers.«arxiv-2012.04488».sum_pointRadius_le_fifteen_mul_rpow_two_thirds`
* `Papers.«arxiv-2012.04488».abs_facilityLocationCostIn_sub_le_sum_norm`,
  `Papers.«arxiv-2012.04488».lipschitzWith_facilityLocationCostIn`,
  `Papers.«arxiv-2012.04488».continuous_facilityLocationCostIn`,
  `Papers.«arxiv-2012.04488».measurable_facilityLocationCostIn`
* `Papers.«arxiv-2012.04488».abs_facilityLocationCost_sub_le_sum_norm`,
  `Papers.«arxiv-2012.04488».lipschitzWith_facilityLocationCost`,
  `Papers.«arxiv-2012.04488».continuous_facilityLocationCost`,
  `Papers.«arxiv-2012.04488».measurable_facilityLocationCost`
* `Papers.«arxiv-2012.04488».measurable_pointRadius_eval`,
  `Papers.«arxiv-2012.04488».measurable_pointRadius_cons`
* `Papers.«arxiv-2012.04488».uniformSquareMeasure`,
  `Papers.«arxiv-2012.04488».uniformSampleMeasure`
* `Papers.«arxiv-2012.04488».uniformSquareMeasure_closedBall_le`,
  `Papers.«arxiv-2012.04488».le_uniformSquareMeasure_closedBall`

## Source correspondence

* `main.tex` (`arXiv:2012.04488v2`):
  - Section 2 (`\label{thm:expectation}`, lines 253–262) & Theorem 3.2 proof (line 322):
    `gridCenter`, `gridFacilitySet`, `facilityLocationCost_le_grid_bound`,
    `facilityLocationCost_le_five_mul_rpow_two_thirds`,
    `sum_pointRadius_le_fifteen_mul_rpow_two_thirds`, `uniformSquareMeasure`,
    `uniformSampleMeasure`, `uniformSquareMeasure_closedBall_le`,
    `le_uniformSquareMeasure_closedBall`, measurability of $C_n$ and $r_{X_i}$.

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2012_04488

private lemma sq_rpow_one_third {a : ℝ} (ha : 0 ≤ a) :
    (a ^ (1 / 3 : ℝ)) ^ 2 = a ^ (2 / 3 : ℝ) := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ha]
  norm_num

private lemma rpow_one_third_cubed {a : ℝ} (ha : 0 ≤ a) :
    (a ^ (1 / 3 : ℝ)) ^ 3 = a := by
  rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul ha]
  norm_num

/-! ### 1. Deterministic Uniform-Grid Bounds on $C_n(X)$ and $\sum_{i=1}^n r_{X_i}$ -/

/-- The grid center $((a + 1/2)/m, (b + 1/2)/m) \in [0, 1]^2$ for cell `(a, b) : Fin m × Fin m`. -/
noncomputable def gridCenter {m : ℕ} (ab : Fin m × Fin m) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![((ab.1.1 : ℝ) + 1 / 2) / (m : ℝ), ((ab.2.1 : ℝ) + 1 / 2) / (m : ℝ)]

/-- Definitional unfolding of `gridCenter`. -/
theorem gridCenter_def {m : ℕ} (ab : Fin m × Fin m) :
    gridCenter ab = (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![((ab.1.1 : ℝ) + 1 / 2) / (m : ℝ), ((ab.2.1 : ℝ) + 1 / 2) / (m : ℝ)] := by
  rfl

/-- Every grid center `gridCenter ab` (`ab : Fin m × Fin m`, `m ≥ 1`) lies in `unitSquare`. -/
theorem gridCenter_mem_unitSquare {m : ℕ} (ab : Fin m × Fin m) :
    gridCenter ab ∈ unitSquare := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Fin.pos ab.1).ne'
  rw [mem_unitSquare_iff]
  intro i
  fin_cases i
  · have ha : (ab.1.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast ab.1.2
    have ha0 : (0 : ℝ) ≤ (ab.1.1 : ℝ) := Nat.cast_nonneg _
    change ((ab.1.1 : ℝ) + 1 / 2) / (m : ℝ) ∈ Set.Icc (0 : ℝ) 1
    exact ⟨by positivity, (div_le_iff₀ hm_pos).mpr (by linarith)⟩
  · have hb : (ab.2.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast ab.2.2
    have hb0 : (0 : ℝ) ≤ (ab.2.1 : ℝ) := Nat.cast_nonneg _
    change ((ab.2.1 : ℝ) + 1 / 2) / (m : ℝ) ∈ Set.Icc (0 : ℝ) 1
    exact ⟨by positivity, (div_le_iff₀ hm_pos).mpr (by linarith)⟩

/-- The finite facility set of $m \times m$ uniform grid cell centers in $[0, 1]^2$. -/
noncomputable def gridFacilitySet (m : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.univ.image (gridCenter (m := m))

/-- Definitional unfolding of `gridFacilitySet`. -/
theorem gridFacilitySet_def (m : ℕ) :
    gridFacilitySet m = Finset.univ.image (gridCenter (m := m)) := by
  rfl

/-- For `m ≥ 1`, `gridFacilitySet m` is an admissible facility set of cardinality at most `m^2`. -/
theorem isAdmissibleFacilitySet_gridFacilitySet {m : ℕ} (hm : 0 < m) :
    IsAdmissibleFacilitySet (gridFacilitySet m) := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  rw [isAdmissibleFacilitySet_iff]
  refine ⟨Finset.univ_nonempty.image gridCenter, ?_⟩
  intro p hp
  rw [gridFacilitySet, Finset.mem_coe, Finset.mem_image] at hp
  obtain ⟨ab, _, rfl⟩ := hp
  exact gridCenter_mem_unitSquare ab

/-- The cardinality of `gridFacilitySet m` is at most `m ^ 2`. -/
theorem card_gridFacilitySet_le (m : ℕ) :
    (gridFacilitySet m).card ≤ m ^ 2 := by
  calc (gridFacilitySet m).card
      ≤ (Finset.univ : Finset (Fin m × Fin m)).card := Finset.card_image_le
    _ = m ^ 2 := by simp [sq]

private lemma exists_fin_abs_sub_grid_coord_le {m : ℕ} (hm : 0 < m) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ k : Fin m, |t - ((k.1 : ℝ) + 1 / 2) / (m : ℝ)| ≤ 1 / (2 * (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let j := min ⌊t * (m : ℝ)⌋₊ (m - 1)
  have hj_lt : j < m := Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hm Nat.one_pos)
  refine ⟨⟨j, hj_lt⟩, ?_⟩
  have htm_nonneg : 0 ≤ t * (m : ℝ) := mul_nonneg ht0 hm_pos.le
  have htm_le : t * (m : ℝ) ≤ (m : ℝ) := by nlinarith
  have hj_le : (j : ℝ) ≤ t * (m : ℝ) := by
    dsimp only [j]
    rw [Nat.cast_min]
    refine min_le_iff.mpr ?_
    left
    exact Nat.floor_le htm_nonneg
  have htm_lt : t * (m : ℝ) ≤ (j : ℝ) + 1 := by
    dsimp only [j]
    rcases le_total ⌊t * (m : ℝ)⌋₊ (m - 1) with hmin | hmin
    · rw [min_eq_left hmin]
      exact (Nat.lt_floor_add_one (t * (m : ℝ))).le
    · rw [min_eq_right hmin, Nat.cast_sub hm]
      simpa using htm_le
  have h3 : |2 * (t * (m : ℝ)) - (2 * (j : ℝ) + 1)| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hEq : t - ((j : ℝ) + 1 / 2) / (m : ℝ) =
      (2 * (t * (m : ℝ)) - (2 * (j : ℝ) + 1)) / (2 * (m : ℝ)) := by
    field_simp
  rw [hEq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
  exact div_le_div_of_nonneg_right h3 (by positivity)

/-- Every point `x ∈ unitSquare` is at distance at most `1 / m` from some facility in
`gridFacilitySet m` (`m ≥ 1`). -/
theorem infDist_gridFacilitySet_le {m : ℕ} (hm : 0 < m)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ unitSquare) :
    Metric.infDist x (↑(gridFacilitySet m) : Set (EuclideanSpace ℝ (Fin 2))) ≤ 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hxu := mem_unitSquare_iff.mp hx
  obtain ⟨k0, hk0⟩ := exists_fin_abs_sub_grid_coord_le hm (hxu 0).1 (hxu 0).2
  obtain ⟨k1, hk1⟩ := exists_fin_abs_sub_grid_coord_le hm (hxu 1).1 (hxu 1).2
  have hmem : gridCenter (k0, k1) ∈ gridFacilitySet m :=
    Finset.mem_image_of_mem gridCenter (Finset.mem_univ (k0, k1))
  refine (infDist_le_norm_sub_of_mem hmem x).trans ?_
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  set d : ℝ := 1 / (2 * (m : ℝ))
  have h0 : ‖(x - gridCenter (k0, k1)) 0‖ ^ 2 ≤ d ^ 2 := by
    change |x 0 - ((k0.1 : ℝ) + 1 / 2) / (m : ℝ)| ^ 2 ≤ d ^ 2
    exact pow_le_pow_left₀ (abs_nonneg _) hk0 2
  have h1 : ‖(x - gridCenter (k0, k1)) 1‖ ^ 2 ≤ d ^ 2 := by
    change |x 1 - ((k1.1 : ℝ) + 1 / 2) / (m : ℝ)| ^ 2 ≤ d ^ 2
    exact pow_le_pow_left₀ (abs_nonneg _) hk1 2
  have hsum : ‖(x - gridCenter (k0, k1)) 0‖ ^ 2 + ‖(x - gridCenter (k0, k1)) 1‖ ^ 2 ≤
      (1 / (m : ℝ)) ^ 2 := by
    have hhalf : 2 * d ^ 2 ≤ (1 / (m : ℝ)) ^ 2 := by
      have : (1 / (m : ℝ)) ^ 2 - 2 * d ^ 2 = 2 * d ^ 2 := by
        dsimp only [d]
        ring
      nlinarith [sq_nonneg d]
    linarith
  exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq (by positivity))

/-- Uniform-grid cost bound (Section 2.1, line 255): for any grid resolution `m ≥ 1` and any
$n$-tuple `X` in `unitSquare`, $C_n(X) \le m^2 + n / m$. -/
theorem facilityLocationCost_le_grid_bound {n m : ℕ} (hm : 0 < m)
    {X : Fin n → EuclideanSpace ℝ (Fin 2)} (hX : ∀ i, X i ∈ unitSquare) :
    facilityLocationCost X ≤ (m : ℝ) ^ 2 + (n : ℝ) / (m : ℝ) := by
  rw [facilityLocationCost_eq_indexed]
  refine (indexedFacilityLocationCost_le_of_isAdmissible Finset.univ X
    (isAdmissibleFacilitySet_gridFacilitySet hm)).trans ?_
  rw [indexedFacilityCost_def]
  have hcard : ((gridFacilitySet m).card : ℝ) ≤ (m : ℝ) ^ 2 := by
    exact_mod_cast card_gridFacilitySet_le m
  have hsum : ∑ i : Fin n,
      Metric.infDist (X i) (↑(gridFacilitySet m) : Set (EuclideanSpace ℝ (Fin 2))) ≤
        (n : ℝ) / (m : ℝ) := by
    calc ∑ i : Fin n,
          Metric.infDist (X i) (↑(gridFacilitySet m) : Set (EuclideanSpace ℝ (Fin 2)))
        ≤ ∑ _i : Fin n, (1 / (m : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ infDist_gridFacilitySet_le hm (hX i)
      _ = (n : ℝ) / (m : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  linarith

/-- Deterministic $O(n^{2/3})$ upper bound on the facility location cost: for every `n ≥ 1` and
every configuration `X : Fin n → EuclideanSpace ℝ (Fin 2)` in `unitSquare`,
$C_n(X) \le 5 n^{2/3}$. -/
theorem facilityLocationCost_le_five_mul_rpow_two_thirds {n : ℕ} (hn : 0 < n)
    {X : Fin n → EuclideanSpace ℝ (Fin 2)} (hX : ∀ i, X i ∈ unitSquare) :
    facilityLocationCost X ≤ 5 * (n : ℝ) ^ (2 / 3 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set q := (n : ℝ) ^ (1 / 3 : ℝ)
  have hq_ge_one : 1 ≤ q := Real.one_le_rpow hn_ge_one (by norm_num)
  let m := ⌈q⌉₊
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hq_le_m : q ≤ (m : ℝ) := Nat.le_ceil q
  have hm_le_two_q : (m : ℝ) ≤ 2 * q := by
    have hlt : (m : ℝ) < q + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hm_sq : (m : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ (2 / 3 : ℝ) := by
    calc (m : ℝ) ^ 2 ≤ (2 * q) ^ 2 := by nlinarith
      _ = 4 * q ^ 2 := by ring
      _ = 4 * (n : ℝ) ^ (2 / 3 : ℝ) := by rw [sq_rpow_one_third hn_pos.le]
  have hdiv : (n : ℝ) / (m : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
    have h1 : (n : ℝ) / (m : ℝ) ≤ (n : ℝ) / q :=
      div_le_div_of_nonneg_left hn_pos.le (by positivity) hq_le_m
    have h2 : (n : ℝ) / q = (n : ℝ) ^ (2 / 3 : ℝ) := by
      rw [div_eq_iff (by positivity), ← sq_rpow_one_third hn_pos.le]
      calc (n : ℝ) = q ^ 3 := (rpow_one_third_cubed hn_pos.le).symm
        _ = q ^ 2 * q := by ring
    linarith
  exact (facilityLocationCost_le_grid_bound hm_pos hX).trans (by linarith)

/-- Deterministic $O(n^{2/3})$ upper bound on the sum of local radii (used in the proof of
Theorem 3.2, line 302): for every `n : ℕ` and every configuration
`X : Fin n → EuclideanSpace ℝ (Fin 2)` in `unitSquare`,
$\sum_{i=1}^n r_{X_i} \le 15 n^{2/3}$. -/
theorem sum_pointRadius_le_fifteen_mul_rpow_two_thirds {n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin 2)} (hX : ∀ i, X i ∈ unitSquare) :
    ∑ i : Fin n, pointRadius X (X i) ≤ 15 * (n : ℝ) ^ (2 / 3 : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 := (facilityLocationCost_bounds hn hX).1
    have h2 := facilityLocationCost_le_five_mul_rpow_two_thirds hn hX
    linarith

/-! ### 2. Lipschitz Continuity and Measurability of $C_n$ and $r_p$ -/

/-- Global Lipschitz estimate for `facilityLocationCostIn`: for any nonempty domain `D` and
configurations `X, Y : Fin n → EuclideanSpace ℝ (Fin d)`,
$C_n(X) \le C_n(Y) + \sum_{i=1}^n \|X_i - Y_i\|$. -/
theorem facilityLocationCostIn_le_add_sum_norm {d n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : D.Nonempty)
    (X Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    facilityLocationCostIn D X ≤ facilityLocationCostIn D Y + ∑ i : Fin n, ‖X i - Y i‖ := by
  obtain ⟨p₀, hp₀⟩ := hD
  have hne : (facilityCost Y '' {F | IsAdmissibleFacilitySetIn D F}).Nonempty :=
    ⟨facilityCost Y {p₀}, {p₀}, isAdmissibleFacilitySetIn_singleton hp₀, rfl⟩
  rw [facilityLocationCostIn_def (D := D) (X := Y)]
  have hle : facilityLocationCostIn D X - ∑ i : Fin n, ‖X i - Y i‖ ≤
      sInf (facilityCost Y '' {F | IsAdmissibleFacilitySetIn D F}) := by
    refine le_csInf hne ?_
    rintro _ ⟨F, hF, rfl⟩
    have hFX : facilityLocationCostIn D X ≤ facilityCost X F :=
      facilityLocationCostIn_le_of_isAdmissible D X hF
    have hcost : facilityCost X F ≤ facilityCost Y F + ∑ i : Fin n, ‖X i - Y i‖ := by
      rw [facilityCost_def, facilityCost_def]
      calc (F.card : ℝ) + ∑ i : Fin n, Metric.infDist (X i) (↑F : Set _)
          ≤ (F.card : ℝ) +
              ∑ i : Fin n, (Metric.infDist (Y i) (↑F : Set _) + ‖X i - Y i‖) := by
            refine add_le_add_right (Finset.sum_le_sum fun i _ ↦ ?_) _
            simpa only [dist_eq_norm] using
              Metric.infDist_le_infDist_add_dist (x := X i) (y := Y i) (s := (↑F : Set _))
        _ = ((F.card : ℝ) + ∑ i : Fin n, Metric.infDist (Y i) (↑F : Set _)) +
              ∑ i : Fin n, ‖X i - Y i‖ := by
            rw [Finset.sum_add_distrib, add_assoc]
    linarith
  linarith

/-- Global Lipschitz estimate for `facilityLocationCost`: for any two configurations
`X, Y : Fin n → EuclideanSpace ℝ (Fin 2)`,
$C_n(X) \le C_n(Y) + \sum_{i=1}^n \|X_i - Y_i\|$. -/
theorem facilityLocationCost_le_add_sum_norm {n : ℕ}
    (X Y : Fin n → EuclideanSpace ℝ (Fin 2)) :
    facilityLocationCost X ≤ facilityLocationCost Y + ∑ i : Fin n, ‖X i - Y i‖ := by
  simp_rw [facilityLocationCost_eq_in]
  exact facilityLocationCostIn_le_add_sum_norm unitSquare_nonempty X Y

/-- Symmetric Lipschitz bound for `facilityLocationCostIn`: for any nonempty domain `D`,
$|C_n(X) - C_n(Y)| \le \sum_{i=1}^n \|X_i - Y_i\|$. -/
theorem abs_facilityLocationCostIn_sub_le_sum_norm {d n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : D.Nonempty)
    (X Y : Fin n → EuclideanSpace ℝ (Fin d)) :
    |facilityLocationCostIn D X - facilityLocationCostIn D Y| ≤ ∑ i : Fin n, ‖X i - Y i‖ := by
  rw [abs_sub_le_iff]
  refine ⟨by linarith [facilityLocationCostIn_le_add_sum_norm hD X Y], ?_⟩
  have hYX := facilityLocationCostIn_le_add_sum_norm hD Y X
  have hrev : ∑ i : Fin n, ‖Y i - X i‖ = ∑ i : Fin n, ‖X i - Y i‖ :=
    Finset.sum_congr rfl fun i _ ↦ norm_sub_rev (Y i) (X i)
  linarith

/-- Symmetric Lipschitz bound for `facilityLocationCost`:
$|C_n(X) - C_n(Y)| \le \sum_{i=1}^n \|X_i - Y_i\|$. -/
theorem abs_facilityLocationCost_sub_le_sum_norm {n : ℕ}
    (X Y : Fin n → EuclideanSpace ℝ (Fin 2)) :
    |facilityLocationCost X - facilityLocationCost Y| ≤ ∑ i : Fin n, ‖X i - Y i‖ := by
  simp_rw [facilityLocationCost_eq_in]
  exact abs_facilityLocationCostIn_sub_le_sum_norm unitSquare_nonempty X Y

/-- `facilityLocationCostIn D` is `n`-Lipschitz with respect to the sup norm on
`Fin n → EuclideanSpace ℝ (Fin d)` when `D` is nonempty. -/
theorem lipschitzWith_facilityLocationCostIn {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : D.Nonempty) (n : ℕ) :
    LipschitzWith (n : ℝ≥0) (facilityLocationCostIn D (n := n)) := by
  refine LipschitzWith.of_dist_le_mul fun X Y ↦ ?_
  rw [Real.dist_eq]
  refine (abs_facilityLocationCostIn_sub_le_sum_norm hD X Y).trans ?_
  calc ∑ i : Fin n, ‖X i - Y i‖
      ≤ ∑ _i : Fin n, dist X Y :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [← dist_eq_norm]
          exact dist_le_pi_dist X Y i
    _ = (n : ℝ) * dist X Y := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- `facilityLocationCost` is `n`-Lipschitz with respect to the sup norm on
`Fin n → EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitzWith_facilityLocationCost (n : ℕ) :
    LipschitzWith (n : ℝ≥0) (facilityLocationCost (n := n)) := by
  have hEq : (facilityLocationCost (n := n)) = facilityLocationCostIn unitSquare (n := n) :=
    funext fun X ↦ facilityLocationCost_eq_in X
  rw [hEq]
  exact lipschitzWith_facilityLocationCostIn unitSquare_nonempty n

/-- `facilityLocationCostIn D` is continuous on `Fin n → EuclideanSpace ℝ (Fin d)` when `D` is
nonempty. -/
theorem continuous_facilityLocationCostIn {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : D.Nonempty) (n : ℕ) :
    Continuous (facilityLocationCostIn D (n := n)) :=
  (lipschitzWith_facilityLocationCostIn hD n).continuous

/-- `facilityLocationCost` is continuous on `Fin n → EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_facilityLocationCost (n : ℕ) :
    Continuous (facilityLocationCost (n := n)) :=
  (lipschitzWith_facilityLocationCost n).continuous

/-- `facilityLocationCostIn D` is Borel measurable on `Fin n → EuclideanSpace ℝ (Fin d)` when `D`
is nonempty. -/
theorem measurable_facilityLocationCostIn {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : D.Nonempty) (n : ℕ) :
    Measurable (facilityLocationCostIn D (n := n)) :=
  (continuous_facilityLocationCostIn hD n).measurable

/-- `facilityLocationCost` is Borel measurable on `Fin n → EuclideanSpace ℝ (Fin 2)`. -/
theorem measurable_facilityLocationCost (n : ℕ) :
    Measurable (facilityLocationCost (n := n)) :=
  (continuous_facilityLocationCost n).measurable

/-- Strict lower-bound characterization of `indexedPointRadius`: for `i ∈ I`,
`c < indexedPointRadius I X (X i)` if and only if `c ≤ 0` or `indexedRadiusSum I X (X i) c < 1`. -/
theorem lt_indexedPointRadius_iff {d : ℕ} {ι : Type*} {I : Finset ι}
    (X : ι → EuclideanSpace ℝ (Fin d)) {i : ι} (hi : i ∈ I) (c : ℝ) :
    c < indexedPointRadius I X (X i) ↔ c ≤ 0 ∨ indexedRadiusSum I X (X i) c < 1 := by
  constructor
  · intro hlt
    rcases le_or_gt c 0 with hc | hc
    · exact Or.inl hc
    · right
      have h1 := (indexedRadiusSum_strictMonoOn X hi) hc.le
        (indexedPointRadius_pos X hi).le hlt
      rwa [indexedRadiusSum_indexedPointRadius X hi] at h1
  · rintro (hc | hsum)
    · exact hc.trans_lt (indexedPointRadius_pos X hi)
    · by_contra hge
      push Not at hge
      have h1 := indexedRadiusSum_mono_radius I X (X i) hge
      rw [indexedRadiusSum_indexedPointRadius X hi] at h1
      linarith

/-- For every `i : Fin n`, `X ↦ pointRadius X (X i)` is Borel measurable on
`Fin n → EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_pointRadius_eval {d n : ℕ} (i : Fin n) :
    Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ pointRadius X (X i)) := by
  refine measurable_of_Ioi fun c ↦ ?_
  have hEq : (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ pointRadius X (X i)) ⁻¹' Set.Ioi c =
      {X | c ≤ 0} ∪ {X | tupleRadiusSum X (X i) c < 1} := by
    ext X
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_union, Set.mem_ofPred_eq,
      pointRadius_eq_indexedPointRadius, tupleRadiusSum_eq_indexedRadiusSum]
    exact lt_indexedPointRadius_iff X (Finset.mem_univ i) c
  rw [hEq]
  refine MeasurableSet.union (MeasurableSet.const _) ?_
  have hcont : Continuous (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦
      tupleRadiusSum X (X i) c) := by
    have hsum : (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ tupleRadiusSum X (X i) c) =
        fun X ↦ ∑ j : Fin n, max (c - ‖X i - X j‖) 0 :=
      funext fun X ↦ by
        rw [tupleRadiusSum_eq_indexedRadiusSum]
        exact indexedRadiusSum_eq_sum_max Finset.univ X (X i) c
    rw [hsum]
    fun_prop
  exact (isOpen_lt hcont continuous_const).measurableSet

/-- For every fixed `p : EuclideanSpace ℝ (Fin d)`,
`Y ↦ pointRadius (Fin.cons p Y) p` is Borel measurable on `Fin m → EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_pointRadius_cons {d : ℕ} (m : ℕ) (p : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun Y : Fin m → EuclideanSpace ℝ (Fin d) ↦ pointRadius (Fin.cons p Y) p) := by
  have hcomp : (fun Y : Fin m → EuclideanSpace ℝ (Fin d) ↦ pointRadius (Fin.cons p Y) p) =
      (fun X : Fin (m + 1) → EuclideanSpace ℝ (Fin d) ↦ pointRadius X (X 0)) ∘
        (Fin.cons p) := by
    ext Y
    simp
  rw [hcomp]
  refine (measurable_pointRadius_eval 0).comp ?_
  rw [measurable_pi_iff]
  intro i
  refine Fin.cases ?_ ?_ i
  · simp [measurable_const]
  · intro j
    simp [measurable_pi_apply j]

/-! ### 3. Uniform Probability Measure on $[0, 1]^2$ and Product Sample Measure -/

/-- Volume of an axis-aligned rectangle `{p | ∀ i : Fin 2, p i ∈ s i}` in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem volume_box_fin_two (s : Fin 2 → Set ℝ) :
    volume {p : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, p i ∈ s i} =
      volume (s 0) * volume (s 1) := by
  have hpre : {p : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, p i ∈ s i} =
      (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' (Set.univ.pi s) := by
    ext p
    simp
  rw [hpre,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage_equiv]
  change (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) (Set.univ.pi s) =
    volume (s 0) * volume (s 1)
  rw [Measure.pi_pi, Fin.prod_univ_two]

/-- `unitSquare` is Borel measurable. -/
theorem measurableSet_unitSquare : MeasurableSet unitSquare :=
  isClosed_unitSquare.measurableSet

/-- The Lebesgue volume of `unitSquare` is `1`. -/
@[simp, grind =]
theorem volume_unitSquare : volume unitSquare = 1 := by
  rw [unitSquare_def, volume_box_fin_two, Real.volume_Icc]
  simp

/-- The uniform probability measure on the unit square $[0, 1]^2 \subseteq \mathbb{R}^2$. -/
noncomputable def uniformSquareMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  volume.restrict unitSquare

/-- Definitional unfolding of `uniformSquareMeasure`. -/
theorem uniformSquareMeasure_def :
    uniformSquareMeasure = volume.restrict unitSquare := by
  rfl

/-- `uniformSquareMeasure` is a probability measure on `EuclideanSpace ℝ (Fin 2)`. -/
instance isProbabilityMeasure_uniformSquareMeasure :
    IsProbabilityMeasure uniformSquareMeasure :=
  ⟨by rw [uniformSquareMeasure_def, Measure.restrict_apply_univ, volume_unitSquare]⟩

/-- The complement of `unitSquare` has `uniformSquareMeasure` zero. -/
@[simp, grind =]
theorem uniformSquareMeasure_compl_unitSquare :
    uniformSquareMeasure unitSquareᶜ = 0 := by
  rw [uniformSquareMeasure_def, Measure.restrict_apply measurableSet_unitSquare.compl,
    Set.compl_inter_self, measure_empty]

/-- Almost every point under `uniformSquareMeasure` belongs to `unitSquare`. -/
theorem ae_mem_unitSquare_uniformSquareMeasure :
    ∀ᵐ p ∂uniformSquareMeasure, p ∈ unitSquare := by
  rw [ae_iff]
  exact uniformSquareMeasure_compl_unitSquare

/-- The product probability measure on $n$-tuples of i.i.d. uniform points in $[0, 1]^2$. -/
noncomputable def uniformSampleMeasure (n : ℕ) :
    Measure (Fin n → EuclideanSpace ℝ (Fin 2)) :=
  Measure.pi (fun _ : Fin n ↦ uniformSquareMeasure)

/-- Definitional unfolding of `uniformSampleMeasure`. -/
theorem uniformSampleMeasure_def (n : ℕ) :
    uniformSampleMeasure n = Measure.pi (fun _ : Fin n ↦ uniformSquareMeasure) := by
  rfl

/-- `uniformSampleMeasure n` is a probability measure for every `n : ℕ`. -/
instance isProbabilityMeasure_uniformSampleMeasure (n : ℕ) :
    IsProbabilityMeasure (uniformSampleMeasure n) := by
  rw [uniformSampleMeasure_def]
  infer_instance

/-- Almost every $n$-tuple under `uniformSampleMeasure n` has all coordinates in `unitSquare`. -/
theorem ae_forall_mem_unitSquare_uniformSampleMeasure (n : ℕ) :
    ∀ᵐ X ∂uniformSampleMeasure n, ∀ i : Fin n, X i ∈ unitSquare := by
  rw [uniformSampleMeasure_def]
  exact Filter.eventually_all.mpr fun i ↦
    (MeasureTheory.measurePreserving_eval
      (fun _ : Fin n ↦ uniformSquareMeasure) i).quasiMeasurePreserving.tendsto_ae.eventually
      ae_mem_unitSquare_uniformSquareMeasure

/-- Circumscribed-square upper bound on the uniform measure of a closed ball $B(p, r)$:
for any `p` and `0 ≤ r`, `(uniformSquareMeasure (Metric.closedBall p r)).toReal ≤ 4 * r ^ 2`. -/
theorem uniformSquareMeasure_closedBall_le (p : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    (uniformSquareMeasure (Metric.closedBall p r)).toReal ≤ 4 * r ^ 2 := by
  have hsub : Metric.closedBall p r ⊆
      {q : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, q i ∈ Set.Icc (p i - r) (p i + r)} := by
    intro q hq i
    rw [Metric.mem_closedBall, dist_eq_norm] at hq
    have hcoord : |q i - p i| ≤ r := by
      have h1 : ‖(q - p) i‖ ≤ ‖q - p‖ := PiLp.norm_apply_le (q - p) i
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using h1.trans hq
    rw [abs_sub_le_iff] at hcoord
    exact ⟨by linarith [hcoord.2], by linarith [hcoord.1]⟩
  have hmeas_le : uniformSquareMeasure (Metric.closedBall p r) ≤ ENNReal.ofReal (4 * r ^ 2) := by
    calc uniformSquareMeasure (Metric.closedBall p r)
        ≤ volume (Metric.closedBall p r) := by
          rw [uniformSquareMeasure_def]
          exact Measure.restrict_le_self _
      _ ≤ volume {q : EuclideanSpace ℝ (Fin 2) |
            ∀ i : Fin 2, q i ∈ Set.Icc (p i - r) (p i + r)} := measure_mono hsub
      _ = ENNReal.ofReal (4 * r ^ 2) := by
          rw [volume_box_fin_two, Real.volume_Icc, Real.volume_Icc]
          have h0 : p 0 + r - (p 0 - r) = 2 * r := by ring
          have h1 : p 1 + r - (p 1 - r) = 2 * r := by ring
          rw [h0, h1, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Inscribed-square lower bound on the uniform measure of a closed ball $B(p, r)$ centered at
`p ∈ unitSquare` with `0 ≤ r ≤ 1`:
`r ^ 2 / 4 ≤ (uniformSquareMeasure (Metric.closedBall p r)).toReal`. -/
theorem le_uniformSquareMeasure_closedBall {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ unitSquare)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    r ^ 2 / 4 ≤ (uniformSquareMeasure (Metric.closedBall p r)).toReal := by
  have hpu := mem_unitSquare_iff.mp hp
  let a : Fin 2 → ℝ := fun i ↦ if p i ≤ 1 / 2 then p i else p i - r / 2
  let b : Fin 2 → ℝ := fun i ↦ if p i ≤ 1 / 2 then p i + r / 2 else p i
  have hba : ∀ i : Fin 2, b i - a i = r / 2 := fun i ↦ by
    dsimp only [a, b]
    split_ifs <;> ring
  have hIcc_sub : ∀ i : Fin 2, Set.Icc (a i) (b i) ⊆ Set.Icc (0 : ℝ) 1 := fun i x hx ↦ by
    have hpi := hpu i
    dsimp only [a, b] at hx
    split_ifs at hx with h
    · exact ⟨by linarith [hpi.1, hx.1], by linarith [hx.2]⟩
    · exact ⟨by linarith [hx.1], by linarith [hpi.2, hx.2]⟩
  have hIcc_dist : ∀ i : Fin 2, ∀ x ∈ Set.Icc (a i) (b i), |x - p i| ≤ r / 2 := fun i x hx ↦ by
    dsimp only [a, b] at hx
    rw [abs_le]
    split_ifs at hx with h
    · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let R : Set (EuclideanSpace ℝ (Fin 2)) := {q | ∀ i : Fin 2, q i ∈ Set.Icc (a i) (b i)}
  have hR_sub : R ⊆ Metric.closedBall p r ∩ unitSquare := fun q hq ↦ by
    refine ⟨?_, mem_unitSquare_iff.mpr fun i ↦ hIcc_sub i (hq i)⟩
    rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h0 : ‖(q - p) 0‖ ^ 2 ≤ (r / 2) ^ 2 := by
      have hd := hIcc_dist 0 (q 0) (hq 0)
      simp only [PiLp.sub_apply, Real.norm_eq_abs]
      nlinarith [abs_nonneg (q 0 - p 0)]
    have h1 : ‖(q - p) 1‖ ^ 2 ≤ (r / 2) ^ 2 := by
      have hd := hIcc_dist 1 (q 1) (hq 1)
      simp only [PiLp.sub_apply, Real.norm_eq_abs]
      nlinarith [abs_nonneg (q 1 - p 1)]
    have hsum : ‖(q - p) 0‖ ^ 2 + ‖(q - p) 1‖ ^ 2 ≤ r ^ 2 := by
      nlinarith [sq_nonneg r]
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq hr0)
  have hvolR : volume R = ENNReal.ofReal (r ^ 2 / 4) := by
    rw [volume_box_fin_two, Real.volume_Icc, Real.volume_Icc, hba 0, hba 1,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hle : ENNReal.ofReal (r ^ 2 / 4) ≤ uniformSquareMeasure (Metric.closedBall p r) := by
    rw [← hvolR, uniformSquareMeasure_def, Measure.restrict_apply' measurableSet_unitSquare]
    exact measure_mono hR_sub
  rw [← ENNReal.toReal_ofReal (show 0 ≤ r ^ 2 / 4 by positivity)]
  exact ENNReal.toReal_mono (measure_ne_top _ _) hle

end Papers.arxiv_2012_04488
