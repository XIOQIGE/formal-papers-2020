module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adem Kaya, "Application of adapted-bubbles
   to the Helmholtz equation with large wave numbers in 2d", arXiv:2011.11021,
   https://arxiv.org/abs/2011.11021, DOI: https://doi.org/10.4208/nmtma.OA-2022-0083. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.AEDisjoint
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2011_11021.PlanarTriangles

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-!
# The Residual-Free Bubble Method in 2D: Pyramid Pseudo-Bubble and Hexagonal Stencil Assembly

This module formalizes the two-dimensional centroid pyramid pseudo-bubble, the Galerkin formula
for the bubble height $\alpha_2$, and the genuine six-triangle 2D Lebesgue variational assembly of
the 7-point hexagonal stencil from Adem Kaya, *Application of adapted-bubbles to the Helmholtz
equation with large wave numbers in 2d* (`arXiv:2011.11021v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2011_11021.pyramidBubble2D`, `subTri`: piecewise-linear centroid pyramid
  pseudo-bubble $b^T$ on planar triangles and its three-subtriangle decomposition.
- `Papers.arxiv_2011_11021.integral_grad_pyramidBubble2D_triBarycentric`,
  `IsEquilateralTri.integral_grad_pyramidBubble2D`,
  `IsEquilateralTri.integral_sq_pyramidBubble2D`,
  `IsEquilateralTri.integral_triBarycentric_mul_pyramidBubble2D`: exact 2D Lebesgue stiffness,
  mass, and coupling integrals for $b^T$.
- `Papers.arxiv_2011_11021.pseudoBubbleAlpha2`, `pseudoBubbleAlpha2_galerkin_eq`,
  `pseudoBubbleAlpha2_galerkin_iff`, `erratum2_galerkin_rhs_counterexample`: Galerkin projection
  formula for $\alpha_2$ and counterexample for the omitted $c^2$ factor in the source display.
- `Papers.arxiv_2011_11021.hexShift`, `hexNeighbor`, `hexTri`, `hexStencilDiscrete`,
  `hexStencil2D`, `hexPatch_integral_eq_hexStencilDiscrete`: 6-triangle hexagonal patch around an
  interior mesh node and exact 2D Lebesgue variational assembly of the 7-point difference stencil.

## Source correspondence

- Element-level RFB sub-problems: Section 4, Eqs. (18)–(19) (lines 568–585).
- Centroid pyramid pseudo-bubble $b^T$ and Galerkin height $\alpha_2$: Section 4, Eqs. (20)–(21)
  (lines 586–594).
- Six-element hexagonal patch and finite-difference stencil: Section 4, Figure 4 and Eq. (22)
  (lines 595–619).

## Formalization notes

- **Galerkin projection right-hand side (`arXiv:2011.11021v2`, Section 4, Eq. (20), line 588)**:
  The displayed scalar Galerkin equation omits the factor $c^2$ from the right-hand side of
  Eq. (18), writing $\alpha_2 \int_K \psi_i b^T\,\mathrm{d}S$ instead of
  $\alpha_2 c^2 \int_K \psi_i b^T\,\mathrm{d}S$. Including $c^2$ yields
  $\alpha_2 = \frac{2 c^2 h^2}{3(72 - c^2 h^2)}$ (`pseudoBubbleAlpha2_galerkin_eq`); see
  `erratum2_galerkin_rhs_counterexample`.
-/

public section

open scoped Topology
open MeasureTheory

namespace Papers.arxiv_2011_11021

/-! ### 1. Centroid Pyramid Pseudo-Bubble and Three-Subtriangle Decomposition -/

/-- Piecewise-linear centroid pyramid pseudo-bubble $b^T(z) = \max(0, 3 \min_i \psi_i(z))$
taking value $1$ at the centroid of $V$ and vanishing outside `triSet V`. -/
noncomputable def pyramidBubble2D (V : Fin 3 → ℝ × ℝ) (z : ℝ × ℝ) : ℝ :=
  max 0 (3 * min (min (triBarycentric V 0 z) (triBarycentric V 1 z)) (triBarycentric V 2 z))

theorem pyramidBubble2D_def (V : Fin 3 → ℝ × ℝ) (z : ℝ × ℝ) :
    pyramidBubble2D V z =
      max 0 (3 * min (min (triBarycentric V 0 z) (triBarycentric V 1 z))
        (triBarycentric V 2 z)) := by rfl

theorem continuous_pyramidBubble2D (V : Fin 3 → ℝ × ℝ) : Continuous (pyramidBubble2D V) := by
  change Continuous (fun z : ℝ × ℝ ↦
    max 0 (3 * min (min (triBarycentric V 0 z) (triBarycentric V 1 z)) (triBarycentric V 2 z)))
  exact continuous_const.max (continuous_const.mul
    (((continuous_triBarycentric V 0).min (continuous_triBarycentric V 1)).min
      (continuous_triBarycentric V 2)))

theorem pyramidBubble2D_nonneg (V : Fin 3 → ℝ × ℝ) (z : ℝ × ℝ) :
    0 ≤ pyramidBubble2D V z := by
  rw [pyramidBubble2D_def]
  exact le_max_left _ _

theorem pyramidBubble2D_le_one (V : Fin 3 → ℝ × ℝ) (z : ℝ × ℝ) :
    pyramidBubble2D V z ≤ 1 := by
  rw [pyramidBubble2D_def, max_le_iff]
  refine ⟨zero_le_one, ?_⟩
  set m := min (min (triBarycentric V 0 z) (triBarycentric V 1 z)) (triBarycentric V 2 z)
  have hm0 : m ≤ triBarycentric V 0 z := (min_le_left _ _).trans (min_le_left _ _)
  have hm1 : m ≤ triBarycentric V 1 z := (min_le_left _ _).trans (min_le_right _ _)
  have hm2 : m ≤ triBarycentric V 2 z := min_le_right _ _
  have hsum := sum_triBarycentric V z
  rw [Fin.sum_univ_three] at hsum
  linarith

@[simp, grind =]
theorem pyramidBubble2D_centroid {V : Fin 3 → ℝ × ℝ} (hV : triSignedArea V ≠ 0) :
    pyramidBubble2D V (triCentroid V) = 1 := by
  rw [pyramidBubble2D_def]
  simp [hV]

theorem pyramidBubble2D_vertex {V : Fin 3 → ℝ × ℝ} (hV : triSignedArea V ≠ 0) (i : Fin 3) :
    pyramidBubble2D V (V i) = 0 := by
  rw [pyramidBubble2D_def, max_eq_left_iff]
  fin_cases i <;> simp [triBarycentric_vertex hV]

theorem pyramidBubble2D_eq_zero_of_exists_triBarycentric_eq_zero {V : Fin 3 → ℝ × ℝ}
    {z : ℝ × ℝ} (h : ∃ i : Fin 3, triBarycentric V i z = 0) :
    pyramidBubble2D V z = 0 := by
  rcases h with ⟨i, hi⟩
  rw [pyramidBubble2D_def, max_eq_left_iff]
  set m := min (min (triBarycentric V 0 z) (triBarycentric V 1 z)) (triBarycentric V 2 z)
  have hm : m ≤ 0 := by
    fin_cases i
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans_eq hi
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans_eq hi
    · exact (min_le_right _ _).trans_eq hi
  linarith

theorem pyramidBubble2D_eq_zero_of_notMem_triSet {V : Fin 3 → ℝ × ℝ}
    (hV : triSignedArea V ≠ 0) {z : ℝ × ℝ} (hz : z ∉ triSet V) :
    pyramidBubble2D V z = 0 := by
  rw [mem_triSet_iff_triBarycentric_nonneg hV] at hz
  push Not at hz
  rcases hz with ⟨i, hi⟩
  rw [pyramidBubble2D_def, max_eq_left_iff]
  set m := min (min (triBarycentric V 0 z) (triBarycentric V 1 z)) (triBarycentric V 2 z)
  have hm : m ≤ 0 := by
    fin_cases i
    · exact ((min_le_left _ _).trans (min_le_left _ _)).trans hi.le
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans hi.le
    · exact (min_le_right _ _).trans hi.le
  linarith

/-- The $m$-th centroid subtriangle of $V$, obtained by replacing vertex $V_m$ with
`triCentroid V`. -/
noncomputable def subTri (V : Fin 3 → ℝ × ℝ) (m : Fin 3) : Fin 3 → ℝ × ℝ :=
  fun i ↦ if i = m then triCentroid V else V i

theorem subTri_def (V : Fin 3 → ℝ × ℝ) (m i : Fin 3) :
    subTri V m i = if i = m then triCentroid V else V i := by rfl

@[simp, grind =]
theorem subTri_self (V : Fin 3 → ℝ × ℝ) (m : Fin 3) :
    subTri V m m = triCentroid V := by simp [subTri]

theorem subTri_of_ne (V : Fin 3 → ℝ × ℝ) {m i : Fin 3} (h : i ≠ m) :
    subTri V m i = V i := by simp [subTri, h]

@[simp, grind =]
theorem triSignedArea_subTri (V : Fin 3 → ℝ × ℝ) (m : Fin 3) :
    triSignedArea (subTri V m) = triSignedArea V / 3 := by
  fin_cases m <;> simp [triSignedArea_def, subTri_def] <;> ring

theorem abs_triSignedArea_subTri (V : Fin 3 → ℝ × ℝ) (m : Fin 3) :
    |triSignedArea (subTri V m)| = |triSignedArea V| / 3 := by
  rw [triSignedArea_subTri, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]

theorem triSignedArea_subTri_ne_zero {V : Fin 3 → ℝ × ℝ} (hV : triSignedArea V ≠ 0) (m : Fin 3) :
    triSignedArea (subTri V m) ≠ 0 := by
  rw [triSignedArea_subTri]
  exact div_ne_zero hV (by norm_num)

theorem triBarycentric_subTri_self {V : Fin 3 → ℝ × ℝ} (hV : triSignedArea V ≠ 0)
    (m : Fin 3) (z : ℝ × ℝ) :
    triBarycentric (subTri V m) m z = 3 * triBarycentric V m z := by
  have h2J : 2 * triSignedArea V ≠ 0 := mul_ne_zero two_ne_zero hV
  have h2Js : 2 * (triSignedArea V / 3) ≠ 0 :=
    mul_ne_zero two_ne_zero (div_ne_zero hV (by norm_num))
  fin_cases m
  · simp only [Fin.zero_eta, triBarycentric_zero_def, triBarycentric_one_def,
      triBarycentric_two_def, triSignedArea_subTri, subTri_def, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, triCentroid_fst, triCentroid_snd]
    rw [← sub_eq_zero]
    field_simp [h2J, h2Js]
    rw [triSignedArea_def]
    ring
  · simp only [Fin.mk_one, triBarycentric_one_def, triSignedArea_subTri, subTri_def, Fin.isValue,
      ↓reduceIte, Fin.reduceEq]
    rw [← sub_eq_zero]
    field_simp [h2J, h2Js]
    ring
  · simp only [Fin.reduceFinMk, triBarycentric_two_def, triSignedArea_subTri, subTri_def,
      Fin.isValue, ↓reduceIte, Fin.reduceEq]
    rw [← sub_eq_zero]
    field_simp [h2J, h2Js]
    ring

theorem triBarycentric_subTri_of_ne {V : Fin 3 → ℝ × ℝ} (hV : triSignedArea V ≠ 0)
    {m k : Fin 3} (hk : k ≠ m) (z : ℝ × ℝ) :
    triBarycentric (subTri V m) k z = triBarycentric V k z - triBarycentric V m z := by
  have h2J : 2 * triSignedArea V ≠ 0 := mul_ne_zero two_ne_zero hV
  have h2Js : 2 * (triSignedArea V / 3) ≠ 0 :=
    mul_ne_zero two_ne_zero (div_ne_zero hV (by norm_num))
  fin_cases m <;> fin_cases k
  · exact absurd rfl hk
  · simp only [Fin.zero_eta, Fin.mk_one, triBarycentric_zero_def, triBarycentric_one_def,
      triBarycentric_two_def, triSignedArea_subTri, subTri_def, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, triCentroid_fst, triCentroid_snd]
    rw [← sub_eq_zero]; field_simp [h2J, h2Js]; rw [triSignedArea_def]; ring
  · simp only [Fin.zero_eta, Fin.reduceFinMk, triBarycentric_zero_def, triBarycentric_one_def,
      triBarycentric_two_def, triSignedArea_subTri, subTri_def, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, triCentroid_fst, triCentroid_snd]
    rw [← sub_eq_zero]; field_simp [h2J, h2Js]; rw [triSignedArea_def]; ring
  · simp only [Fin.mk_one, Fin.zero_eta, triBarycentric_zero_def, triBarycentric_one_def,
      triBarycentric_two_def, triSignedArea_subTri, subTri_def, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, triCentroid_fst, triCentroid_snd]
    rw [← sub_eq_zero]; field_simp [h2J, h2Js]; rw [triSignedArea_def]; ring
  · exact absurd rfl hk
  · simp only [Fin.mk_one, Fin.reduceFinMk, triBarycentric_one_def, triBarycentric_two_def,
      triSignedArea_subTri, subTri_def, Fin.isValue, ↓reduceIte, Fin.reduceEq,
      triCentroid_fst, triCentroid_snd]
    rw [← sub_eq_zero]; field_simp [h2J, h2Js]; rw [triSignedArea_def]; ring
  · simp only [Fin.reduceFinMk, Fin.zero_eta, triBarycentric_zero_def, triBarycentric_one_def,
      triBarycentric_two_def, triSignedArea_subTri, subTri_def, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, triCentroid_fst, triCentroid_snd]
    rw [← sub_eq_zero]; field_simp [h2J, h2Js]; rw [triSignedArea_def]; ring
  · simp only [Fin.reduceFinMk, Fin.mk_one, triBarycentric_one_def, triBarycentric_two_def,
      triSignedArea_subTri, subTri_def, Fin.isValue, ↓reduceIte, Fin.reduceEq,
      triCentroid_fst, triCentroid_snd]
    rw [← sub_eq_zero]; field_simp [h2J, h2Js]; rw [triSignedArea_def]; ring
  · exact absurd rfl hk

/-- Decomposition of `triSet V` as the union of its three centroid subtriangles. -/
theorem iUnion_triSet_subTri {V : Fin 3 → ℝ × ℝ} (hV : triSignedArea V ≠ 0) :
    (⋃ m : Fin 3, triSet (subTri V m)) = triSet V := by
  ext z
  rw [Set.mem_iUnion, mem_triSet_iff_triBarycentric_nonneg hV]
  constructor
  · rintro ⟨m, hz⟩ i
    have hm := (mem_triSet_iff_triBarycentric_nonneg (triSignedArea_subTri_ne_zero hV m) z).mp hz
    have hm0 : 0 ≤ triBarycentric V m z := by
      have := hm m; rw [triBarycentric_subTri_self hV] at this; linarith
    by_cases him : i = m
    · rwa [him]
    · have hik := hm i; rw [triBarycentric_subTri_of_ne hV him] at hik; linarith
  · intro hz
    have hmem_of_min (m : Fin 3) (hmin : ∀ k : Fin 3, triBarycentric V m z ≤ triBarycentric V k z) :
        z ∈ triSet (subTri V m) := by
      rw [mem_triSet_iff_triBarycentric_nonneg (triSignedArea_subTri_ne_zero hV m)]
      intro k
      by_cases hkm : k = m
      · rw [hkm, triBarycentric_subTri_self hV]; linarith [hz m]
      · rw [triBarycentric_subTri_of_ne hV hkm]; linarith [hmin k]
    by_cases h01 : triBarycentric V 0 z ≤ triBarycentric V 1 z
    · by_cases h02 : triBarycentric V 0 z ≤ triBarycentric V 2 z
      · exact ⟨0, hmem_of_min 0 fun k ↦ by fin_cases k <;> simp [*]⟩
      · exact ⟨2, hmem_of_min 2 fun k ↦ by fin_cases k <;> simp <;> linarith⟩
    · by_cases h12 : triBarycentric V 1 z ≤ triBarycentric V 2 z
      · exact ⟨1, hmem_of_min 1 fun k ↦ by fin_cases k <;> simp <;> linarith⟩
      · exact ⟨2, hmem_of_min 2 fun k ↦ by fin_cases k <;> simp <;> linarith⟩

/-- The open interiors of the three centroid subtriangles are pairwise strictly disjoint. -/
theorem pairwise_disjoint_interior_subTri {V : Fin 3 → ℝ × ℝ} (hV : triSignedArea V ≠ 0) :
    Pairwise (Function.onFun Disjoint fun m : Fin 3 ↦ interior (triSet (subTri V m))) := by
  intro m n hmn
  rw [Function.onFun, Set.disjoint_left]
  intro z hzm hzn
  have hm := (mem_interior_triSet_iff_triBarycentric_pos
    (triSignedArea_subTri_ne_zero hV m) z).mp hzm n
  have hn := (mem_interior_triSet_iff_triBarycentric_pos
    (triSignedArea_subTri_ne_zero hV n) z).mp hzn m
  rw [triBarycentric_subTri_of_ne hV hmn.symm] at hm
  rw [triBarycentric_subTri_of_ne hV hmn] at hn
  linarith

/-- The three closed centroid subtriangles are pairwise almost-everywhere disjoint under 2D
Lebesgue measure. -/
theorem pairwise_aedisjoint_triSet_subTri {V : Fin 3 → ℝ × ℝ} (hV : triSignedArea V ≠ 0) :
    Pairwise (Function.onFun (AEDisjoint volume) fun m : Fin 3 ↦ triSet (subTri V m)) := by
  intro m n hmn
  change volume (triSet (subTri V m) ∩ triSet (subTri V n)) = 0
  have hdisj := Set.disjoint_left.mp (pairwise_disjoint_interior_subTri hV hmn)
  have hsub : triSet (subTri V m) ∩ triSet (subTri V n) ⊆
      (triSet (subTri V m) \ interior (triSet (subTri V m))) ∪
        (triSet (subTri V n) \ interior (triSet (subTri V n))) := by
    rintro z ⟨hzm, hzn⟩
    by_cases h : z ∈ interior (triSet (subTri V m))
    · exact Or.inr ⟨hzn, hdisj h⟩
    · exact Or.inl ⟨hzm, h⟩
  exact measure_mono_null hsub (measure_union_null
    (volume_triSet_sdiff_interior _) (volume_triSet_sdiff_interior _))

/-- On the $m$-th centroid subtriangle, `pyramidBubble2D V` coincides identically with
$3 \psi_m$. -/
theorem pyramidBubble2D_eq_on_subTri {V : Fin 3 → ℝ × ℝ} (hV : triSignedArea V ≠ 0)
    (m : Fin 3) {z : ℝ × ℝ} (hz : z ∈ triSet (subTri V m)) :
    pyramidBubble2D V z = 3 * triBarycentric V m z := by
  have hm := (mem_triSet_iff_triBarycentric_nonneg (triSignedArea_subTri_ne_zero hV m) z).mp hz
  have hm0 : 0 ≤ triBarycentric V m z := by
    have := hm m; rw [triBarycentric_subTri_self hV] at this; linarith
  have hle : ∀ k : Fin 3, triBarycentric V m z ≤ triBarycentric V k z := fun k ↦ by
    by_cases hkm : k = m
    · rw [hkm]
    · have := hm k; rw [triBarycentric_subTri_of_ne hV hkm] at this; linarith
  have hmin : min (min (triBarycentric V 0 z) (triBarycentric V 1 z)) (triBarycentric V 2 z) =
      triBarycentric V m z := by
    apply le_antisymm
    · fin_cases m
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · exact min_le_right _ _
    · exact le_min (le_min (hle 0) (hle 1)) (hle 2)
  rw [pyramidBubble2D_def, hmin, max_eq_right (by linarith)]

/-- On the interior of the $m$-th centroid subtriangle, the spatial gradient of `pyramidBubble2D V`
equals $3 \nabla \psi_m$. -/
theorem grad2D_pyramidBubble2D_on_interior_subTri {V : Fin 3 → ℝ × ℝ}
    (hV : triSignedArea V ≠ 0) (m : Fin 3) {z : ℝ × ℝ}
    (hz : z ∈ interior (triSet (subTri V m))) :
    grad2D (pyramidBubble2D V) z = (3 : ℝ) • grad2D (triBarycentric V m) z := by
  have hev : pyramidBubble2D V =ᶠ[𝓝 z] fun w ↦ 3 * triBarycentric V m w :=
    Filter.eventually_of_mem (isOpen_interior.mem_nhds hz) fun w hw ↦
      pyramidBubble2D_eq_on_subTri hV m (interior_subset hw)
  rw [grad2D_eq_of_eventuallyEq hev]
  have hx := deriv_const_mul 3 (differentiableAt_triBarycentric_fst V m z)
  have hy := deriv_const_mul 3 (differentiableAt_triBarycentric_snd V m z)
  ext <;> simp [hx, hy]

/-! ### 2. Exact 2D Lebesgue Integrals & Repaired Galerkin Projection -/

private theorem iUnion_interior_subTri_ae_eq {V : Fin 3 → ℝ × ℝ} (hV : triSignedArea V ≠ 0) :
    (⋃ m : Fin 3, interior (triSet (subTri V m))) =ᵐ[volume] triSet V := by
  rw [ae_eq_set]
  constructor
  · have hsub : (⋃ m : Fin 3, interior (triSet (subTri V m))) ⊆ triSet V := by
      rw [← iUnion_triSet_subTri hV]
      exact Set.iUnion_mono fun _ ↦ interior_subset
    simp [Set.sdiff_eq_empty.mpr hsub]
  · refine measure_mono_null ?_
      (measure_iUnion_null fun m : Fin 3 ↦ volume_triSet_sdiff_interior (subTri V m))
    rw [← iUnion_triSet_subTri hV]
    rintro z ⟨hz, hnot⟩
    rcases Set.mem_iUnion.mp hz with ⟨m, hzm⟩
    exact Set.mem_iUnion.mpr ⟨m, hzm, fun hzi ↦ hnot (Set.mem_iUnion.mpr ⟨m, hzi⟩)⟩

private theorem integral_triSet_eq_sum_subTri {V : Fin 3 → ℝ × ℝ} (hV : triSignedArea V ≠ 0)
    {F : ℝ × ℝ → ℝ} {G : Fin 3 → ℝ × ℝ → ℝ}
    (hG_cont : ∀ m : Fin 3, ContinuousOn (G m) (triSet (subTri V m)))
    (hFG : ∀ m : Fin 3, ∀ z ∈ interior (triSet (subTri V m)), F z = G m z) :
    ∫ z in triSet V, F z = ∑ m : Fin 3, ∫ z in triSet (subTri V m), G m z := by
  rw [← MeasureTheory.setIntegral_congr_set (iUnion_interior_subTri_ae_eq hV)]
  have hint : ∀ m : Fin 3, IntegrableOn F (interior (triSet (subTri V m))) volume := fun m ↦
    (((hG_cont m).integrableOn_compact (isCompact_triSet _)).mono_set interior_subset).congr_fun
      (fun z hz ↦ (hFG m z hz).symm) isOpen_interior.measurableSet
  rw [MeasureTheory.integral_iUnion_fintype (fun _ ↦ isOpen_interior.measurableSet)
    (pairwise_disjoint_interior_subTri hV) hint]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MeasureTheory.setIntegral_congr_fun isOpen_interior.measurableSet (hFG m),
    MeasureTheory.setIntegral_congr_set (interior_triSet_ae_eq (subTri V m))]

/-- Exact 2D Lebesgue gradient orthogonality $\int_K \nabla b^T \cdot \nabla \psi_i\,\mathrm{d}S
= 0$ on any planar triangle $V$. -/
theorem integral_grad_pyramidBubble2D_triBarycentric (V : Fin 3 → ℝ × ℝ) (i : Fin 3) :
    ∫ z in triSet V, dot2D (grad2D (pyramidBubble2D V) z) (grad2D (triBarycentric V i) z) = 0 := by
  by_cases hV : triSignedArea V = 0
  · have hreal := volume_real_triSet V
    simp only [hV, abs_zero, Measure.real, ENNReal.toReal_eq_zero_iff] at hreal
    rcases hreal with hnull | htop
    · rw [Measure.restrict_eq_zero.mpr hnull, integral_zero_measure]
    · exact absurd htop (isCompact_triSet V).measure_lt_top.ne
  · rw [integral_triSet_eq_sum_subTri hV
      (G := fun m z ↦ 3 * dot2D (grad2D (triBarycentric V m) z) (grad2D (triBarycentric V i) z))]
    · have hconst : ∀ m : Fin 3,
          ∫ z in triSet (subTri V m),
            3 * dot2D (grad2D (triBarycentric V m) z) (grad2D (triBarycentric V i) z) =
          |triSignedArea V| *
            dot2D (grad2D (triBarycentric V m) 0) (grad2D (triBarycentric V i) 0) := fun m ↦ by
        have hc : (fun z ↦ 3 * dot2D (grad2D (triBarycentric V m) z)
            (grad2D (triBarycentric V i) z)) =
            fun _ ↦ 3 * dot2D (grad2D (triBarycentric V m) 0) (grad2D (triBarycentric V i) 0) := by
          ext z; simp only [grad2D_triBarycentric]
        rw [hc, MeasureTheory.setIntegral_const, smul_eq_mul, volume_real_triSet,
          abs_triSignedArea_subTri]; ring
      simp_rw [hconst, ← Finset.mul_sum]
      have hsum0 := sum_grad2D_triBarycentric V 0
      rw [Fin.sum_univ_three] at hsum0 ⊢
      have hfst := congr_arg Prod.fst hsum0
      have hsnd := congr_arg Prod.snd hsum0
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at hfst hsnd
      simp only [dot2D_apply]
      linear_combination |triSignedArea V| * (grad2D (triBarycentric V i) 0).1 * hfst +
        |triSignedArea V| * (grad2D (triBarycentric V i) 0).2 * hsnd
    · intro m
      have hc : (fun z ↦ 3 * dot2D (grad2D (triBarycentric V m) z)
          (grad2D (triBarycentric V i) z)) =
          fun _ ↦ 3 * dot2D (grad2D (triBarycentric V m) 0) (grad2D (triBarycentric V i) 0) := by
        ext z; simp only [grad2D_triBarycentric]
      rw [hc]; exact continuousOn_const
    · intro m z hz
      rw [grad2D_pyramidBubble2D_on_interior_subTri hV m hz, dot2D_smul_left]

/-- Exact 2D Lebesgue stiffness integral $\int_K |\nabla b^T|^2\,\mathrm{d}S = 3\sqrt{3}$ on any
equilateral triangle of side length $h$. -/
theorem IsEquilateralTri.integral_grad_pyramidBubble2D {V : Fin 3 → ℝ × ℝ} {h : ℝ}
    (hV : IsEquilateralTri V h) :
    ∫ z in triSet V, dot2D (grad2D (pyramidBubble2D V) z) (grad2D (pyramidBubble2D V) z) =
      3 * Real.sqrt 3 := by
  have hh : h ≠ 0 := ((isEquilateralTri_def V h).mp hV).1.ne'
  rw [integral_triSet_eq_sum_subTri hV.triSignedArea_ne_zero (G := fun _ _ ↦ 12 / h ^ 2)]
  · simp only [MeasureTheory.setIntegral_const, smul_eq_mul, volume_real_triSet,
      abs_triSignedArea_subTri, hV.abs_triSignedArea, Fin.sum_univ_three]
    field_simp [hh]; ring
  · exact fun _ ↦ continuousOn_const
  · intro m z hz
    rw [grad2D_pyramidBubble2D_on_interior_subTri hV.triSignedArea_ne_zero m hz,
      dot2D_smul_left, dot2D_smul_right, hV.dot2D_grad2D_triBarycentric m m z]
    simp only [↓reduceIte]; field_simp [hh]; ring

/-- Exact 2D Lebesgue mass integral $\int_K (b^T)^2\,\mathrm{d}S = \frac{\sqrt{3}}{24} h^2$ on any
equilateral triangle of side length $h$. -/
theorem IsEquilateralTri.integral_sq_pyramidBubble2D {V : Fin 3 → ℝ × ℝ} {h : ℝ}
    (hV : IsEquilateralTri V h) :
    ∫ z in triSet V, (pyramidBubble2D V z) ^ 2 = Real.sqrt 3 / 24 * h ^ 2 := by
  have harea_ne := hV.triSignedArea_ne_zero
  rw [integral_triSet_eq_sum_subTri harea_ne
    (G := fun m z ↦ triBarycentric (subTri V m) m z * triBarycentric (subTri V m) m z)]
  · have hterm : ∀ m : Fin 3,
        ∫ z in triSet (subTri V m),
          triBarycentric (subTri V m) m z * triBarycentric (subTri V m) m z =
        Real.sqrt 3 / 72 * h ^ 2 := fun m ↦ by
      rw [Papers.arxiv_2011_11021.integral_mul_triBarycentric
        (triSignedArea_subTri_ne_zero harea_ne m) m m,
        abs_triSignedArea_subTri, hV.abs_triSignedArea]
      simp only [↓reduceIte]; ring
    simp [hterm]; ring
  · exact fun m ↦ ((continuous_triBarycentric _ m).mul
      (continuous_triBarycentric _ m)).continuousOn
  · intro m z hz
    rw [pyramidBubble2D_eq_on_subTri harea_ne m (interior_subset hz),
      triBarycentric_subTri_self harea_ne m z]; ring

/-- Exact 2D Lebesgue coupling integral $\int_K \psi_i b^T\,\mathrm{d}S = \frac{\sqrt{3}}{36} h^2$
on any equilateral triangle of side length $h$. -/
theorem IsEquilateralTri.integral_triBarycentric_mul_pyramidBubble2D {V : Fin 3 → ℝ × ℝ} {h : ℝ}
    (hV : IsEquilateralTri V h) (i : Fin 3) :
    ∫ z in triSet V, triBarycentric V i z * pyramidBubble2D V z =
      Real.sqrt 3 / 36 * h ^ 2 := by
  have harea_ne := hV.triSignedArea_ne_zero
  rw [integral_triSet_eq_sum_subTri harea_ne
    (G := fun m z ↦ triBarycentric V i z * triBarycentric (subTri V m) m z)]
  · have hterm : ∀ m : Fin 3,
        ∫ z in triSet (subTri V m),
          triBarycentric V i z * triBarycentric (subTri V m) m z =
        if i = m then Real.sqrt 3 / 216 * h ^ 2 else 5 * Real.sqrt 3 / 432 * h ^ 2 := fun m ↦ by
      have hm_ne := triSignedArea_subTri_ne_zero harea_ne m
      by_cases him : i = m
      · subst him
        have hfn : (fun z ↦ triBarycentric V i z * triBarycentric (subTri V i) i z) =
            fun z ↦ (1 / 3 : ℝ) * (triBarycentric (subTri V i) i z *
              triBarycentric (subTri V i) i z) := by
          ext z; rw [triBarycentric_subTri_self harea_ne i z]; ring
        rw [hfn, MeasureTheory.integral_const_mul,
          Papers.arxiv_2011_11021.integral_mul_triBarycentric hm_ne i i,
          abs_triSignedArea_subTri, hV.abs_triSignedArea]
        simp only [↓reduceIte]; ring
      · have hfn : (fun z ↦ triBarycentric V i z * triBarycentric (subTri V m) m z) =
            fun z ↦ triBarycentric (subTri V m) i z * triBarycentric (subTri V m) m z +
              (1 / 3 : ℝ) * (triBarycentric (subTri V m) m z *
                triBarycentric (subTri V m) m z) := by
          ext z
          have hsub := triBarycentric_subTri_of_ne harea_ne him z
          have hself := triBarycentric_subTri_self harea_ne m z
          linear_combination
            triBarycentric (subTri V m) m z * (-hsub - (1 / 3 : ℝ) * hself)
        have hint1 : IntegrableOn (fun z ↦ triBarycentric (subTri V m) i z *
            triBarycentric (subTri V m) m z) (triSet (subTri V m)) volume :=
          (((continuous_triBarycentric _ i).mul
            (continuous_triBarycentric _ m)).continuousOn).integrableOn_compact (isCompact_triSet _)
        have hint2 : IntegrableOn (fun z ↦ (1 / 3 : ℝ) * (triBarycentric (subTri V m) m z *
            triBarycentric (subTri V m) m z)) (triSet (subTri V m)) volume :=
          ((continuous_const.mul ((continuous_triBarycentric _ m).mul
            (continuous_triBarycentric _ m))).continuousOn).integrableOn_compact
            (isCompact_triSet _)
        rw [hfn, MeasureTheory.integral_add hint1 hint2, MeasureTheory.integral_const_mul,
          Papers.arxiv_2011_11021.integral_mul_triBarycentric hm_ne i m,
          Papers.arxiv_2011_11021.integral_mul_triBarycentric hm_ne m m,
          abs_triSignedArea_subTri, hV.abs_triSignedArea]
        simp only [him, ↓reduceIte]; ring
    simp_rw [hterm]
    fin_cases i <;> simp [Fin.sum_univ_three] <;> ring
  · exact fun m ↦ ((continuous_triBarycentric V i).mul
      (continuous_triBarycentric _ m)).continuousOn
  · intro m z hz
    rw [pyramidBubble2D_eq_on_subTri harea_ne m (interior_subset hz),
      triBarycentric_subTri_self harea_ne m z]

/-- Galerkin pseudo-bubble height $\alpha_2 = \frac{2 c^2 h^2}{3(72 - c^2 h^2)}$ on an equilateral
triangular element of side length $h$. -/
noncomputable def pseudoBubbleAlpha2 (c h : ℝ) : ℝ :=
  2 * c ^ 2 * h ^ 2 / (3 * (72 - c ^ 2 * h ^ 2))

theorem pseudoBubbleAlpha2_def (c h : ℝ) :
    pseudoBubbleAlpha2 c h = 2 * c ^ 2 * h ^ 2 / (3 * (72 - c ^ 2 * h ^ 2)) := by rfl

@[simp, grind =]
theorem pseudoBubbleAlpha2_zero_left (h : ℝ) : pseudoBubbleAlpha2 0 h = 0 := by
  simp [pseudoBubbleAlpha2]

@[simp, grind =]
theorem pseudoBubbleAlpha2_zero_right (c : ℝ) : pseudoBubbleAlpha2 c 0 = 0 := by
  simp [pseudoBubbleAlpha2]

/-- Repaired Galerkin projection identity on any equilateral triangle `V` of side length `h`:
with the factor $c^2$ included on the right-hand side from the RFB sub-problem, setting
$\alpha_2 = \mathrm{pseudoBubbleAlpha2}\,c\,h$ satisfies the scalar Galerkin equation identically
for every $i \in \{0, 1, 2\}$. -/
theorem pseudoBubbleAlpha2_galerkin_eq {V : Fin 3 → ℝ × ℝ} {c h : ℝ}
    (hV : IsEquilateralTri V h) (hch : c ^ 2 * h ^ 2 ≠ 72) (i : Fin 3) :
    let α₂ := pseudoBubbleAlpha2 c h
    α₂ ^ 2 * (∫ z in triSet V, dot2D (grad2D (pyramidBubble2D V) z)
        (grad2D (pyramidBubble2D V) z)) -
      α₂ ^ 2 * c ^ 2 * (∫ z in triSet V, (pyramidBubble2D V z) ^ 2) =
      α₂ * c ^ 2 * (∫ z in triSet V, triBarycentric V i z * pyramidBubble2D V z) := by
  dsimp only
  rw [hV.integral_grad_pyramidBubble2D, hV.integral_sq_pyramidBubble2D,
    hV.integral_triBarycentric_mul_pyramidBubble2D i, pseudoBubbleAlpha2_def]
  have hden : 72 - c ^ 2 * h ^ 2 ≠ 0 := sub_ne_zero.mpr hch.symm
  field_simp [hden]; ring

/-- Complete root characterization of the repaired Galerkin projection equation on an equilateral
triangle: when $c^2 h^2 \neq 72$, its solutions are $\alpha = 0$ and
$\alpha = \mathrm{pseudoBubbleAlpha2}\,c\,h$. -/
theorem pseudoBubbleAlpha2_galerkin_iff {V : Fin 3 → ℝ × ℝ} {c h α : ℝ}
    (hV : IsEquilateralTri V h) (hch : c ^ 2 * h ^ 2 ≠ 72) (i : Fin 3) :
    α ^ 2 * (∫ z in triSet V, dot2D (grad2D (pyramidBubble2D V) z)
        (grad2D (pyramidBubble2D V) z)) -
      α ^ 2 * c ^ 2 * (∫ z in triSet V, (pyramidBubble2D V z) ^ 2) =
      α * c ^ 2 * (∫ z in triSet V, triBarycentric V i z * pyramidBubble2D V z) ↔
      α = 0 ∨ α = pseudoBubbleAlpha2 c h := by
  rw [hV.integral_grad_pyramidBubble2D, hV.integral_sq_pyramidBubble2D,
    hV.integral_triBarycentric_mul_pyramidBubble2D i, pseudoBubbleAlpha2_def]
  have hden : 72 - c ^ 2 * h ^ 2 ≠ 0 := sub_ne_zero.mpr hch.symm
  have hrt3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  constructor
  · intro h_eq
    by_cases hα : α = 0
    · exact Or.inl hα
    · right
      have hlin : α * (3 * (72 - c ^ 2 * h ^ 2)) = 2 * c ^ 2 * h ^ 2 := by
        apply mul_left_cancel₀ hα
        apply mul_left_cancel₀ hrt3
        linear_combination 72 * h_eq
      rwa [eq_div_iff (mul_ne_zero (by norm_num) hden)]
  · rintro (rfl | rfl)
    · ring
    · field_simp [hden]; ring

/-- Concrete counterexample for the unaugmented Galerkin equation on a genuine equilateral triangle
in the sub-problem half-wave regime ($c = 2$, $h = 1/10$, $0 < c h < \pi$, $c^2 h^2 \neq 72$):
`pseudoBubbleAlpha2 2 (1 / 10)` satisfies the repaired identity with $c^2$ on the right-hand side
while falsifying the unaugmented identity that omits $c^2$. -/
theorem erratum2_galerkin_rhs_counterexample :
    let V := stdEquilateralTri (0, 0) (1 / 10)
    let c : ℝ := 2
    let h : ℝ := 1 / 10
    let α₂ := pseudoBubbleAlpha2 c h
    IsEquilateralTri V h ∧
      0 < c * h ∧ c * h < Real.pi ∧ c ^ 2 * h ^ 2 ≠ 72 ∧
      (α₂ ^ 2 * (∫ z in triSet V, dot2D (grad2D (pyramidBubble2D V) z)
          (grad2D (pyramidBubble2D V) z)) -
        α₂ ^ 2 * c ^ 2 * (∫ z in triSet V, (pyramidBubble2D V z) ^ 2) =
        α₂ * c ^ 2 * (∫ z in triSet V, triBarycentric V 0 z * pyramidBubble2D V z)) ∧
      (α₂ ^ 2 * (∫ z in triSet V, dot2D (grad2D (pyramidBubble2D V) z)
          (grad2D (pyramidBubble2D V) z)) -
        α₂ ^ 2 * c ^ 2 * (∫ z in triSet V, (pyramidBubble2D V z) ^ 2) ≠
        α₂ * (∫ z in triSet V, triBarycentric V 0 z * pyramidBubble2D V z)) := by
  dsimp only
  have hV : IsEquilateralTri (stdEquilateralTri (0, 0) (1 / 10)) (1 / 10) :=
    isEquilateralTri_stdEquilateralTri (0, 0) (by norm_num)
  have hch : (2 : ℝ) ^ 2 * (1 / 10 : ℝ) ^ 2 ≠ 72 := by norm_num
  have hpi : (2 : ℝ) * (1 / 10 : ℝ) < Real.pi := by linarith [Real.two_le_pi]
  refine ⟨hV, by norm_num, hpi, hch, pseudoBubbleAlpha2_galerkin_eq hV hch 0, ?_⟩
  rw [pseudoBubbleAlpha2_galerkin_eq hV hch 0, hV.integral_triBarycentric_mul_pyramidBubble2D 0]
  intro hbad
  have hrt3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hα : pseudoBubbleAlpha2 2 (1 / 10) ≠ 0 := by rw [pseudoBubbleAlpha2_def]; norm_num
  have : (4 : ℝ) = 1 := by
    apply mul_left_cancel₀ hα
    apply mul_left_cancel₀ hrt3
    linear_combination 3600 * hbad
  norm_num at this

/-! ### 3. Six-Triangle Hexagonal Patch Stencil Assembly -/

/-- Six displacement vectors of a uniform equilateral triangulation of mesh size $h$ around an
interior node. -/
noncomputable def hexShift (h : ℝ) : Fin 6 → ℝ × ℝ
  | ⟨0, _⟩ => (-h, 0)
  | ⟨1, _⟩ => (-h / 2, Real.sqrt 3 / 2 * h)
  | ⟨2, _⟩ => (h / 2, Real.sqrt 3 / 2 * h)
  | ⟨3, _⟩ => (h, 0)
  | ⟨4, _⟩ => (h / 2, -Real.sqrt 3 / 2 * h)
  | ⟨5, _⟩ => (-h / 2, -Real.sqrt 3 / 2 * h)

theorem hexShift_def (h : ℝ) (m : Fin 6) :
    hexShift h m =
      match m with
      | ⟨0, _⟩ => (-h, 0)
      | ⟨1, _⟩ => (-h / 2, Real.sqrt 3 / 2 * h)
      | ⟨2, _⟩ => (h / 2, Real.sqrt 3 / 2 * h)
      | ⟨3, _⟩ => (h, 0)
      | ⟨4, _⟩ => (h / 2, -Real.sqrt 3 / 2 * h)
      | ⟨5, _⟩ => (-h / 2, -Real.sqrt 3 / 2 * h) := by rfl

@[simp, grind =]
theorem hexShift_zero (h : ℝ) : hexShift h 0 = (-h, 0) := by rfl

@[simp, grind =]
theorem hexShift_one (h : ℝ) : hexShift h 1 = (-h / 2, Real.sqrt 3 / 2 * h) := by rfl

@[simp, grind =]
theorem hexShift_two (h : ℝ) : hexShift h 2 = (h / 2, Real.sqrt 3 / 2 * h) := by rfl

@[simp, grind =]
theorem hexShift_three (h : ℝ) : hexShift h 3 = (h, 0) := by rfl

@[simp, grind =]
theorem hexShift_four (h : ℝ) : hexShift h 4 = (h / 2, -Real.sqrt 3 / 2 * h) := by rfl

@[simp, grind =]
theorem hexShift_five (h : ℝ) : hexShift h 5 = (-h / 2, -Real.sqrt 3 / 2 * h) := by rfl

/-- The $m$-th hexagonal neighbor $z_0 + \mathrm{hexShift}\,h\,m$ of an interior node $z_0$. -/
noncomputable def hexNeighbor (z₀ : ℝ × ℝ) (h : ℝ) (m : Fin 6) : ℝ × ℝ :=
  (z₀.1 + (hexShift h m).1, z₀.2 + (hexShift h m).2)

theorem hexNeighbor_def (z₀ : ℝ × ℝ) (h : ℝ) (m : Fin 6) :
    hexNeighbor z₀ h m = (z₀.1 + (hexShift h m).1, z₀.2 + (hexShift h m).2) := by rfl

@[simp, grind =]
theorem hexNeighbor_fst (z₀ : ℝ × ℝ) (h : ℝ) (m : Fin 6) :
    (hexNeighbor z₀ h m).1 = z₀.1 + (hexShift h m).1 := by rfl

@[simp, grind =]
theorem hexNeighbor_snd (z₀ : ℝ × ℝ) (h : ℝ) (m : Fin 6) :
    (hexNeighbor z₀ h m).2 = z₀.2 + (hexShift h m).2 := by rfl

/-- The $m$-th equilateral triangle surrounding interior node $z_0$, with vertices $z_0$,
`hexNeighbor z₀ h m`, and `hexNeighbor z₀ h (m + 1)`. -/
noncomputable def hexTri (z₀ : ℝ × ℝ) (h : ℝ) (m : Fin 6) : Fin 3 → ℝ × ℝ :=
  ![z₀, hexNeighbor z₀ h m, hexNeighbor z₀ h (m + 1)]

theorem hexTri_def (z₀ : ℝ × ℝ) (h : ℝ) (m : Fin 6) :
    hexTri z₀ h m = ![z₀, hexNeighbor z₀ h m, hexNeighbor z₀ h (m + 1)] := by rfl

@[simp, grind =]
theorem hexTri_zero (z₀ : ℝ × ℝ) (h : ℝ) (m : Fin 6) : hexTri z₀ h m 0 = z₀ := by rfl

@[simp, grind =]
theorem hexTri_one (z₀ : ℝ × ℝ) (h : ℝ) (m : Fin 6) :
    hexTri z₀ h m 1 = hexNeighbor z₀ h m := by rfl

@[simp, grind =]
theorem hexTri_two (z₀ : ℝ × ℝ) (h : ℝ) (m : Fin 6) :
    hexTri z₀ h m 2 = hexNeighbor z₀ h (m + 1) := by rfl

/-- All six triangles surrounding $z_0$ are equilateral of side length $h$ whenever $0 < h$. -/
theorem isEquilateralTri_hexTri (z₀ : ℝ × ℝ) {h : ℝ} (hh : 0 < h) (m : Fin 6) :
    IsEquilateralTri (hexTri z₀ h m) h := by
  rw [isEquilateralTri_def]
  refine ⟨hh, fun i j hij ↦ ?_⟩
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hedge (m' : Fin 6) :
      ∀ a b : Fin 3, a ≠ b →
        ((hexTri z₀ h m' a).1 - (hexTri z₀ h m' b).1) ^ 2 +
          ((hexTri z₀ h m' a).2 - (hexTri z₀ h m' b).2) ^ 2 = h ^ 2 := by
    fin_cases m' <;> intro a b hab <;> fin_cases a <;> fin_cases b
    all_goals try exact absurd rfl hab
    all_goals
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd,
        hexTri_zero, hexTri_one, hexTri_two, hexNeighbor_fst, hexNeighbor_snd,
        hexShift_zero, hexShift_one, hexShift_two, hexShift_three, hexShift_four,
        hexShift_five]
    all_goals ring_nf
    all_goals simp only [hsq]
    all_goals ring
  exact hedge m i j hij

/-- Discrete 7-point hexagonal finite-difference stencil associated with the 2D pseudo-bubble RFB
method at mesh size $h$, wave number $c$, and bubble parameter $\alpha_2$. -/
noncomputable def hexStencilDiscrete (c h α₂ U₀ : ℝ) (U : Fin 6 → ℝ) : ℝ :=
  (6 * U₀ - ∑ m : Fin 6, U m) / (Real.sqrt 3 * h ^ 2) -
    c ^ 2 * (6 * U₀ + ∑ m : Fin 6, U m) / (8 * Real.sqrt 3) -
    α₂ * c ^ 2 * (3 * U₀ + ∑ m : Fin 6, U m) / (6 * Real.sqrt 3)

theorem hexStencilDiscrete_def (c h α₂ U₀ : ℝ) (U : Fin 6 → ℝ) :
    hexStencilDiscrete c h α₂ U₀ U =
      (6 * U₀ - ∑ m : Fin 6, U m) / (Real.sqrt 3 * h ^ 2) -
        c ^ 2 * (6 * U₀ + ∑ m : Fin 6, U m) / (8 * Real.sqrt 3) -
        α₂ * c ^ 2 * (3 * U₀ + ∑ m : Fin 6, U m) / (6 * Real.sqrt 3) := by rfl

@[simp, grind =]
theorem hexStencilDiscrete_zero_alpha (c h U₀ : ℝ) (U : Fin 6 → ℝ) :
    hexStencilDiscrete c h 0 U₀ U =
      (6 * U₀ - ∑ m : Fin 6, U m) / (Real.sqrt 3 * h ^ 2) -
        c ^ 2 * (6 * U₀ + ∑ m : Fin 6, U m) / (8 * Real.sqrt 3) := by
  simp [hexStencilDiscrete]

/-- Continuum 7-point hexagonal stencil operator evaluated on a function $u : \mathbb{R}^2 \to
\mathbb{R}$ at $z_0$. -/
noncomputable def hexStencil2D (c h α₂ : ℝ) (u : ℝ × ℝ → ℝ) (z₀ : ℝ × ℝ) : ℝ :=
  hexStencilDiscrete c h α₂ (u z₀) (fun m ↦ u (hexNeighbor z₀ h m))

theorem hexStencil2D_def (c h α₂ : ℝ) (u : ℝ × ℝ → ℝ) (z₀ : ℝ × ℝ) :
    hexStencil2D c h α₂ u z₀ =
      hexStencilDiscrete c h α₂ (u z₀) (fun m ↦ u (hexNeighbor z₀ h m)) := by rfl

@[simp, grind =]
theorem hexStencil2D_zero_alpha (c h : ℝ) (u : ℝ × ℝ → ℝ) (z₀ : ℝ × ℝ) :
    hexStencil2D c h 0 u z₀ =
      (6 * u z₀ - ∑ m : Fin 6, u (hexNeighbor z₀ h m)) / (Real.sqrt 3 * h ^ 2) -
        c ^ 2 * (6 * u z₀ + ∑ m : Fin 6, u (hexNeighbor z₀ h m)) / (8 * Real.sqrt 3) := by
  simp [hexStencil2D]

private theorem grad2D_localLinear_add_bubble {V : Fin 3 → ℝ × ℝ}
    (hV : triSignedArea V ≠ 0) (d₀ d₁ d₂ bCoeff : ℝ) (k : Fin 3) {z : ℝ × ℝ}
    (hz : z ∈ interior (triSet (subTri V k))) :
    grad2D (fun w ↦ (d₀ * triBarycentric V 0 w + d₁ * triBarycentric V 1 w +
        d₂ * triBarycentric V 2 w) + bCoeff * pyramidBubble2D V w) z =
      d₀ • grad2D (triBarycentric V 0) z + d₁ • grad2D (triBarycentric V 1) z +
        d₂ • grad2D (triBarycentric V 2) z +
        (3 * bCoeff) • grad2D (triBarycentric V k) z := by
  have hev : (fun w ↦ (d₀ * triBarycentric V 0 w + d₁ * triBarycentric V 1 w +
        d₂ * triBarycentric V 2 w) + bCoeff * pyramidBubble2D V w) =ᶠ[𝓝 z]
      fun w ↦ d₀ * triBarycentric V 0 w + d₁ * triBarycentric V 1 w +
        d₂ * triBarycentric V 2 w + (3 * bCoeff) * triBarycentric V k w :=
    Filter.eventually_of_mem (isOpen_interior.mem_nhds hz) fun w hw ↦ by
      dsimp only
      rw [pyramidBubble2D_eq_on_subTri hV k (interior_subset hw)]; ring
  rw [grad2D_eq_of_eventuallyEq hev]
  have hdx := fun i ↦ (differentiableAt_triBarycentric_fst V i z).hasDerivAt
  have hdy := fun i ↦ (differentiableAt_triBarycentric_snd V i z).hasDerivAt
  ext
  · simp only [grad2D_fst, partialDeriv2D_one_zero, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    have hx : HasDerivAt
        (fun x ↦ d₀ * triBarycentric V 0 (x, z.2) + d₁ * triBarycentric V 1 (x, z.2) +
          d₂ * triBarycentric V 2 (x, z.2) + 3 * bCoeff * triBarycentric V k (x, z.2))
        (d₀ * deriv (fun x ↦ triBarycentric V 0 (x, z.2)) z.1 +
          d₁ * deriv (fun x ↦ triBarycentric V 1 (x, z.2)) z.1 +
          d₂ * deriv (fun x ↦ triBarycentric V 2 (x, z.2)) z.1 +
          3 * bCoeff * deriv (fun x ↦ triBarycentric V k (x, z.2)) z.1) z.1 :=
      ((((hdx 0).const_mul d₀).add ((hdx 1).const_mul d₁)).add ((hdx 2).const_mul d₂)).add
        ((hdx k).const_mul (3 * bCoeff))
    exact hx.deriv
  · simp only [grad2D_snd, partialDeriv2D_zero_one, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    have hy : HasDerivAt
        (fun y ↦ d₀ * triBarycentric V 0 (z.1, y) + d₁ * triBarycentric V 1 (z.1, y) +
          d₂ * triBarycentric V 2 (z.1, y) + 3 * bCoeff * triBarycentric V k (z.1, y))
        (d₀ * deriv (fun y ↦ triBarycentric V 0 (z.1, y)) z.2 +
          d₁ * deriv (fun y ↦ triBarycentric V 1 (z.1, y)) z.2 +
          d₂ * deriv (fun y ↦ triBarycentric V 2 (z.1, y)) z.2 +
          3 * bCoeff * deriv (fun y ↦ triBarycentric V k (z.1, y)) z.2) z.2 :=
      ((((hdy 0).const_mul d₀).add ((hdy 1).const_mul d₁)).add ((hdy 2).const_mul d₂)).add
        ((hdy k).const_mul (3 * bCoeff))
    exact hy.deriv

/-- Exact single-element 2D Lebesgue variational pairing of $u_L + u_B$ against the vertex-0 hat
function $\psi_0$ on any equilateral triangle of side length $h$. -/
theorem IsEquilateralTri.integral_element_rfb_pairing {V : Fin 3 → ℝ × ℝ} {h : ℝ}
    (hV : IsEquilateralTri V h) (c α₂ d₀ d₁ d₂ : ℝ) :
    let uL : ℝ × ℝ → ℝ := fun z ↦
      d₀ * triBarycentric V 0 z + d₁ * triBarycentric V 1 z + d₂ * triBarycentric V 2 z
    let uB : ℝ × ℝ → ℝ := fun z ↦ (d₀ + d₁ + d₂) * α₂ * pyramidBubble2D V z
    ∫ z in triSet V,
      (dot2D (grad2D (fun w ↦ uL w + uB w) z) (grad2D (triBarycentric V 0) z) -
        c ^ 2 * (uL z + uB z) * triBarycentric V 0 z) =
      (d₀ - (d₁ + d₂) / 2) / Real.sqrt 3 -
        c ^ 2 * h ^ 2 * (Real.sqrt 3 / 48) * (2 * d₀ + d₁ + d₂) -
        α₂ * c ^ 2 * h ^ 2 * (Real.sqrt 3 / 36) * (d₀ + d₁ + d₂) := by
  dsimp only
  set uL : ℝ × ℝ → ℝ := fun z ↦
    d₀ * triBarycentric V 0 z + d₁ * triBarycentric V 1 z + d₂ * triBarycentric V 2 z
  set bC : ℝ := (d₀ + d₁ + d₂) * α₂
  have harea_ne := hV.triSignedArea_ne_zero
  have hcont_uL : Continuous uL :=
    ((continuous_const.mul (continuous_triBarycentric V 0)).add
      (continuous_const.mul (continuous_triBarycentric V 1))).add
      (continuous_const.mul (continuous_triBarycentric V 2))
  have hcont_mass : Continuous
      (fun z ↦ c ^ 2 * (uL z + bC * pyramidBubble2D V z) * triBarycentric V 0 z) :=
    (continuous_const.mul (hcont_uL.add
      (continuous_const.mul (continuous_pyramidBubble2D V)))).mul (continuous_triBarycentric V 0)
  have hgrad_eq : ∀ k : Fin 3, ∀ z ∈ interior (triSet (subTri V k)),
      dot2D (grad2D (fun w ↦ uL w + bC * pyramidBubble2D V w) z)
        (grad2D (triBarycentric V 0) z) =
      (d₀ * dot2D (grad2D (triBarycentric V 0) z) (grad2D (triBarycentric V 0) z) +
        d₁ * dot2D (grad2D (triBarycentric V 1) z) (grad2D (triBarycentric V 0) z) +
        d₂ * dot2D (grad2D (triBarycentric V 2) z) (grad2D (triBarycentric V 0) z)) +
        bC * dot2D (grad2D (pyramidBubble2D V) z) (grad2D (triBarycentric V 0) z) := by
    intro k z hz
    rw [grad2D_localLinear_add_bubble harea_ne d₀ d₁ d₂ bC k hz,
      grad2D_pyramidBubble2D_on_interior_subTri harea_ne k hz]
    simp only [dot2D_add_left, dot2D_smul_left]; ring
  rw [integral_triSet_eq_sum_subTri harea_ne
    (G := fun k z ↦
      (d₀ * (4 / (3 * h ^ 2)) + d₁ * (-2 / (3 * h ^ 2)) + d₂ * (-2 / (3 * h ^ 2)) +
        3 * bC * dot2D (grad2D (triBarycentric V k) 0) (grad2D (triBarycentric V 0) 0)) -
      c ^ 2 * (uL z + bC * pyramidBubble2D V z) * triBarycentric V 0 z)]
  · have hsplit : ∀ k : Fin 3,
        ∫ z in triSet (subTri V k),
          ((d₀ * (4 / (3 * h ^ 2)) + d₁ * (-2 / (3 * h ^ 2)) + d₂ * (-2 / (3 * h ^ 2)) +
            3 * bC * dot2D (grad2D (triBarycentric V k) 0) (grad2D (triBarycentric V 0) 0)) -
          c ^ 2 * (uL z + bC * pyramidBubble2D V z) * triBarycentric V 0 z) =
        (∫ _z in triSet (subTri V k),
          (d₀ * (4 / (3 * h ^ 2)) + d₁ * (-2 / (3 * h ^ 2)) + d₂ * (-2 / (3 * h ^ 2)) +
            3 * bC * dot2D (grad2D (triBarycentric V k) 0) (grad2D (triBarycentric V 0) 0))) -
        ∫ z in triSet (subTri V k),
          c ^ 2 * (uL z + bC * pyramidBubble2D V z) * triBarycentric V 0 z := fun k ↦
      MeasureTheory.integral_sub
        (continuousOn_const.integrableOn_compact (isCompact_triSet _))
        (hcont_mass.continuousOn.integrableOn_compact (isCompact_triSet _))
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hsum_mass : (∑ k : Fin 3, ∫ z in triSet (subTri V k),
        c ^ 2 * (uL z + bC * pyramidBubble2D V z) * triBarycentric V 0 z) =
        ∫ z in triSet V,
          c ^ 2 * (uL z + bC * pyramidBubble2D V z) * triBarycentric V 0 z :=
      (integral_triSet_eq_sum_subTri harea_ne
        (fun _ ↦ hcont_mass.continuousOn) (fun _ _ _ ↦ rfl)).symm
    rw [hsum_mass]
    have hstiff : (∑ k : Fin 3, ∫ _z in triSet (subTri V k),
        (d₀ * (4 / (3 * h ^ 2)) + d₁ * (-2 / (3 * h ^ 2)) + d₂ * (-2 / (3 * h ^ 2)) +
          3 * bC * dot2D (grad2D (triBarycentric V k) 0) (grad2D (triBarycentric V 0) 0))) =
        (d₀ - (d₁ + d₂) / 2) / Real.sqrt 3 := by
      simp only [MeasureTheory.setIntegral_const, smul_eq_mul, volume_real_triSet,
        abs_triSignedArea_subTri, hV.abs_triSignedArea]
      have hsum0 := sum_grad2D_triBarycentric V 0
      rw [Fin.sum_univ_three] at hsum0 ⊢
      have hfst := congr_arg Prod.fst hsum0
      have hsnd := congr_arg Prod.snd hsum0
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] at hfst hsnd
      have hzero_dot : dot2D (grad2D (triBarycentric V 0) 0) (grad2D (triBarycentric V 0) 0) +
          dot2D (grad2D (triBarycentric V 1) 0) (grad2D (triBarycentric V 0) 0) +
          dot2D (grad2D (triBarycentric V 2) 0) (grad2D (triBarycentric V 0) 0) = 0 := by
        simp only [dot2D_apply]
        linear_combination (grad2D (triBarycentric V 0) 0).1 * hfst +
          (grad2D (triBarycentric V 0) 0).2 * hsnd
      have hh : h ≠ 0 := ((isEquilateralTri_def V h).mp hV).1.ne'
      have hrt3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
      have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hcancel : Real.sqrt 3 / 4 * h ^ 2 / 3 *
          (d₀ * (4 / (3 * h ^ 2)) + d₁ * (-2 / (3 * h ^ 2)) + d₂ * (-2 / (3 * h ^ 2)) +
            3 * bC * dot2D (grad2D (triBarycentric V 0) 0) (grad2D (triBarycentric V 0) 0)) +
          Real.sqrt 3 / 4 * h ^ 2 / 3 *
          (d₀ * (4 / (3 * h ^ 2)) + d₁ * (-2 / (3 * h ^ 2)) + d₂ * (-2 / (3 * h ^ 2)) +
            3 * bC * dot2D (grad2D (triBarycentric V 1) 0) (grad2D (triBarycentric V 0) 0)) +
          Real.sqrt 3 / 4 * h ^ 2 / 3 *
          (d₀ * (4 / (3 * h ^ 2)) + d₁ * (-2 / (3 * h ^ 2)) + d₂ * (-2 / (3 * h ^ 2)) +
            3 * bC * dot2D (grad2D (triBarycentric V 2) 0) (grad2D (triBarycentric V 0) 0)) =
          Real.sqrt 3 / 4 * h ^ 2 *
            (d₀ * (4 / (3 * h ^ 2)) + d₁ * (-2 / (3 * h ^ 2)) + d₂ * (-2 / (3 * h ^ 2))) := by
        linear_combination (Real.sqrt 3 / 4 * h ^ 2 * bC) * hzero_dot
      rw [hcancel]
      field_simp [hh, hrt3]
      ring_nf
      simp only [hsq3]
      ring
    have hint0 : IntegrableOn (fun z ↦ (c ^ 2 * d₀) *
        (triBarycentric V 0 z * triBarycentric V 0 z)) (triSet V) volume :=
      ((continuous_const.mul ((continuous_triBarycentric V 0).mul
        (continuous_triBarycentric V 0))).continuousOn).integrableOn_compact (isCompact_triSet V)
    have hint1 : IntegrableOn (fun z ↦ (c ^ 2 * d₁) *
        (triBarycentric V 1 z * triBarycentric V 0 z)) (triSet V) volume :=
      ((continuous_const.mul ((continuous_triBarycentric V 1).mul
        (continuous_triBarycentric V 0))).continuousOn).integrableOn_compact (isCompact_triSet V)
    have hint2 : IntegrableOn (fun z ↦ (c ^ 2 * d₂) *
        (triBarycentric V 2 z * triBarycentric V 0 z)) (triSet V) volume :=
      ((continuous_const.mul ((continuous_triBarycentric V 2).mul
        (continuous_triBarycentric V 0))).continuousOn).integrableOn_compact (isCompact_triSet V)
    have hintb : IntegrableOn (fun z ↦ (c ^ 2 * bC) *
        (triBarycentric V 0 z * pyramidBubble2D V z)) (triSet V) volume :=
      ((continuous_const.mul ((continuous_triBarycentric V 0).mul
        (continuous_pyramidBubble2D V))).continuousOn).integrableOn_compact (isCompact_triSet V)
    have hint01 : IntegrableOn (fun z ↦ (c ^ 2 * d₀) *
        (triBarycentric V 0 z * triBarycentric V 0 z) +
        (c ^ 2 * d₁) * (triBarycentric V 1 z * triBarycentric V 0 z)) (triSet V) volume :=
      hint0.add hint1
    have hint2b : IntegrableOn (fun z ↦ (c ^ 2 * d₂) *
        (triBarycentric V 2 z * triBarycentric V 0 z) +
        (c ^ 2 * bC) * (triBarycentric V 0 z * pyramidBubble2D V z)) (triSet V) volume :=
      hint2.add hintb
    have hmass_expand : (fun z ↦ c ^ 2 * (uL z + bC * pyramidBubble2D V z) *
        triBarycentric V 0 z) =
        fun z ↦ ((c ^ 2 * d₀) * (triBarycentric V 0 z * triBarycentric V 0 z) +
          (c ^ 2 * d₁) * (triBarycentric V 1 z * triBarycentric V 0 z)) +
          ((c ^ 2 * d₂) * (triBarycentric V 2 z * triBarycentric V 0 z) +
          (c ^ 2 * bC) * (triBarycentric V 0 z * pyramidBubble2D V z)) := by
      ext z; simp only [uL]; ring
    have hmass : ∫ z in triSet V,
        c ^ 2 * (uL z + bC * pyramidBubble2D V z) * triBarycentric V 0 z =
        c ^ 2 * h ^ 2 * (Real.sqrt 3 / 48) * (2 * d₀ + d₁ + d₂) +
          α₂ * c ^ 2 * h ^ 2 * (Real.sqrt 3 / 36) * (d₀ + d₁ + d₂) := by
      rw [hmass_expand,
        MeasureTheory.integral_add hint01 hint2b,
        MeasureTheory.integral_add hint0 hint1,
        MeasureTheory.integral_add hint2 hintb]
      simp only [MeasureTheory.integral_const_mul,
        hV.integral_mul_triBarycentric, hV.integral_triBarycentric_mul_pyramidBubble2D 0,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, bC]
      ring
    rw [hstiff, hmass]; ring
  · exact fun _ ↦ continuousOn_const.sub hcont_mass.continuousOn
  · intro k z hz
    rw [hgrad_eq k z hz, grad2D_pyramidBubble2D_on_interior_subTri harea_ne k hz,
      dot2D_smul_left, hV.dot2D_grad2D_triBarycentric 0 0 z,
      hV.dot2D_grad2D_triBarycentric 1 0 z, hV.dot2D_grad2D_triBarycentric 2 0 z]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, grad2D_triBarycentric]
    ring

/-- Genuine 6-triangle 2D Lebesgue variational assembly theorem: summing the Helmholtz bilinear
pairing of the local linear + pseudo-bubble fields $u_{L,m} + u_{B,m}$ against the central nodal
hat function $\psi_{m,0}$ over the six equilateral triangles `hexTri z₀ h m` surrounding $z_0$ and
dividing by $h^2$ yields `hexStencilDiscrete c h α₂ U₀ U` identically. -/
theorem hexPatch_integral_eq_hexStencilDiscrete (z₀ : ℝ × ℝ) {h : ℝ} (hh : 0 < h)
    (c α₂ U₀ : ℝ) (U : Fin 6 → ℝ) :
    ((∑ m : Fin 6,
      let Vm := hexTri z₀ h m
      let uLm : ℝ × ℝ → ℝ := fun z ↦
        U₀ * triBarycentric Vm 0 z + U m * triBarycentric Vm 1 z +
          U (m + 1) * triBarycentric Vm 2 z
      let uBm : ℝ × ℝ → ℝ := fun z ↦ (U₀ + U m + U (m + 1)) * α₂ * pyramidBubble2D Vm z
      ∫ z in triSet Vm,
        (dot2D (grad2D (fun w ↦ uLm w + uBm w) z) (grad2D (triBarycentric Vm 0) z) -
          c ^ 2 * (uLm z + uBm z) * triBarycentric Vm 0 z)) / h ^ 2) =
      hexStencilDiscrete c h α₂ U₀ U := by
  have helem : ∀ m : Fin 6,
      (let Vm := hexTri z₀ h m
      let uLm : ℝ × ℝ → ℝ := fun z ↦
        U₀ * triBarycentric Vm 0 z + U m * triBarycentric Vm 1 z +
          U (m + 1) * triBarycentric Vm 2 z
      let uBm : ℝ × ℝ → ℝ := fun z ↦ (U₀ + U m + U (m + 1)) * α₂ * pyramidBubble2D Vm z
      ∫ z in triSet Vm,
        (dot2D (grad2D (fun w ↦ uLm w + uBm w) z) (grad2D (triBarycentric Vm 0) z) -
          c ^ 2 * (uLm z + uBm z) * triBarycentric Vm 0 z)) =
      (U₀ - (U m + U (m + 1)) / 2) / Real.sqrt 3 -
        c ^ 2 * h ^ 2 * (Real.sqrt 3 / 48) * (2 * U₀ + U m + U (m + 1)) -
        α₂ * c ^ 2 * h ^ 2 * (Real.sqrt 3 / 36) * (U₀ + U m + U (m + 1)) := fun m ↦
    (isEquilateralTri_hexTri z₀ hh m).integral_element_rfb_pairing c α₂ U₀ (U m) (U (m + 1))
  simp_rw [helem]
  rw [hexStencilDiscrete_def, Fin.sum_univ_six, Fin.sum_univ_six]
  simp only [Fin.isValue, Fin.reduceAdd]
  have hh_ne : h ≠ 0 := hh.ne'
  have hrt3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [hh_ne, hrt3]
  ring_nf
  simp only [hsq3]
  ring

end Papers.arxiv_2011_11021
