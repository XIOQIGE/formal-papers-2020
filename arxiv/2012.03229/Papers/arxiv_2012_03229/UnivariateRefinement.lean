module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hendrik Speleers, Deepesh Toshniwal, "A
   general class of $C^1$ smooth rational splines: Application to construction of exact ellipses
   and ellipsoids", arXiv:2012.03229, https://arxiv.org/abs/2012.03229. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03229.MdbContinuity

import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Univariate Multi-Degree Refinement, Moore–Penrose Inverse, and Knot Insertion

Formalizes Section 2.3 of `arXiv:2012.03229v1` on top of `Papers.arxiv-2012.03229.MdbContinuity`:

1. **Abstract DTA refinement (`eq:ref-system`, `eq:two-representations`, `rmk:choice-G`)**:
   `refinementMat` (`R = H * S * Gtilde`) and `refinedCtrlPts` (`\tilde{F} = F * R`), with
   uniqueness, right-inverse independence, and control-point preservation.
2. **Concrete multi-degree refinement**: existence, uniqueness, right-inverse characterization,
   and control-point preservation for non-periodic (`mdbSplineBasis`, `extractMat`) and periodic
   (`mdbPeriodicBasis`, `extractMatPer`) multi-degree NURBS spaces.
3. **Moore–Penrose right inverse (`rmk:choice-G`)**: `moorePenroseRightInv` (`Hᵀ * (H * Hᵀ)⁻¹`),
   positive definiteness and invertibility of `H * Hᵀ` for full-row-rank `H`, and specialization
   to `extractMat` and `extractMatPer`.
4. **Canonical NURBS Böhm knot-insertion bridge**: `NurbsSegment.insertKnot`, `segInsertKnot`,
   `IsC1` preservation, `composedDomain` invariance, space nesting, sparse refinement matrix
   `boehmSegmentRefineMat`, and multi-degree control-point refinement under knot insertion.

## Main declarations

* `refinementMat`, `refinementMat_eq_of_mul_eq`, `refinementMat_indep_rightInv`,
  `existsUnique_refinementMat`, `refinedCtrlPts`, `basisExpansion_refinedCtrlPts_eq`
* `exists_refinementMat_mdbSpline`, `mdbSpline_refinement`, `mdbSpline_refinement_of_space_le`,
  `exists_refinementMat_mdbPeriodic`, `mdbPeriodic_refinement`,
  `mdbPeriodic_refinement_of_space_le`
* `moorePenroseRightInv`, `posDef_mul_transpose_of_rank_eq`,
  `mul_moorePenroseRightInv_of_rank_eq`, `refinementMat_moorePenrose_eq_extractMatInv`,
  `refinementMat_moorePenrose_eq_extractMatPerInv`
* `NurbsSegment.insertKnot`, `NurbsSegment.IsC1.insertKnot`,
  `clampedBasisClosed_comb_coarse_eq_fine_boehm`, `boehmLocalRefineMat`,
  `boehmLocalRefineMat_basisFun_eq`, `segNurbsSpace_le_insertKnot`, `segInsertKnot`,
  `boehmSegmentRefineMat`, `piecewiseBasis_eq_boehmSegmentRefineMat`, `boehmSegment_refinement`,
  `boehmSegment_refinement_periodic`

## Source correspondence (`arXiv:2012.03229v1`)

* Section 2.3 (`conics_2d.tex:321-389`):
  `refinementMat`, `refinementMat_eq_of_mul_eq`, `refinementMat_indep_rightInv`,
  `existsUnique_refinementMat`, `refinedCtrlPts`, `basisExpansion_refinedCtrlPts_eq`,
  `mdbSpline_refinement`, `mdbPeriodic_refinement`.
* Section 2.3 (`conics_2d.tex:390-392`): `moorePenroseRightInv`,
  `posDef_mul_transpose_of_rank_eq`, `mul_moorePenroseRightInv_of_rank_eq`,
  `refinementMat_moorePenrose_eq_extractMatInv`, `refinementMat_moorePenrose_eq_extractMatPerInv`.
* Section 2.3 (`conics_2d.tex:322-324,373`): `NurbsSegment.insertKnot`,
  `NurbsSegment.IsC1.insertKnot`, `boehmLocalRefineMat`, `segInsertKnot`, `boehmSegmentRefineMat`,
  `piecewiseBasis_eq_boehmSegmentRefineMat`, `boehmSegment_refinement`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_03229

open Matrix

/-! ### 1. Abstract Multi-Degree Refinement and Control-Point Identity -/

/-- Multi-degree refinement matrix `R = H * S * Gtilde` (`eq:ref-system`, `arXiv:2012.03229v1`). -/
noncomputable def refinementMat {d d' m₀ m₁ : ℕ} (H : Matrix (Fin d) (Fin m₀) ℝ)
    (S : Matrix (Fin m₀) (Fin m₁) ℝ) (Gtilde : Matrix (Fin m₁) (Fin d') ℝ) :
    Matrix (Fin d) (Fin d') ℝ :=
  H * S * Gtilde

theorem refinementMat_def {d d' m₀ m₁ : ℕ} (H : Matrix (Fin d) (Fin m₀) ℝ)
    (S : Matrix (Fin m₀) (Fin m₁) ℝ) (Gtilde : Matrix (Fin m₁) (Fin d') ℝ) :
    refinementMat H S Gtilde = H * S * Gtilde := by rfl

@[simp, grind =]
theorem refinementMat_apply {d d' m₀ m₁ : ℕ} (H : Matrix (Fin d) (Fin m₀) ℝ)
    (S : Matrix (Fin m₀) (Fin m₁) ℝ) (Gtilde : Matrix (Fin m₁) (Fin d') ℝ)
    (i : Fin d) (k : Fin d') :
    refinementMat H S Gtilde i k = (H * S * Gtilde) i k := by rfl

/-- Any `R'` solving `R' * Htilde = H * S` equals `H * S * Gtilde` for every right inverse
`Gtilde` of `Htilde` (`eq:ref-system`, `rmk:choice-G`, `arXiv:2012.03229v1`). -/
theorem refinementMat_eq_of_mul_eq {d d' m₀ m₁ : ℕ} {H : Matrix (Fin d) (Fin m₀) ℝ}
    {Htilde : Matrix (Fin d') (Fin m₁) ℝ} {S : Matrix (Fin m₀) (Fin m₁) ℝ}
    {Gtilde : Matrix (Fin m₁) (Fin d') ℝ} {R' : Matrix (Fin d) (Fin d') ℝ}
    (hG : Htilde * Gtilde = 1) (hR : R' * Htilde = H * S) : R' = refinementMat H S Gtilde := by
  rw [← Matrix.mul_one R', ← hG, ← Matrix.mul_assoc, hR]; rfl

/-- When `R' * Htilde = H * S` is solvable, `refinementMat H S Gtilde` solves `R * Htilde = H * S`
for every right inverse `Gtilde` of `Htilde` (`arXiv:2012.03229v1`). -/
theorem refinementMat_mul_eq_of_exists {d d' m₀ m₁ : ℕ} {H : Matrix (Fin d) (Fin m₀) ℝ}
    {Htilde : Matrix (Fin d') (Fin m₁) ℝ} {S : Matrix (Fin m₀) (Fin m₁) ℝ}
    {Gtilde : Matrix (Fin m₁) (Fin d') ℝ} (hG : Htilde * Gtilde = 1)
    (hex : ∃ R' : Matrix (Fin d) (Fin d') ℝ, R' * Htilde = H * S) :
    refinementMat H S Gtilde * Htilde = H * S := by
  obtain ⟨R', hR'⟩ := hex; rwa [← refinementMat_eq_of_mul_eq hG hR']

/-- Right-inverse independence (`rmk:choice-G`, `arXiv:2012.03229v1`): when `R' * Htilde = H * S`
is solvable, any two right inverses of `Htilde` produce the same `H * S * Gtilde`. -/
theorem refinementMat_indep_rightInv {d d' m₀ m₁ : ℕ} {H : Matrix (Fin d) (Fin m₀) ℝ}
    {Htilde : Matrix (Fin d') (Fin m₁) ℝ} {S : Matrix (Fin m₀) (Fin m₁) ℝ}
    {Gtilde₁ Gtilde₂ : Matrix (Fin m₁) (Fin d') ℝ}
    (hG₁ : Htilde * Gtilde₁ = 1) (hG₂ : Htilde * Gtilde₂ = 1)
    (hex : ∃ R' : Matrix (Fin d) (Fin d') ℝ, R' * Htilde = H * S) :
    refinementMat H S Gtilde₁ = refinementMat H S Gtilde₂ := by
  obtain ⟨R', hR'⟩ := hex
  exact (refinementMat_eq_of_mul_eq hG₁ hR').symm.trans (refinementMat_eq_of_mul_eq hG₂ hR')

/-- Existence and uniqueness of `R` solving `R * Htilde = H * S` (`eq:ref-system`), given
solvability and any right inverse `Gtilde` of `Htilde` (`arXiv:2012.03229v1`). -/
theorem existsUnique_refinementMat {d d' m₀ m₁ : ℕ} {H : Matrix (Fin d) (Fin m₀) ℝ}
    {Htilde : Matrix (Fin d') (Fin m₁) ℝ} {S : Matrix (Fin m₀) (Fin m₁) ℝ}
    {Gtilde : Matrix (Fin m₁) (Fin d') ℝ} (hG : Htilde * Gtilde = 1)
    (hex : ∃ R' : Matrix (Fin d) (Fin d') ℝ, R' * Htilde = H * S) :
    ∃! R : Matrix (Fin d) (Fin d') ℝ, R * Htilde = H * S :=
  ⟨refinementMat H S Gtilde, refinementMat_mul_eq_of_exists hG hex,
    fun _ hR' ↦ refinementMat_eq_of_mul_eq hG hR'⟩

/-- Refined control points `\tilde{F} = F * R`, i.e., `\tilde{f}_k = ∑ i, R i k • f i`
(`eq:two-representations`, `arXiv:2012.03229v1`). -/
noncomputable def refinedCtrlPts {d d' : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (R : Matrix (Fin d) (Fin d') ℝ) (f : Fin d → E) (k : Fin d') : E :=
  ∑ i : Fin d, R i k • f i

theorem refinedCtrlPts_def {d d' : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (R : Matrix (Fin d) (Fin d') ℝ) (f : Fin d → E) (k : Fin d') :
    refinedCtrlPts R f k = ∑ i : Fin d, R i k • f i := by rfl

@[simp, grind =]
theorem refinedCtrlPts_apply {d d' : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (R : Matrix (Fin d) (Fin d') ℝ) (f : Fin d → E) (k : Fin d') :
    refinedCtrlPts R f k = ∑ i : Fin d, R i k • f i := by rfl

/-- Control-point refinement identity (`eq:two-representations`, `arXiv:2012.03229v1`): whenever
`b j x = ∑ l, S j l * bFine l x` and `R * Htilde = H * S`, combining `Htilde * bFine` with
`refinedCtrlPts R f` equals `∑ i, (H * b)_i(x) • f_i`. -/
theorem basisExpansion_refinedCtrlPts_eq {d d' m₀ m₁ : ℕ} {E : Type*} [AddCommMonoid E]
    [Module ℝ E] {H : Matrix (Fin d) (Fin m₀) ℝ} {Htilde : Matrix (Fin d') (Fin m₁) ℝ}
    {S : Matrix (Fin m₀) (Fin m₁) ℝ} {R : Matrix (Fin d) (Fin d') ℝ}
    (hR : R * Htilde = H * S) {b : Fin m₀ → ℝ → ℝ} {bFine : Fin m₁ → ℝ → ℝ}
    (f : Fin d → E) {x : ℝ} (hb : ∀ j : Fin m₀, b j x = ∑ l : Fin m₁, S j l * bFine l x) :
    ∑ k : Fin d', basisExpansion Htilde bFine k x • refinedCtrlPts R f k =
      ∑ i : Fin d, basisExpansion H b i x • f i := by
  calc
    ∑ k : Fin d', basisExpansion Htilde bFine k x • refinedCtrlPts R f k
        = ∑ k : Fin d', ∑ l : Fin m₁, ∑ i : Fin d,
            (R i k * Htilde k l) • (bFine l x • f i) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [basisExpansion_apply, refinedCtrlPts_apply, Finset.sum_smul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, smul_smul]; congr 1; ring
    _ = ∑ l : Fin m₁, ∑ i : Fin d, (R * Htilde) i l • (bFine l x • f i) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Matrix.mul_apply, Finset.sum_smul]
    _ = ∑ i : Fin d, ∑ l : Fin m₁, (H * S) i l • (bFine l x • f i) := by
      rw [Finset.sum_comm]; simp_rw [hR]
    _ = ∑ i : Fin d, basisExpansion H b i x • f i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [basisExpansion_apply, Finset.sum_smul]
      simp_rw [Matrix.mul_apply, Finset.sum_smul, smul_smul, mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by simp_rw [← Finset.sum_smul, ← Finset.mul_sum, hb j]

/-! ### 2. Concrete Multi-Degree Refinement for `mdbSplineBasis` and `mdbPeriodicBasis` -/

private lemma sum_mul_basis_eq {d m₀ m₁ : ℕ} (A : Matrix (Fin d) (Fin m₀) ℝ)
    (B : Matrix (Fin m₀) (Fin m₁) ℝ) (g : Fin m₁ → ℝ → ℝ) (i : Fin d) (x : ℝ) :
    ∑ L : Fin m₁, (A * B) i L * g L x = ∑ k : Fin m₀, A i k * ∑ L : Fin m₁, B k L * g L x := by
  simp_rw [Matrix.mul_apply, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]

private lemma exists_refinementMat_of_spans {d d' m₀ m₁ : ℕ}
    {H : Matrix (Fin d) (Fin m₀) ℝ} {Htilde : Matrix (Fin d') (Fin m₁) ℝ}
    {S : Matrix (Fin m₀) (Fin m₁) ℝ} {b : Fin m₀ → ℝ → ℝ} {bFine : Fin m₁ → ℝ → ℝ}
    {Ω Ω' : Set ℝ} (hdom : Ω = Ω')
    (hli : LinearIndependent ℝ (fun L : Fin m₁ ↦ Set.domRestrict Ω' (bFine L)))
    (hb : ∀ K : Fin m₀, ∀ x ∈ Ω, b K x = ∑ L : Fin m₁, S K L * bFine L x)
    (hspan : ∀ i : Fin d, ∃ a : Fin d' → ℝ, ∀ x ∈ Ω',
      basisExpansion H b i x = ∑ k : Fin d', a k * basisExpansion Htilde bFine k x) :
    ∃ R' : Matrix (Fin d) (Fin d') ℝ, R' * Htilde = H * S := by
  classical
  choose a ha using hspan; refine ⟨Matrix.of fun i k ↦ a i k, ?_⟩
  rw [Fintype.linearIndependent_iff] at hli; ext i L
  refine sub_eq_zero.mp (hli (fun L' ↦ ((Matrix.of fun i' k ↦ a i' k) * Htilde - H * S) i L') ?_ L)
  ext ⟨x, hx⟩
  simp only [Finset.sum_apply, Pi.smul_apply, Set.domRestrict_apply, smul_eq_mul, Pi.zero_apply,
    Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
  have hlhs : ∑ L' : Fin m₁, ((Matrix.of fun i' k ↦ a i' k) * Htilde) i L' * bFine L' x =
      basisExpansion H b i x := by
    rw [sum_mul_basis_eq]; simp_rw [Matrix.of_apply, ← basisExpansion_apply, ← ha i x hx]
  have hrhs : ∑ L' : Fin m₁, (H * S) i L' * bFine L' x = basisExpansion H b i x := by
    rw [sum_mul_basis_eq]
    rw [show (∑ K : Fin m₀, H i K * ∑ L' : Fin m₁, S K L' * bFine L' x) =
        ∑ K : Fin m₀, H i K * b K x from
      Finset.sum_congr rfl fun K _ ↦ by rw [hb K x (hdom.symm ▸ hx)]]
    exact (basisExpansion_apply _ _ _ _).symm
  rw [hlhs, hrhs, sub_self]

/-- Existence of a non-periodic refinement matrix solving
`R' * extractMat segFine = extractMat seg * S` (`arXiv:2012.03229v1`). -/
theorem exists_refinementMat_mdbSpline {m m' : ℕ} (seg : Fin m → NurbsSegment)
    (segFine : Fin m' → NurbsSegment) (origin : ℝ) (hm' : 0 < m') (hseg' : ∀ i, (segFine i).IsC1)
    (S : Matrix (Fin (totalDim seg)) (Fin (totalDim segFine)) ℝ)
    (hdom : composedDomain seg origin = composedDomain segFine origin)
    (hb : ∀ K : Fin (totalDim seg), ∀ x ∈ composedDomain seg origin,
      piecewiseBasis seg origin K x =
        ∑ L : Fin (totalDim segFine), S K L * piecewiseBasis segFine origin L x)
    (hsub : ∀ i : Fin (mdbDim seg), mdbSplineBasis seg origin i ∈ mdbSplineSpace segFine origin) :
    ∃ R' : Matrix (Fin (mdbDim seg)) (Fin (mdbDim segFine)) ℝ,
      R' * extractMat segFine = extractMat seg * S :=
  exists_refinementMat_of_spans hdom (linearIndependent_piecewiseBasis segFine origin hseg') hb
    fun i ↦ by simpa only [mdbSplineBasis_def] using
      mdbSplineBasis_spans segFine origin hm' hseg' (hsub i)

/-- Existence, uniqueness, right-inverse independence, and control-point preservation for
non-periodic multi-degree spline refinement (`eq:ref-system`, `eq:two-representations`,
`rmk:choice-G`, `arXiv:2012.03229v1`). -/
theorem mdbSpline_refinement {m m' : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (seg : Fin m → NurbsSegment) (segFine : Fin m' → NurbsSegment) (origin : ℝ)
    (hm' : 0 < m') (hseg' : ∀ i, (segFine i).IsC1)
    (S : Matrix (Fin (totalDim seg)) (Fin (totalDim segFine)) ℝ)
    (hdom : composedDomain seg origin = composedDomain segFine origin)
    (hb : ∀ K : Fin (totalDim seg), ∀ x ∈ composedDomain seg origin,
      piecewiseBasis seg origin K x =
        ∑ L : Fin (totalDim segFine), S K L * piecewiseBasis segFine origin L x)
    (hsub : ∀ i : Fin (mdbDim seg), mdbSplineBasis seg origin i ∈ mdbSplineSpace segFine origin)
    (f : Fin (mdbDim seg) → E) :
    (∃! R : Matrix (Fin (mdbDim seg)) (Fin (mdbDim segFine)) ℝ,
      R * extractMat segFine = extractMat seg * S) ∧
    (∀ Gtilde : Matrix (Fin (totalDim segFine)) (Fin (mdbDim segFine)) ℝ,
      extractMat segFine * Gtilde = 1 →
      let R := refinementMat (extractMat seg) S Gtilde
      R * extractMat segFine = extractMat seg * S ∧
        R = refinementMat (extractMat seg) S (extractMatInv segFine) ∧
        ∀ x ∈ composedDomain seg origin,
          ∑ k : Fin (mdbDim segFine), mdbSplineBasis segFine origin k x • refinedCtrlPts R f k =
            ∑ i : Fin (mdbDim seg), mdbSplineBasis seg origin i x • f i) := by
  have hex := exists_refinementMat_mdbSpline seg segFine origin hm' hseg' S hdom hb hsub
  have hInv := extractMat_mul_inv segFine hm' hseg'
  refine ⟨existsUnique_refinementMat hInv hex, fun Gtilde hG ↦ ?_⟩
  have hR := refinementMat_mul_eq_of_exists hG hex
  refine ⟨hR, refinementMat_indep_rightInv hG hInv hex, fun x hx ↦ ?_⟩
  simpa only [mdbSplineBasis_def] using basisExpansion_refinedCtrlPts_eq hR f fun K ↦ hb K x hx

/-- Space-nesting specialization of `mdbSpline_refinement` when
`mdbSplineSpace seg origin ≤ mdbSplineSpace segFine origin` (`arXiv:2012.03229v1`). -/
theorem mdbSpline_refinement_of_space_le {m m' : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (seg : Fin m → NurbsSegment) (segFine : Fin m' → NurbsSegment) (origin : ℝ)
    (hm : 0 < m) (hseg : ∀ i, (seg i).IsC1) (hm' : 0 < m') (hseg' : ∀ i, (segFine i).IsC1)
    (S : Matrix (Fin (totalDim seg)) (Fin (totalDim segFine)) ℝ)
    (hdom : composedDomain seg origin = composedDomain segFine origin)
    (hb : ∀ K : Fin (totalDim seg), ∀ x ∈ composedDomain seg origin,
      piecewiseBasis seg origin K x =
        ∑ L : Fin (totalDim segFine), S K L * piecewiseBasis segFine origin L x)
    (hspace : mdbSplineSpace seg origin ≤ mdbSplineSpace segFine origin)
    (f : Fin (mdbDim seg) → E) :
    (∃! R : Matrix (Fin (mdbDim seg)) (Fin (mdbDim segFine)) ℝ,
      R * extractMat segFine = extractMat seg * S) ∧
    (∀ Gtilde : Matrix (Fin (totalDim segFine)) (Fin (mdbDim segFine)) ℝ,
      extractMat segFine * Gtilde = 1 →
      let R := refinementMat (extractMat seg) S Gtilde
      R * extractMat segFine = extractMat seg * S ∧
        R = refinementMat (extractMat seg) S (extractMatInv segFine) ∧
        ∀ x ∈ composedDomain seg origin,
          ∑ k : Fin (mdbDim segFine), mdbSplineBasis segFine origin k x • refinedCtrlPts R f k =
            ∑ i : Fin (mdbDim seg), mdbSplineBasis seg origin i x • f i) :=
  mdbSpline_refinement seg segFine origin hm' hseg' S hdom hb
    (fun i ↦ hspace (mdbSplineBasis_mem seg origin hm hseg i)) f

/-- Existence of a periodic refinement matrix solving
`R' * extractMatPer segFine hm' = extractMatPer seg hm * S` (`arXiv:2012.03229v1`). -/
theorem exists_refinementMat_mdbPeriodic {m m' : ℕ} (seg : Fin m → NurbsSegment)
    (segFine : Fin m' → NurbsSegment) (origin : ℝ) (hm : 0 < m) (hm' : 0 < m')
    (hseg' : ∀ i, (segFine i).IsC1)
    (S : Matrix (Fin (totalDim seg)) (Fin (totalDim segFine)) ℝ)
    (hdom : composedDomain seg origin = composedDomain segFine origin)
    (hb : ∀ K : Fin (totalDim seg), ∀ x ∈ composedDomain seg origin,
      piecewiseBasis seg origin K x =
        ∑ L : Fin (totalDim segFine), S K L * piecewiseBasis segFine origin L x)
    (hsub : ∀ i : Fin (etaTotal seg),
      mdbPeriodicBasis seg origin hm i ∈ mdbPeriodicSplineSpace segFine origin hm' hseg') :
    ∃ R' : Matrix (Fin (etaTotal seg)) (Fin (etaTotal segFine)) ℝ,
      R' * extractMatPer segFine hm' = extractMatPer seg hm * S :=
  exists_refinementMat_of_spans hdom (linearIndependent_piecewiseBasis segFine origin hseg') hb
    fun i ↦ by simpa only [mdbPeriodicBasis_def] using
      mdbPeriodicBasis_spans segFine origin hm' hseg' (hsub i)

/-- Existence, uniqueness, right-inverse independence, and control-point preservation for
periodic multi-degree spline refinement (`eq:ref-system`, `eq:two-representations`, `rmk:choice-G`,
`arXiv:2012.03229v1`). -/
theorem mdbPeriodic_refinement {m m' : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (seg : Fin m → NurbsSegment) (segFine : Fin m' → NurbsSegment) (origin : ℝ)
    (hm : 0 < m) (hm' : 0 < m') (hseg' : ∀ i, (segFine i).IsC1)
    (S : Matrix (Fin (totalDim seg)) (Fin (totalDim segFine)) ℝ)
    (hdom : composedDomain seg origin = composedDomain segFine origin)
    (hb : ∀ K : Fin (totalDim seg), ∀ x ∈ composedDomain seg origin,
      piecewiseBasis seg origin K x =
        ∑ L : Fin (totalDim segFine), S K L * piecewiseBasis segFine origin L x)
    (hsub : ∀ i : Fin (etaTotal seg),
      mdbPeriodicBasis seg origin hm i ∈ mdbPeriodicSplineSpace segFine origin hm' hseg')
    (f : Fin (etaTotal seg) → E) :
    (∃! R : Matrix (Fin (etaTotal seg)) (Fin (etaTotal segFine)) ℝ,
      R * extractMatPer segFine hm' = extractMatPer seg hm * S) ∧
    (∀ Gtilde : Matrix (Fin (totalDim segFine)) (Fin (etaTotal segFine)) ℝ,
      extractMatPer segFine hm' * Gtilde = 1 →
      let R := refinementMat (extractMatPer seg hm) S Gtilde
      R * extractMatPer segFine hm' = extractMatPer seg hm * S ∧
        R = refinementMat (extractMatPer seg hm) S (extractMatPerInv segFine) ∧
        ∀ x ∈ composedDomain seg origin,
          ∑ k : Fin (etaTotal segFine),
              mdbPeriodicBasis segFine origin hm' k x • refinedCtrlPts R f k =
            ∑ i : Fin (etaTotal seg), mdbPeriodicBasis seg origin hm i x • f i) := by
  have hex := exists_refinementMat_mdbPeriodic seg segFine origin hm hm' hseg' S hdom hb hsub
  have hInv := extractMatPer_mul_inv segFine hm' hseg'
  refine ⟨existsUnique_refinementMat hInv hex, fun Gtilde hG ↦ ?_⟩
  have hR := refinementMat_mul_eq_of_exists hG hex
  refine ⟨hR, refinementMat_indep_rightInv hG hInv hex, fun x hx ↦ ?_⟩
  simpa only [mdbPeriodicBasis_def] using basisExpansion_refinedCtrlPts_eq hR f fun K ↦ hb K x hx

/-- Space-nesting specialization of `mdbPeriodic_refinement` when
`mdbPeriodicSplineSpace seg origin hm hseg ≤ mdbPeriodicSplineSpace segFine origin hm' hseg'`
(`arXiv:2012.03229v1`). -/
theorem mdbPeriodic_refinement_of_space_le {m m' : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (seg : Fin m → NurbsSegment) (segFine : Fin m' → NurbsSegment) (origin : ℝ)
    (hm : 0 < m) (hseg : ∀ i, (seg i).IsC1) (hm' : 0 < m') (hseg' : ∀ i, (segFine i).IsC1)
    (S : Matrix (Fin (totalDim seg)) (Fin (totalDim segFine)) ℝ)
    (hdom : composedDomain seg origin = composedDomain segFine origin)
    (hb : ∀ K : Fin (totalDim seg), ∀ x ∈ composedDomain seg origin,
      piecewiseBasis seg origin K x =
        ∑ L : Fin (totalDim segFine), S K L * piecewiseBasis segFine origin L x)
    (hspace : mdbPeriodicSplineSpace seg origin hm hseg ≤
      mdbPeriodicSplineSpace segFine origin hm' hseg')
    (f : Fin (etaTotal seg) → E) :
    (∃! R : Matrix (Fin (etaTotal seg)) (Fin (etaTotal segFine)) ℝ,
      R * extractMatPer segFine hm' = extractMatPer seg hm * S) ∧
    (∀ Gtilde : Matrix (Fin (totalDim segFine)) (Fin (etaTotal segFine)) ℝ,
      extractMatPer segFine hm' * Gtilde = 1 →
      let R := refinementMat (extractMatPer seg hm) S Gtilde
      R * extractMatPer segFine hm' = extractMatPer seg hm * S ∧
        R = refinementMat (extractMatPer seg hm) S (extractMatPerInv segFine) ∧
        ∀ x ∈ composedDomain seg origin,
          ∑ k : Fin (etaTotal segFine),
              mdbPeriodicBasis segFine origin hm' k x • refinedCtrlPts R f k =
            ∑ i : Fin (etaTotal seg), mdbPeriodicBasis seg origin hm i x • f i) :=
  mdbPeriodic_refinement seg segFine origin hm hm' hseg' S hdom hb
    (fun i ↦ hspace (mdbPeriodicBasis_mem seg origin hm hseg i)) f

/-! ### 3. Moore–Penrose Right Inverse (`rmk:choice-G`) -/

/-- Moore–Penrose right inverse `Hᵀ * (H * Hᵀ)⁻¹` (`rmk:choice-G`, `arXiv:2012.03229v1`). -/
noncomputable def moorePenroseRightInv {d m : ℕ} (H : Matrix (Fin d) (Fin m) ℝ) :
    Matrix (Fin m) (Fin d) ℝ :=
  Hᵀ * (H * Hᵀ)⁻¹

theorem moorePenroseRightInv_def {d m : ℕ} (H : Matrix (Fin d) (Fin m) ℝ) :
    moorePenroseRightInv H = Hᵀ * (H * Hᵀ)⁻¹ := by rfl

@[simp, grind =]
theorem moorePenroseRightInv_apply {d m : ℕ} (H : Matrix (Fin d) (Fin m) ℝ)
    (i : Fin m) (j : Fin d) :
    moorePenroseRightInv H i j = (Hᵀ * (H * Hᵀ)⁻¹) i j := by rfl

private lemma dotProduct_mul_transpose_self_eq {d m : ℕ} (H : Matrix (Fin d) (Fin m) ℝ)
    (v : Fin d → ℝ) :
    v ⬝ᵥ ((H * Hᵀ) *ᵥ v) = ∑ j : Fin m, (Hᵀ *ᵥ v) j * (Hᵀ *ᵥ v) j := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]; rfl

private lemma eq_zero_of_dotProduct_mul_transpose_eq_zero {d m : ℕ} {H : Matrix (Fin d) (Fin m) ℝ}
    (hH : H.rank = d) {v : Fin d → ℝ} (hv : v ⬝ᵥ ((H * Hᵀ) *ᵥ v) = 0) : v = 0 := by
  rw [dotProduct_mul_transpose_self_eq] at hv
  have hHT : Hᵀ *ᵥ v = 0 := funext fun j ↦ mul_self_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg ((Hᵀ *ᵥ v) k)).mp hv j
      (Finset.mem_univ j))
  rw [← Matrix.mulVec_zero Hᵀ] at hHT
  exact mulVec_transpose_injective_of_rank_eq hH hHT

/-- If `H : Matrix (Fin d) (Fin m) ℝ` has full row rank `H.rank = d`, then `(H * Hᵀ).mulVec`
is injective (`arXiv:2012.03229v1`). -/
theorem mulVec_mul_transpose_injective_of_rank_eq {d m : ℕ} {H : Matrix (Fin d) (Fin m) ℝ}
    (hH : H.rank = d) : Function.Injective (H * Hᵀ).mulVec := by
  intro v₁ v₂ hv
  have h0 : (H * Hᵀ) *ᵥ (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, hv, sub_self]
  exact sub_eq_zero.mp
    (eq_zero_of_dotProduct_mul_transpose_eq_zero hH (by rw [h0, dotProduct_zero]))

/-- If `H : Matrix (Fin d) (Fin m) ℝ` has full row rank `H.rank = d`, then `H * Hᵀ` is positive
definite (`arXiv:2012.03229v1`). -/
theorem posDef_mul_transpose_of_rank_eq {d m : ℕ} {H : Matrix (Fin d) (Fin m) ℝ}
    (hH : H.rank = d) : (H * Hᵀ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]) fun x hx ↦ ?_
  rw [star_trivial]
  refine lt_of_le_of_ne ?_ fun heq ↦ hx (eq_zero_of_dotProduct_mul_transpose_eq_zero hH heq.symm)
  rw [dotProduct_mul_transpose_self_eq]
  exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- If `H : Matrix (Fin d) (Fin m) ℝ` has full row rank `H.rank = d`, then `(H * Hᵀ).det` is a
unit (`arXiv:2012.03229v1`). -/
theorem isUnit_det_mul_transpose_of_rank_eq {d m : ℕ} {H : Matrix (Fin d) (Fin m) ℝ}
    (hH : H.rank = d) : IsUnit (H * Hᵀ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp
    ((Matrix.mulVec_injective_iff_isUnit).mp (mulVec_mul_transpose_injective_of_rank_eq hH))

/-- Any full-row-rank matrix `H : Matrix (Fin d) (Fin m) ℝ` satisfies
`H * moorePenroseRightInv H = 1` (`rmk:choice-G`, `arXiv:2012.03229v1`). -/
theorem mul_moorePenroseRightInv_of_rank_eq {d m : ℕ} {H : Matrix (Fin d) (Fin m) ℝ}
    (hH : H.rank = d) : H * moorePenroseRightInv H = 1 := by
  rw [moorePenroseRightInv_def, ← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv (H * Hᵀ) (isUnit_det_mul_transpose_of_rank_eq hH)

/-- Moore–Penrose right invertibility of `extractMat seg` (`rmk:choice-G`, `arXiv:2012.03229v1`).
-/
theorem extractMat_mul_moorePenroseRightInv {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) :
    extractMat seg * moorePenroseRightInv (extractMat seg) = 1 :=
  mul_moorePenroseRightInv_of_rank_eq (extractMat_rank seg hm hseg)

/-- Moore–Penrose right invertibility of `extractMatPer seg hm` (`rmk:choice-G`,
`arXiv:2012.03229v1`). -/
theorem extractMatPer_mul_moorePenroseRightInv {m : ℕ} (seg : Fin m → NurbsSegment) (hm : 0 < m)
    (hseg : ∀ i, (seg i).IsC1) :
    extractMatPer seg hm * moorePenroseRightInv (extractMatPer seg hm) = 1 :=
  mul_moorePenroseRightInv_of_rank_eq (extractMatPer_rank seg hm hseg)

/-- In the non-periodic refinement problem (`eq:ref-system`), `moorePenroseRightInv` yields the
same refinement matrix `R` as `extractMatInv segFine` (`rmk:choice-G`, `arXiv:2012.03229v1`). -/
theorem refinementMat_moorePenrose_eq_extractMatInv {m m' : ℕ} (seg : Fin m → NurbsSegment)
    (segFine : Fin m' → NurbsSegment) (hm' : 0 < m') (hseg' : ∀ i, (segFine i).IsC1)
    (S : Matrix (Fin (totalDim seg)) (Fin (totalDim segFine)) ℝ)
    (hex : ∃ R' : Matrix (Fin (mdbDim seg)) (Fin (mdbDim segFine)) ℝ,
      R' * extractMat segFine = extractMat seg * S) :
    refinementMat (extractMat seg) S (moorePenroseRightInv (extractMat segFine)) =
      refinementMat (extractMat seg) S (extractMatInv segFine) :=
  refinementMat_indep_rightInv (extractMat_mul_moorePenroseRightInv segFine hm' hseg')
    (extractMat_mul_inv segFine hm' hseg') hex

/-- In the periodic refinement problem (`eq:ref-system`), `moorePenroseRightInv` yields the same
refinement matrix `R` as `extractMatPerInv segFine` (`rmk:choice-G`, `arXiv:2012.03229v1`). -/
theorem refinementMat_moorePenrose_eq_extractMatPerInv {m m' : ℕ} (seg : Fin m → NurbsSegment)
    (segFine : Fin m' → NurbsSegment) (hm : 0 < m) (hm' : 0 < m')
    (hseg' : ∀ i, (segFine i).IsC1)
    (S : Matrix (Fin (totalDim seg)) (Fin (totalDim segFine)) ℝ)
    (hex : ∃ R' : Matrix (Fin (etaTotal seg)) (Fin (etaTotal segFine)) ℝ,
      R' * extractMatPer segFine hm' = extractMatPer seg hm * S) :
    refinementMat (extractMatPer seg hm) S
        (moorePenroseRightInv (extractMatPer segFine hm')) =
      refinementMat (extractMatPer seg hm) S (extractMatPerInv segFine) :=
  refinementMat_indep_rightInv (extractMatPer_mul_moorePenroseRightInv segFine hm' hseg')
    (extractMatPer_mul_inv segFine hm' hseg') hex

/-! ### 4. Canonical NURBS Böhm Knot Insertion Bridge -/

/-- Single-knot insertion on a `NurbsSegment`: inserts `z` after knot index `k`, incrementing
`dim` by `1` and transforming `weights` by `BSpline.boehmCoeff` (`arXiv:2012.03229v1`). -/
noncomputable def NurbsSegment.insertKnot (s : NurbsSegment) (k : ℤ) (z : ℝ) : NurbsSegment where
  degree := s.degree
  dim := s.dim + 1
  a := s.a
  b := s.b
  knots := BSpline.insertKnot s.knots k z
  weights := BSpline.boehmCoeff s.knots s.degree k z s.weights

@[simp] theorem NurbsSegment.insertKnot_degree (s : NurbsSegment) (k : ℤ) (z : ℝ) :
    (s.insertKnot k z).degree = s.degree := by rfl
@[simp] theorem NurbsSegment.insertKnot_dim (s : NurbsSegment) (k : ℤ) (z : ℝ) :
    (s.insertKnot k z).dim = s.dim + 1 := by rfl
@[simp] theorem NurbsSegment.insertKnot_a (s : NurbsSegment) (k : ℤ) (z : ℝ) :
    (s.insertKnot k z).a = s.a := by rfl
@[simp] theorem NurbsSegment.insertKnot_b (s : NurbsSegment) (k : ℤ) (z : ℝ) :
    (s.insertKnot k z).b = s.b := by rfl
@[simp] theorem NurbsSegment.insertKnot_knots (s : NurbsSegment) (k : ℤ) (z : ℝ) :
    (s.insertKnot k z).knots = BSpline.insertKnot s.knots k z := by rfl
@[simp] theorem NurbsSegment.insertKnot_weights (s : NurbsSegment) (k : ℤ) (z : ℝ) :
    (s.insertKnot k z).weights = BSpline.boehmCoeff s.knots s.degree k z s.weights := by rfl

private lemma basisFun_congr_seg {s₁ s₂ : NurbsSegment} (hs : s₁ = s₂)
    {j₁ : Fin s₁.dim} {j₂ : Fin s₂.dim} (hj : j₁.1 = j₂.1) (u : ℝ) :
    s₁.basisFun j₁ u = s₂.basisFun j₂ u := by subst hs; congr 1; exact Fin.ext hj

private lemma knotMult_insertKnot_eq (t : ℤ → ℝ) {p N : ℕ} {k : ℤ} (z τ : ℝ)
    (hk0 : 0 ≤ k) (hkN : k ≤ (N : ℤ) - (p : ℤ) - 1) :
    BSpline.knotMult (BSpline.insertKnot t k z) 1 (((N + 1 : ℕ) : ℤ) - (p : ℤ) - 1) τ =
      BSpline.knotMult t 1 ((N : ℤ) - (p : ℤ) - 1) τ + (if τ = z then 1 else 0) := by
  have hup : ((N + 1 : ℕ) : ℤ) - (p : ℤ) - 1 = (N : ℤ) - (p : ℤ) := by omega
  rw [BSpline.knotMult_apply, BSpline.knotMult_apply, hup]; simp only [Finset.card_filter]
  have hsplitL : Finset.Icc 1 ((N : ℤ) - (p : ℤ)) =
      Finset.Icc 1 k ∪ insert (k + 1) (Finset.Icc (k + 2) ((N : ℤ) - (p : ℤ))) := by
    ext i; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_Icc]; omega
  have hdisjL : Disjoint (Finset.Icc 1 k)
      (insert (k + 1) (Finset.Icc (k + 2) ((N : ℤ) - (p : ℤ)))) := by
    rw [Finset.disjoint_left]; intro i hi hmem
    simp only [Finset.mem_Icc, Finset.mem_insert] at hi hmem; omega
  rw [hsplitL, Finset.sum_union hdisjL, Finset.sum_insert (by rw [Finset.mem_Icc]; omega)]
  have hsum1 : ∑ i ∈ Finset.Icc 1 k, (if BSpline.insertKnot t k z i = τ then 1 else 0) =
      ∑ i ∈ Finset.Icc 1 k, (if t i = τ then 1 else 0) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [BSpline.insertKnot_of_le t z (Finset.mem_Icc.mp hi).2]
  have hsum2 : ∑ i ∈ Finset.Icc (k + 2) ((N : ℤ) - (p : ℤ)),
        (if BSpline.insertKnot t k z i = τ then 1 else 0) =
      ∑ i ∈ Finset.Icc (k + 1) ((N : ℤ) - (p : ℤ) - 1), (if t i = τ then 1 else 0) :=
    Finset.sum_bij (fun i _ ↦ i - 1) (fun _ hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun i hi ↦ ⟨i + 1, by rw [Finset.mem_Icc] at hi ⊢; omega, by omega⟩)
      (fun _ hi ↦ by rw [Finset.mem_Icc] at hi; rw [BSpline.insertKnot_of_gt_succ t z (by omega)])
  have hsplitR : Finset.Icc 1 ((N : ℤ) - (p : ℤ) - 1) =
      Finset.Icc 1 k ∪ Finset.Icc (k + 1) ((N : ℤ) - (p : ℤ) - 1) := by
    ext i; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisjR : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) ((N : ℤ) - (p : ℤ) - 1)) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2; rw [Finset.mem_Icc] at hi1 hi2; omega
  rw [hsum1, hsum2, hsplitR, Finset.sum_union hdisjR, BSpline.insertKnot_succ]
  have hzeq : (if z = τ then (1 : ℕ) else 0) = if τ = z then 1 else 0 := by simp only [eq_comm]
  rw [hzeq]; omega

/-- Single-knot insertion preserves `NurbsSegment.IsC1` whenever `z ∈ (s.a, s.b)` lies in
`[s.knots k, s.knots (k + 1)]` with `0 ≤ k ≤ s.dim - s.degree - 1` and existing interior knot
multiplicity strictly less than `s.degree - 1` (`arXiv:2012.03229v1`). -/
theorem NurbsSegment.IsC1.insertKnot {s : NurbsSegment} (hs : s.IsC1) {k : ℤ} {z : ℝ}
    (hk0 : 0 ≤ k) (hkN : k ≤ (s.dim : ℤ) - (s.degree : ℤ) - 1)
    (hleft : s.knots k ≤ z) (hright : z ≤ s.knots (k + 1)) (ha : s.a < z) (hb : z < s.b)
    (hmult : BSpline.knotMult s.knots 1 ((s.dim : ℤ) - (s.degree : ℤ) - 1) z + 1 ≤
      s.degree - 1) :
    (s.insertKnot k z).IsC1 := by
  rw [NurbsSegment.isC1_iff]
  refine ⟨hs.two_le_degree,
    BSpline.isClampedKnotVector_insertKnot hs.clamped z hk0 hkN hleft hright ha hb,
    fun τ hτ ↦ ?_, fun j hj ↦ BSpline.boehmCoeff_pos_clamped hs.clamped.monotone s.degree s.dim z
      hleft hright hk0 hkN hs.weight_pos hj⟩
  rw [NurbsSegment.insertKnot_knots, NurbsSegment.insertKnot_dim, NurbsSegment.insertKnot_degree,
    knotMult_insertKnot_eq s.knots z τ hk0 hkN]
  by_cases hτz : τ = z
  · subst hτz; simpa only [ite_true] using hmult
  · simpa only [ite_eq_right hτz, add_zero] using hs.mult_le τ hτ

/-- Extension of `NURBS.nurbsCombination_coarse_eq_fine_boehm` to `[a, b]` using
`NURBS.clampedBasisClosed` (`arXiv:2012.03229v1`). -/
theorem clampedBasisClosed_comb_coarse_eq_fine_boehm {t w : ℤ → ℝ} {p N : ℕ} {a b : ℝ}
    (ht : BSpline.IsClampedKnotVector t p N a b) {k : ℤ} (z : ℝ)
    (hk0 : 0 ≤ k) (hkN : k ≤ (N : ℤ) - (p : ℤ) - 1)
    (hleft : t k ≤ z) (hright : z ≤ t (k + 1)) (ha : a < z) (hb : z < b)
    (hw : ∀ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)), 0 < w i)
    (c : ℤ → ℝ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)),
        c i * NURBS.clampedBasisClosed t w p N i x =
      ∑ j ∈ Finset.Icc (1 - (p : ℤ)) (((N + 1 : ℕ) : ℤ) - (p : ℤ)),
        NURBS.boehmNurbsRefinedCoeff t w p k z c j *
          NURBS.clampedBasisClosed (BSpline.insertKnot t k z) (BSpline.boehmCoeff t p k z w)
            p (N + 1) j x := by
  have ht' := BSpline.isClampedKnotVector_insertKnot ht z hk0 hkN hleft hright ha hb
  have hw' : ∀ j ∈ Finset.Icc (1 - (p : ℤ)) (((N + 1 : ℕ) : ℤ) - (p : ℤ)),
      0 < BSpline.boehmCoeff t p k z w j :=
    fun j hj ↦ BSpline.boehmCoeff_pos_clamped ht.monotone p N z hleft hright hk0 hkN hw hj
  rcases eq_or_lt_of_le hx.2 with rfl | hxb
  · have hpN := ht.add_one_le
    have hmemC : (N : ℤ) - (p : ℤ) ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)) :=
      Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hmemF : ((N + 1 : ℕ) : ℤ) - (p : ℤ) ∈
        Finset.Icc (1 - (p : ℤ)) (((N + 1 : ℕ) : ℤ) - (p : ℤ)) :=
      Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hwC := ne_of_gt (hw _ hmemC); have hwF := ne_of_gt (hw' _ hmemF)
    have hL : ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)),
          c i * NURBS.clampedBasisClosed t w p N i x = c ((N : ℤ) - (p : ℤ)) := by
      simp_rw [NURBS.clampedBasisClosed_right_eq ht hwC]
      rw [Finset.sum_eq_single ((N : ℤ) - (p : ℤ))
        (fun _ _ hne ↦ by rw [ite_eq_right hne, mul_zero]) (fun h ↦ absurd hmemC h),
        ite_eq_left rfl, mul_one]
    have hR : ∑ j ∈ Finset.Icc (1 - (p : ℤ)) (((N + 1 : ℕ) : ℤ) - (p : ℤ)),
          NURBS.boehmNurbsRefinedCoeff t w p k z c j *
            NURBS.clampedBasisClosed (BSpline.insertKnot t k z) (BSpline.boehmCoeff t p k z w)
              p (N + 1) j x = c ((N : ℤ) - (p : ℤ)) := by
      simp_rw [NURBS.clampedBasisClosed_right_eq ht' hwF]
      rw [Finset.sum_eq_single (((N + 1 : ℕ) : ℤ) - (p : ℤ))
        (fun _ _ hne ↦ by rw [ite_eq_right hne, mul_zero]) (fun h ↦ absurd hmemF h),
        ite_eq_left rfl, mul_one, NURBS.boehmNurbsRefinedCoeff_apply,
        (BSpline.boehmCoeff_endpoint_weights_eq t p N z (fun i ↦ c i * w i) hk0 hkN).2,
        (BSpline.boehmCoeff_endpoint_weights_eq t p N z w hk0 hkN).2, mul_div_cancel_right₀ _ hwC]
    exact hL.trans hR.symm
  · have hxIco : x ∈ Set.Ico a b := ⟨hx.1, hxb⟩
    calc
      ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)),
          c i * NURBS.clampedBasisClosed t w p N i x
          = ∑ i ∈ Finset.Icc (1 - (p : ℤ)) ((N : ℤ) - (p : ℤ)),
              c i * NURBS.clampedBasis t w p N i x :=
        Finset.sum_congr rfl fun i _ ↦ by rw [NURBS.clampedBasisClosed_eq_of_mem_Ico ht i hxIco]
      _ = ∑ j ∈ Finset.Icc (1 - (p : ℤ)) (((N + 1 : ℕ) : ℤ) - (p : ℤ)),
            NURBS.boehmNurbsRefinedCoeff t w p k z c j *
              NURBS.clampedBasis (BSpline.insertKnot t k z) (BSpline.boehmCoeff t p k z w)
                p (N + 1) j x :=
        NURBS.nurbsCombination_coarse_eq_fine_boehm ht.monotone p N z hleft hright hk0 hkN hw c x
      _ = ∑ j ∈ Finset.Icc (1 - (p : ℤ)) (((N + 1 : ℕ) : ℤ) - (p : ℤ)),
            NURBS.boehmNurbsRefinedCoeff t w p k z c j *
              NURBS.clampedBasisClosed (BSpline.insertKnot t k z) (BSpline.boehmCoeff t p k z w)
                p (N + 1) j x :=
        Finset.sum_congr rfl fun j _ ↦ by rw [NURBS.clampedBasisClosed_eq_of_mem_Ico ht' j hxIco]

/-- Local single-segment Böhm refinement matrix of size `s.dim × (s.dim + 1)` expressing each
coarse NURBS basis function of `s` as a two-term combination on `s.insertKnot k z`
(`arXiv:2012.03229v1`). -/
noncomputable def boehmLocalRefineMat (s : NurbsSegment) (k : ℤ) (z : ℝ) :
    Matrix (Fin s.dim) (Fin (s.dim + 1)) ℝ :=
  Matrix.of fun i j ↦
    let w' := BSpline.boehmCoeff s.knots s.degree k z s.weights
    let idxF := (j : ℤ) + 1 - (s.degree : ℤ)
    if j.1 = i.1 then
      BSpline.boehmWeight s.knots s.degree k z idxF * s.weights (s.idx i) / w' idxF
    else if j.1 = i.1 + 1 then
      (1 - BSpline.boehmWeight s.knots s.degree k z idxF) * s.weights (s.idx i) / w' idxF
    else 0

theorem boehmLocalRefineMat_apply (s : NurbsSegment) (k : ℤ) (z : ℝ)
    (i : Fin s.dim) (j : Fin (s.dim + 1)) :
    boehmLocalRefineMat s k z i j =
      let w' := BSpline.boehmCoeff s.knots s.degree k z s.weights
      let idxF := (j : ℤ) + 1 - (s.degree : ℤ)
      if j.1 = i.1 then
        BSpline.boehmWeight s.knots s.degree k z idxF * s.weights (s.idx i) / w' idxF
      else if j.1 = i.1 + 1 then
        (1 - BSpline.boehmWeight s.knots s.degree k z idxF) * s.weights (s.idx i) / w' idxF
      else 0 := by rfl

private lemma insertKnot_basisFun_eq (s : NurbsSegment) (k : ℤ) (z : ℝ)
    (j : Fin (s.dim + 1)) (u : ℝ) :
    (s.insertKnot k z).basisFun ⟨j.1, by rw [NurbsSegment.insertKnot_dim]; exact j.2⟩ u =
      NURBS.clampedBasisClosed (BSpline.insertKnot s.knots k z)
        (BSpline.boehmCoeff s.knots s.degree k z s.weights)
        s.degree (s.dim + 1) ((j : ℤ) + 1 - (s.degree : ℤ)) u := by
  rw [NurbsSegment.basisFun_apply, NurbsSegment.idx_apply]; rfl

/-- On `[s.a, s.b]`, every coarse NURBS basis function `s.basisFun i` is the exact linear
combination of `(s.insertKnot k z).basisFun` with weights `boehmLocalRefineMat s k z i`
(`arXiv:2012.03229v1`). -/
theorem boehmLocalRefineMat_basisFun_eq {s : NurbsSegment} (hs : s.IsC1) {k : ℤ} {z : ℝ}
    (hk0 : 0 ≤ k) (hkN : k ≤ (s.dim : ℤ) - (s.degree : ℤ) - 1)
    (hleft : s.knots k ≤ z) (hright : z ≤ s.knots (k + 1))
    (ha : s.a < z) (hb : z < s.b) (i : Fin s.dim) {u : ℝ} (hu : u ∈ Set.Icc s.a s.b) :
    s.basisFun i u = ∑ j : Fin (s.dim + 1), boehmLocalRefineMat s k z i j *
      (s.insertKnot k z).basisFun ⟨j.1, by rw [NurbsSegment.insertKnot_dim]; exact j.2⟩ u := by
  let c : ℤ → ℝ := fun r ↦ if r = s.idx i then 1 else 0
  have hcomb := clampedBasisClosed_comb_coarse_eq_fine_boehm hs.clamped z hk0 hkN hleft hright
    ha hb hs.weight_pos c hu
  have hLHS : ∑ r ∈ Finset.Icc (1 - (s.degree : ℤ)) ((s.dim : ℤ) - (s.degree : ℤ)),
        c r * NURBS.clampedBasisClosed s.knots s.weights s.degree s.dim r u = s.basisFun i u := by
    rw [Finset.sum_eq_single (s.idx i) (fun _ _ hne ↦ by simp only [c, ite_eq_right hne, zero_mul])
      (fun h ↦ absurd (s.idx_mem i) h)]
    simp only [c, ↓reduceIte, one_mul, NurbsSegment.basisFun_apply]
  have hRHS : ∑ r' ∈ Finset.Icc (1 - (s.degree : ℤ)) (((s.dim + 1 : ℕ) : ℤ) - (s.degree : ℤ)),
        NURBS.boehmNurbsRefinedCoeff s.knots s.weights s.degree k z c r' *
          NURBS.clampedBasisClosed (BSpline.insertKnot s.knots k z)
            (BSpline.boehmCoeff s.knots s.degree k z s.weights) s.degree (s.dim + 1) r' u =
      ∑ j : Fin (s.dim + 1), boehmLocalRefineMat s k z i j *
        (s.insertKnot k z).basisFun
          ⟨j.1, by rw [NurbsSegment.insertKnot_dim]; exact j.2⟩ u := by
    symm
    refine Finset.sum_nbij (fun j : Fin (s.dim + 1) ↦ (j : ℤ) + 1 - (s.degree : ℤ))
      (fun j _ ↦ by rw [Finset.mem_Icc]; omega)
      (fun _ _ _ _ h ↦ by dsimp only at h; exact Fin.ext (by omega))
      (fun r' hr' ↦ by
        simp only [Finset.mem_coe, Finset.mem_Icc] at hr'
        exact ⟨⟨(r' - 1 + (s.degree : ℤ)).toNat, by omega⟩, Finset.mem_univ _,
          by dsimp only; omega⟩)
      (fun j _ ↦ ?_)
    rw [insertKnot_basisFun_eq, boehmLocalRefineMat_apply, NURBS.boehmNurbsRefinedCoeff_apply,
      BSpline.boehmCoeff_apply]; congr 1
    have hidx_s : s.idx i = (i : ℤ) + 1 - (s.degree : ℤ) := s.idx_apply i
    by_cases hj1 : j.1 = i.1
    · have hr : (j : ℤ) + 1 - (s.degree : ℤ) = s.idx i := by rw [hidx_s, hj1]
      have hr1 : (j : ℤ) + 1 - (s.degree : ℤ) - 1 ≠ s.idx i := by rw [hidx_s]; omega
      rw [ite_eq_left hj1]; dsimp only [c]; rw [ite_eq_left hr, ite_eq_right hr1, ← hr]; ring
    · by_cases hj2 : j.1 = i.1 + 1
      · have hr1 : (j : ℤ) + 1 - (s.degree : ℤ) ≠ s.idx i := by rw [hidx_s]; omega
        have hr2 : (j : ℤ) + 1 - (s.degree : ℤ) - 1 = s.idx i := by
          rw [hidx_s, hj2]; push_cast; ring
        rw [ite_eq_right hj1, ite_eq_left hj2]; dsimp only [c]
        rw [ite_eq_right hr1, ite_eq_left hr2, ← hr2]; ring
      · have hr1 : (j : ℤ) + 1 - (s.degree : ℤ) ≠ s.idx i := by rw [hidx_s]; omega
        have hr2 : (j : ℤ) + 1 - (s.degree : ℤ) - 1 ≠ s.idx i := by rw [hidx_s]; omega
        rw [ite_eq_right hj1, ite_eq_right hj2]; dsimp only [c]
        rw [ite_eq_right hr1, ite_eq_right hr2]; ring
  exact hLHS.symm.trans (hcomb.trans hRHS)

/-- Segment NURBS space nesting under single-knot insertion (`arXiv:2012.03229v1`). -/
theorem segNurbsSpace_le_insertKnot {s : NurbsSegment} (hs : s.IsC1) {k : ℤ} {z : ℝ}
    (hk0 : 0 ≤ k) (hkN : k ≤ (s.dim : ℤ) - (s.degree : ℤ) - 1)
    (hleft : s.knots k ≤ z) (hright : z ≤ s.knots (k + 1)) (ha : s.a < z) (hb : z < s.b) :
    segNurbsSpace s ≤ segNurbsSpace (s.insertKnot k z) := by
  intro g hg; rw [mem_segNurbsSpace_iff] at hg ⊢; obtain ⟨c, hc⟩ := hg
  refine ⟨fun j' ↦ ∑ j : Fin s.dim,
      boehmLocalRefineMat s k z j ⟨j'.1, by rw [← NurbsSegment.insertKnot_dim s k z]; exact j'.2⟩ *
        c j, fun u hu ↦ ?_⟩
  have hu' : u ∈ Set.Icc s.a s.b := by
    simpa only [NurbsSegment.insertKnot_a, NurbsSegment.insertKnot_b] using hu
  rw [hc u hu']
  calc
    ∑ j : Fin s.dim, c j * s.basisFun j u
        = ∑ j : Fin s.dim, c j * ∑ j' : Fin (s.dim + 1), boehmLocalRefineMat s k z j j' *
            (s.insertKnot k z).basisFun
              ⟨j'.1, by rw [NurbsSegment.insertKnot_dim]; exact j'.2⟩ u :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [boehmLocalRefineMat_basisFun_eq hs hk0 hkN hleft hright ha hb j hu']
    _ = ∑ j' : Fin (s.insertKnot k z).dim,
          (∑ j : Fin s.dim, boehmLocalRefineMat s k z j
            ⟨j'.1, by rw [← NurbsSegment.insertKnot_dim s k z]; exact j'.2⟩ * c j) *
            (s.insertKnot k z).basisFun j' u := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_bij (fun j' _ ↦ ⟨j'.1, by rw [NurbsSegment.insertKnot_dim]; exact j'.2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (congrArg Fin.val h))
        (fun j' _ ↦ ⟨⟨j'.1, by rw [← NurbsSegment.insertKnot_dim s k z]; exact j'.2⟩,
          Finset.mem_univ _, Fin.ext rfl⟩)
        (fun j' _ ↦ ?_)
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [basisFun_congr_seg rfl rfl u]; ring

/-- Single-knot insertion applied to segment `l` of a multi-segment family `seg`
(`arXiv:2012.03229v1`). -/
noncomputable def segInsertKnot {m : ℕ} (seg : Fin m → NurbsSegment) (l : Fin m)
    (k : ℤ) (z : ℝ) (i : Fin m) : NurbsSegment :=
  if i = l then (seg l).insertKnot k z else seg i

theorem segInsertKnot_self {m : ℕ} (seg : Fin m → NurbsSegment) (l : Fin m) (k : ℤ) (z : ℝ) :
    segInsertKnot seg l k z l = (seg l).insertKnot k z := by simp [segInsertKnot]

theorem segInsertKnot_of_ne {m : ℕ} (seg : Fin m → NurbsSegment) {l i : Fin m}
    (hi : i ≠ l) (k : ℤ) (z : ℝ) : segInsertKnot seg l k z i = seg i := by simp [segInsertKnot, hi]

@[simp] theorem segInsertKnot_a {m : ℕ} (seg : Fin m → NurbsSegment) (l : Fin m) (k : ℤ) (z : ℝ)
    (i : Fin m) : (segInsertKnot seg l k z i).a = (seg i).a := by
  by_cases hi : i = l <;> [subst hi; skip] <;> simp [segInsertKnot, *]

@[simp] theorem segInsertKnot_b {m : ℕ} (seg : Fin m → NurbsSegment) (l : Fin m) (k : ℤ) (z : ℝ)
    (i : Fin m) : (segInsertKnot seg l k z i).b = (seg i).b := by
  by_cases hi : i = l <;> [subst hi; skip] <;> simp [segInsertKnot, *]

theorem segLeft_segInsertKnot {m : ℕ} (seg : Fin m → NurbsSegment) (l : Fin m) (k : ℤ) (z : ℝ)
    (origin : ℝ) (i : Fin m) :
    segLeft (segInsertKnot seg l k z) origin i = segLeft seg origin i := by simp [segLeft_def]

theorem segRight_segInsertKnot {m : ℕ} (seg : Fin m → NurbsSegment) (l : Fin m) (k : ℤ) (z : ℝ)
    (origin : ℝ) (i : Fin m) :
    segRight (segInsertKnot seg l k z) origin i = segRight seg origin i := by
  simp [segRight_def, segLeft_segInsertKnot]

theorem segPhi_segInsertKnot {m : ℕ} (seg : Fin m → NurbsSegment) (l : Fin m) (k : ℤ) (z : ℝ)
    (origin : ℝ) (i : Fin m) :
    segPhi (segInsertKnot seg l k z) origin i = segPhi seg origin i := by
  ext u; simp [segPhi_apply, segLeft_segInsertKnot]

theorem composedEnd_segInsertKnot {m : ℕ} (seg : Fin m → NurbsSegment) (l : Fin m) (k : ℤ) (z : ℝ)
    (origin : ℝ) : composedEnd (segInsertKnot seg l k z) origin = composedEnd seg origin := by
  simp [composedEnd_def]

/-- `composedDomain` is invariant under single-segment knot insertion (`arXiv:2012.03229v1`). -/
theorem composedDomain_segInsertKnot {m : ℕ} (seg : Fin m → NurbsSegment) (l : Fin m)
    (k : ℤ) (z : ℝ) (origin : ℝ) :
    composedDomain (segInsertKnot seg l k z) origin = composedDomain seg origin := by
  simp [composedDomain_def, composedEnd_segInsertKnot]

/-- Multi-segment knot insertion preserves `NurbsSegment.IsC1` across all segments when segment `l`
satisfies the insertion and multiplicity hypotheses (`arXiv:2012.03229v1`). -/
theorem segInsertKnot_isC1 {m : ℕ} {seg : Fin m → NurbsSegment} (hseg : ∀ i, (seg i).IsC1)
    {l : Fin m} {k : ℤ} {z : ℝ} (hk0 : 0 ≤ k)
    (hkN : k ≤ ((seg l).dim : ℤ) - ((seg l).degree : ℤ) - 1)
    (hleft : (seg l).knots k ≤ z) (hright : z ≤ (seg l).knots (k + 1))
    (ha : (seg l).a < z) (hb : z < (seg l).b)
    (hmult : BSpline.knotMult (seg l).knots 1 (((seg l).dim : ℤ) - ((seg l).degree : ℤ) - 1) z + 1 ≤
      (seg l).degree - 1) :
    ∀ i : Fin m, (segInsertKnot seg l k z i).IsC1 := by
  intro i; by_cases hi : i = l
  · subst hi; rw [segInsertKnot_self]; exact (hseg i).insertKnot hk0 hkN hleft hright ha hb hmult
  · rw [segInsertKnot_of_ne seg hi]; exact hseg i

/-- Multi-degree spline space nesting under single-segment knot insertion (`arXiv:2012.03229v1`).
-/
theorem mdbSplineSpace_le_segInsertKnot {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ)
    {l : Fin m} (hl : (seg l).IsC1) {k : ℤ} {z : ℝ} (hk0 : 0 ≤ k)
    (hkN : k ≤ ((seg l).dim : ℤ) - ((seg l).degree : ℤ) - 1)
    (hleft : (seg l).knots k ≤ z) (hright : z ≤ (seg l).knots (k + 1))
    (ha : (seg l).a < z) (hb : z < (seg l).b) :
    mdbSplineSpace seg origin ≤ mdbSplineSpace (segInsertKnot seg l k z) origin := by
  intro f hf; rw [mem_mdbSplineSpace_iff] at hf ⊢
  refine ⟨by rw [composedDomain_segInsertKnot]; exact hf.1, fun i ↦ ?_⟩
  rw [segPhi_segInsertKnot]; by_cases hi : i = l
  · subst hi; rw [segInsertKnot_self]
    exact segNurbsSpace_le_insertKnot hl hk0 hkN hleft hright ha hb (hf.2 i)
  · rw [segInsertKnot_of_ne seg hi]; exact hf.2 i

/-- Periodic multi-degree spline space nesting under single-segment knot insertion
(`arXiv:2012.03229v1`). -/
theorem mdbPeriodicSplineSpace_le_segInsertKnot {m : ℕ} (seg : Fin m → NurbsSegment) (origin : ℝ)
    (hm : 0 < m) (hseg : ∀ i, (seg i).IsC1) {l : Fin m} {k : ℤ} {z : ℝ}
    (hk0 : 0 ≤ k) (hkN : k ≤ ((seg l).dim : ℤ) - ((seg l).degree : ℤ) - 1)
    (hleft : (seg l).knots k ≤ z) (hright : z ≤ (seg l).knots (k + 1))
    (ha : (seg l).a < z) (hb : z < (seg l).b)
    (hsegFine : ∀ i, (segInsertKnot seg l k z i).IsC1) :
    mdbPeriodicSplineSpace seg origin hm hseg ≤
      mdbPeriodicSplineSpace (segInsertKnot seg l k z) origin hm hsegFine := by
  intro f hf; rw [mem_mdbPeriodicSplineSpace_iff] at hf ⊢
  refine ⟨mdbSplineSpace_le_segInsertKnot seg origin (hseg l) hk0 hkN hleft hright ha hb hf.1,
    ?_, ?_⟩
  · simpa only [composedEnd_segInsertKnot] using hf.2.1
  · simpa only [composedDomain_segInsertKnot, composedEnd_segInsertKnot] using hf.2.2

/-- Sparse global local-refinement matrix `S` for inserting knot `z` at index `k` in segment `l`
of `seg` (`arXiv:2012.03229v1`). -/
noncomputable def boehmSegmentRefineMat {m : ℕ} (seg : Fin m → NurbsSegment) (l : Fin m)
    (k : ℤ) (z : ℝ) :
    Matrix (Fin (totalDim seg)) (Fin (totalDim (segInsertKnot seg l k z))) ℝ :=
  Matrix.of fun K L ↦ ∑ i : Fin m, ∑ j : Fin (seg i).dim,
    if K.1 = cumDim seg i.1 + j.1 then
      if h : i = l then ∑ j' : Fin ((seg l).dim + 1),
        if L.1 = cumDim (segInsertKnot seg l k z) l.1 + j'.1 then
          boehmLocalRefineMat (seg l) k z ⟨j.1, by rw [← h]; exact j.2⟩ j' else 0
      else if L.1 = cumDim (segInsertKnot seg l k z) i.1 + j.1 then (1 : ℝ) else 0
    else 0

theorem boehmSegmentRefineMat_apply {m : ℕ} (seg : Fin m → NurbsSegment) (l : Fin m)
    (k : ℤ) (z : ℝ) (K : Fin (totalDim seg)) (L : Fin (totalDim (segInsertKnot seg l k z))) :
    boehmSegmentRefineMat seg l k z K L = ∑ i : Fin m, ∑ j : Fin (seg i).dim,
      if K.1 = cumDim seg i.1 + j.1 then
        if h : i = l then ∑ j' : Fin ((seg l).dim + 1),
          if L.1 = cumDim (segInsertKnot seg l k z) l.1 + j'.1 then
            boehmLocalRefineMat (seg l) k z ⟨j.1, by rw [← h]; exact j.2⟩ j' else 0
        else if L.1 = cumDim (segInsertKnot seg l k z) i.1 + j.1 then (1 : ℝ) else 0
      else 0 := by rfl

private lemma boehmSegmentRefineMat_globalCol_collapse {m : ℕ} (seg : Fin m → NurbsSegment)
    (l : Fin m) (k : ℤ) (z : ℝ) (i : Fin m) (j : Fin (seg i).dim)
    (L : Fin (totalDim (segInsertKnot seg l k z))) :
    boehmSegmentRefineMat seg l k z (globalCol seg i j) L =
      if h : i = l then ∑ j' : Fin ((seg l).dim + 1),
        if L.1 = cumDim (segInsertKnot seg l k z) l.1 + j'.1 then
          boehmLocalRefineMat (seg l) k z ⟨j.1, by rw [← h]; exact j.2⟩ j' else 0
      else if L.1 = cumDim (segInsertKnot seg l k z) i.1 + j.1 then (1 : ℝ) else 0 := by
  rw [boehmSegmentRefineMat_apply, Finset.sum_eq_single i _ (fun h ↦ absurd (Finset.mem_univ _) h)]
  · rw [Finset.sum_eq_single j _ (fun h ↦ absurd (Finset.mem_univ _) h),
      ite_eq_left (globalCol_val seg i j)]
    intro j' _ hne; exact ite_eq_right fun h ↦ hne (Fin.ext (by rw [globalCol_val] at h; omega))
  · intro i' _ hne; refine Finset.sum_eq_zero fun j' _ ↦ ite_eq_right fun h ↦ hne ?_
    rw [globalCol_val] at h
    exact (globalCol_inj seg (Fin.ext (by rw [globalCol_val, globalCol_val]; exact h.symm))).1

private lemma sum_ite_globalCol {m : ℕ} (seg : Fin m → NurbsSegment) (i : Fin m)
    {n : ℕ} (j : Fin n) (hj : n = (seg i).dim) (c : ℝ) (f : Fin (totalDim seg) → ℝ) :
    ∑ L : Fin (totalDim seg), (if L.1 = cumDim seg i.1 + j.1 then c else 0) * f L =
      c * f (globalCol seg i ⟨j.1, hj ▸ j.2⟩) := by
  let L0 : Fin (totalDim seg) := globalCol seg i ⟨j.1, hj ▸ j.2⟩
  rw [Finset.sum_eq_single L0
    (fun L _ hne ↦ by
      rw [ite_eq_right (fun h ↦ hne (Fin.ext (by simpa [L0, globalCol_val] using h))), zero_mul])
    (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left (by simp [L0, globalCol_val])]

/-- Exact pointwise basis refinement identity `b_K x = ∑ L, S K L * bFine_L x` for single-segment
Böhm knot insertion (`arXiv:2012.03229v1`). -/
theorem piecewiseBasis_eq_boehmSegmentRefineMat {m : ℕ} (seg : Fin m → NurbsSegment)
    (origin : ℝ) {l : Fin m} (hl : (seg l).IsC1) {k : ℤ} {z : ℝ}
    (hk0 : 0 ≤ k) (hkN : k ≤ ((seg l).dim : ℤ) - ((seg l).degree : ℤ) - 1)
    (hleft : (seg l).knots k ≤ z) (hright : z ≤ (seg l).knots (k + 1))
    (ha : (seg l).a < z) (hb : z < (seg l).b)
    (K : Fin (totalDim seg)) (x : ℝ) :
    piecewiseBasis seg origin K x =
      ∑ L : Fin (totalDim (segInsertKnot seg l k z)),
        boehmSegmentRefineMat seg l k z K L *
          piecewiseBasis (segInsertKnot seg l k z) origin L x := by
  obtain ⟨i, j, rfl⟩ := exists_globalCol_eq seg K
  by_cases hi : i = l
  · rcases hi with rfl
    have hrow : ∀ L, boehmSegmentRefineMat seg i k z (globalCol seg i j) L =
        ∑ j' : Fin ((seg i).dim + 1),
          if L.1 = cumDim (segInsertKnot seg i k z) i.1 + j'.1 then
            boehmLocalRefineMat (seg i) k z j j' else 0 := fun L ↦ by
      rw [boehmSegmentRefineMat_globalCol_collapse, dite_eq_left rfl]
    simp_rw [hrow, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hdim : (seg i).dim + 1 = (segInsertKnot seg i k z i).dim := by
      rw [segInsertKnot_self, NurbsSegment.insertKnot_dim]
    simp_rw [sum_ite_globalCol (segInsertKnot seg i k z) i _ hdim, piecewiseBasis_globalCol,
      segLeft_segInsertKnot, segRight_segInsertKnot, segInsertKnot_a]
    by_cases hdom : (segLeft seg origin i ≤ x ∧ x < segRight seg origin i) ∨
        (i.1 + 1 = m ∧ x = segRight seg origin i)
    · simp_rw [ite_eq_left hdom]
      have hu : x - segLeft seg origin i + (seg i).a ∈ Set.Icc (seg i).a (seg i).b := by
        rcases hdom with hx | hx
        · rw [segRight_def] at hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        · rw [hx.2, segRight_def]; exact ⟨by linarith [hl.lt_endpoints], by linarith⟩
      rw [boehmLocalRefineMat_basisFun_eq hl hk0 hkN hleft hright ha hb j hu]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      congr 1; refine Eq.symm (basisFun_congr_seg (segInsertKnot_self seg i k z) ?_ _); rfl
    · simp_rw [ite_eq_right hdom, mul_zero, Finset.sum_const_zero]
  · have hrow : ∀ L, boehmSegmentRefineMat seg l k z (globalCol seg i j) L =
        if L.1 = cumDim (segInsertKnot seg l k z) i.1 + j.1 then (1 : ℝ) else 0 := fun L ↦ by
      rw [boehmSegmentRefineMat_globalCol_collapse, dite_eq_right hi]
    simp_rw [hrow]
    rw [sum_ite_globalCol (segInsertKnot seg l k z) i j (by rw [segInsertKnot_of_ne seg hi]),
      one_mul, piecewiseBasis_globalCol, piecewiseBasis_globalCol,
      segLeft_segInsertKnot, segRight_segInsertKnot, segInsertKnot_a]
    split_ifs with hdom
    · exact (basisFun_congr_seg (segInsertKnot_of_ne seg hi k z) rfl _).symm
    · rfl

/-- Control-point refinement under single-segment Böhm knot insertion (`arXiv:2012.03229v1`):
`R = extractMat seg * boehmSegmentRefineMat seg l k z * extractMatInv segFine` is the unique
solution to `R * extractMat segFine = extractMat seg * boehmSegmentRefineMat seg l k z`, equals
the Moore–Penrose choice `extractMat seg * S * moorePenroseRightInv (extractMat segFine)`, and
preserves vector-valued NURBS curves on `composedDomain seg origin`. -/
theorem boehmSegment_refinement {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (seg : Fin m → NurbsSegment) (origin : ℝ) (hm : 0 < m) (hseg : ∀ i, (seg i).IsC1)
    (l : Fin m) {k : ℤ} {z : ℝ}
    (hk0 : 0 ≤ k) (hkN : k ≤ ((seg l).dim : ℤ) - ((seg l).degree : ℤ) - 1)
    (hleft : (seg l).knots k ≤ z) (hright : z ≤ (seg l).knots (k + 1))
    (ha : (seg l).a < z) (hb : z < (seg l).b)
    (hmult : BSpline.knotMult (seg l).knots 1 (((seg l).dim : ℤ) - ((seg l).degree : ℤ) - 1) z + 1 ≤
      (seg l).degree - 1)
    (f : Fin (mdbDim seg) → E) :
    let segFine := segInsertKnot seg l k z
    let S := boehmSegmentRefineMat seg l k z
    let R := refinementMat (extractMat seg) S (extractMatInv segFine)
    (∃! R' : Matrix (Fin (mdbDim seg)) (Fin (mdbDim segFine)) ℝ,
      R' * extractMat segFine = extractMat seg * S) ∧
    R * extractMat segFine = extractMat seg * S ∧
    R = refinementMat (extractMat seg) S (moorePenroseRightInv (extractMat segFine)) ∧
    ∀ x ∈ composedDomain seg origin,
      ∑ k' : Fin (mdbDim segFine), mdbSplineBasis segFine origin k' x • refinedCtrlPts R f k' =
        ∑ i : Fin (mdbDim seg), mdbSplineBasis seg origin i x • f i := by
  intro segFine S R
  have hsegFine := segInsertKnot_isC1 hseg hk0 hkN hleft hright ha hb hmult
  have hmain := mdbSpline_refinement_of_space_le seg segFine origin hm hseg hm hsegFine S
    (composedDomain_segInsertKnot seg l k z origin).symm
    (fun K x _ ↦ piecewiseBasis_eq_boehmSegmentRefineMat seg origin (hseg l)
      hk0 hkN hleft hright ha hb K x)
    (mdbSplineSpace_le_segInsertKnot seg origin (hseg l) hk0 hkN hleft hright ha hb) f
  have hInv := hmain.2 (extractMatInv segFine) (extractMat_mul_inv segFine hm hsegFine)
  have hMP := hmain.2 (moorePenroseRightInv (extractMat segFine))
    (extractMat_mul_moorePenroseRightInv segFine hm hsegFine)
  exact ⟨hmain.1, hInv.1, hMP.2.1.symm, hInv.2.2⟩

/-- Periodic control-point refinement under single-segment Böhm knot insertion
(`arXiv:2012.03229v1`). -/
theorem boehmSegment_refinement_periodic {m : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (seg : Fin m → NurbsSegment) (origin : ℝ) (hm : 0 < m) (hseg : ∀ i, (seg i).IsC1)
    (l : Fin m) {k : ℤ} {z : ℝ}
    (hk0 : 0 ≤ k) (hkN : k ≤ ((seg l).dim : ℤ) - ((seg l).degree : ℤ) - 1)
    (hleft : (seg l).knots k ≤ z) (hright : z ≤ (seg l).knots (k + 1))
    (ha : (seg l).a < z) (hb : z < (seg l).b)
    (hmult : BSpline.knotMult (seg l).knots 1 (((seg l).dim : ℤ) - ((seg l).degree : ℤ) - 1) z + 1 ≤
      (seg l).degree - 1)
    (f : Fin (etaTotal seg) → E) :
    let segFine := segInsertKnot seg l k z
    let S := boehmSegmentRefineMat seg l k z
    let R := refinementMat (extractMatPer seg hm) S (extractMatPerInv segFine)
    (∃! R' : Matrix (Fin (etaTotal seg)) (Fin (etaTotal segFine)) ℝ,
      R' * extractMatPer segFine hm = extractMatPer seg hm * S) ∧
    R * extractMatPer segFine hm = extractMatPer seg hm * S ∧
    R = refinementMat (extractMatPer seg hm) S
      (moorePenroseRightInv (extractMatPer segFine hm)) ∧
    ∀ x ∈ composedDomain seg origin,
      ∑ k' : Fin (etaTotal segFine),
          mdbPeriodicBasis segFine origin hm k' x • refinedCtrlPts R f k' =
        ∑ i : Fin (etaTotal seg), mdbPeriodicBasis seg origin hm i x • f i := by
  intro segFine S R
  have hsegFine := segInsertKnot_isC1 hseg hk0 hkN hleft hright ha hb hmult
  have hmain := mdbPeriodic_refinement_of_space_le seg segFine origin hm hseg hm hsegFine S
    (composedDomain_segInsertKnot seg l k z origin).symm
    (fun K x _ ↦ piecewiseBasis_eq_boehmSegmentRefineMat seg origin (hseg l)
      hk0 hkN hleft hright ha hb K x)
    (mdbPeriodicSplineSpace_le_segInsertKnot seg origin hm hseg hk0 hkN hleft hright ha hb
      hsegFine) f
  have hInv := hmain.2 (extractMatPerInv segFine) (extractMatPer_mul_inv segFine hm hsegFine)
  have hMP := hmain.2 (moorePenroseRightInv (extractMatPer segFine hm))
    (extractMatPer_mul_moorePenroseRightInv segFine hm hsegFine)
  exact ⟨hmain.1, hInv.1, hMP.2.1.symm, hInv.2.2⟩

end Papers.arxiv_2012_03229
