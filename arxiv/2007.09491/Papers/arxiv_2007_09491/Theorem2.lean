module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahil Gehlawat, Kaushal Verma, "On
   Grauert’s examples of complete Kähler metrics", arXiv:2007.09491,
   https://arxiv.org/abs/2007.09491, DOI: https://doi.org/10.1090/proc/15795. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.BoundedSymmetricDomain.KahlerSubmanifold
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2007_09491.Curvature
public import Papers.arxiv_2007_09491.CurvatureProfiles
public import Papers.arxiv_2007_09491.GrauertFunctions
public import Papers.arxiv_2007_09491.Metrics
public import Papers.arxiv_2007_09491.Theorem1
public import TauCeti.Analysis.Complex.LeviForm

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Complex.Wirtinger.Basic

/-!
# Proof of Theorem 1.2: Curvature of the Grauert–Bergman Metric on `𝔹^N \ A`

This module formalizes Section 3 (`main.tex:159–179, 334–421`) of Gehlawat–Verma
(arXiv:2007.09491v2), establishing:
1. The ambient saddle-node holomorphic vector field `ambientSaddleVectorField` on `𝔹^N \ A`
   (`2 ≤ n ≤ N`), its singular locus `A`, its explicit flow `ambientSaddleFlow` preserving each
   coordinate slice `D_w`, and the biholomorphic slice embedding `sliceEmbed` identifying
   `B^n(0, r) \ {0}` with `D_w \ A` (`r² = 1 - ‖w‖²`).
2. Equations (3.1)–(3.4) and the leaf Gaussian curvature identity
   `bergmanLeafCurvature N n hn α z = bergmanCurvProfile N r (‖π(z)‖²)` along the slice
   orthogonality locus `S_w = S ∩ D_w`.
3. Block-unitary transfer giving `bergmanCurvProfile N r (‖π(z)‖²) ≤ K^+_{g_B}(z)` on all of
   `D_w \ A`, positivity of `K^+_{g_B}` near `w` along `D_w \ A`, and non-vacuity (`NeBot`) of
   both the interior approach filter `z → w` along `D_w \ A` and the boundary approach filter
   `‖z‖ → 1⁻` along `S_w`.
4. **Theorem 1.2** (`theorem1_2_grauertBergmanMetric`): `K^+_{g_B}(z) → +∞` as `z → w` along
   `D_w \ A`, and `𝒦(z) → -6 / (N + 1)` as `‖z‖ → 1⁻` along `S_w`, together with the `n = N`
   punctured-ball specialization (`theorem1_2_puncturedBall`).

All results are proved under standard Lean axioms.
-/

open Filter Function Metric Set Topology
open scoped ComplexConjugate

namespace Papers.arxiv_2007_09491

@[expose] public section

/-! ### Slice Embedding `B^n(0, r) \ {0} ↔ D_w \ A` (`main.tex:348`) -/

private lemma sum_fin_split_lt_local {N n : ℕ} (hn : n ≤ N) (f : Fin N → ℝ) :
    ∑ j : Fin N, f j =
      (∑ i : Fin n, f (Fin.castLE hn i)) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ j.val < n), f j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ j.val < n) f]
  congr 1
  refine Finset.sum_bij
      (fun (j : Fin N) (hj : j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < n)) ↦
        (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a _ b _ hab
    exact Fin.ext (by simpa using congrArg Fin.val hab)
  · intro i _
    exact ⟨Fin.castLE hn i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
  · intro _ _; rfl

private lemma sum_fin_split_lt_complex {N n : ℕ} (hn : n ≤ N) (f : Fin N → ℂ) :
    ∑ j : Fin N, f j =
      (∑ i : Fin n, f (Fin.castLE hn i)) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ j.val < n), f j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ j.val < n) f]
  congr 1
  refine Finset.sum_bij
      (fun (j : Fin N) (hj : j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < n)) ↦
        (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a _ b _ hab
    exact Fin.ext (by simpa using congrArg Fin.val hab)
  · intro i _
    exact ⟨Fin.castLE hn i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
  · intro _ _; rfl

/-- Affine holomorphic embedding `ζ ↦ (ζ₁, …, ζₙ, w_{n+1}, …, w_N)` of `ℂⁿ` into the coordinate
slice through `w ∈ ℂ^N` (`main.tex:348`). -/
noncomputable def sliceEmbed (N n : ℕ) (_hn : n ≤ N) (w : EuclideanSpace ℂ (Fin N))
    (ζ : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun j : Fin N ↦ if hj : j.val < n then ζ ⟨j.val, hj⟩ else w j

/-- Coordinate evaluation of `sliceEmbed`. -/
theorem sliceEmbed_apply (N n : ℕ) (hn : n ≤ N) (w : EuclideanSpace ℂ (Fin N))
    (ζ : EuclideanSpace ℂ (Fin n)) (j : Fin N) :
    sliceEmbed N n hn w ζ j = if hj : j.val < n then ζ ⟨j.val, hj⟩ else w j :=
  rfl

/-- Projection of `sliceEmbed` onto the first `n` coordinates recovers `ζ`. -/
@[simp] theorem coordProj_sliceEmbed (N n : ℕ) (hn : n ≤ N) (w : EuclideanSpace ℂ (Fin N))
    (ζ : EuclideanSpace ℂ (Fin n)) :
    coordProj N n hn (sliceEmbed N n hn w ζ) = ζ := by
  ext i
  simp [coordProj_apply, sliceEmbed_apply, i.isLt]

/-- At `ζ = 0`, `sliceEmbed N n hn w 0 = w` for `w ∈ subspaceA N n hn`. -/
@[simp] theorem sliceEmbed_zero {N n : ℕ} {hn : n ≤ N} {w : EuclideanSpace ℂ (Fin N)}
    (hwA : w ∈ subspaceA N n hn) :
    sliceEmbed N n hn w 0 = w := by
  ext j
  rw [sliceEmbed_apply]
  by_cases hj : j.val < n
  · have hw0 := congrFun (congrArg WithLp.ofLp hwA) ⟨j.val, hj⟩
    simpa [hj, coordProj_apply] using hw0.symm
  · simp [hj]

/-- Left inverse `sliceEmbed N n hn w (coordProj N n hn z) = z` for `z ∈ sliceDw N n w`. -/
theorem sliceEmbed_coordProj_of_mem_sliceDw {N n : ℕ} {hn : n ≤ N}
    {w z : EuclideanSpace ℂ (Fin N)} (hz : z ∈ sliceDw N n w) :
    sliceEmbed N n hn w (coordProj N n hn z) = z := by
  ext j
  rw [sliceEmbed_apply]
  by_cases hj : j.val < n
  · simp [hj, coordProj_apply]
  · simp [hj, hz.2 j (not_lt.mp hj)]

/-- Norm-squared decomposition `‖sliceEmbed N n hn w ζ‖² = ‖ζ‖² + ‖w‖²` for `w ∈ A`. -/
theorem norm_sq_sliceEmbed {N n : ℕ} {hn : n ≤ N} {w : EuclideanSpace ℂ (Fin N)}
    (hwA : w ∈ subspaceA N n hn) (ζ : EuclideanSpace ℂ (Fin n)) :
    ‖sliceEmbed N n hn w ζ‖ ^ 2 = ‖ζ‖ ^ 2 + ‖w‖ ^ 2 := by
  have hw0 : ∀ i : Fin n, w (Fin.castLE hn i) = 0 := fun i ↦ by
    have h := congrFun (congrArg WithLp.ofLp hwA) i
    simpa [coordProj_apply] using h
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    sum_fin_split_lt_local hn (fun j ↦ ‖sliceEmbed N n hn w ζ j‖ ^ 2),
    sum_fin_split_lt_local hn (fun j ↦ ‖w j‖ ^ 2)]
  have hw_first : ∑ i : Fin n, ‖w (Fin.castLE hn i)‖ ^ 2 = 0 := by simp [hw0]
  rw [hw_first, zero_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sliceEmbed_apply, i.isLt]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hnot : ¬ j.val < n := (Finset.mem_filter.mp hj).2
    simp [sliceEmbed_apply, hnot]

/-- Distance identity `‖sliceEmbed N n hn w ζ - w‖ = ‖ζ‖` for `w ∈ A`. -/
theorem norm_sliceEmbed_sub_self {N n : ℕ} {hn : n ≤ N} {w : EuclideanSpace ℂ (Fin N)}
    (hwA : w ∈ subspaceA N n hn) (ζ : EuclideanSpace ℂ (Fin n)) :
    ‖sliceEmbed N n hn w ζ - w‖ = ‖ζ‖ := by
  have hsq : ‖sliceEmbed N n hn w ζ - w‖ ^ 2 = ‖ζ‖ ^ 2 := by
    have hw0 : ∀ i : Fin n, w (Fin.castLE hn i) = 0 := fun i ↦ by
      have h := congrFun (congrArg WithLp.ofLp hwA) i
      simpa [coordProj_apply] using h
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      sum_fin_split_lt_local hn (fun j ↦ ‖(sliceEmbed N n hn w ζ - w) j‖ ^ 2)]
    have htail : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ j.val < n),
        ‖(sliceEmbed N n hn w ζ - w) j‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hnot : ¬ j.val < n := (Finset.mem_filter.mp hj).2
      simp [sliceEmbed_apply, hnot]
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sliceEmbed_apply, i.isLt, hw0 i]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `sliceEmbed N n hn w` maps the punctured ball `{0 < ‖ζ‖² < sliceRadiusSq w}` into
`D_w \ A` (`main.tex:348`). -/
theorem sliceEmbed_mem_sliceDw_diff {N n : ℕ} {hn : n ≤ N} {w : EuclideanSpace ℂ (Fin N)}
    (hwA : w ∈ subspaceA N n hn) {ζ : EuclideanSpace ℂ (Fin n)} (hζ0 : ζ ≠ 0)
    (hζr : ‖ζ‖ ^ 2 < sliceRadiusSq w) :
    sliceEmbed N n hn w ζ ∈ sliceDw N n w \ subspaceA N n hn := by
  refine ⟨⟨?_, fun j hj ↦ ?_⟩, ?_⟩
  · rw [mem_unitBall]
    have hsq : ‖sliceEmbed N n hn w ζ‖ ^ 2 < 1 := by
      rw [norm_sq_sliceEmbed hwA ζ]
      rw [sliceRadiusSq_def] at hζr
      linarith
    nlinarith [norm_nonneg (sliceEmbed N n hn w ζ)]
  · have hnot : ¬ j.val < n := not_lt.mpr hj
    simp [sliceEmbed_apply, hnot]
  · rw [mem_subspaceA, coordProj_sliceEmbed]
    exact hζ0

/-! ### Ambient Saddle-Node Vector Field and Flow on `𝔹^N \ A` (`main.tex:169–174, 341–356`) -/

/-- Ambient linear saddle-node holomorphic vector field
`X(z) = (z₁, …, z_{n-1}, α zₙ, 0, …, 0)` on `ℂ^N` (`main.tex:169–170, 344`). -/
noncomputable def ambientSaddleVectorField (N n : ℕ) (hn : n ≤ N) (α : ℝ) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 fun j : Fin N ↦
        if hj : j.val < n then saddleVectorField n α (coordProj N n hn z) ⟨j.val, hj⟩ else 0
      map_add' := fun x y ↦ by
        ext j
        by_cases hj : j.val < n <;> simp [hj]
      map_smul' := fun c x ↦ by
        ext j
        by_cases hj : j.val < n <;> simp [hj] }

/-- Coordinate evaluation of `ambientSaddleVectorField`. -/
theorem ambientSaddleVectorField_apply (N n : ℕ) (hn : n ≤ N) (α : ℝ)
    (z : EuclideanSpace ℂ (Fin N)) (j : Fin N) :
    ambientSaddleVectorField N n hn α z j =
      if hj : j.val < n then saddleVectorField n α (coordProj N n hn z) ⟨j.val, hj⟩ else 0 :=
  rfl

/-- Projection identity `π(X(z)) = X̃(π(z))` (`main.tex:356`). -/
@[simp] theorem coordProj_ambientSaddleVectorField (N n : ℕ) (hn : n ≤ N) (α : ℝ)
    (z : EuclideanSpace ℂ (Fin N)) :
    coordProj N n hn (ambientSaddleVectorField N n hn α z) =
      saddleVectorField n α (coordProj N n hn z) := by
  ext i
  simp [coordProj_apply, ambientSaddleVectorField_apply, i.isLt]

/-- Singular locus of `ambientSaddleVectorField`: for `α ≠ 0`, `X(z) = 0 ↔ z ∈ A`
(`main.tex:170, 356`). -/
theorem ambientSaddleVectorField_eq_zero_iff {N n : ℕ} (hn : n ≤ N) {α : ℝ} (hα : α ≠ 0)
    (z : EuclideanSpace ℂ (Fin N)) :
    ambientSaddleVectorField N n hn α z = 0 ↔ z ∈ subspaceA N n hn := by
  constructor
  · intro h
    rw [mem_subspaceA, ← saddleVectorField_eq_zero_iff hα,
      ← coordProj_ambientSaddleVectorField N n hn α z, h, map_zero]
  · intro hzA
    have hz0 : coordProj N n hn z = 0 := mem_subspaceA.mp hzA
    ext j
    rw [ambientSaddleVectorField_apply]
    by_cases hj : j.val < n <;> simp [hj, hz0]

/-- Norm identity `‖X(z)‖ = ‖X̃(π(z))‖` (`main.tex:356`). -/
theorem norm_ambientSaddleVectorField (N n : ℕ) (hn : n ≤ N) (α : ℝ)
    (z : EuclideanSpace ℂ (Fin N)) :
    ‖ambientSaddleVectorField N n hn α z‖ =
      ‖saddleVectorField n α (coordProj N n hn z)‖ := by
  have hsq : ‖ambientSaddleVectorField N n hn α z‖ ^ 2 =
      ‖saddleVectorField n α (coordProj N n hn z)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      sum_fin_split_lt_local hn (fun j ↦ ‖ambientSaddleVectorField N n hn α z j‖ ^ 2)]
    have htail : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ j.val < n),
        ‖ambientSaddleVectorField N n hn α z j‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hnot : ¬ j.val < n := (Finset.mem_filter.mp hj).2
      simp [ambientSaddleVectorField_apply, hnot]
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [ambientSaddleVectorField_apply, i.isLt]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Inner product identity `⟨z, X(z)⟩ = ⟨π(z), X̃(π(z))⟩` (`main.tex:356`). -/
theorem inner_ambientSaddleVectorField (N n : ℕ) (hn : n ≤ N) (α : ℝ)
    (z : EuclideanSpace ℂ (Fin N)) :
    inner ℂ z (ambientSaddleVectorField N n hn α z) =
      inner ℂ (coordProj N n hn z) (saddleVectorField n α (coordProj N n hn z)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct]
  simp only [Pi.star_apply]
  rw [sum_fin_split_lt_complex hn
    (fun j ↦ ambientSaddleVectorField N n hn α z j * star (z j))]
  have htail : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ j.val < n),
      ambientSaddleVectorField N n hn α z j * star (z j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hnot : ¬ j.val < n := (Finset.mem_filter.mp hj).2
    simp [ambientSaddleVectorField_apply, hnot]
  rw [htail, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ambientSaddleVectorField N n hn α z (Fin.castLE hn i) * star (z (Fin.castLE hn i)) =
    saddleVectorField n α (coordProj N n hn z) i * star (coordProj N n hn z i)
  simp [ambientSaddleVectorField_apply, i.isLt, coordProj_apply]

/-- Explicit holomorphic flow
`Z(T) = (e^T z₁, …, e^T z_{n-1}, e^{α T} zₙ, z_{n+1}, …, z_N)` of
`ambientSaddleVectorField` (`main.tex:341–350`). -/
noncomputable def ambientSaddleFlow (N n : ℕ) (hn : n ≤ N) (α : ℝ)
    (z : EuclideanSpace ℂ (Fin N)) (T : ℂ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun j : Fin N ↦
    if hj : j.val < n then saddleFlow n α (coordProj N n hn z) T ⟨j.val, hj⟩ else z j

/-- Coordinate evaluation of `ambientSaddleFlow`. -/
theorem ambientSaddleFlow_apply (N n : ℕ) (hn : n ≤ N) (α : ℝ)
    (z : EuclideanSpace ℂ (Fin N)) (T : ℂ) (j : Fin N) :
    ambientSaddleFlow N n hn α z T j =
      if hj : j.val < n then saddleFlow n α (coordProj N n hn z) T ⟨j.val, hj⟩ else z j :=
  rfl

/-- Initial condition `Z(0) = z` for `ambientSaddleFlow`. -/
@[simp] theorem ambientSaddleFlow_zero (N n : ℕ) (hn : n ≤ N) (α : ℝ)
    (z : EuclideanSpace ℂ (Fin N)) :
    ambientSaddleFlow N n hn α z 0 = z := by
  ext j
  rw [ambientSaddleFlow_apply]
  by_cases hj : j.val < n <;> simp [hj, coordProj_apply]

/-- Projection identity `π(Z(T)) = Z̃(T)` (`main.tex:350`). -/
@[simp] theorem coordProj_ambientSaddleFlow (N n : ℕ) (hn : n ≤ N) (α : ℝ)
    (z : EuclideanSpace ℂ (Fin N)) (T : ℂ) :
    coordProj N n hn (ambientSaddleFlow N n hn α z T) =
      saddleFlow n α (coordProj N n hn z) T := by
  ext i
  simp [coordProj_apply, ambientSaddleFlow_apply, i.isLt]

/-- Coordinates `j ≥ n` are constant along `ambientSaddleFlow` (`main.tex:344`). -/
theorem ambientSaddleFlow_apply_ge {N n : ℕ} (hn : n ≤ N) (α : ℝ)
    (z : EuclideanSpace ℂ (Fin N)) (T : ℂ) {j : Fin N} (hj : n ≤ j.val) :
    ambientSaddleFlow N n hn α z T j = z j := by
  have hnot : ¬ j.val < n := not_lt.mpr hj
  simp [ambientSaddleFlow_apply, hnot]

/-- ODE identity `dZ/dT = X(Z(T))` for `ambientSaddleFlow` on all of `ℂ`. -/
theorem hasDerivAt_ambientSaddleFlow (N n : ℕ) (hn : n ≤ N) (α : ℝ)
    (z : EuclideanSpace ℂ (Fin N)) (T : ℂ) :
    HasDerivAt (ambientSaddleFlow N n hn α z)
      (ambientSaddleVectorField N n hn α (ambientSaddleFlow N n hn α z T)) T := by
  let eN := (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin N ↦ ℂ)).symm
  let en := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n ↦ ℂ)
  have hsf_pi : ∀ i : Fin n,
      HasDerivAt (fun w : ℂ ↦ saddleFlow n α (coordProj N n hn z) w i)
        (saddleVectorField n α (saddleFlow n α (coordProj N n hn z) T) i) T := by
    have hcomp := en.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt T
      (hasDerivAt_saddleFlow n α (coordProj N n hn z) T)
    have hcomp' : HasDerivAt (fun w : ℂ ↦ (saddleFlow n α (coordProj N n hn z) w).ofLp)
        (saddleVectorField n α (saddleFlow n α (coordProj N n hn z) T)).ofLp T := by
      simpa [Function.comp_def, en, PiLp.coe_continuousLinearEquiv] using hcomp
    exact hasDerivAt_pi.mp hcomp'
  have hpi : HasDerivAt (fun w : ℂ ↦ (ambientSaddleFlow N n hn α z w).ofLp)
      (ambientSaddleVectorField N n hn α (ambientSaddleFlow N n hn α z T)).ofLp T := by
    rw [hasDerivAt_pi]
    intro j
    change HasDerivAt (fun w : ℂ ↦ ambientSaddleFlow N n hn α z w j)
      (ambientSaddleVectorField N n hn α (ambientSaddleFlow N n hn α z T) j) T
    by_cases hj : j.val < n
    · simp only [ambientSaddleFlow_apply, ambientSaddleVectorField_apply, hj, ↓reduceDIte,
        coordProj_ambientSaddleFlow]
      exact hsf_pi ⟨j.val, hj⟩
    · simp only [ambientSaddleFlow_apply, ambientSaddleVectorField_apply, hj, ↓reduceDIte]
      exact hasDerivAt_const T (z j)
  simpa [Function.comp_def, eN, PiLp.coe_symm_continuousLinearEquiv] using
    eN.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt T hpi

/-- `ambientSaddleFlow N n hn α z` is entire holomorphic on `ℂ`. -/
theorem differentiable_ambientSaddleFlow (N n : ℕ) (hn : n ≤ N) (α : ℝ)
    (z : EuclideanSpace ℂ (Fin N)) :
    Differentiable ℂ (ambientSaddleFlow N n hn α z) :=
  fun T ↦ (hasDerivAt_ambientSaddleFlow N n hn α z T).differentiableAt

/-- Derivative formula `deriv (ambientSaddleFlow N n hn α z) T = X(Z(T))`. -/
@[simp] theorem deriv_ambientSaddleFlow (N n : ℕ) (hn : n ≤ N) (α : ℝ)
    (z : EuclideanSpace ℂ (Fin N)) (T : ℂ) :
    deriv (ambientSaddleFlow N n hn α z) T =
      ambientSaddleVectorField N n hn α (ambientSaddleFlow N n hn α z T) :=
  (hasDerivAt_ambientSaddleFlow N n hn α z T).deriv

/-- Slice invariance of `ambientSaddleFlow` (`main.tex:174, 344–346`): if `z ∈ D_w` and
`Z(T) ∈ 𝔹^N`, then `Z(T) ∈ D_w`. -/
theorem ambientSaddleFlow_mem_sliceDw {N n : ℕ} (hn : n ≤ N) (α : ℝ)
    {w z : EuclideanSpace ℂ (Fin N)} (hz : z ∈ sliceDw N n w) {T : ℂ}
    (hball : ambientSaddleFlow N n hn α z T ∈ unitBall N) :
    ambientSaddleFlow N n hn α z T ∈ sliceDw N n w :=
  ⟨hball, fun j hj ↦ by rw [ambientSaddleFlow_apply_ge hn α z T hj, hz.2 j hj]⟩

/-- For `z ∈ 𝔹^N \ A`, `ambientSaddleFlow` defines a local holomorphic disk in `𝔹^N \ A` centered
at `z` with tangent vector `X(z)`. -/
theorem isHolomorphicDiskAt_ambientSaddleFlow {N n : ℕ} (hn : n ≤ N) (α : ℝ)
    {z : EuclideanSpace ℂ (Fin N)} (hz : z ∈ ballMinusSubspace N n hn) :
    IsHolomorphicDiskAt (ballMinusSubspace N n hn) z
      (ambientSaddleVectorField N n hn α z) (ambientSaddleFlow N n hn α z) := by
  let φ := ambientSaddleFlow N n hn α z
  have hcont : Continuous φ := (differentiable_ambientSaddleFlow N n hn α z).continuous
  refine ⟨φ ⁻¹' ballMinusSubspace N n hn, (isOpen_ballMinusSubspace N n hn).preimage hcont,
    by simpa [φ] using hz, mapsTo_preimage φ _,
    (differentiable_ambientSaddleFlow N n hn α z).differentiableOn,
    ambientSaddleFlow_zero N n hn α z, deriv_ambientSaddleFlow N n hn α z 0 ▸ by simp⟩

/-! ### Leaf Curvature `𝒦(z)` and Slice Orthogonality Locus `S_w` (`main.tex:360–399`) -/

/-- Slice orthogonality locus `S_w = S ∩ D_w` (`main.tex:362`). -/
def orthogSlice (N n : ℕ) (hn : n ≤ N) (α : ℝ) (w : EuclideanSpace ℂ (Fin N)) :
    Set (EuclideanSpace ℂ (Fin N)) :=
  {z ∈ sliceDw N n w \ subspaceA N n hn |
    inner ℂ z (ambientSaddleVectorField N n hn α z) = 0}

/-- Definitional expansion of `orthogSlice`. -/
theorem orthogSlice_def (N n : ℕ) (hn : n ≤ N) (α : ℝ) (w : EuclideanSpace ℂ (Fin N)) :
    orthogSlice N n hn α w =
      {z ∈ sliceDw N n w \ subspaceA N n hn |
        inner ℂ z (ambientSaddleVectorField N n hn α z) = 0} :=
  rfl

/-- Membership characterization for `orthogSlice` in terms of `orthogLocus`. -/
theorem mem_orthogSlice_iff {N n : ℕ} {hn : n ≤ N} {α : ℝ}
    {w z : EuclideanSpace ℂ (Fin N)} :
    z ∈ orthogSlice N n hn α w ↔
      z ∈ sliceDw N n w ∧ coordProj N n hn z ∈ orthogLocus n (saddleVectorField n α) := by
  change (z ∈ sliceDw N n w \ subspaceA N n hn ∧
      inner ℂ z (ambientSaddleVectorField N n hn α z) = 0) ↔ _
  rw [Set.mem_sdiff, mem_subspaceA, mem_orthogLocus, inner_ambientSaddleVectorField]
  tauto

/-- Gaussian curvature `𝒦(z)` of the restriction of `grauertBergmanMetric` to the leaf of `X`
passing through `z` (`main.tex:174, 387`). -/
noncomputable def bergmanLeafCurvature (N n : ℕ) (hn : n ≤ N) (α : ℝ)
    (z : EuclideanSpace ℂ (Fin N)) : ℝ :=
  conformalGaussianCurvature
    (pullbackDensity (grauertBergmanMetric N n hn) (ambientSaddleFlow N n hn α z)) 0

/-- Definitional expansion of `bergmanLeafCurvature`. -/
theorem bergmanLeafCurvature_def (N n : ℕ) (hn : n ≤ N) (α : ℝ)
    (z : EuclideanSpace ℂ (Fin N)) :
    bergmanLeafCurvature N n hn α z =
      conformalGaussianCurvature
        (pullbackDensity (grauertBergmanMetric N n hn) (ambientSaddleFlow N n hn α z)) 0 :=
  rfl

/-- Upper bound `𝒦(z) ≤ K^+_{g_B}(z)` on `𝔹^N \ A` for `α ≠ 0` (`main.tex:175`). -/
theorem bergmanLeafCurvature_le_max {N n : ℕ} (hn : n ≤ N) {α : ℝ} (hα : α ≠ 0)
    {z : EuclideanSpace ℂ (Fin N)} (hz : z ∈ ballMinusSubspace N n hn) :
    bergmanLeafCurvature N n hn α z ≤
      maxHolomorphicSectionalCurvature (grauertBergmanMetric N n hn) z := by
  have hX : ambientSaddleVectorField N n hn α z ≠ 0 :=
    mt (ambientSaddleVectorField_eq_zero_iff hn hα z).mp hz.2
  exact conformalGaussianCurvature_pullback_le_max
    (isKahlerPotentialMetricOn_grauertBergmanMetric N n hn) hz hX
    (isHolomorphicDiskAt_ambientSaddleFlow hn α hz)

/-- Pullback density formula `h_B(T)` along `ambientSaddleFlow` on a slice `D_w \ A`
(`main.tex:370`). -/
theorem pullbackDensity_grauertBergmanMetric_eventuallyEq {N n : ℕ} (hn : n ≤ N) (α : ℝ)
    {w z : EuclideanSpace ℂ (Fin N)} (hwA : w ∈ subspaceA N n hn)
    (hz : z ∈ sliceDw N n w \ subspaceA N n hn) :
    let z₀ := coordProj N n hn z
    let Zt := saddleFlow n α z₀
    let r2 := sliceRadiusSq w
    pullbackDensity (grauertBergmanMetric N n hn) (ambientSaddleFlow N n hn α z) =ᶠ[𝓝 (0 : ℂ)]
      fun T ↦
        (1 + grauertV (‖Zt T‖ ^ 2) / ‖Zt T‖ ^ 2 + ((N : ℝ) + 1) / (r2 - ‖Zt T‖ ^ 2)) *
          ‖deriv Zt T‖ ^ 2 +
        ((grauertU (‖Zt T‖ ^ 2)) ^ 2 - grauertV (‖Zt T‖ ^ 2) / (‖Zt T‖ ^ 2) ^ 2 +
          ((N : ℝ) + 1) / (r2 - ‖Zt T‖ ^ 2) ^ 2) *
          ‖inner ℂ (Zt T) (deriv Zt T)‖ ^ 2 := by
  intro z₀ Zt r2
  let Z := ambientSaddleFlow N n hn α z
  have hz_bm : z ∈ ballMinusSubspace N n hn := ⟨hz.1.1, hz.2⟩
  have hcont : Continuous Z := (differentiable_ambientSaddleFlow N n hn α z).continuous
  have hopen : IsOpen (Z ⁻¹' ballMinusSubspace N n hn) :=
    (isOpen_ballMinusSubspace N n hn).preimage hcont
  have hmem0 : (0 : ℂ) ∈ Z ⁻¹' ballMinusSubspace N n hn := by
    simpa [Z] using hz_bm
  filter_upwards [hopen.mem_nhds hmem0] with T hT
  have hZT_bm : Z T ∈ ballMinusSubspace N n hn := hT
  have hZT_sl : Z T ∈ sliceDw N n w := ambientSaddleFlow_mem_sliceDw hn α hz.1 hZT_bm.1
  have hproj_Z : coordProj N n hn (Z T) = Zt T := coordProj_ambientSaddleFlow N n hn α z T
  have hdZ : deriv Z T = ambientSaddleVectorField N n hn α (Z T) :=
    deriv_ambientSaddleFlow N n hn α z T
  have hdZt : deriv Zt T = saddleVectorField n α (Zt T) := deriv_saddleFlow n α z₀ T
  have hproj_dZ : coordProj N n hn (deriv Z T) = deriv Zt T := by
    rw [hdZ, coordProj_ambientSaddleVectorField, hproj_Z, hdZt]
  have hnorm_dZ : ‖deriv Z T‖ = ‖deriv Zt T‖ := by
    rw [hdZ, norm_ambientSaddleVectorField, hproj_Z, hdZt]
  have hinner_Z : inner ℂ (Z T) (deriv Z T) = inner ℂ (Zt T) (deriv Zt T) := by
    rw [hdZ, inner_ambientSaddleVectorField, hproj_Z, hdZt]
  have hsub_eq : 1 - ‖Z T‖ ^ 2 = r2 - ‖Zt T‖ ^ 2 := by
    rw [one_sub_norm_sq_eq_sliceRadiusSq_sub hwA hZT_sl, hproj_Z]
  have hZT_ne : Zt T ≠ 0 := by rw [← hproj_Z]; exact hZT_bm.2
  have hpow4 : (‖Zt T‖ ^ 2) ^ 2 = ‖Zt T‖ ^ 4 := by ring
  rw [pullbackDensity_def, grauertBergmanMetric_re_self hZT_bm (deriv Z T), hproj_Z, hproj_dZ,
    grauertMetric_re_self hZT_ne (deriv Zt T), bergmanMetric_re_self hZT_bm.1 (deriv Z T),
    hnorm_dZ, hinner_Z, hsub_eq, hpow4]
  ring

private lemma grauertBergmanRadialCoeffs_regular (N : ℕ) {r t : ℝ} (ht0 : 0 < t)
    (htr : t < r ^ 2) :
    let c₁ : ℝ → ℝ := fun s ↦ 1 + grauertV s / s + ((N : ℝ) + 1) / (r ^ 2 - s)
    let c₂ : ℝ → ℝ := fun s ↦
      (grauertU s) ^ 2 - grauertV s / s ^ 2 + ((N : ℝ) + 1) / (r ^ 2 - s) ^ 2
    ContDiffAt ℝ 2 c₁ t ∧ ContDiffAt ℝ 2 c₂ t ∧ deriv c₁ t = c₂ t ∧ 0 < c₁ t := by
  intro c₁ c₂
  obtain ⟨hg₁, hg₂, hgd, hg_pos⟩ := grauertRadialCoeffs_regular ht0
  have hsub_pos : 0 < r ^ 2 - t := sub_pos.mpr htr
  have hsub_ne : r ^ 2 - t ≠ 0 := hsub_pos.ne'
  have hsub_c2 : ContDiffAt ℝ 2 (fun s : ℝ ↦ r ^ 2 - s) t := contDiffAt_const.sub contDiffAt_id
  have hb₁ : ContDiffAt ℝ 2 (fun s : ℝ ↦ ((N : ℝ) + 1) / (r ^ 2 - s)) t :=
    contDiffAt_const.div hsub_c2 hsub_ne
  have hb₂ : ContDiffAt ℝ 2 (fun s : ℝ ↦ ((N : ℝ) + 1) / (r ^ 2 - s) ^ 2) t :=
    contDiffAt_const.div (hsub_c2.pow 2) (pow_ne_zero 2 hsub_ne)
  have hbd : HasDerivAt (fun s : ℝ ↦ ((N : ℝ) + 1) / (r ^ 2 - s))
      (((N : ℝ) + 1) / (r ^ 2 - t) ^ 2) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ r ^ 2 - s) (-1) t := by
      simpa using (hasDerivAt_const t (r ^ 2)).fun_sub (hasDerivAt_id t)
    have h2 := (h1.inv hsub_ne).const_mul ((N : ℝ) + 1)
    refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      simp [div_eq_mul_inv])).congr_deriv ?_
    field_simp [hsub_ne]
  have hg₁_d : HasDerivAt (fun s : ℝ ↦ 1 + grauertV s / s)
      ((grauertU t) ^ 2 - grauertV t / t ^ 2) t := by
    rw [← hgd]
    exact (hg₁.differentiableAt (by norm_num)).hasDerivAt
  refine ⟨hg₁.add hb₁, hg₂.add hb₂, (hg₁_d.fun_add hbd).deriv, ?_⟩
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hfrac : 0 < ((N : ℝ) + 1) / (r ^ 2 - t) := div_pos hN hsub_pos
  dsimp only [c₁]
  linarith

private lemma bergman_curv_profile_algebra {t r u v N1 w6 : ℝ} (ht : t ≠ 0)
    (hsub : r ^ 2 - t ≠ 0)
    (hd1 : (1 + v / t + N1 / (r ^ 2 - t)) ^ 2 * w6 ≠ 0)
    (hd2 : (t + v + N1 * t / (r ^ 2 - t)) ^ 2 ≠ 0) :
    -2 * ((u ^ 2 - v / t ^ 2 + N1 / (r ^ 2 - t) ^ 2) * (2 * w6 + w6) +
        (1 + v / t + N1 / (r ^ 2 - t)) * (w6 / t)) /
        ((1 + v / t + N1 / (r ^ 2 - t)) ^ 2 * w6) =
      -(2 * (3 * t ^ 2 * u ^ 2 - 2 * v + t + N1 * t * (r ^ 2 + 2 * t) / (r ^ 2 - t) ^ 2)) /
        (t + v + N1 * t / (r ^ 2 - t)) ^ 2 := by
  rw [div_eq_div_iff hd1 hd2]
  field_simp [ht, hsub]
  ring

/-- **Equations (3.1)–(3.4) and Curvature Profile Reduction (`main.tex:374–398`)**:
for `2 ≤ n ≤ N`, `α < 0`, `w ∈ A ∩ 𝔹^N`, and `z ∈ orthogSlice N n hn α w`, the leaf Gaussian
curvature `𝒦(z)` equals `bergmanCurvProfile N (√(1 - ‖w‖²)) (‖π(z)‖²)`. -/
theorem bergmanLeafCurvature_eq_bergmanCurvProfile {N n : ℕ} (hn2 : 2 ≤ n) (hn : n ≤ N)
    {α : ℝ} (hα : α < 0) {w z : EuclideanSpace ℂ (Fin N)}
    (hw : w ∈ subspaceA N n hn ∩ unitBall N) (hz : z ∈ orthogSlice N n hn α w) :
    bergmanLeafCurvature N n hn α z =
      bergmanCurvProfile N (Real.sqrt (sliceRadiusSq w)) (‖coordProj N n hn z‖ ^ 2) := by
  have hz_iff := (mem_orthogSlice_iff.mp hz)
  have hz_sl : z ∈ sliceDw N n w \ subspaceA N n hn := ⟨hz_iff.1, hz_iff.2.1⟩
  let z₀ := coordProj N n hn z
  let r := Real.sqrt (sliceRadiusSq w)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (sliceRadiusSq_pos hw.2)
  have hr_sq : r ^ 2 = sliceRadiusSq w := Real.sq_sqrt (sliceRadiusSq_pos hw.2).le
  have ht0 : 0 < ‖z₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz_iff.2.1)
  have htr : ‖z₀‖ ^ 2 < r ^ 2 := by
    rw [hr_sq]
    exact norm_sq_coordProj_lt_sliceRadiusSq hw.1 hz_iff.1
  obtain ⟨hc₁, hc₂, hc₁_d, hc₁_pos⟩ := grauertBergmanRadialCoeffs_regular N ht0 htr
  let Zt := saddleFlow n α z₀
  let W := saddleVectorField n α z₀
  let Y := saddleVectorField n α W
  have hW_ne : W ≠ 0 := mt (saddleVectorField_eq_zero_iff hα.ne z₀).mp hz_iff.2.1
  have hZt0 : Zt 0 = z₀ := saddleFlow_zero n α z₀
  have hdZt0 : deriv Zt 0 = W := by simp [Zt, W]
  have hddZt0 : deriv (deriv Zt) 0 = Y := by
    have hd_eq : deriv Zt = saddleVectorField n α ∘ Zt :=
      funext fun T ↦ deriv_saddleFlow n α z₀ T
    rw [hd_eq]
    have hc := ((saddleVectorField n α).hasFDerivAt (x := Zt 0)).comp_hasDerivAt 0
      (hasDerivAt_saddleFlow n α z₀ 0)
    rw [saddleFlow_zero] at hc
    exact hc.deriv
  have hev := pullbackDensity_grauertBergmanMetric_eventuallyEq hn α hw.1 hz_sl
  dsimp only at hev
  rw [← hr_sq] at hev
  have hcurv := radialPullback_conformalGaussianCurvature isOpen_univ (mem_univ 0)
    (differentiable_saddleFlow n α z₀).differentiableOn hZt0 hdZt0 hddZt0 hz_iff.2.2
    hc₁ hc₂ hc₁_d hc₁_pos.ne' hW_ne hev
  obtain ⟨_, _, _, hinner_W, hwedge_W⟩ := saddleVectorField_orthog_identities hn2 hα hz_iff.2
  change bergmanLeafCurvature N n hn α z = bergmanCurvProfile N r (‖z₀‖ ^ 2)
  rw [bergmanLeafCurvature_def, hcurv]
  have hwedge_div : wedgeNormSq W Y = ‖W‖ ^ 6 / ‖z₀‖ ^ 2 := by
    rw [eq_div_iff ht0.ne', mul_comm, hwedge_W]
  rw [hinner_W, hwedge_div, bergmanCurvProfile_def]
  dsimp only
  have hWn : ‖W‖ ≠ 0 := norm_ne_zero_iff.mpr hW_ne
  have hsub_pos : 0 < r ^ 2 - ‖z₀‖ ^ 2 := sub_pos.mpr htr
  have hsub_ne : r ^ 2 - ‖z₀‖ ^ 2 ≠ 0 := hsub_pos.ne'
  have hv_pos : 0 < grauertV (‖z₀‖ ^ 2) := grauertV_pos ht0
  have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hden_pos : 0 < ‖z₀‖ ^ 2 + grauertV (‖z₀‖ ^ 2) +
      ((N : ℝ) + 1) * ‖z₀‖ ^ 2 / (r ^ 2 - ‖z₀‖ ^ 2) := by positivity
  have hd1_ne : (1 + grauertV (‖z₀‖ ^ 2) / ‖z₀‖ ^ 2 +
      ((N : ℝ) + 1) / (r ^ 2 - ‖z₀‖ ^ 2)) ^ 2 * ‖W‖ ^ 6 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hc₁_pos.ne') (pow_ne_zero 6 hWn)
  have hd2_ne : (‖z₀‖ ^ 2 + grauertV (‖z₀‖ ^ 2) +
      ((N : ℝ) + 1) * ‖z₀‖ ^ 2 / (r ^ 2 - ‖z₀‖ ^ 2)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 hden_pos.ne'
  exact bergman_curv_profile_algebra ht0.ne' hsub_ne hd1_ne hd2_ne

/-- Lower bound `bergmanCurvProfile N r (‖π(z)‖²) ≤ K^+_{g_B}(z)` on all of `D_w \ A` (`2 ≤ n ≤ N`,
`w ∈ A ∩ 𝔹^N`) via block-unitary invariance (`main.tex:175`). -/
theorem bergmanCurvProfile_le_maxHolomorphicSectionalCurvature {N n : ℕ} (hn2 : 2 ≤ n)
    (hn : n ≤ N) {w z : EuclideanSpace ℂ (Fin N)}
    (hw : w ∈ subspaceA N n hn ∩ unitBall N) (hz : z ∈ sliceDw N n w \ subspaceA N n hn) :
    bergmanCurvProfile N (Real.sqrt (sliceRadiusSq w)) (‖coordProj N n hn z‖ ^ 2) ≤
      maxHolomorphicSectionalCurvature (grauertBergmanMetric N n hn) z := by
  have hρ : 0 < ‖coordProj N n hn z‖ := norm_pos_iff.mpr hz.2
  obtain ⟨ζ₀, hζ₀_mem, hζ₀_norm⟩ :=
    exists_mem_orthogLocus_saddleVectorField_of_norm hn2 neg_one_lt_zero hρ
  have hζ₀_r : ‖ζ₀‖ ^ 2 < sliceRadiusSq w := by
    rw [hζ₀_norm]
    exact norm_sq_coordProj_lt_sliceRadiusSq hw.1 hz.1
  let z' := sliceEmbed N n hn w ζ₀
  have hz'_sl : z' ∈ sliceDw N n w \ subspaceA N n hn :=
    sliceEmbed_mem_sliceDw_diff hw.1 hζ₀_mem.1 hζ₀_r
  have hz'_orth : z' ∈ orthogSlice N n hn (-1) w :=
    mem_orthogSlice_iff.mpr ⟨hz'_sl.1, by simpa [z'] using hζ₀_mem⟩
  have hproj_norm : ‖coordProj N n hn z‖ = ‖coordProj N n hn z'‖ := by
    simp [z', hζ₀_norm]
  rw [hproj_norm, ← bergmanLeafCurvature_eq_bergmanCurvProfile hn2 hn neg_one_lt_zero hw hz'_orth,
    maxHolomorphicSectionalCurvature_grauertBergmanMetric_eq_of_slice_norm_eq hn hw hz hz'_sl
      hproj_norm]
  exact bergmanLeafCurvature_le_max hn (by norm_num) ⟨hz'_sl.1.1, hz'_sl.2⟩

/-! ### Non-Vacuity (`NeBot`) Witnesses and Theorem 1.2 -/

/-- For `2 ≤ n ≤ N` and `w ∈ A ∩ 𝔹^N`, `w` is an accumulation point of `D_w \ A`
(`(𝓝[D_w \ A] w).NeBot`). -/
theorem nhdsWithin_sliceDw_diff_neBot {N n : ℕ} (hn2 : 2 ≤ n) (hn : n ≤ N)
    {w : EuclideanSpace ℂ (Fin N)} (hw : w ∈ subspaceA N n hn ∩ unitBall N) :
    (𝓝[sliceDw N n w \ subspaceA N n hn] w).NeBot := by
  rw [mem_closure_iff_nhdsWithin_neBot.symm, Metric.mem_closure_iff]
  intro ε hε
  let r := Real.sqrt (sliceRadiusSq w)
  have hr : 0 < r := Real.sqrt_pos.mpr (sliceRadiusSq_pos hw.2)
  let ρ : ℝ := min (ε / 2) (r / 2)
  have hρ : 0 < ρ := lt_min (half_pos hε) (half_pos hr)
  obtain ⟨ζ, hζ_mem, hζ_norm⟩ :=
    exists_mem_orthogLocus_saddleVectorField_of_norm hn2 neg_one_lt_zero hρ
  have hζ_r : ‖ζ‖ ^ 2 < sliceRadiusSq w := by
    have hlt : ρ < r := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr)
    have hsq : ρ ^ 2 < r ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hρ, abs_of_pos hr]; exact hlt)
    rwa [← hζ_norm, Real.sq_sqrt (sliceRadiusSq_pos hw.2).le] at hsq
  refine ⟨sliceEmbed N n hn w ζ, sliceEmbed_mem_sliceDw_diff hw.1 hζ_mem.1 hζ_r, ?_⟩
  rw [dist_comm, dist_eq_norm, norm_sliceEmbed_sub_self hw.1 ζ, hζ_norm]
  exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)

/-- For `2 ≤ n ≤ N`, `α < 0`, and `w ∈ A ∩ 𝔹^N`, the boundary approach filter
`comap norm (𝓝[<] 1) ⊓ 𝓟 (orthogSlice N n hn α w)` is nontrivial (`NeBot`). -/
theorem comap_norm_orthogSlice_neBot {N n : ℕ} (hn2 : 2 ≤ n) (hn : n ≤ N) {α : ℝ} (hα : α < 0)
    {w : EuclideanSpace ℂ (Fin N)} (hw : w ∈ subspaceA N n hn ∩ unitBall N) :
    (comap norm (𝓝[<] (1 : ℝ)) ⊓ 𝓟 (orthogSlice N n hn α w)).NeBot := by
  rw [Filter.inf_principal_neBot_iff]
  intro U hU
  obtain ⟨V, hV, hsub⟩ := mem_comap.mp hU
  obtain ⟨a, ha1, haV⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hV
  let r := Real.sqrt (sliceRadiusSq w)
  have hr2_pos : 0 < sliceRadiusSq w := sliceRadiusSq_pos hw.2
  have hr : 0 < r := Real.sqrt_pos.mpr hr2_pos
  let t₀ : ℝ := max (r ^ 2 / 2) (max a 0 ^ 2 - ‖w‖ ^ 2 + (1 - max a 0 ^ 2) / 2)
  have ha_lt1 : max a 0 < 1 := max_lt ha1 zero_lt_one
  have ha_sq_lt1 : max a 0 ^ 2 < 1 := by
    have h0 : 0 ≤ max a 0 := le_max_right _ _
    nlinarith
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le (half_pos (sq_pos_of_pos hr)) (le_max_left _ _)
  have ht₀_lt : t₀ < r ^ 2 := by
    have hw_sub : 0 < 1 - ‖w‖ ^ 2 := by rwa [← sliceRadiusSq_def]
    rw [Real.sq_sqrt hr2_pos.le, sliceRadiusSq_def]
    refine max_lt ?_ ?_
    · rw [Real.sq_sqrt hr2_pos.le, sliceRadiusSq_def]
      linarith
    · linarith
  let ρ : ℝ := Real.sqrt t₀
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr ht₀_pos
  obtain ⟨ζ, hζ_mem, hζ_norm⟩ :=
    exists_mem_orthogLocus_saddleVectorField_of_norm hn2 hα hρ_pos
  have hζ_sq : ‖ζ‖ ^ 2 = t₀ := by rw [hζ_norm, Real.sq_sqrt ht₀_pos.le]
  have hζ_lt_r : ‖ζ‖ ^ 2 < sliceRadiusSq w := by
    rwa [hζ_sq, ← Real.sq_sqrt hr2_pos.le]
  let z := sliceEmbed N n hn w ζ
  have hz_sl := sliceEmbed_mem_sliceDw_diff hw.1 hζ_mem.1 hζ_lt_r
  have hz_orth : z ∈ orthogSlice N n hn α w :=
    mem_orthogSlice_iff.mpr ⟨hz_sl.1, by simpa [z] using hζ_mem⟩
  have hz_norm_sq : ‖z‖ ^ 2 = t₀ + ‖w‖ ^ 2 := by
    rw [norm_sq_sliceEmbed hw.1 ζ, hζ_sq]
  have hz_lt1 : ‖z‖ < 1 := hz_sl.1.1
  have hz_gt_a : a < ‖z‖ := by
    have hgt_sq : max a 0 ^ 2 < ‖z‖ ^ 2 := by
      have hge : max a 0 ^ 2 - ‖w‖ ^ 2 + (1 - max a 0 ^ 2) / 2 ≤ t₀ := le_max_right _ _
      linarith [hz_norm_sq, ha_sq_lt1]
    have hgt_max : max a 0 < ‖z‖ := by
      by_contra hle
      push Not at hle
      have h0 : 0 ≤ max a 0 := le_max_right _ _
      nlinarith [norm_nonneg z]
    exact lt_of_le_of_lt (le_max_left a 0) hgt_max
  exact ⟨z, hsub (haV ⟨hz_gt_a, hz_lt1⟩), hz_orth⟩

/-- Positivity of `K^+_{g_B}` in a punctured slice neighborhood of `w` in `D_w \ A` (`2 ≤ n ≤ N`,
`w ∈ A ∩ 𝔹^N`). -/
theorem exists_sliceNeighborhood_maxHolomorphicSectionalCurvature_pos {N n : ℕ} (hn2 : 2 ≤ n)
    (hn : n ≤ N) {w : EuclideanSpace ℂ (Fin N)} (hw : w ∈ subspaceA N n hn ∩ unitBall N) :
    ∃ δ > 0, ∀ z ∈ sliceDw N n w \ subspaceA N n hn, ‖z - w‖ < δ →
      0 < maxHolomorphicSectionalCurvature (grauertBergmanMetric N n hn) z := by
  let r := Real.sqrt (sliceRadiusSq w)
  have hr : 0 < r := Real.sqrt_pos.mpr (sliceRadiusSq_pos hw.2)
  have hev := (tendsto_bergmanCurvProfile_zero N hr).eventually_gt_atTop 0
  obtain ⟨η, hη_pos, hη_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨Real.sqrt η, Real.sqrt_pos.mpr hη_pos, fun z hz hdist ↦ ?_⟩
  have hnorm_eq : ‖z - w‖ = ‖coordProj N n hn z‖ := by
    rw [← sliceEmbed_coordProj_of_mem_sliceDw (hn := hn) hz.1, norm_sliceEmbed_sub_self hw.1,
      coordProj_sliceEmbed]
  rw [hnorm_eq] at hdist
  have ht_pos : 0 < ‖coordProj N n hn z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz.2)
  have ht_lt : ‖coordProj N n hn z‖ ^ 2 < η := by
    have hsq : ‖coordProj N n hn z‖ ^ 2 < (Real.sqrt η) ^ 2 :=
      sq_lt_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_pos (Real.sqrt_pos.mpr hη_pos)]
        exact hdist)
    rwa [Real.sq_sqrt hη_pos.le] at hsq
  exact lt_of_lt_of_le (hη_sub ⟨ht_pos, ht_lt⟩)
    (bergmanCurvProfile_le_maxHolomorphicSectionalCurvature hn2 hn hw hz)

/-- First claim of Theorem 1.2: `K^+_{g_B}(z) → +∞` as `z → w` along `D_w \ A`. -/
theorem tendsto_maxHolomorphicSectionalCurvature_grauertBergmanMetric_sliceDw {N n : ℕ}
    (hn2 : 2 ≤ n) (hn : n ≤ N) {w : EuclideanSpace ℂ (Fin N)}
    (hw : w ∈ subspaceA N n hn ∩ unitBall N) :
    Tendsto (maxHolomorphicSectionalCurvature (grauertBergmanMetric N n hn))
      (𝓝[sliceDw N n w \ subspaceA N n hn] w) atTop := by
  let r := Real.sqrt (sliceRadiusSq w)
  have hr : 0 < r := Real.sqrt_pos.mpr (sliceRadiusSq_pos hw.2)
  have hproj_tend : Tendsto (fun z : EuclideanSpace ℂ (Fin N) ↦ ‖coordProj N n hn z‖ ^ 2)
      (𝓝[sliceDw N n w \ subspaceA N n hn] w) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hw0 : ‖coordProj N n hn w‖ ^ 2 = 0 := by
        rw [hw.1, norm_zero, zero_pow two_ne_zero]
      have hcont : Continuous (fun z : EuclideanSpace ℂ (Fin N) ↦ ‖coordProj N n hn z‖ ^ 2) :=
        (continuous_norm.comp (coordProj N n hn).continuous).pow 2
      simpa [hw0] using (hcont.tendsto w).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact sq_pos_of_pos (norm_pos_iff.mpr hz.2)
  have hprof : Tendsto
      (fun z : EuclideanSpace ℂ (Fin N) ↦ bergmanCurvProfile N r (‖coordProj N n hn z‖ ^ 2))
      (𝓝[sliceDw N n w \ subspaceA N n hn] w) atTop :=
    (tendsto_bergmanCurvProfile_zero N hr).comp hproj_tend
  refine tendsto_atTop_mono' _ ?_ hprof
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact bergmanCurvProfile_le_maxHolomorphicSectionalCurvature hn2 hn hw hz

/-- Second claim of Theorem 1.2 (repaired onto `S_w = S ∩ D_w`):
`𝒦(z) → -6 / (N + 1)` as `‖z‖ → 1⁻` along `orthogSlice N n hn α w`. -/
theorem tendsto_bergmanLeafCurvature_orthogSlice {N n : ℕ} (hn2 : 2 ≤ n) (hn : n ≤ N)
    {α : ℝ} (hα : α < 0) {w : EuclideanSpace ℂ (Fin N)}
    (hw : w ∈ subspaceA N n hn ∩ unitBall N) :
    Tendsto (bergmanLeafCurvature N n hn α)
      (comap norm (𝓝[<] (1 : ℝ)) ⊓ 𝓟 (orthogSlice N n hn α w))
      (𝓝 (-6 / ((N : ℝ) + 1))) := by
  let r := Real.sqrt (sliceRadiusSq w)
  have hr2_pos : 0 < sliceRadiusSq w := sliceRadiusSq_pos hw.2
  have hr : 0 < r := Real.sqrt_pos.mpr hr2_pos
  have hr_sq : r ^ 2 = sliceRadiusSq w := Real.sq_sqrt hr2_pos.le
  have hnorm_sq : Tendsto (fun z : EuclideanSpace ℂ (Fin N) ↦ ‖z‖ ^ 2)
      (comap norm (𝓝[<] (1 : ℝ)) ⊓ 𝓟 (orthogSlice N n hn α w)) (𝓝 (1 : ℝ)) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 ((1 : ℝ) ^ 2)) :=
      ((continuous_pow 2).tendsto 1).mono_left nhdsWithin_le_nhds
    rw [one_pow] at h1
    exact (h1.comp tendsto_comap).mono_left inf_le_left
  have hproj_tend : Tendsto (fun z : EuclideanSpace ℂ (Fin N) ↦ ‖coordProj N n hn z‖ ^ 2)
      (comap norm (𝓝[<] (1 : ℝ)) ⊓ 𝓟 (orthogSlice N n hn α w)) (𝓝[<] (r ^ 2)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hsub : Tendsto (fun z : EuclideanSpace ℂ (Fin N) ↦ ‖z‖ ^ 2 - ‖w‖ ^ 2)
          (comap norm (𝓝[<] (1 : ℝ)) ⊓ 𝓟 (orthogSlice N n hn α w))
          (𝓝 (1 - ‖w‖ ^ 2)) := hnorm_sq.sub tendsto_const_nhds
      rw [← sliceRadiusSq_def, ← hr_sq] at hsub
      refine hsub.congr' ?_
      filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
      have hz_sl := (mem_orthogSlice_iff.mp hz).1
      linarith [norm_sq_eq_coordProj_add_of_mem_sliceDw hw.1 hz_sl]
    · filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
      rw [hr_sq]
      exact norm_sq_coordProj_lt_sliceRadiusSq hw.1 (mem_orthogSlice_iff.mp hz).1
  have hcomp := (tendsto_bergmanCurvProfile_r_sq N hr).comp hproj_tend
  refine hcomp.congr' ?_
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
  exact (bergmanLeafCurvature_eq_bergmanCurvProfile hn2 hn hα hw hz).symm

/-- **Theorem 1.2 (`main.tex:176–178`, with boundary leaf-curvature limit repaired onto `S_w`)**:
for the Grauert–Bergman metric `g_B` on `𝔹^N \ A` (`2 ≤ n ≤ N`), `α < 0`, and `w ∈ A ∩ 𝔹^N`,
`K^+_{g_B}(z) → +∞` as `z → w` along `D_w \ A`, and `𝒦(z) → -6 / (N + 1)` as `‖z‖ → 1⁻` along
`S_w = S ∩ D_w`. -/
theorem theorem1_2_grauertBergmanMetric {N n : ℕ} (hn2 : 2 ≤ n) (hn : n ≤ N)
    {α : ℝ} (hα : α < 0) {w : EuclideanSpace ℂ (Fin N)}
    (hw : w ∈ subspaceA N n hn ∩ unitBall N) :
    Tendsto (maxHolomorphicSectionalCurvature (grauertBergmanMetric N n hn))
      (𝓝[sliceDw N n w \ subspaceA N n hn] w) atTop ∧
    Tendsto (bergmanLeafCurvature N n hn α)
      (comap norm (𝓝[<] (1 : ℝ)) ⊓ 𝓟 (orthogSlice N n hn α w))
      (𝓝 (-6 / ((N : ℝ) + 1))) :=
  ⟨tendsto_maxHolomorphicSectionalCurvature_grauertBergmanMetric_sliceDw hn2 hn hw,
    tendsto_bergmanLeafCurvature_orthogSlice hn2 hn hα hw⟩

/-- Punctured-ball specialization `n = N`, `A = {0}` (`main.tex:420–421`): on `𝔹^N \ {0}`
(`N ≥ 2`), `K^+_{g_B}(z) → +∞` as `z → 0` and `𝒦(z) → -6 / (N + 1)` as `‖z‖ → 1⁻` along
`orthogSlice N N le_rfl α 0`. -/
theorem theorem1_2_puncturedBall {N : ℕ} (hN : 2 ≤ N) {α : ℝ} (hα : α < 0) :
    Tendsto (maxHolomorphicSectionalCurvature (grauertBergmanMetric N N le_rfl))
      (𝓝[ballMinusSubspace N N le_rfl] 0) atTop ∧
    Tendsto (bergmanLeafCurvature N N le_rfl α)
      (comap norm (𝓝[<] (1 : ℝ)) ⊓ 𝓟 (orthogSlice N N le_rfl α 0))
      (𝓝 (-6 / ((N : ℝ) + 1))) := by
  have hw : (0 : EuclideanSpace ℂ (Fin N)) ∈ subspaceA N N le_rfl ∩ unitBall N :=
    ⟨by simp [mem_subspaceA], by simp [mem_unitBall]⟩
  have hsl_eq : sliceDw N N (0 : EuclideanSpace ℂ (Fin N)) \ subspaceA N N le_rfl =
      ballMinusSubspace N N le_rfl := by
    ext z
    simp only [Set.mem_sdiff, mem_sliceDw, mem_ballMinusSubspace, mem_subspaceA,
      and_congr_left_iff]
    intro _
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun j hj ↦ False.elim (by omega)⟩⟩
  simpa [hsl_eq] using theorem1_2_grauertBergmanMetric hN le_rfl hα hw

end

end Papers.arxiv_2007_09491
