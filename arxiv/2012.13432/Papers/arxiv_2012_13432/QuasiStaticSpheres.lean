module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dimitra C. Antonopoulou, Marina Bitsaki, and Georgia Karali, "The multi-dimensional Stochastic
Stefan Financial Model for a portfolio of assets", arXiv:2012.13432 (v1),
https://arxiv.org/abs/2012.13432v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import TauCeti.Analysis.InnerProductSpace.Harmonic.Isometry
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Three-Dimensional Spherical Interfaces and Quasi-Static Stefan Profiles

This module formalizes the three-dimensional spherical moving-boundary geometry and the exact
single-sphere and multi-sphere quasi-static exterior solutions of Dimitra C. Antonopoulou, Marina
Bitsaki, and Georgia Karali, *The multi-dimensional Stochastic Stefan Financial Model for a
portfolio of assets* (`arXiv:2012.13432v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2012_13432.sphereOutwardNormal`: unit outward normal `(x - c) / ‖x - c‖` to a
  sphere in `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2012_13432.solidPhase`, `Papers.arxiv_2012_13432.solidBoundary`: multi-sphere
  solid phase `⋃ i, B(xc_i, R_i)` and sharp interface `⋃ i, ∂B(xc_i, R_i)` in
  `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2012_13432.euclideanHausdorffMeasure_sphere_fin_three`,
  `Papers.arxiv_2012_13432.measureReal_sphere_fin_three`: two-dimensional Hausdorff surface area
  `4πR²` of a sphere in `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2012_13432.quasiStaticExterior`,
  `Papers.arxiv_2012_13432.quasiStaticSingle`,
  `Papers.arxiv_2012_13432.quasiStaticMulti`: exact radial single-sphere and multi-sphere
  quasi-static profiles `v_∞ + (1 - R v_∞) / ‖x - c‖` and
  `v_∞ + ∑_i (1 - R_i v_∞) / ‖x - xc_i‖`.
* `Papers.arxiv_2012_13432.harmonicAt_quasiStaticExterior`,
  `Papers.arxiv_2012_13432.laplacian_quasiStaticExterior_eq_zero`,
  `Papers.arxiv_2012_13432.quasiStaticExterior_of_mem_sphere`,
  `Papers.arxiv_2012_13432.tendsto_quasiStaticExterior_cobounded`,
  `Papers.arxiv_2012_13432.gradient_quasiStaticExterior`,
  `Papers.arxiv_2012_13432.stefan_condition_quasiStaticExterior`: exterior harmonic PDE,
  Gibbs–Thomson boundary condition, far-field limit, spatial gradient, and integrated Stefan
  velocity law `Ṙ = v_∞ / R - 1 / R²`.
* `Papers.arxiv_2012_13432.harmonicAt_quasiStaticMulti`,
  `Papers.arxiv_2012_13432.laplacian_quasiStaticMulti_eq_zero`,
  `Papers.arxiv_2012_13432.tendsto_quasiStaticMulti_cobounded`,
  `Papers.arxiv_2012_13432.abs_quasiStaticMulti_sub_inv_le_of_mem_sphere`: multi-sphere
  harmonicity, far-field limit, and quantitative Gibbs–Thomson error bound for well-separated
  spheres.

## Source correspondence

* Section 2.2 (, lines 555–647): spherical solid phase `solidPhase`, sharp
  spherical interface `solidBoundary`, outward unit normal `sphereOutwardNormal`, and 3D sphere
  surface area `4πR²` (`euclideanHausdorffMeasure_sphere_fin_three`,
  `measureReal_sphere_fin_three`).
* Section 4.2 (, , lines 1498–1580) and Section 4.3
  (, , , , ,
  lines 1748–1825): exact single- and multi-sphere quasi-static profiles, harmonicity, boundary
  values, far-field limits, spatial gradient, integrated Stefan velocity law, and multi-sphere
  Gibbs–Thomson approximation bound.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_13432

open Filter Function InnerProductSpace Laplacian MeasureTheory Measure Metric Module Set
open scoped ENNReal Gradient NNReal RealInnerProductSpace Topology

/-! ### Three-Dimensional Spherical Geometry and Surface Area -/

/-- The unit outward normal `(x - c) / ‖x - c‖` to spheres centered at `c` in `ℝ³`. -/
def sphereOutwardNormal (c x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ‖x - c‖⁻¹ • (x - c)

/-- Unfolding identity for `sphereOutwardNormal`. -/
theorem sphereOutwardNormal_def (c x : EuclideanSpace ℝ (Fin 3)) :
    sphereOutwardNormal c x = ‖x - c‖⁻¹ • (x - c) := (rfl)

@[simp, grind =]
theorem sphereOutwardNormal_self (c : EuclideanSpace ℝ (Fin 3)) :
    sphereOutwardNormal c c = 0 := by simp [sphereOutwardNormal_def]

/-- On `Metric.sphere c R`, the outward normal equals `R⁻¹ • (x - c)`. -/
theorem sphereOutwardNormal_of_mem_sphere {c x : EuclideanSpace ℝ (Fin 3)} {R : ℝ}
    (hx : x ∈ Metric.sphere c R) :
    sphereOutwardNormal c x = R⁻¹ • (x - c) := by
  rw [sphereOutwardNormal_def, mem_sphere_iff_norm.mp hx]

/-- Away from the center `c`, `sphereOutwardNormal c x` is a unit vector. -/
@[simp, grind =]
theorem norm_sphereOutwardNormal {c x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ c) :
    ‖sphereOutwardNormal c x‖ = 1 := by
  have hsub : ‖x - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  rw [sphereOutwardNormal_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hsub]

/-- Along the polar parametrization `u ↦ c + R • u` (`R > 0`, `‖u‖ = 1`), the outward normal
equals `u`. -/
@[simp, grind =]
theorem sphereOutwardNormal_add_smul_of_norm_eq_one (c : EuclideanSpace ℝ (Fin 3)) {R : ℝ}
    (hR : 0 < R) {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    sphereOutwardNormal c (c + R • u) = u := by
  rw [sphereOutwardNormal_def, add_sub_cancel_left, norm_smul, hu,
    mul_one, Real.norm_of_nonneg hR.le, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]

/-- Unit-sphere membership specialization of `sphereOutwardNormal_add_smul_of_norm_eq_one`. -/
theorem sphereOutwardNormal_add_smul (c : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 < R)
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereOutwardNormal c (c + R • u) = u :=
  sphereOutwardNormal_add_smul_of_norm_eq_one c hR (mem_sphere_zero_iff_norm.mp hu)

/-- The multi-sphere solid phase `𝓓 = ⋃ i, B(xc_i, R_i)` in `ℝ³`. -/
def solidPhase {I : ℕ} (xc : Fin I → EuclideanSpace ℝ (Fin 3)) (R : Fin I → ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ i, Metric.ball (xc i) (R i)

/-- Unfolding identity for `solidPhase`. -/
theorem solidPhase_def {I : ℕ} (xc : Fin I → EuclideanSpace ℝ (Fin 3)) (R : Fin I → ℝ) :
    solidPhase xc R = ⋃ i, Metric.ball (xc i) (R i) := (rfl)

@[simp, grind =]
theorem mem_solidPhase_iff {I : ℕ} {xc : Fin I → EuclideanSpace ℝ (Fin 3)} {R : Fin I → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ solidPhase xc R ↔ ∃ i, x ∈ Metric.ball (xc i) (R i) := by
  rw [solidPhase_def, Set.mem_iUnion]

@[simp, grind =]
theorem solidPhase_zero (xc : Fin 0 → EuclideanSpace ℝ (Fin 3)) (R : Fin 0 → ℝ) :
    solidPhase xc R = ∅ := by simp [solidPhase_def]

/-- Each constituent open ball lies inside `solidPhase`. -/
theorem ball_subset_solidPhase {I : ℕ} (xc : Fin I → EuclideanSpace ℝ (Fin 3)) (R : Fin I → ℝ)
    (i : Fin I) : Metric.ball (xc i) (R i) ⊆ solidPhase xc R := by
  rw [solidPhase_def]
  exact Set.subset_iUnion (fun j ↦ Metric.ball (xc j) (R j)) i

/-- The solid phase `solidPhase xc R` is an open subset of `ℝ³`. -/
theorem isOpen_solidPhase {I : ℕ} (xc : Fin I → EuclideanSpace ℝ (Fin 3)) (R : Fin I → ℝ) :
    IsOpen (solidPhase xc R) := by
  rw [solidPhase_def]
  exact isOpen_iUnion fun _ ↦ Metric.isOpen_ball

/-- The multi-sphere sharp phase-transition boundary `Γ = ⋃ i, ∂B(xc_i, R_i)` in `ℝ³`. -/
def solidBoundary {I : ℕ} (xc : Fin I → EuclideanSpace ℝ (Fin 3)) (R : Fin I → ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ i, Metric.sphere (xc i) (R i)

/-- Unfolding identity for `solidBoundary`. -/
theorem solidBoundary_def {I : ℕ} (xc : Fin I → EuclideanSpace ℝ (Fin 3)) (R : Fin I → ℝ) :
    solidBoundary xc R = ⋃ i, Metric.sphere (xc i) (R i) := (rfl)

@[simp, grind =]
theorem mem_solidBoundary_iff {I : ℕ} {xc : Fin I → EuclideanSpace ℝ (Fin 3)} {R : Fin I → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ solidBoundary xc R ↔ ∃ i, x ∈ Metric.sphere (xc i) (R i) := by
  rw [solidBoundary_def, Set.mem_iUnion]

@[simp, grind =]
theorem solidBoundary_zero (xc : Fin 0 → EuclideanSpace ℝ (Fin 3)) (R : Fin 0 → ℝ) :
    solidBoundary xc R = ∅ := by simp [solidBoundary_def]

/-- Each constituent sphere lies inside `solidBoundary`. -/
theorem sphere_subset_solidBoundary {I : ℕ} (xc : Fin I → EuclideanSpace ℝ (Fin 3))
    (R : Fin I → ℝ) (i : Fin I) : Metric.sphere (xc i) (R i) ⊆ solidBoundary xc R := by
  rw [solidBoundary_def]
  exact Set.subset_iUnion (fun j ↦ Metric.sphere (xc j) (R j)) i

/-- The finite union of spherical interfaces `solidBoundary xc R` is compact in `ℝ³`. -/
theorem isCompact_solidBoundary {I : ℕ} (xc : Fin I → EuclideanSpace ℝ (Fin 3)) (R : Fin I → ℝ) :
    IsCompact (solidBoundary xc R) := by
  rw [solidBoundary_def]
  exact isCompact_iUnion fun i ↦ isCompact_sphere (xc i) (R i)

/-- The finite union of spherical interfaces `solidBoundary xc R` is closed in `ℝ³`. -/
theorem isClosed_solidBoundary {I : ℕ} (xc : Fin I → EuclideanSpace ℝ (Fin 3)) (R : Fin I → ℝ) :
    IsClosed (solidBoundary xc R) :=
  (isCompact_solidBoundary xc R).isClosed

/-- A sphere of positive radius `R` in `EuclideanSpace ℝ (Fin 3)` has two-dimensional Hausdorff
measure `ENNReal.ofReal (4 * π * R ^ 2)`. -/
theorem euclideanHausdorffMeasure_sphere_fin_three (c : EuclideanSpace ℝ (Fin 3)) {R : ℝ}
    (hR : 0 < R) :
    (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))) (Metric.sphere c R) =
      ENNReal.ofReal (4 * Real.pi * R ^ 2) := by
  have h := TauCeti.euclideanHausdorffMeasure_sphere c hR
  rw [finrank_euclideanSpace_fin, show 3 - 1 = 2 from rfl,
    EuclideanSpace.volume_ball_fin_three] at h
  rw [h, ENNReal.ofReal_one, one_pow, one_mul, ← ENNReal.ofReal_pow hR.le,
    show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by simp,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- A sphere of positive radius `R` in `EuclideanSpace ℝ (Fin 3)` has real-valued two-dimensional
Hausdorff surface area `4 * π * R ^ 2`. -/
theorem measureReal_sphere_fin_three (c : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 < R) :
    (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))).real (Metric.sphere c R) =
      4 * Real.pi * R ^ 2 := by
  rw [Measure.real, euclideanHausdorffMeasure_sphere_fin_three c hR,
    ENNReal.toReal_ofReal (by positivity)]

/-! ### Exact Single-Sphere and Multi-Sphere Quasi-Static Solutions -/

/-- Exact radial exterior profile `v(x) = v_∞ + (1 - R v_∞) / ‖x - c‖` for the single-sphere
quasi-static Stefan problem in `ℝ³`. -/
def quasiStaticExterior (c : EuclideanSpace ℝ (Fin 3)) (R vInf : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  vInf + (1 - R * vInf) / ‖x - c‖

/-- Unfolding identity for `quasiStaticExterior`. -/
theorem quasiStaticExterior_def (c : EuclideanSpace ℝ (Fin 3)) (R vInf : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    quasiStaticExterior c R vInf x = vInf + (1 - R * vInf) / ‖x - c‖ := (rfl)

@[simp, grind =]
theorem quasiStaticExterior_self (c : EuclideanSpace ℝ (Fin 3)) (R vInf : ℝ) :
    quasiStaticExterior c R vInf c = vInf := by simp [quasiStaticExterior_def]

/-- Piecewise single-sphere quasi-static solution vanishing on the open solid ball `B(c, R)` and
equal to `quasiStaticExterior c R vInf` outside `B(c, R)`. -/
def quasiStaticSingle (c : EuclideanSpace ℝ (Fin 3)) (R vInf : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ := by
  classical
  exact if x ∈ Metric.ball c R then 0 else quasiStaticExterior c R vInf x

/-- Unfolding identity for `quasiStaticSingle`. -/
theorem quasiStaticSingle_def (c : EuclideanSpace ℝ (Fin 3)) (R vInf : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    quasiStaticSingle c R vInf x =
      if dist x c < R then 0 else quasiStaticExterior c R vInf x := by
  classical
  change (if x ∈ Metric.ball c R then 0 else quasiStaticExterior c R vInf x) = _
  simp [Metric.mem_ball]

/-- Inside the open solid ball `Metric.ball c R`, `quasiStaticSingle` vanishes identically. -/
@[simp, grind =]
theorem quasiStaticSingle_eq_zero_of_mem_ball {c x : EuclideanSpace ℝ (Fin 3)} {R : ℝ} (vInf : ℝ)
    (hx : x ∈ Metric.ball c R) : quasiStaticSingle c R vInf x = 0 := by
  rw [quasiStaticSingle_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (Metric.mem_ball.mp hx) h

/-- Outside the open solid ball `Metric.ball c R`, `quasiStaticSingle` agrees with
`quasiStaticExterior`. -/
@[simp, grind =]
theorem quasiStaticSingle_eq_of_notMem_ball {c x : EuclideanSpace ℝ (Fin 3)} {R : ℝ} (vInf : ℝ)
    (hx : x ∉ Metric.ball c R) :
    quasiStaticSingle c R vInf x = quasiStaticExterior c R vInf x := by
  rw [quasiStaticSingle_def]
  rw [Metric.mem_ball] at hx
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- Multi-sphere quasi-static superposition `v_∞ + ∑ i, (1 - R_i v_∞) / ‖x - xc_i‖` in `ℝ³`. -/
def quasiStaticMulti {I : ℕ} (xc : Fin I → EuclideanSpace ℝ (Fin 3)) (R : Fin I → ℝ)
    (vInf : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  vInf + ∑ i, (1 - R i * vInf) / ‖x - xc i‖

/-- Unfolding identity for `quasiStaticMulti`. -/
theorem quasiStaticMulti_def {I : ℕ} (xc : Fin I → EuclideanSpace ℝ (Fin 3)) (R : Fin I → ℝ)
    (vInf : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    quasiStaticMulti xc R vInf x = vInf + ∑ i, (1 - R i * vInf) / ‖x - xc i‖ := (rfl)

@[simp, grind =]
theorem quasiStaticMulti_zero (xc : Fin 0 → EuclideanSpace ℝ (Fin 3)) (R : Fin 0 → ℝ)
    (vInf : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    quasiStaticMulti xc R vInf x = vInf := by simp [quasiStaticMulti_def]

/-- For a single sphere (`I = 1`), `quasiStaticMulti` reduces to `quasiStaticExterior`. -/
theorem quasiStaticMulti_one (xc : Fin 1 → EuclideanSpace ℝ (Fin 3)) (R : Fin 1 → ℝ)
    (vInf : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    quasiStaticMulti xc R vInf x = quasiStaticExterior (xc 0) (R 0) vInf x := by
  simp [quasiStaticMulti_def, quasiStaticExterior_def]

private lemma contDiffAt_inv_norm_sub {n : WithTop ℕ∞} (c : EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ c) :
    ContDiffAt ℝ n (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y - c‖⁻¹) x := by
  have hsub : x - c ≠ 0 := sub_ne_zero.mpr hx
  exact ((contDiffAt_id.sub contDiffAt_const).norm ℝ hsub).inv (norm_ne_zero_iff.mpr hsub)

private lemma harmonicAt_inv_norm_sub (c : EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ c) :
    HarmonicAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y - c‖⁻¹) x := by
  have h0 := TauCeti.harmonicAt_norm_rpow_two_sub_finrank
    (E := EuclideanSpace ℝ (Fin 3)) (sub_ne_zero.mpr hx)
  rw [finrank_euclideanSpace_fin, show (fun y : EuclideanSpace ℝ (Fin 3) ↦
      ‖y‖ ^ (2 - ((3 : ℕ) : ℝ))) = fun y ↦ ‖y‖⁻¹ by funext y; norm_num [Real.rpow_neg_one]] at h0
  have htr : HarmonicAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y + -c‖⁻¹) x :=
    TauCeti.harmonicAt_comp_add_right_iff.mpr (by simpa [sub_eq_add_neg] using h0)
  simpa [sub_eq_add_neg] using htr

/-- Away from the sphere center `c`, `quasiStaticExterior c R vInf` is `C^n` smooth. -/
theorem contDiffAt_quasiStaticExterior {n : WithTop ℕ∞} (c : EuclideanSpace ℝ (Fin 3))
    (R vInf : ℝ) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ c) :
    ContDiffAt ℝ n (quasiStaticExterior c R vInf) x := by
  rw [show quasiStaticExterior c R vInf = fun y ↦ vInf + (1 - R * vInf) * ‖y - c‖⁻¹ by
    funext y; rw [quasiStaticExterior_def, div_eq_mul_inv]]
  exact contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_inv_norm_sub c hx))

/-- Away from the sphere center `c`, `quasiStaticExterior c R vInf` is harmonic in `ℝ³`. -/
theorem harmonicAt_quasiStaticExterior (c : EuclideanSpace ℝ (Fin 3)) (R vInf : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ c) :
    HarmonicAt (quasiStaticExterior c R vInf) x := by
  rw [show quasiStaticExterior c R vInf = (fun _ ↦ vInf) + (1 - R * vInf) • fun y ↦ ‖y - c‖⁻¹ by
    funext y; simp [quasiStaticExterior_def, div_eq_mul_inv]]
  exact (harmonicAt_const vInf).add ((harmonicAt_inv_norm_sub c hx).const_smul)

/-- On the punctured space `{c}ᶜ`, `quasiStaticExterior c R vInf` is harmonic. -/
theorem harmonicOnNhd_quasiStaticExterior (c : EuclideanSpace ℝ (Fin 3)) (R vInf : ℝ) :
    HarmonicOnNhd (quasiStaticExterior c R vInf) ({c}ᶜ) :=
  fun _ hx ↦ harmonicAt_quasiStaticExterior c R vInf hx

/-- Away from the sphere center `c`, the Laplacian of `quasiStaticExterior c R vInf` vanishes. -/
theorem laplacian_quasiStaticExterior_eq_zero (c : EuclideanSpace ℝ (Fin 3)) (R vInf : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ c) :
    Δ (quasiStaticExterior c R vInf) x = 0 :=
  (harmonicAt_quasiStaticExterior c R vInf hx).2.self_of_nhds

/-- Strictly outside the closed solid ball (`x ∉ Metric.closedBall c R`, with `0 ≤ R`), the
piecewise field `quasiStaticSingle c R vInf` is harmonic. -/
theorem harmonicAt_quasiStaticSingle_of_notMem_closedBall {c x : EuclideanSpace ℝ (Fin 3)}
    {R : ℝ} (vInf : ℝ) (hR : 0 ≤ R) (hx : x ∉ Metric.closedBall c R) :
    HarmonicAt (quasiStaticSingle c R vInf) x := by
  have hxc : x ≠ c := fun h ↦ hx (h ▸ mem_closedBall_self hR)
  have heq : quasiStaticSingle c R vInf =ᶠ[𝓝 x] quasiStaticExterior c R vInf := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
    exact quasiStaticSingle_eq_of_notMem_ball vInf fun hb ↦ hy (ball_subset_closedBall hb)
  exact (harmonicAt_congr_nhds heq).mpr (harmonicAt_quasiStaticExterior c R vInf hxc)

/-- On `Metric.sphere c R` (`R > 0`), `quasiStaticExterior c R vInf` satisfies the Gibbs–Thomson
boundary condition `v = 1 / R`. -/
theorem quasiStaticExterior_of_mem_sphere {c x : EuclideanSpace ℝ (Fin 3)} {R : ℝ} (vInf : ℝ)
    (hx : x ∈ Metric.sphere c R) (hR : 0 < R) :
    quasiStaticExterior c R vInf x = 1 / R := by
  rw [quasiStaticExterior_def, mem_sphere_iff_norm.mp hx]
  have hR' : R ≠ 0 := hR.ne'
  field_simp; ring

/-- On `Metric.sphere c R` (`R > 0`), the piecewise single-sphere solution `quasiStaticSingle`
satisfies the Gibbs–Thomson boundary condition `v = 1 / R`. -/
theorem quasiStaticSingle_of_mem_sphere {c x : EuclideanSpace ℝ (Fin 3)} {R : ℝ} (vInf : ℝ)
    (hx : x ∈ Metric.sphere c R) (hR : 0 < R) :
    quasiStaticSingle c R vInf x = 1 / R := by
  have hnotball : x ∉ Metric.ball c R := by rw [mem_ball, mem_sphere.mp hx]; exact lt_irrefl R
  rw [quasiStaticSingle_eq_of_notMem_ball vInf hnotball]
  exact quasiStaticExterior_of_mem_sphere vInf hx hR

private lemma tendsto_inv_norm_sub_cobounded (c : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x - c‖⁻¹)
      (Bornology.cobounded (EuclideanSpace ℝ (Fin 3))) (𝓝 0) := by
  refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun x ↦ norm_sub_norm_le x c) ?_)
  simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right _ (-‖c‖) tendsto_norm_cobounded_atTop

/-- As `‖x‖ → ∞`, `quasiStaticExterior c R vInf x` converges to the far-field value `vInf`. -/
theorem tendsto_quasiStaticExterior_cobounded (c : EuclideanSpace ℝ (Fin 3)) (R vInf : ℝ) :
    Tendsto (quasiStaticExterior c R vInf)
      (Bornology.cobounded (EuclideanSpace ℝ (Fin 3))) (𝓝 vInf) := by
  rw [funext (quasiStaticExterior_def c R vInf)]
  have h0 : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ (1 - R * vInf) / ‖x - c‖)
      (Bornology.cobounded (EuclideanSpace ℝ (Fin 3))) (𝓝 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (tendsto_inv_norm_sub_cobounded c)
  simpa using tendsto_const_nhds.add h0

/-- Away from `c`, `quasiStaticExterior c R vInf` has spatial gradient
`-((1 - R * vInf) / ‖x - c‖ ^ 3) • (x - c)`. -/
theorem hasGradientAt_quasiStaticExterior (c : EuclideanSpace ℝ (Fin 3)) (R vInf : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ c) :
    HasGradientAt (quasiStaticExterior c R vInf)
      (-((1 - R * vInf) / ‖x - c‖ ^ 3) • (x - c)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hsub : x - c ≠ 0 := sub_ne_zero.mpr hx
  have hnorm : 0 < ‖x - c‖ := norm_pos_iff.mpr hsub
  have hd_rpow : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y - c‖ ^ (-1 : ℝ))
      (((-1 : ℝ) * ‖x - c‖ ^ ((-1 : ℝ) - 2)) • innerSL ℝ (x - c)) x := by
    simpa [Function.comp_def] using
      (TauCeti.hasFDerivAt_norm_rpow_of_ne (-1) hsub).comp x ((hasFDerivAt_id x).sub_const c)
  have hd := (hd_rpow.const_mul (1 - R * vInf)).const_add vInf
  rw [show (fun y : EuclideanSpace ℝ (Fin 3) ↦ vInf + (1 - R * vInf) * ‖y - c‖ ^ (-1 : ℝ)) =
      quasiStaticExterior c R vInf by
    funext y; rw [quasiStaticExterior_def, Real.rpow_neg_one, div_eq_mul_inv]] at hd
  refine hd.congr_fderiv ?_
  have hpow3 : ‖x - c‖ ^ ((-1 : ℝ) - 2) = (‖x - c‖ ^ 3)⁻¹ := by
    rw [show (-1 : ℝ) - 2 = -(3 : ℕ) by norm_num, Real.rpow_neg hnorm.le, Real.rpow_natCast]
  ext w
  simp only [_root_.smul_apply, innerSL_apply_apply, toDual_apply_apply, inner_smul_left,
    RCLike.conj_to_real, smul_eq_mul, hpow3]
  ring

/-- Spatial gradient formula for `quasiStaticExterior` at `x ≠ c`. -/
theorem gradient_quasiStaticExterior (c : EuclideanSpace ℝ (Fin 3)) (R vInf : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ c) :
    ∇ (quasiStaticExterior c R vInf) x = -((1 - R * vInf) / ‖x - c‖ ^ 3) • (x - c) :=
  (hasGradientAt_quasiStaticExterior c R vInf hx).gradient

/-- On `Metric.sphere c R` (`R > 0`), the outward normal derivative `⟪∇ v(x), η(x)⟫` of
`quasiStaticExterior c R vInf` equals the constant radial velocity `vInf / R - 1 / R ^ 2`. -/
theorem inner_gradient_quasiStaticExterior_sphereOutwardNormal
    {c x : EuclideanSpace ℝ (Fin 3)} {R : ℝ} (vInf : ℝ)
    (hx : x ∈ Metric.sphere c R) (hR : 0 < R) :
    ⟪∇ (quasiStaticExterior c R vInf) x, sphereOutwardNormal c x⟫_ℝ =
      vInf / R - 1 / R ^ 2 := by
  have hnorm : ‖x - c‖ = R := mem_sphere_iff_norm.mp hx
  have hxc : x ≠ c := by rintro rfl; rw [sub_self, norm_zero] at hnorm; linarith
  rw [gradient_quasiStaticExterior c R vInf hxc, sphereOutwardNormal_of_mem_sphere hx, hnorm,
    inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, hnorm, RCLike.conj_to_real]
  have hR' : R ≠ 0 := hR.ne'
  field_simp; ring

/-- **Integrated Stefan boundary condition** for the single-sphere quasi-static solution:
averaging `⟪∇ v, η⟫` against two-dimensional Hausdorff measure `μHE[2]` over `Metric.sphere c R`
(`R > 0`) yields `vInf / R - 1 / R ^ 2`. -/
theorem stefan_condition_quasiStaticExterior (c : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (vInf : ℝ)
    (hR : 0 < R) :
    (1 / (4 * Real.pi * R ^ 2)) *
        ∫ x in Metric.sphere c R,
          ⟪∇ (quasiStaticExterior c R vInf) x, sphereOutwardNormal c x⟫_ℝ ∂μHE[2] =
      vInf / R - 1 / R ^ 2 := by
  rw [setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦
      inner_gradient_quasiStaticExterior_sphereOutwardNormal vInf hx hR,
    setIntegral_const, measureReal_sphere_fin_three c hR, smul_eq_mul]
  have harea : 4 * Real.pi * R ^ 2 ≠ 0 := by positivity
  field_simp

/-- Away from all sphere centers `xc i`, `quasiStaticMulti xc R vInf` is `C^n` smooth. -/
theorem contDiffAt_quasiStaticMulti {n : WithTop ℕ∞} {I : ℕ}
    (xc : Fin I → EuclideanSpace ℝ (Fin 3)) (R : Fin I → ℝ) (vInf : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ∀ i, x ≠ xc i) :
    ContDiffAt ℝ n (quasiStaticMulti xc R vInf) x := by
  rw [show quasiStaticMulti xc R vInf = fun y ↦ vInf + ∑ i, (1 - R i * vInf) * ‖y - xc i‖⁻¹ by
    funext y; simp [quasiStaticMulti_def, div_eq_mul_inv]]
  exact contDiffAt_const.add
    (ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (contDiffAt_inv_norm_sub (xc i) (hx i)))

/-- Away from all sphere centers `xc i`, `quasiStaticMulti xc R vInf` is harmonic in `ℝ³`. -/
theorem harmonicAt_quasiStaticMulti {I : ℕ} (xc : Fin I → EuclideanSpace ℝ (Fin 3))
    (R : Fin I → ℝ) (vInf : ℝ) {x : EuclideanSpace ℝ (Fin 3)} (hx : ∀ i, x ≠ xc i) :
    HarmonicAt (quasiStaticMulti xc R vInf) x := by
  refine (harmonicAt_const vInf).add (HarmonicAt.sum fun i _ ↦ ?_)
  rw [show (fun y : EuclideanSpace ℝ (Fin 3) ↦ (1 - R i * vInf) / ‖y - xc i‖) =
      (1 - R i * vInf) • fun y ↦ ‖y - xc i‖⁻¹ by funext y; simp [div_eq_mul_inv]]
  exact (harmonicAt_inv_norm_sub (xc i) (hx i)).const_smul

/-- Away from all sphere centers `xc i`, the Laplacian of `quasiStaticMulti xc R vInf` vanishes. -/
theorem laplacian_quasiStaticMulti_eq_zero {I : ℕ} (xc : Fin I → EuclideanSpace ℝ (Fin 3))
    (R : Fin I → ℝ) (vInf : ℝ) {x : EuclideanSpace ℝ (Fin 3)} (hx : ∀ i, x ≠ xc i) :
    Δ (quasiStaticMulti xc R vInf) x = 0 :=
  (harmonicAt_quasiStaticMulti xc R vInf hx).2.self_of_nhds

/-- As `‖x‖ → ∞`, `quasiStaticMulti xc R vInf x` converges to the far-field value `vInf`. -/
theorem tendsto_quasiStaticMulti_cobounded {I : ℕ} (xc : Fin I → EuclideanSpace ℝ (Fin 3))
    (R : Fin I → ℝ) (vInf : ℝ) :
    Tendsto (quasiStaticMulti xc R vInf)
      (Bornology.cobounded (EuclideanSpace ℝ (Fin 3))) (𝓝 vInf) := by
  rw [funext (quasiStaticMulti_def xc R vInf)]
  have hsum : ∀ s : Finset (Fin I), Tendsto
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ ∑ i ∈ s, (1 - R i * vInf) / ‖x - xc i‖)
      (Bornology.cobounded (EuclideanSpace ℝ (Fin 3))) (𝓝 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      have hi0 : Tendsto (fun x : EuclideanSpace ℝ (Fin 3) ↦ (1 - R i * vInf) / ‖x - xc i‖)
          (Bornology.cobounded (EuclideanSpace ℝ (Fin 3))) (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          tendsto_const_nhds.mul (tendsto_inv_norm_sub_cobounded (xc i))
      simpa using hi0.add ih
  simpa using tendsto_const_nhds.add (hsum Finset.univ)

/-- **Quantitative Gibbs–Thomson approximation on well-separated spheres**: if every center
`xc j` (`j ≠ i`) lies at distance at least `D + R i` (`D > 0`, `R i > 0`) from `xc i`, then on
`Metric.sphere (xc i) (R i)` the multi-sphere profile `quasiStaticMulti xc R vInf` deviates from
`1 / R i` by at most `(∑ j ≠ i, |1 - R j * vInf|) / D`. -/
theorem abs_quasiStaticMulti_sub_inv_le_of_mem_sphere {I : ℕ}
    (xc : Fin I → EuclideanSpace ℝ (Fin 3)) (R : Fin I → ℝ) (vInf : ℝ) {i : Fin I} {D : ℝ}
    (hRi : 0 < R i) (hD : 0 < D) (hsep : ∀ j, j ≠ i → D + R i ≤ dist (xc i) (xc j))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Metric.sphere (xc i) (R i)) :
    |quasiStaticMulti xc R vInf x - 1 / R i| ≤
      (∑ j ∈ Finset.univ.erase i, |1 - R j * vInf|) / D := by
  have hsplit := (Finset.add_sum_erase Finset.univ
    (fun j ↦ (1 - R j * vInf) / ‖x - xc j‖) (Finset.mem_univ i)).symm
  have hdiff : quasiStaticMulti xc R vInf x - 1 / R i =
      ∑ j ∈ Finset.univ.erase i, (1 - R j * vInf) / ‖x - xc j‖ := by
    rw [quasiStaticMulti_def, hsplit, ← add_assoc, ← quasiStaticExterior_def,
      quasiStaticExterior_of_mem_sphere vInf hx hRi, add_sub_cancel_left]
  rw [hdiff, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hdist_i : dist (xc i) x = R i := by rw [dist_comm, mem_sphere.mp hx]
  have hnorm_ge : D ≤ ‖x - xc j‖ := by
    rw [← dist_eq_norm]
    linarith [hsep j (Finset.ne_of_mem_erase hj), hdist_i, dist_triangle (xc i) x (xc j)]
  rw [abs_div, abs_of_pos (lt_of_lt_of_le hD hnorm_ge)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hD hnorm_ge

end Papers.arxiv_2012_13432

end
