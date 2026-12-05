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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2007_09491.Curvature
public import Papers.arxiv_2007_09491.GrauertFunctions
public import TauCeti.Analysis.Complex.LeviForm

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Grauert, Bergman, and Grauert–Bergman Kähler Metrics

This module establishes the general radial Levi form formula on complex inner product spaces,
constructs the Grauert pseudometric `g̃` and Grauert metric `g` on `(ℂⁿ)*`, the Bergman metric
`g̃_B` on `𝔹^N`, and the Grauert–Bergman metric `g_B = π^* g + g̃_B` on `𝔹^N \ A`, verifies that
each is a Kähler potential metric on its domain, and proves unitary invariance of `g` and
block-unitary invariance of `g_B` along coordinate slices `D_w`.

All results are proved under standard Lean axioms.
-/

open Filter Function Set
open scoped Topology ComplexConjugate

namespace Papers.arxiv_2007_09491

@[expose] public section

/-! ### General Radial Levi Form Formula -/

section RadialLeviForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma fderiv_norm_sq_apply_eq (z u : E) :
    fderiv ℝ (fun w : E ↦ ‖w‖ ^ 2) z u = 2 * (inner ℂ z u).re := by
  have h1 : fderiv ℝ (fun w : E ↦ inner ℂ w w) z u = inner ℂ z u + inner ℂ u z := by
    simpa using fderiv_inner_apply ℂ (differentiableAt_id (x := z)) differentiableAt_id u
  have hfn : (fun w : E ↦ ‖w‖ ^ 2) = fun w ↦ (inner ℂ w w).re := funext fun w ↦ by
    rw [inner_self_eq_norm_sq_to_K, sq, sq, Complex.mul_re]
    simp
  have hdiff : DifferentiableAt ℝ (fun w : E ↦ inner ℂ w w) z :=
    differentiableAt_id.inner ℂ differentiableAt_id
  have hcomp := Complex.reCLM.hasFDerivAt.comp z hdiff.hasFDerivAt
  have hfd : fderiv ℝ (fun w : E ↦ ‖w‖ ^ 2) z u =
      (fderiv ℝ (fun w : E ↦ inner ℂ w w) z u).re := by
    rw [hfn]
    exact congr($(hcomp.fderiv) u)
  rw [hfd, h1, Complex.add_re, ← inner_conj_symm z u, Complex.conj_re]
  ring

private lemma extendRCLike_fderiv_norm_sq (z u : E) :
    StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (fun w : E ↦ ‖w‖ ^ 2) z) u = 2 * inner ℂ z u := by
  apply Complex.ext <;>
    simp [StrongDual.extendRCLike_apply, fderiv_norm_sq_apply_eq, inner_smul_right]

/-- General Levi form formula for a radial function `w ↦ F (‖w‖²)` on a complex inner product
space `E`. -/
theorem leviForm_radial_apply {F : ℝ → ℝ} {z : E} (hF : ContDiffAt ℝ 2 F (‖z‖ ^ 2)) (u v : E) :
    TauCeti.leviForm (fun w : E ↦ F (‖w‖ ^ 2)) z u v =
      ((deriv F (‖z‖ ^ 2) : ℝ) : ℂ) * inner ℂ u v +
        ((deriv (deriv F) (‖z‖ ^ 2) : ℝ) : ℂ) * (inner ℂ u z * inner ℂ z v) := by
  have hq : ContDiffAt ℝ 2 (fun w : E ↦ ‖w‖ ^ 2) z := (contDiff_norm_sq ℂ).contDiffAt
  have hlev := TauCeti.leviForm_scalar_comp_apply (f := fun w : E ↦ ‖w‖ ^ 2) hF hq u v
  change TauCeti.leviForm (F ∘ fun w : E ↦ ‖w‖ ^ 2) z u v = _
  rw [hlev, Complex.leviForm_norm_sq z, innerₛₗ_apply_apply, iteratedDeriv_succ,
    iteratedDeriv_one, extendRCLike_fderiv_norm_sq, extendRCLike_fderiv_norm_sq]
  simp only [map_mul, map_ofNat, inner_conj_symm]
  ring

/-- Real part of the diagonal Levi form of a radial function `w ↦ F (‖w‖²)` at `z` along `X`. -/
theorem re_leviForm_radial_self {F : ℝ → ℝ} {z : E} (hF : ContDiffAt ℝ 2 F (‖z‖ ^ 2)) (X : E) :
    (TauCeti.leviForm (fun w : E ↦ F (‖w‖ ^ 2)) z X X).re =
      deriv F (‖z‖ ^ 2) * ‖X‖ ^ 2 + deriv (deriv F) (‖z‖ ^ 2) * ‖inner ℂ z X‖ ^ 2 := by
  have hX : (inner ℂ X X).re = ‖X‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, sq, Complex.mul_re]
    simp [sq]
  rw [leviForm_radial_apply hF X X, Complex.add_re, Complex.re_ofReal_mul, hX,
    ← inner_conj_symm z X, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.re_ofReal_mul, Complex.ofReal_re, Complex.norm_conj]

end RadialLeviForm

/-! ### Domains, Projections, and Coordinate Slices -/

/-- The punctured complex space `(ℂⁿ)* = ℂⁿ \ {0}`. -/
def puncturedSpace (n : ℕ) : Set (EuclideanSpace ℂ (Fin n)) :=
  {z | z ≠ 0}

/-- Definitional expansion of `puncturedSpace`. -/
theorem puncturedSpace_def (n : ℕ) :
    puncturedSpace n = {z : EuclideanSpace ℂ (Fin n) | z ≠ 0} := by
  rfl

/-- Membership characterization for `puncturedSpace`. -/
@[simp] theorem mem_puncturedSpace {n : ℕ} {z : EuclideanSpace ℂ (Fin n)} :
    z ∈ puncturedSpace n ↔ z ≠ 0 :=
  Iff.rfl

/-- `puncturedSpace n` is open in `ℂⁿ`. -/
theorem isOpen_puncturedSpace (n : ℕ) : IsOpen (puncturedSpace n) :=
  isOpen_ne

/-- The open unit ball `𝔹^N = {z ∈ ℂ^N | ‖z‖ < 1}`. -/
def unitBall (N : ℕ) : Set (EuclideanSpace ℂ (Fin N)) :=
  {z | ‖z‖ < 1}

/-- Definitional expansion of `unitBall`. -/
theorem unitBall_def (N : ℕ) :
    unitBall N = {z : EuclideanSpace ℂ (Fin N) | ‖z‖ < 1} := by
  rfl

/-- Membership characterization for `unitBall`. -/
@[simp] theorem mem_unitBall {N : ℕ} {z : EuclideanSpace ℂ (Fin N)} :
    z ∈ unitBall N ↔ ‖z‖ < 1 :=
  Iff.rfl

/-- `unitBall N` is open in `ℂ^N`. -/
theorem isOpen_unitBall (N : ℕ) : IsOpen (unitBall N) :=
  isOpen_lt continuous_norm continuous_const

private lemma norm_sq_coordProj_raw_le (N n : ℕ) (hn : n ≤ N) (z : EuclideanSpace ℂ (Fin N)) :
    ‖WithLp.toLp 2 (fun i : Fin n ↦ z (Fin.castLE hn i))‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hinj : Function.Injective (Fin.castLE hn) := Fin.castLE_injective hn
  calc ∑ i : Fin n, ‖z (Fin.castLE hn i)‖ ^ 2
      = ∑ j ∈ Finset.univ.image (Fin.castLE hn), ‖z j‖ ^ 2 := by
        rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
    _ ≤ ∑ j : Fin N, ‖z j‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg _

/-- Natural complex linear projection `π : ℂ^N → ℂ^n` onto the first `n` coordinates. -/
noncomputable def coordProj (N n : ℕ) (hn : n ≤ N) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ WithLp.toLp 2 (fun i : Fin n ↦ z (Fin.castLE hn i))
      map_add' := fun x y ↦ by ext i; rfl
      map_smul' := fun c x ↦ by ext i; rfl }
    1
    (fun z ↦ by
      rw [one_mul]
      have hsq := norm_sq_coordProj_raw_le N n hn z
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq)

/-- Definitional expansion of `coordProj` applied to a vector and coordinate index. -/
theorem coordProj_def (N n : ℕ) (hn : n ≤ N) (z : EuclideanSpace ℂ (Fin N)) :
    coordProj N n hn z = WithLp.toLp 2 (fun i : Fin n ↦ z (Fin.castLE hn i)) := by
  rfl

/-- Coordinatewise evaluation of `coordProj`. -/
@[simp] theorem coordProj_apply (N n : ℕ) (hn : n ≤ N) (z : EuclideanSpace ℂ (Fin N))
    (i : Fin n) : coordProj N n hn z i = z (Fin.castLE hn i) := by
  rfl

/-- Squared norm contraction for `coordProj`. -/
theorem norm_sq_coordProj_le (N n : ℕ) (hn : n ≤ N) (z : EuclideanSpace ℂ (Fin N)) :
    ‖coordProj N n hn z‖ ^ 2 ≤ ‖z‖ ^ 2 :=
  norm_sq_coordProj_raw_le N n hn z

/-- Norm contraction for `coordProj`. -/
theorem norm_coordProj_le (N n : ℕ) (hn : n ≤ N) (z : EuclideanSpace ℂ (Fin N)) :
    ‖coordProj N n hn z‖ ≤ ‖z‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (norm_sq_coordProj_le N n hn z)

/-- The coordinate subspace `A = {z ∈ ℂ^N | z₁ = ⋯ = zₙ = 0}`. -/
def subspaceA (N n : ℕ) (hn : n ≤ N) : Set (EuclideanSpace ℂ (Fin N)) :=
  {z | coordProj N n hn z = 0}

/-- Definitional expansion of `subspaceA`. -/
theorem subspaceA_def (N n : ℕ) (hn : n ≤ N) :
    subspaceA N n hn = {z : EuclideanSpace ℂ (Fin N) | coordProj N n hn z = 0} := by
  rfl

/-- Membership characterization for `subspaceA`. -/
@[simp] theorem mem_subspaceA {N n : ℕ} {hn : n ≤ N} {z : EuclideanSpace ℂ (Fin N)} :
    z ∈ subspaceA N n hn ↔ coordProj N n hn z = 0 :=
  Iff.rfl

/-- `subspaceA N n hn` is closed in `ℂ^N`. -/
theorem isClosed_subspaceA (N n : ℕ) (hn : n ≤ N) : IsClosed (subspaceA N n hn) :=
  isClosed_eq (coordProj N n hn).continuous continuous_const

/-- The domain `𝔹^N \ A = {z ∈ 𝔹^N | π(z) ≠ 0}`. -/
def ballMinusSubspace (N n : ℕ) (hn : n ≤ N) : Set (EuclideanSpace ℂ (Fin N)) :=
  unitBall N \ subspaceA N n hn

/-- Definitional expansion of `ballMinusSubspace`. -/
theorem ballMinusSubspace_def (N n : ℕ) (hn : n ≤ N) :
    ballMinusSubspace N n hn = unitBall N \ subspaceA N n hn := by
  rfl

/-- Membership characterization for `ballMinusSubspace`. -/
@[simp] theorem mem_ballMinusSubspace {N n : ℕ} {hn : n ≤ N} {z : EuclideanSpace ℂ (Fin N)} :
    z ∈ ballMinusSubspace N n hn ↔ ‖z‖ < 1 ∧ coordProj N n hn z ≠ 0 :=
  Iff.rfl

/-- `ballMinusSubspace N n hn` is open in `ℂ^N`. -/
theorem isOpen_ballMinusSubspace (N n : ℕ) (hn : n ≤ N) : IsOpen (ballMinusSubspace N n hn) :=
  (isOpen_unitBall N).sdiff (isClosed_subspaceA N n hn)

/-- The projection `coordProj N n hn` maps `𝔹^N \ A` into `(ℂⁿ)*`. -/
theorem mapsTo_coordProj_ballMinusSubspace (N n : ℕ) (hn : n ≤ N) :
    MapsTo (coordProj N n hn) (ballMinusSubspace N n hn) (puncturedSpace n) :=
  fun _ hz ↦ hz.2

/-- The coordinate slice `D_w = {z ∈ 𝔹^N | zⱼ = wⱼ for all j ≥ n}`. -/
def sliceDw (N n : ℕ) (w : EuclideanSpace ℂ (Fin N)) : Set (EuclideanSpace ℂ (Fin N)) :=
  {z ∈ unitBall N | ∀ j : Fin N, n ≤ j.val → z j = w j}

/-- Definitional expansion of `sliceDw`. -/
theorem sliceDw_def (N n : ℕ) (w : EuclideanSpace ℂ (Fin N)) :
    sliceDw N n w = {z ∈ unitBall N | ∀ j : Fin N, n ≤ j.val → z j = w j} := by
  rfl

/-- Membership characterization for `sliceDw`. -/
@[simp] theorem mem_sliceDw {N n : ℕ} {w z : EuclideanSpace ℂ (Fin N)} :
    z ∈ sliceDw N n w ↔ ‖z‖ < 1 ∧ ∀ j : Fin N, n ≤ j.val → z j = w j :=
  Iff.rfl

/-- Squared radius `r² = 1 - ‖w‖²` of the coordinate slice `D_w`. -/
noncomputable def sliceRadiusSq {N : ℕ} (w : EuclideanSpace ℂ (Fin N)) : ℝ :=
  1 - ‖w‖ ^ 2

/-- Definitional expansion of `sliceRadiusSq`. -/
theorem sliceRadiusSq_def {N : ℕ} (w : EuclideanSpace ℂ (Fin N)) :
    sliceRadiusSq w = 1 - ‖w‖ ^ 2 := by
  rfl

private lemma sum_fin_split_lt {N n : ℕ} (hn : n ≤ N) (f : Fin N → ℝ) :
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
  · intro j hj
    rfl

/-- Positivity of `sliceRadiusSq w` for `w ∈ 𝔹^N`. -/
theorem sliceRadiusSq_pos {N : ℕ} {w : EuclideanSpace ℂ (Fin N)} (hw : w ∈ unitBall N) :
    0 < sliceRadiusSq w := by
  rw [sliceRadiusSq_def]
  have h1 : ‖w‖ < 1 := hw
  nlinarith [norm_nonneg w]

/-- Pythagorean decomposition `‖z‖² = ‖π(z)‖² + ‖w‖²` along the slice `D_w` for `w ∈ A`. -/
theorem norm_sq_eq_coordProj_add_of_mem_sliceDw {N n : ℕ} {hn : n ≤ N}
    {w z : EuclideanSpace ℂ (Fin N)} (hwA : w ∈ subspaceA N n hn) (hz : z ∈ sliceDw N n w) :
    ‖z‖ ^ 2 = ‖coordProj N n hn z‖ ^ 2 + ‖w‖ ^ 2 := by
  have hw0 : ∀ i : Fin n, w (Fin.castLE hn i) = 0 := fun i ↦ by
    have := congrFun (congrArg WithLp.ofLp hwA) i
    simpa [coordProj_apply] using this
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    sum_fin_split_lt hn (fun j ↦ ‖z j‖ ^ 2), sum_fin_split_lt hn (fun j ↦ ‖w j‖ ^ 2)]
  have hw_first : ∑ i : Fin n, ‖w (Fin.castLE hn i)‖ ^ 2 = 0 := by
    simp [hw0]
  rw [hw_first, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hge : n ≤ j.val := not_lt.mp (Finset.mem_filter.mp hj).2
  rw [hz.2 j hge]

/-- Slice boundary distance identity `1 - ‖z‖² = r² - ‖π(z)‖²` for `w ∈ A` and `z ∈ D_w`. -/
theorem one_sub_norm_sq_eq_sliceRadiusSq_sub {N n : ℕ} {hn : n ≤ N}
    {w z : EuclideanSpace ℂ (Fin N)} (hwA : w ∈ subspaceA N n hn) (hz : z ∈ sliceDw N n w) :
    1 - ‖z‖ ^ 2 = sliceRadiusSq w - ‖coordProj N n hn z‖ ^ 2 := by
  rw [sliceRadiusSq_def, norm_sq_eq_coordProj_add_of_mem_sliceDw hwA hz]
  ring

/-- Along the slice `D_w` with `w ∈ A`, `‖π(z)‖² < sliceRadiusSq w`. -/
theorem norm_sq_coordProj_lt_sliceRadiusSq {N n : ℕ} {hn : n ≤ N}
    {w z : EuclideanSpace ℂ (Fin N)} (hwA : w ∈ subspaceA N n hn) (hz : z ∈ sliceDw N n w) :
    ‖coordProj N n hn z‖ ^ 2 < sliceRadiusSq w := by
  have h1 : ‖z‖ < 1 := hz.1
  have hpos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  linarith [one_sub_norm_sq_eq_sliceRadiusSq_sub hwA hz]

/-! ### Grauert Pseudometric `g̃` and Grauert Metric `g` on `(ℂⁿ)*` -/

/-- Global Kähler potential `H(z) = U(‖z‖²)` for the Grauert pseudometric `g̃` on `(ℂⁿ)*`. -/
noncomputable def tildeGrauertPotential (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  grauertUInt (‖z‖ ^ 2)

/-- Definitional expansion of `tildeGrauertPotential`. -/
theorem tildeGrauertPotential_def (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    tildeGrauertPotential n z = grauertUInt (‖z‖ ^ 2) := by
  rfl

/-- Global Kähler potential `H(z) + ‖z‖² = U(‖z‖²) + ‖z‖²` for the Grauert metric `g`. -/
noncomputable def grauertPotential (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  grauertUInt (‖z‖ ^ 2) + ‖z‖ ^ 2

/-- Definitional expansion of `grauertPotential`. -/
theorem grauertPotential_def (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    grauertPotential n z = grauertUInt (‖z‖ ^ 2) + ‖z‖ ^ 2 := by
  rfl

/-- The Grauert Kähler pseudometric `g̃ = ∂∂̄ H` on `(ℂⁿ)*`. -/
noncomputable def tildeGrauertMetric (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) →ₗ⋆[ℂ] EuclideanSpace ℂ (Fin n) →ₗ[ℂ] ℂ :=
  TauCeti.leviForm (tildeGrauertPotential n) z

/-- Definitional expansion of `tildeGrauertMetric`. -/
theorem tildeGrauertMetric_def (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    tildeGrauertMetric n z = TauCeti.leviForm (tildeGrauertPotential n) z := by
  rfl

/-- The Grauert complete Kähler metric `g = g̃ + |dz|² = ∂∂̄ (H + ‖z‖²)` on `(ℂⁿ)*`. -/
noncomputable def grauertMetric (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) →ₗ⋆[ℂ] EuclideanSpace ℂ (Fin n) →ₗ[ℂ] ℂ :=
  TauCeti.leviForm (grauertPotential n) z

/-- Definitional expansion of `grauertMetric`. -/
theorem grauertMetric_def (n : ℕ) (z : EuclideanSpace ℂ (Fin n)) :
    grauertMetric n z = TauCeti.leviForm (grauertPotential n) z := by
  rfl

private lemma deriv_grauertUInt_eq {t : ℝ} (ht : 0 < t) :
    deriv grauertUInt t = grauertV t / t :=
  (hasDerivAt_grauertUInt ht).deriv

private lemma deriv_deriv_grauertUInt_eq {t : ℝ} (ht : 0 < t) :
    deriv (deriv grauertUInt) t = (grauertU t) ^ 2 - grauertV t / t ^ 2 := by
  have hev : deriv grauertUInt =ᶠ[𝓝 t] fun s : ℝ ↦ grauertV s / s := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    exact deriv_grauertUInt_eq hs
  rw [hev.deriv_eq, (hasDerivAt_deriv_grauertUInt ht).deriv]

/-- Explicit sesquilinear form formula for the Grauert pseudometric `g̃` at `z ≠ 0`. -/
theorem tildeGrauertMetric_apply {n : ℕ} {z : EuclideanSpace ℂ (Fin n)} (hz : z ≠ 0)
    (u v : EuclideanSpace ℂ (Fin n)) :
    tildeGrauertMetric n z u v =
      (grauertV (‖z‖ ^ 2) / ‖z‖ ^ 2 : ℂ) * inner ℂ u v +
        ((grauertU (‖z‖ ^ 2)) ^ 2 - grauertV (‖z‖ ^ 2) / ‖z‖ ^ 4 : ℂ) *
          (inner ℂ u z * inner ℂ z v) := by
  have ht : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hF : ContDiffAt ℝ 2 grauertUInt (‖z‖ ^ 2) :=
    (contDiffOn_grauertUInt.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le le_top
  rw [tildeGrauertMetric_def]
  change TauCeti.leviForm (fun w : EuclideanSpace ℂ (Fin n) ↦ grauertUInt (‖w‖ ^ 2)) z u v = _
  rw [leviForm_radial_apply hF u v, deriv_grauertUInt_eq ht, deriv_deriv_grauertUInt_eq ht]
  have hpow4 : (‖z‖ ^ 2) ^ 2 = ‖z‖ ^ 4 := by ring
  rw [hpow4]
  push_cast
  rfl

/-- Explicit diagonal formula for the Grauert pseudometric `g̃` at `z ≠ 0`. -/
theorem tildeGrauertMetric_re_self {n : ℕ} {z : EuclideanSpace ℂ (Fin n)} (hz : z ≠ 0)
    (X : EuclideanSpace ℂ (Fin n)) :
    (tildeGrauertMetric n z X X).re =
      (grauertU (‖z‖ ^ 2)) ^ 2 * ‖inner ℂ z X‖ ^ 2 +
        (grauertV (‖z‖ ^ 2) / ‖z‖ ^ 2) * (‖X‖ ^ 2 - ‖inner ℂ z X‖ ^ 2 / ‖z‖ ^ 2) := by
  have ht : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hF : ContDiffAt ℝ 2 grauertUInt (‖z‖ ^ 2) :=
    (contDiffOn_grauertUInt.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le le_top
  rw [tildeGrauertMetric_def]
  change (TauCeti.leviForm
    (fun w : EuclideanSpace ℂ (Fin n) ↦ grauertUInt (‖w‖ ^ 2)) z X X).re = _
  rw [re_leviForm_radial_self hF X, deriv_grauertUInt_eq ht, deriv_deriv_grauertUInt_eq ht]
  have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  field_simp [hnz]
  ring

/-- Nonnegativity of the Grauert pseudometric `g̃(z, X) ≥ 0` on `(ℂⁿ)*`, by Cauchy–Schwarz. -/
theorem tildeGrauertMetric_re_nonneg {n : ℕ} {z : EuclideanSpace ℂ (Fin n)} (hz : z ≠ 0)
    (X : EuclideanSpace ℂ (Fin n)) :
    0 ≤ (tildeGrauertMetric n z X X).re := by
  rw [tildeGrauertMetric_re_self hz X]
  have ht : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hv : 0 < grauertV (‖z‖ ^ 2) := grauertV_pos ht
  have hcs : ‖inner ℂ z X‖ ^ 2 ≤ ‖z‖ ^ 2 * ‖X‖ ^ 2 := by
    have h := norm_inner_le_norm (𝕜 := ℂ) z X
    have hsq := mul_self_le_mul_self (norm_nonneg _) h
    nlinarith
  have hdiff : 0 ≤ ‖X‖ ^ 2 - ‖inner ℂ z X‖ ^ 2 / ‖z‖ ^ 2 := by
    rw [sub_nonneg, div_le_iff₀ ht]
    linarith
  positivity

/-- Decomposition `grauertMetric n z = tildeGrauertMetric n z + innerₛₗ ℂ` for `z ≠ 0`. -/
theorem grauertMetric_eq_tilde_add_inner {n : ℕ} {z : EuclideanSpace ℂ (Fin n)} (hz : z ≠ 0) :
    grauertMetric n z = tildeGrauertMetric n z + innerₛₗ ℂ := by
  have ht : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hU : ContDiffAt ℝ 2 (tildeGrauertPotential n) z :=
    ((contDiffOn_grauertUInt.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le le_top).comp z
      (contDiff_norm_sq ℂ).contDiffAt
  have hN : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2) z :=
    (contDiff_norm_sq ℂ).contDiffAt
  rw [grauertMetric_def, tildeGrauertMetric_def]
  change TauCeti.leviForm (tildeGrauertPotential n + fun w ↦ ‖w‖ ^ 2) z = _
  rw [TauCeti.leviForm_add hU hN, Complex.leviForm_norm_sq z]

/-- Explicit sesquilinear form formula for the Grauert metric `g` at `z ≠ 0`. -/
theorem grauertMetric_apply {n : ℕ} {z : EuclideanSpace ℂ (Fin n)} (hz : z ≠ 0)
    (u v : EuclideanSpace ℂ (Fin n)) :
    grauertMetric n z u v =
      (1 + grauertV (‖z‖ ^ 2) / ‖z‖ ^ 2 : ℂ) * inner ℂ u v +
        ((grauertU (‖z‖ ^ 2)) ^ 2 - grauertV (‖z‖ ^ 2) / ‖z‖ ^ 4 : ℂ) *
          (inner ℂ u z * inner ℂ z v) := by
  rw [grauertMetric_eq_tilde_add_inner hz, LinearMap.add_apply, LinearMap.add_apply,
    tildeGrauertMetric_apply hz u v, innerₛₗ_apply_apply]
  ring

/-- Explicit diagonal formula for the Grauert metric `g(z, X)` at `z ≠ 0`. -/
theorem grauertMetric_re_self {n : ℕ} {z : EuclideanSpace ℂ (Fin n)} (hz : z ≠ 0)
    (X : EuclideanSpace ℂ (Fin n)) :
    (grauertMetric n z X X).re =
      (1 + grauertV (‖z‖ ^ 2) / ‖z‖ ^ 2) * ‖X‖ ^ 2 +
        ((grauertU (‖z‖ ^ 2)) ^ 2 - grauertV (‖z‖ ^ 2) / ‖z‖ ^ 4) * ‖inner ℂ z X‖ ^ 2 := by
  have hX : (inner ℂ X X).re = ‖X‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, sq, Complex.mul_re]
    simp [sq]
  rw [grauertMetric_eq_tilde_add_inner hz, LinearMap.add_apply, LinearMap.add_apply,
    Complex.add_re, tildeGrauertMetric_re_self hz X, innerₛₗ_apply_apply, hX]
  have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  field_simp [hnz]
  ring

/-- Strict positivity of the Grauert metric `g(z, X) > 0` for `z ≠ 0` and `X ≠ 0`. -/
theorem grauertMetric_re_pos {n : ℕ} {z X : EuclideanSpace ℂ (Fin n)} (hz : z ≠ 0) (hX : X ≠ 0) :
    0 < (grauertMetric n z X X).re := by
  have hXre : (inner ℂ X X).re = ‖X‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, sq, Complex.mul_re]
    simp [sq]
  rw [grauertMetric_eq_tilde_add_inner hz, LinearMap.add_apply, LinearMap.add_apply,
    Complex.add_re, innerₛₗ_apply_apply, hXre]
  have h1 : 0 ≤ (tildeGrauertMetric n z X X).re := tildeGrauertMetric_re_nonneg hz X
  have h2 : 0 < ‖X‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hX)
  linarith

/-- The Grauert metric `g` is a Kähler potential metric on `(ℂⁿ)*` with global potential
`grauertPotential n`. -/
theorem isKahlerPotentialMetricOn_grauertMetric (n : ℕ) :
    Complex.IsKahlerPotentialMetricOn (grauertPotential n) (grauertMetric n)
      (puncturedSpace n) := by
  refine Complex.isKahlerPotentialMetricOn_iff.mpr ⟨isOpen_puncturedSpace n, ?_, ?_, ?_⟩
  · have hU : ContDiffOn ℝ 4 (tildeGrauertPotential n) (puncturedSpace n) := by
      refine (contDiffOn_grauertUInt.of_le le_top).comp (contDiff_norm_sq ℂ).contDiffOn ?_
      intro z hz
      exact sq_pos_of_pos (norm_pos_iff.mpr hz)
    exact hU.add (contDiff_norm_sq ℂ).contDiffOn
  · intro z _
    exact grauertMetric_def n z
  · intro z hz v hv
    exact grauertMetric_re_pos hz hv

/-- In complex dimension `n = 1`, the Grauert metric simplifies to
`g(z, X) = (1 + ‖z‖² u(‖z‖²)²) ‖X‖²`. -/
theorem grauertMetric_one_re_self {z : EuclideanSpace ℂ (Fin 1)} (hz : z ≠ 0)
    (X : EuclideanSpace ℂ (Fin 1)) :
    (grauertMetric 1 z X X).re = (1 + ‖z‖ ^ 2 * (grauertU (‖z‖ ^ 2)) ^ 2) * ‖X‖ ^ 2 := by
  rw [grauertMetric_re_self hz X]
  have hinner : ‖inner ℂ z X‖ ^ 2 = ‖z‖ ^ 2 * ‖X‖ ^ 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_one, Pi.star_apply, norm_mul, norm_star, mul_pow]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Fin.sum_univ_one]
    ring
  rw [hinner]
  have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  field_simp [hnz]
  ring

/-! ### Unitary Invariance of `grauertMetric` and Constancy of `K^±_g` on Spheres -/

/-- Unitary invariance of the Grauert metric `g` on `(ℂⁿ)*`. -/
theorem grauertMetric_linearIsometryEquiv {n : ℕ}
    (L : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ≠ 0) (u v : EuclideanSpace ℂ (Fin n)) :
    grauertMetric n (L z) (L u) (L v) = grauertMetric n z u v := by
  have hLz : L z ≠ 0 := fun h0 ↦ hz (L.injective (by simpa using h0))
  rw [grauertMetric_apply hLz, grauertMetric_apply hz, L.norm_map, L.inner_map_map,
    L.inner_map_map, L.inner_map_map]

/-- Unitary invariance of `K^+_g` on `(ℂⁿ)*`. -/
theorem maxHolomorphicSectionalCurvature_grauertMetric_linearIsometryEquiv {n : ℕ}
    (L : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ≠ 0) :
    maxHolomorphicSectionalCurvature (grauertMetric n) (L z) =
      maxHolomorphicSectionalCurvature (grauertMetric n) z :=
  maxHolomorphicSectionalCurvature_linearIsometryEquiv (isKahlerPotentialMetricOn_grauertMetric n)
    hz L
    (fun _ hw h0 ↦ hw (L.injective (by simpa using h0)))
    (fun _ hw h0 ↦ hw (L.symm.injective (by simpa using h0)))
    (fun _ hw u v ↦ grauertMetric_linearIsometryEquiv L hw u v)

/-- Unitary invariance of `K^-_g` on `(ℂⁿ)*`. -/
theorem minHolomorphicSectionalCurvature_grauertMetric_linearIsometryEquiv {n : ℕ}
    (L : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ≠ 0) :
    minHolomorphicSectionalCurvature (grauertMetric n) (L z) =
      minHolomorphicSectionalCurvature (grauertMetric n) z :=
  minHolomorphicSectionalCurvature_linearIsometryEquiv (isKahlerPotentialMetricOn_grauertMetric n)
    hz L
    (fun _ hw h0 ↦ hw (L.injective (by simpa using h0)))
    (fun _ hw h0 ↦ hw (L.symm.injective (by simpa using h0)))
    (fun _ hw u v ↦ grauertMetric_linearIsometryEquiv L hw u v)

/-- Transitivity of the unitary group on spheres in `ℂⁿ`: any two vectors of the same norm are
related by a complex linear isometry equivalence. -/
theorem exists_linearIsometryEquiv_map_eq {n : ℕ} {z₁ z₂ : EuclideanSpace ℂ (Fin n)}
    (h : ‖z₁‖ = ‖z₂‖) :
    ∃ L : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n), L z₁ = z₂ := by
  by_cases hz₁ : z₁ = 0
  · subst hz₁
    have hz₂ : z₂ = 0 := norm_eq_zero.mp (by simpa using h.symm)
    subst hz₂
    exact ⟨LinearIsometryEquiv.refl ℂ _, rfl⟩
  · have hn_pos : 0 < n := by
      by_contra hn0
      have hn : n = 0 := Nat.eq_zero_of_not_pos hn0
      subst hn
      exact hz₁ (Subsingleton.elim z₁ 0)
    have hr_pos : 0 < ‖z₁‖ := norm_pos_iff.mpr hz₁
    have hr_ne : ‖z₁‖ ≠ 0 := hr_pos.ne'
    let i₀ : Fin n := ⟨0, hn_pos⟩
    let u₁ : EuclideanSpace ℂ (Fin n) := ((‖z₁‖⁻¹ : ℝ) : ℂ) • z₁
    let u₂ : EuclideanSpace ℂ (Fin n) := ((‖z₂‖⁻¹ : ℝ) : ℂ) • z₂
    have hu₁ : ‖u₁‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
        inv_mul_cancel₀ hr_ne]
    have hu₂ : ‖u₂‖ = 1 := by
      rw [norm_smul, ← h, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
        inv_mul_cancel₀ hr_ne]
    have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = Fintype.card (Fin n) := by
      simp [finrank_euclideanSpace]
    have horth₁ : Orthonormal ℂ (({i₀} : Set (Fin n)).domRestrict (fun _ : Fin n ↦ u₁)) := by
      rw [orthonormal_iff_ite]
      intro a b
      have hab : a = b := Subtype.ext (by
        have ha : (a : Fin n) = i₀ := a.2
        have hb : (b : Fin n) = i₀ := b.2
        rw [ha, hb])
      subst hab
      simp [inner_self_eq_norm_sq_to_K, hu₁]
    have horth₂ : Orthonormal ℂ (({i₀} : Set (Fin n)).domRestrict (fun _ : Fin n ↦ u₂)) := by
      rw [orthonormal_iff_ite]
      intro a b
      have hab : a = b := Subtype.ext (by
        have ha : (a : Fin n) = i₀ := a.2
        have hb : (b : Fin n) = i₀ := b.2
        rw [ha, hb])
      subst hab
      simp [inner_self_eq_norm_sq_to_K, hu₂]
    obtain ⟨b₁, hb₁⟩ := horth₁.exists_orthonormalBasis_extension_of_card_eq hcard
    obtain ⟨b₂, hb₂⟩ := horth₂.exists_orthonormalBasis_extension_of_card_eq hcard
    have hb₁0 : b₁ i₀ = u₁ := hb₁ i₀ (Set.mem_singleton i₀)
    have hb₂0 : b₂ i₀ = u₂ := hb₂ i₀ (Set.mem_singleton i₀)
    refine ⟨b₁.equiv b₂ (Equiv.refl (Fin n)), ?_⟩
    have hz₁_eq : z₁ = ((‖z₁‖ : ℝ) : ℂ) • u₁ := by
      simp only [u₁, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr_ne, Complex.ofReal_one,
        one_smul]
    have hz₂_eq : z₂ = ((‖z₁‖ : ℝ) : ℂ) • u₂ := by
      simp only [u₂, ← h, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr_ne,
        Complex.ofReal_one, one_smul]
    rw [hz₁_eq, map_smul, ← hb₁0, b₁.equiv_apply_basis, Equiv.refl_apply, hb₂0, ← hz₂_eq]

/-- Constancy of `K^+_g` on spheres centered at the origin in `(ℂⁿ)*`. -/
theorem maxHolomorphicSectionalCurvature_grauertMetric_eq_of_norm_eq {n : ℕ}
    {z₁ z₂ : EuclideanSpace ℂ (Fin n)} (hz₁ : z₁ ≠ 0) (_hz₂ : z₂ ≠ 0) (h : ‖z₁‖ = ‖z₂‖) :
    maxHolomorphicSectionalCurvature (grauertMetric n) z₁ =
      maxHolomorphicSectionalCurvature (grauertMetric n) z₂ := by
  obtain ⟨L, hL⟩ := exists_linearIsometryEquiv_map_eq h
  rw [← hL, maxHolomorphicSectionalCurvature_grauertMetric_linearIsometryEquiv L hz₁]

/-- Constancy of `K^-_g` on spheres centered at the origin in `(ℂⁿ)*`. -/
theorem minHolomorphicSectionalCurvature_grauertMetric_eq_of_norm_eq {n : ℕ}
    {z₁ z₂ : EuclideanSpace ℂ (Fin n)} (hz₁ : z₁ ≠ 0) (_hz₂ : z₂ ≠ 0) (h : ‖z₁‖ = ‖z₂‖) :
    minHolomorphicSectionalCurvature (grauertMetric n) z₁ =
      minHolomorphicSectionalCurvature (grauertMetric n) z₂ := by
  obtain ⟨L, hL⟩ := exists_linearIsometryEquiv_map_eq h
  rw [← hL, minHolomorphicSectionalCurvature_grauertMetric_linearIsometryEquiv L hz₁]

/-! ### Bergman Metric `g̃_B` on `𝔹^N` and Grauert–Bergman Metric `g_B` on `𝔹^N \ A` -/

/-- Kähler potential `-(N + 1) log(1 - ‖z‖²)` for the Bergman metric `g̃_B` on `𝔹^N`. -/
noncomputable def bergmanPotential (N : ℕ) (z : EuclideanSpace ℂ (Fin N)) : ℝ :=
  -((N : ℝ) + 1) * Real.log (1 - ‖z‖ ^ 2)

/-- Definitional expansion of `bergmanPotential`. -/
theorem bergmanPotential_def (N : ℕ) (z : EuclideanSpace ℂ (Fin N)) :
    bergmanPotential N z = -((N : ℝ) + 1) * Real.log (1 - ‖z‖ ^ 2) := by
  rfl

/-- The Bergman metric `g̃_B = ∂∂̄ (-(N + 1) log(1 - ‖z‖²))` on `𝔹^N`. -/
noncomputable def bergmanMetric (N : ℕ) (z : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) →ₗ⋆[ℂ] EuclideanSpace ℂ (Fin N) →ₗ[ℂ] ℂ :=
  TauCeti.leviForm (bergmanPotential N) z

/-- Definitional expansion of `bergmanMetric`. -/
theorem bergmanMetric_def (N : ℕ) (z : EuclideanSpace ℂ (Fin N)) :
    bergmanMetric N z = TauCeti.leviForm (bergmanPotential N) z := by
  rfl

private lemma hasDerivAt_bergmanRadial (N : ℕ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun s : ℝ ↦ -((N : ℝ) + 1) * Real.log (1 - s))
      (((N : ℝ) + 1) / (1 - t)) t := by
  have hne : 1 - t ≠ 0 := by linarith
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) ((-1) / (1 - t)) t := h1.log hne
  refine (h2.const_mul (-((N : ℝ) + 1))).congr_deriv ?_
  ring

private lemma hasDerivAt_deriv_bergmanRadial (N : ℕ) {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun s : ℝ ↦ ((N : ℝ) + 1) / (1 - s))
      (((N : ℝ) + 1) / (1 - t) ^ 2) t := by
  have hne : 1 - t ≠ 0 := by linarith
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
  have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s)⁻¹) (-(-1) / (1 - t) ^ 2) t := h1.inv hne
  have h3 := h2.const_mul ((N : ℝ) + 1)
  refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
    simp [div_eq_mul_inv])).congr_deriv ?_
  field_simp [hne]

private lemma contDiffOn_bergmanRadial (N : ℕ) :
    ContDiffOn ℝ ⊤ (fun s : ℝ ↦ -((N : ℝ) + 1) * Real.log (1 - s)) (Iio 1) := by
  refine contDiffOn_const.mul ?_
  exact (contDiffOn_const.sub contDiffOn_id).log fun s hs ↦ by
    change 1 - s ≠ 0
    have : s < 1 := hs
    linarith

/-- Explicit sesquilinear form formula for the Bergman metric `g̃_B` on `𝔹^N`. -/
theorem bergmanMetric_apply {N : ℕ} {z : EuclideanSpace ℂ (Fin N)} (hz : z ∈ unitBall N)
    (u v : EuclideanSpace ℂ (Fin N)) :
    bergmanMetric N z u v =
      (((N : ℝ) + 1) / (1 - ‖z‖ ^ 2) : ℂ) * inner ℂ u v +
        (((N : ℝ) + 1) / (1 - ‖z‖ ^ 2) ^ 2 : ℂ) * (inner ℂ u z * inner ℂ z v) := by
  have ht : ‖z‖ ^ 2 < 1 := by
    have h1 : ‖z‖ < 1 := hz
    nlinarith [norm_nonneg z]
  have hF : ContDiffAt ℝ 2 (fun s : ℝ ↦ -((N : ℝ) + 1) * Real.log (1 - s)) (‖z‖ ^ 2) :=
    ((contDiffOn_bergmanRadial N).contDiffAt (isOpen_Iio.mem_nhds ht)).of_le le_top
  have hd1 : deriv (fun s : ℝ ↦ -((N : ℝ) + 1) * Real.log (1 - s)) (‖z‖ ^ 2) =
      ((N : ℝ) + 1) / (1 - ‖z‖ ^ 2) := (hasDerivAt_bergmanRadial N ht).deriv
  have hd2 : deriv (deriv (fun s : ℝ ↦ -((N : ℝ) + 1) * Real.log (1 - s))) (‖z‖ ^ 2) =
      ((N : ℝ) + 1) / (1 - ‖z‖ ^ 2) ^ 2 := by
    have hev : deriv (fun s : ℝ ↦ -((N : ℝ) + 1) * Real.log (1 - s)) =ᶠ[𝓝 (‖z‖ ^ 2)]
        fun s : ℝ ↦ ((N : ℝ) + 1) / (1 - s) := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
      exact (hasDerivAt_bergmanRadial N hs).deriv
    rw [hev.deriv_eq, (hasDerivAt_deriv_bergmanRadial N ht).deriv]
  rw [bergmanMetric_def]
  change TauCeti.leviForm
    (fun w : EuclideanSpace ℂ (Fin N) ↦ -((N : ℝ) + 1) * Real.log (1 - ‖w‖ ^ 2)) z u v = _
  rw [leviForm_radial_apply hF u v, hd1, hd2]
  push_cast
  rfl

/-- Explicit diagonal formula for the Bergman metric `g̃_B(z, X)` on `𝔹^N`. -/
theorem bergmanMetric_re_self {N : ℕ} {z : EuclideanSpace ℂ (Fin N)} (hz : z ∈ unitBall N)
    (X : EuclideanSpace ℂ (Fin N)) :
    (bergmanMetric N z X X).re =
      ((N : ℝ) + 1) *
        (‖inner ℂ z X‖ ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 + ‖X‖ ^ 2 / (1 - ‖z‖ ^ 2)) := by
  have ht : ‖z‖ ^ 2 < 1 := by
    have h1 : ‖z‖ < 1 := hz
    nlinarith [norm_nonneg z]
  have hF : ContDiffAt ℝ 2 (fun s : ℝ ↦ -((N : ℝ) + 1) * Real.log (1 - s)) (‖z‖ ^ 2) :=
    ((contDiffOn_bergmanRadial N).contDiffAt (isOpen_Iio.mem_nhds ht)).of_le le_top
  have hd1 : deriv (fun s : ℝ ↦ -((N : ℝ) + 1) * Real.log (1 - s)) (‖z‖ ^ 2) =
      ((N : ℝ) + 1) / (1 - ‖z‖ ^ 2) := (hasDerivAt_bergmanRadial N ht).deriv
  have hd2 : deriv (deriv (fun s : ℝ ↦ -((N : ℝ) + 1) * Real.log (1 - s))) (‖z‖ ^ 2) =
      ((N : ℝ) + 1) / (1 - ‖z‖ ^ 2) ^ 2 := by
    have hev : deriv (fun s : ℝ ↦ -((N : ℝ) + 1) * Real.log (1 - s)) =ᶠ[𝓝 (‖z‖ ^ 2)]
        fun s : ℝ ↦ ((N : ℝ) + 1) / (1 - s) := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
      exact (hasDerivAt_bergmanRadial N hs).deriv
    rw [hev.deriv_eq, (hasDerivAt_deriv_bergmanRadial N ht).deriv]
  rw [bergmanMetric_def]
  change (TauCeti.leviForm
    (fun w : EuclideanSpace ℂ (Fin N) ↦ -((N : ℝ) + 1) * Real.log (1 - ‖w‖ ^ 2)) z X X).re = _
  rw [re_leviForm_radial_self hF X, hd1, hd2]
  ring

/-- Strict positivity of the Bergman metric on `𝔹^N`. -/
theorem bergmanMetric_re_pos {N : ℕ} {z X : EuclideanSpace ℂ (Fin N)} (hz : z ∈ unitBall N)
    (hX : X ≠ 0) :
    0 < (bergmanMetric N z X X).re := by
  rw [bergmanMetric_re_self hz X]
  have h1 : ‖z‖ < 1 := hz
  have hden : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have hXpos : 0 < ‖X‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hX)
  have hterm1 : 0 ≤ ‖inner ℂ z X‖ ^ 2 / (1 - ‖z‖ ^ 2) ^ 2 := by positivity
  have hterm2 : 0 < ‖X‖ ^ 2 / (1 - ‖z‖ ^ 2) := div_pos hXpos hden
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  nlinarith

/-- The Bergman metric `g̃_B` is a Kähler potential metric on `𝔹^N`. -/
theorem isKahlerPotentialMetricOn_bergmanMetric (N : ℕ) :
    Complex.IsKahlerPotentialMetricOn (bergmanPotential N) (bergmanMetric N) (unitBall N) := by
  refine Complex.isKahlerPotentialMetricOn_iff.mpr ⟨isOpen_unitBall N, ?_, ?_, ?_⟩
  · refine ((contDiffOn_bergmanRadial N).of_le le_top).comp (contDiff_norm_sq ℂ).contDiffOn ?_
    intro z hz
    have h1 : ‖z‖ < 1 := hz
    change ‖z‖ ^ 2 < 1
    nlinarith [norm_nonneg z]
  · intro z _
    exact bergmanMetric_def N z
  · intro z hz v hv
    exact bergmanMetric_re_pos hz hv

/-- Unitary invariance of the Bergman metric `g̃_B` on `𝔹^N`. -/
theorem bergmanMetric_linearIsometryEquiv {N : ℕ}
    (L : EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N))
    {z : EuclideanSpace ℂ (Fin N)} (hz : z ∈ unitBall N) (u v : EuclideanSpace ℂ (Fin N)) :
    bergmanMetric N (L z) (L u) (L v) = bergmanMetric N z u v := by
  have hLz : L z ∈ unitBall N := by simpa [mem_unitBall, L.norm_map] using hz
  rw [bergmanMetric_apply hLz, bergmanMetric_apply hz, L.norm_map, L.inner_map_map,
    L.inner_map_map, L.inner_map_map]

/-- Kähler potential `Φ_B(z) = (H + ‖·‖²)(π(z)) - (N + 1) log(1 - ‖z‖²)` for the
Grauert–Bergman metric `g_B = π^* g + g̃_B` on `𝔹^N \ A`. -/
noncomputable def grauertBergmanPotential (N n : ℕ) (hn : n ≤ N)
    (z : EuclideanSpace ℂ (Fin N)) : ℝ :=
  grauertPotential n (coordProj N n hn z) + bergmanPotential N z

/-- Definitional expansion of `grauertBergmanPotential`. -/
theorem grauertBergmanPotential_def (N n : ℕ) (hn : n ≤ N) (z : EuclideanSpace ℂ (Fin N)) :
    grauertBergmanPotential N n hn z =
      grauertPotential n (coordProj N n hn z) + bergmanPotential N z := by
  rfl

/-- The Grauert–Bergman complete Kähler metric `g_B = π^* g + g̃_B` on `𝔹^N \ A`. -/
noncomputable def grauertBergmanMetric (N n : ℕ) (hn : n ≤ N) (z : EuclideanSpace ℂ (Fin N)) :
    EuclideanSpace ℂ (Fin N) →ₗ⋆[ℂ] EuclideanSpace ℂ (Fin N) →ₗ[ℂ] ℂ :=
  TauCeti.leviForm (grauertBergmanPotential N n hn) z

/-- Definitional expansion of `grauertBergmanMetric`. -/
theorem grauertBergmanMetric_def (N n : ℕ) (hn : n ≤ N) (z : EuclideanSpace ℂ (Fin N)) :
    grauertBergmanMetric N n hn z = TauCeti.leviForm (grauertBergmanPotential N n hn) z := by
  rfl

/-- Explicit pullback-plus-Bergman formula `g_B(z)(u, v) = g(π(z))(π(u), π(v)) + g̃_B(z)(u, v)`
on `𝔹^N \ A`. -/
theorem grauertBergmanMetric_apply {N n : ℕ} {hn : n ≤ N} {z : EuclideanSpace ℂ (Fin N)}
    (hz : z ∈ ballMinusSubspace N n hn) (u v : EuclideanSpace ℂ (Fin N)) :
    grauertBergmanMetric N n hn z u v =
      grauertMetric n (coordProj N n hn z) (coordProj N n hn u) (coordProj N n hn v) +
        bergmanMetric N z u v := by
  have hg := Complex.isKahlerPotentialMetricOn_iff.mp (isKahlerPotentialMetricOn_grauertMetric n)
  have hb := Complex.isKahlerPotentialMetricOn_iff.mp (isKahlerPotentialMetricOn_bergmanMetric N)
  have h1_c2 : ContDiffAt ℝ 2 (grauertPotential n) (coordProj N n hn z) :=
    (hg.2.1.contDiffAt (hg.1.mem_nhds hz.2)).of_le (by norm_num)
  have hproj_c2 : ContDiffAt ℂ 2 (coordProj N n hn) z := (coordProj N n hn).contDiff.contDiffAt
  have hcomp_c2 : ContDiffAt ℝ 2 (grauertPotential n ∘ coordProj N n hn) z :=
    h1_c2.comp z (hproj_c2.restrict_scalars ℝ)
  have h2_c2 : ContDiffAt ℝ 2 (bergmanPotential N) z :=
    (hb.2.1.contDiffAt (hb.1.mem_nhds hz.1)).of_le (by norm_num)
  rw [grauertBergmanMetric_def]
  change TauCeti.leviForm ((grauertPotential n ∘ coordProj N n hn) + bergmanPotential N) z u v = _
  rw [TauCeti.leviForm_add hcomp_c2 h2_c2, LinearMap.add_apply, LinearMap.add_apply,
    TauCeti.leviForm_comp_apply h1_c2 hproj_c2 u v, (coordProj N n hn).fderiv,
    ← grauertMetric_def, ← bergmanMetric_def]

/-- Explicit diagonal formula for the Grauert–Bergman metric `g_B(z, X)` on `𝔹^N \ A`. -/
theorem grauertBergmanMetric_re_self {N n : ℕ} {hn : n ≤ N} {z : EuclideanSpace ℂ (Fin N)}
    (hz : z ∈ ballMinusSubspace N n hn) (X : EuclideanSpace ℂ (Fin N)) :
    (grauertBergmanMetric N n hn z X X).re =
      (grauertMetric n (coordProj N n hn z) (coordProj N n hn X) (coordProj N n hn X)).re +
        (bergmanMetric N z X X).re := by
  rw [grauertBergmanMetric_apply hz X X, Complex.add_re]

/-- Strict positivity of the Grauert–Bergman metric `g_B` on `𝔹^N \ A`. -/
theorem grauertBergmanMetric_re_pos {N n : ℕ} {hn : n ≤ N} {z X : EuclideanSpace ℂ (Fin N)}
    (hz : z ∈ ballMinusSubspace N n hn) (hX : X ≠ 0) :
    0 < (grauertBergmanMetric N n hn z X X).re := by
  rw [grauertBergmanMetric_re_self hz X]
  have h1 : 0 ≤ (grauertMetric n (coordProj N n hn z)
      (coordProj N n hn X) (coordProj N n hn X)).re := by
    by_cases hp : coordProj N n hn X = 0
    · simp [hp]
    · exact le_of_lt (grauertMetric_re_pos hz.2 hp)
  have h2 : 0 < (bergmanMetric N z X X).re := bergmanMetric_re_pos hz.1 hX
  linarith

/-- The Grauert–Bergman metric `g_B` is a Kähler potential metric on `𝔹^N \ A`. -/
theorem isKahlerPotentialMetricOn_grauertBergmanMetric (N n : ℕ) (hn : n ≤ N) :
    Complex.IsKahlerPotentialMetricOn (grauertBergmanPotential N n hn)
      (grauertBergmanMetric N n hn) (ballMinusSubspace N n hn) := by
  have hg := Complex.isKahlerPotentialMetricOn_iff.mp (isKahlerPotentialMetricOn_grauertMetric n)
  have hb := Complex.isKahlerPotentialMetricOn_iff.mp (isKahlerPotentialMetricOn_bergmanMetric N)
  refine Complex.isKahlerPotentialMetricOn_iff.mpr
    ⟨isOpen_ballMinusSubspace N n hn, ?_, ?_, ?_⟩
  · have h1 : ContDiffOn ℝ 4 (grauertPotential n ∘ coordProj N n hn)
        (ballMinusSubspace N n hn) :=
      hg.2.1.comp ((coordProj N n hn).contDiff.restrict_scalars ℝ).contDiffOn
        (mapsTo_coordProj_ballMinusSubspace N n hn)
    have h2 : ContDiffOn ℝ 4 (bergmanPotential N) (ballMinusSubspace N n hn) :=
      hb.2.1.mono sdiff_subset
    exact h1.add h2
  · intro z _
    exact grauertBergmanMetric_def N n hn z
  · intro z hz v hv
    exact grauertBergmanMetric_re_pos hz hv

/-! ### Block-Unitary Invariance on the First `n` Coordinates -/

/-- Action of a unitary map `L` on the first `n` coordinates of `ℂ^N` and the identity on the
remaining `N - n` coordinates. -/
noncomputable def blockUnitaryFun (N n : ℕ) (hn : n ≤ N)
    (L : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin N)) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun j : Fin N ↦
    if hj : j.val < n then L (coordProj N n hn z) ⟨j.val, hj⟩ else z j

/-- Definitional expansion of `blockUnitaryFun`. -/
theorem blockUnitaryFun_def (N n : ℕ) (hn : n ≤ N)
    (L : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin N)) :
    blockUnitaryFun N n hn L z =
      WithLp.toLp 2 fun j : Fin N ↦
        if hj : j.val < n then L (coordProj N n hn z) ⟨j.val, hj⟩ else z j :=
  rfl

private lemma blockUnitaryFun_apply_lt (N n : ℕ) (hn : n ≤ N)
    (L : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin N)) {j : Fin N} (hj : j.val < n) :
    blockUnitaryFun N n hn L z j = L (coordProj N n hn z) ⟨j.val, hj⟩ := by
  simp [blockUnitaryFun, hj]

private lemma blockUnitaryFun_apply_ge (N n : ℕ) (hn : n ≤ N)
    (L : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin N)) {j : Fin N} (hj : n ≤ j.val) :
    blockUnitaryFun N n hn L z j = z j := by
  have hnot : ¬ j.val < n := not_lt.mpr hj
  simp [blockUnitaryFun, hnot]

private lemma coordProj_blockUnitaryFun (N n : ℕ) (hn : n ≤ N)
    (L : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin N)) :
    coordProj N n hn (blockUnitaryFun N n hn L z) = L (coordProj N n hn z) := by
  ext i
  exact blockUnitaryFun_apply_lt N n hn L z i.isLt

private lemma norm_blockUnitaryFun (N n : ℕ) (hn : n ≤ N)
    (L : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin N)) :
    ‖blockUnitaryFun N n hn L z‖ = ‖z‖ := by
  have hsq : ‖blockUnitaryFun N n hn L z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      sum_fin_split_lt hn (fun j ↦ ‖blockUnitaryFun N n hn L z j‖ ^ 2),
      sum_fin_split_lt hn (fun j ↦ ‖z j‖ ^ 2)]
    have hfirst : ∑ i : Fin n, ‖blockUnitaryFun N n hn L z (Fin.castLE hn i)‖ ^ 2 =
        ∑ i : Fin n, ‖z (Fin.castLE hn i)‖ ^ 2 := by
      have h1 : ∑ i : Fin n, ‖blockUnitaryFun N n hn L z (Fin.castLE hn i)‖ ^ 2 =
          ‖L (coordProj N n hn z)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [blockUnitaryFun_apply_lt N n hn L z i.isLt]
        rfl
      rw [h1, L.norm_map, EuclideanSpace.norm_sq_eq]
      rfl
    rw [hfirst]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [blockUnitaryFun_apply_ge N n hn L z (not_lt.mp (Finset.mem_filter.mp hj).2)]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Block-unitary complex linear isometry on `ℂ^N` acting as `L` on the first `n` coordinates
and as the identity on the remaining `N - n` coordinates. -/
noncomputable def blockUnitary (N n : ℕ) (hn : n ≤ N)
    (L : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin N) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N) where
  toFun := blockUnitaryFun N n hn L
  invFun := blockUnitaryFun N n hn L.symm
  map_add' x y := by
    ext j
    by_cases hj : j.val < n <;> simp [blockUnitaryFun, hj]
  map_smul' c x := by
    ext j
    by_cases hj : j.val < n <;> simp [blockUnitaryFun, hj]
  left_inv x := by
    ext j
    by_cases hj : j.val < n
    · rw [blockUnitaryFun_apply_lt N n hn L.symm _ hj, coordProj_blockUnitaryFun,
        L.symm_apply_apply]
      rfl
    · rw [blockUnitaryFun_apply_ge N n hn L.symm _ (not_lt.mp hj),
        blockUnitaryFun_apply_ge N n hn L _ (not_lt.mp hj)]
  right_inv x := by
    ext j
    by_cases hj : j.val < n
    · rw [blockUnitaryFun_apply_lt N n hn L _ hj, coordProj_blockUnitaryFun, L.apply_symm_apply]
      rfl
    · rw [blockUnitaryFun_apply_ge N n hn L _ (not_lt.mp hj),
        blockUnitaryFun_apply_ge N n hn L.symm _ (not_lt.mp hj)]
  norm_map' x := by exact norm_blockUnitaryFun N n hn L x

/-- Action of `blockUnitary` on coordinates `< n`. -/
theorem blockUnitary_apply_lt {N n : ℕ} (hn : n ≤ N)
    (L : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin N)) {j : Fin N} (hj : j.val < n) :
    blockUnitary N n hn L z j = L (coordProj N n hn z) ⟨j.val, hj⟩ :=
  blockUnitaryFun_apply_lt N n hn L z hj

/-- Action of `blockUnitary` on coordinates `≥ n`. -/
theorem blockUnitary_apply_ge {N n : ℕ} (hn : n ≤ N)
    (L : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin N)) {j : Fin N} (hj : n ≤ j.val) :
    blockUnitary N n hn L z j = z j :=
  blockUnitaryFun_apply_ge N n hn L z hj

/-- Intertwining of `coordProj` and `blockUnitary`. -/
@[simp] theorem coordProj_blockUnitary {N n : ℕ} (hn : n ≤ N)
    (L : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin N)) :
    coordProj N n hn (blockUnitary N n hn L z) = L (coordProj N n hn z) :=
  coordProj_blockUnitaryFun N n hn L z

/-- Inverse of `blockUnitary N n hn L` is `blockUnitary N n hn L.symm`. -/
@[simp] theorem blockUnitary_symm {N n : ℕ} (hn : n ≤ N)
    (L : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    (blockUnitary N n hn L).symm = blockUnitary N n hn L.symm := by
  ext z
  rfl

/-- `blockUnitary` preserves `𝔹^N \ A`. -/
theorem mapsTo_blockUnitary_ballMinusSubspace {N n : ℕ} (hn : n ≤ N)
    (L : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    MapsTo (blockUnitary N n hn L) (ballMinusSubspace N n hn) (ballMinusSubspace N n hn) := by
  intro z hz
  refine ⟨?_, ?_⟩
  · simpa [mem_unitBall, (blockUnitary N n hn L).norm_map] using hz.1
  · rw [mem_subspaceA, coordProj_blockUnitary]
    intro h0
    exact hz.2 (L.injective (by simpa using h0))

/-- `blockUnitary` preserves every coordinate slice `D_w`. -/
theorem mapsTo_blockUnitary_sliceDw {N n : ℕ} (hn : n ≤ N)
    (L : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (w : EuclideanSpace ℂ (Fin N)) :
    MapsTo (blockUnitary N n hn L) (sliceDw N n w) (sliceDw N n w) := by
  intro z hz
  refine ⟨by simpa [mem_unitBall, (blockUnitary N n hn L).norm_map] using hz.1, fun j hj ↦ ?_⟩
  rw [blockUnitary_apply_ge hn L z hj, hz.2 j hj]

/-- Block-unitary invariance of the Grauert–Bergman metric `g_B` on `𝔹^N \ A`. -/
theorem grauertBergmanMetric_blockUnitary {N n : ℕ} (hn : n ≤ N)
    (L : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    {z : EuclideanSpace ℂ (Fin N)} (hz : z ∈ ballMinusSubspace N n hn)
    (u v : EuclideanSpace ℂ (Fin N)) :
    grauertBergmanMetric N n hn (blockUnitary N n hn L z)
        (blockUnitary N n hn L u) (blockUnitary N n hn L v) =
      grauertBergmanMetric N n hn z u v := by
  have hLz : blockUnitary N n hn L z ∈ ballMinusSubspace N n hn :=
    mapsTo_blockUnitary_ballMinusSubspace hn L hz
  rw [grauertBergmanMetric_apply hLz, grauertBergmanMetric_apply hz,
    coordProj_blockUnitary, coordProj_blockUnitary, coordProj_blockUnitary,
    grauertMetric_linearIsometryEquiv L hz.2,
    bergmanMetric_linearIsometryEquiv (blockUnitary N n hn L) hz.1]

/-- Block-unitary invariance of `K^+_{g_B}` on `𝔹^N \ A`. -/
theorem maxHolomorphicSectionalCurvature_grauertBergmanMetric_blockUnitary {N n : ℕ} (hn : n ≤ N)
    (L : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    {z : EuclideanSpace ℂ (Fin N)} (hz : z ∈ ballMinusSubspace N n hn) :
    maxHolomorphicSectionalCurvature (grauertBergmanMetric N n hn) (blockUnitary N n hn L z) =
      maxHolomorphicSectionalCurvature (grauertBergmanMetric N n hn) z :=
  maxHolomorphicSectionalCurvature_linearIsometryEquiv
    (isKahlerPotentialMetricOn_grauertBergmanMetric N n hn) hz (blockUnitary N n hn L)
    (mapsTo_blockUnitary_ballMinusSubspace hn L)
    (mapsTo_blockUnitary_ballMinusSubspace hn L.symm)
    (fun _ hw u v ↦ grauertBergmanMetric_blockUnitary hn L hw u v)

/-- Block-unitary invariance of `K^-_{g_B}` on `𝔹^N \ A`. -/
theorem minHolomorphicSectionalCurvature_grauertBergmanMetric_blockUnitary {N n : ℕ} (hn : n ≤ N)
    (L : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    {z : EuclideanSpace ℂ (Fin N)} (hz : z ∈ ballMinusSubspace N n hn) :
    minHolomorphicSectionalCurvature (grauertBergmanMetric N n hn) (blockUnitary N n hn L z) =
      minHolomorphicSectionalCurvature (grauertBergmanMetric N n hn) z :=
  minHolomorphicSectionalCurvature_linearIsometryEquiv
    (isKahlerPotentialMetricOn_grauertBergmanMetric N n hn) hz (blockUnitary N n hn L)
    (mapsTo_blockUnitary_ballMinusSubspace hn L)
    (mapsTo_blockUnitary_ballMinusSubspace hn L.symm)
    (fun _ hw u v ↦ grauertBergmanMetric_blockUnitary hn L hw u v)

/-- Constancy of `K^+_{g_B}` on spheres in the coordinate slice `D_w \ A`. -/
theorem maxHolomorphicSectionalCurvature_grauertBergmanMetric_eq_of_slice_norm_eq
    {N n : ℕ} (hn : n ≤ N) {w z₁ z₂ : EuclideanSpace ℂ (Fin N)}
    (_hw : w ∈ subspaceA N n hn ∩ unitBall N)
    (hz₁ : z₁ ∈ sliceDw N n w \ subspaceA N n hn)
    (hz₂ : z₂ ∈ sliceDw N n w \ subspaceA N n hn)
    (hnorm : ‖coordProj N n hn z₁‖ = ‖coordProj N n hn z₂‖) :
    maxHolomorphicSectionalCurvature (grauertBergmanMetric N n hn) z₁ =
      maxHolomorphicSectionalCurvature (grauertBergmanMetric N n hn) z₂ := by
  obtain ⟨L, hL⟩ := exists_linearIsometryEquiv_map_eq hnorm
  have hmap : blockUnitary N n hn L z₁ = z₂ := by
    ext j
    by_cases hj : j.val < n
    · rw [blockUnitary_apply_lt hn L z₁ hj, hL]
      exact rfl
    · have hge : n ≤ j.val := not_lt.mp hj
      rw [blockUnitary_apply_ge hn L z₁ hge, hz₁.1.2 j hge, hz₂.1.2 j hge]
  have hz₁' : z₁ ∈ ballMinusSubspace N n hn := ⟨hz₁.1.1, hz₁.2⟩
  rw [← hmap, maxHolomorphicSectionalCurvature_grauertBergmanMetric_blockUnitary hn L hz₁']

end

end Papers.arxiv_2007_09491
