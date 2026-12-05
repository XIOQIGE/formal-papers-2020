module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Huang, Lvzhou Li, "Query complexity
   of unitary operation discrimination", arXiv:2012.02944, https://arxiv.org/abs/2012.02944,
   DOI: https://doi.org/10.1016/j.physa.2022.127863. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02944.Defs
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import CslibFrontier.Foundations.Quantum.Bipartite
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import TauCeti.Analysis.Matrix.Normal

/-!
# Unitary Fidelity, Spectral Arc Length, and Pure-State Trace Distance

Formalizes Section 2 (*Preliminaries*, Eqs. (1)–(7), Footnote 1) and the single-query
distinguishability criterion of Section 1 of Xiaowei Huang and Lvzhou Li, *Query complexity of
unitary operation discrimination* (`arXiv:2012.02944`):

- `exists_unitary_diagonal_of_mem_unitaryGroup`: spectral diagonalization of a unitary matrix
  `W = Q * diagonal d * Qᴴ` with unit-circle eigenvalues `‖d i‖ = 1` and `spectrum ℂ W = range d`.
- `numericalRange_eq_convexHull_spectrum`: the numerical range `{⟨ψ | W | ψ⟩ : ‖ψ‖ = 1}` equals
  the convex hull `convexHull ℝ (spectrum ℂ W)` (Eqs. (2)–(3)).
- `unitaryFidelity_eq_infDist_convexHull_spectrum` and
  `unitaryFidelity_eq_zero_iff_zero_mem_convexHull`:
  `F(U₁, U₂) = min_{P ∈ conv(S)} ‖0 - P‖` and attainment by a unit vector (Eqs. (4)–(5)).
- `unitaryFidelity_le_norm_inner_kronecker_one` and `unitaryFidelityAncilla_eq_unitaryFidelity`:
  ancilla-assisted fidelity coincides with `unitaryFidelity` (Footnote 1 and Lemma 2's step bound).
- `unitaryFidelity_eq_cos_half_eigenArcLength`, `unitaryFidelity_eq_zero_of_pi_le_eigenArcLength`,
  and `unitaryFidelity_eq_piecewise`: the exact piecewise formula relating `F(U₁, U₂)` to
  `Θ(U₁† U₂)` (Eq. (6)).
- `sqrt_one_sub_unitaryFidelity_sq_eq_sin` and
  `sqrt_one_sub_unitaryFidelity_sq_le_half_eigenArcLength`: `√(1 - F²(U₁, U₂)) ≤ Θ(U₁† U₂) / 2`
  (Eqs. (20)–(22)).
- `exists_orthogonal_unitary_apply_iff`: single-query perfect distinguishability holds iff
  `π ≤ Θ(U₁† U₂)` (Section 1).
- `pureStateTraceDist_eq_two_mul_sqrt_one_sub_norm_inner_sq`:
  `‖ |φ⟩⟨φ| - |ψ⟩⟨ψ| ‖_{tr} = 2 √(1 - |⟨φ|ψ⟩|²)` for unit states (Eq. (7)).
-/

public section

namespace Papers.arxiv_2012_02944

open Matrix Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

section SpectralDecomposition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every unitary matrix `W ∈ unitaryGroup ι ℂ` is unitarily diagonalizable with unit-modulus
eigenvalues forming its complex spectrum. -/
theorem exists_unitary_diagonal_of_mem_unitaryGroup {W : Matrix ι ι ℂ}
    (hW : W ∈ unitaryGroup ι ℂ) :
    ∃ (Q : Matrix ι ι ℂ) (d : ι → ℂ),
      Q ∈ unitaryGroup ι ℂ ∧
      (∀ i, ‖d i‖ = 1) ∧
      W = Q * diagonal d * Qᴴ ∧
      spectrum ℂ W = Set.range d := by
  have : IsStarNormal W := isStarNormal_of_mem_unitary hW
  obtain ⟨Q, hQ, d, hdiag⟩ := Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal W
  have hQQ : Q * Qᴴ = 1 := mem_unitaryGroup_iff.mp hQ
  have hQ'Q : Qᴴ * Q = 1 := mem_unitaryGroup_iff'.mp hQ
  have hW_eq : W = Q * diagonal d * Qᴴ := by
    calc W = 1 * W * 1 := by simp
      _ = (Q * Qᴴ) * W * (Q * Qᴴ) := by rw [hQQ]
      _ = Q * (Qᴴ * W * Q) * Qᴴ := by simp only [Matrix.mul_assoc]
      _ = Q * diagonal d * Qᴴ := by rw [← Matrix.star_eq_conjTranspose, hdiag]
  have hdiag_u : diagonal d ∈ unitary (Matrix ι ι ℂ) := by
    rw [← hdiag]
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem hQ) hW) hQ
  have hd_u : d ∈ unitary (ι → ℂ) := Matrix.diagonal_mem_unitary.mp hdiag_u
  have hd_norm : ∀ i, ‖d i‖ = 1 := by
    intro i
    have hi : star (d i) * d i = 1 := congrFun (Unitary.mem_iff.mp hd_u).1 i
    have hns : ‖d i‖ ^ 2 = 1 := by
      have h1 : (star (d i) * d i).re = 1 := by rw [hi]; simp
      rw [Complex.star_def, Complex.conj_mul'] at h1
      rw [← Complex.ofReal_pow, Complex.ofReal_re] at h1
      exact h1
    nlinarith [norm_nonneg (d i)]
  have hspec : spectrum ℂ W = Set.range d := by
    have hconj : W = Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) ⟨Q, hQ⟩ (diagonal d) := by
      rw [Unitary.conjStarAlgAut_apply]
      exact hW_eq
    rw [hconj, AlgEquiv.spectrum_eq, spectrum_diagonal]
  exact ⟨Q, d, hQ, hd_norm, hW_eq, hspec⟩

/-- Every element of the spectrum of a unitary matrix lies on the unit circle. -/
theorem norm_eq_one_of_mem_spectrum_unitary {W : Matrix ι ι ℂ} (hW : W ∈ unitaryGroup ι ℂ)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ W) : ‖μ‖ = 1 := by
  obtain ⟨_, d, _, hd, _, hspec⟩ := exists_unitary_diagonal_of_mem_unitaryGroup hW
  rw [hspec] at hμ
  obtain ⟨i, rfl⟩ := hμ
  exact hd i

/-- The spectrum of a unitary matrix on a finite index type is finite. -/
theorem finite_spectrum_of_mem_unitaryGroup {W : Matrix ι ι ℂ} (hW : W ∈ unitaryGroup ι ℂ) :
    (spectrum ℂ W).Finite := by
  obtain ⟨_, d, _, _, _, hspec⟩ := exists_unitary_diagonal_of_mem_unitaryGroup hW
  rw [hspec]
  exact Set.finite_range d

/-- The spectrum of a unitary matrix on a nonempty finite index type is nonempty. -/
theorem nonempty_spectrum_of_mem_unitaryGroup [Nonempty ι] {W : Matrix ι ι ℂ}
    (hW : W ∈ unitaryGroup ι ℂ) : (spectrum ℂ W).Nonempty := by
  obtain ⟨_, d, _, _, _, hspec⟩ := exists_unitary_diagonal_of_mem_unitaryGroup hW
  rw [hspec]
  exact Set.range_nonempty d

private lemma inner_diagonal_toEuclideanLin (d : ι → ℂ) (v : EuclideanSpace ℂ ι) :
    inner ℂ v ((diagonal d).toEuclideanLin v) = ∑ i : ι, (‖v.ofLp i‖ ^ 2 : ℝ) • d i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (diagonal d *ᵥ v.ofLp) ⬝ᵥ star v.ofLp = _
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.real_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  ring

omit [DecidableEq ι] in
private lemma convexHull_range_eq_probSum (d : ι → ℂ) :
    convexHull ℝ (Set.range d) =
      { z : ℂ | ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∑ i, p i • d i = z } := by
  classical
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨j, rfl⟩
      refine ⟨fun i => if i = j then 1 else 0, ?_, ?_, ?_⟩
      · intro i; dsimp only; split_ifs <;> norm_num
      · simp
      · simp
    · rintro x ⟨p, hp0, hpsum, rfl⟩ y ⟨q, hq0, hqsum, rfl⟩ a b ha hb hab
      refine ⟨fun i => a * p i + b * q i, ?_, ?_, ?_⟩
      · intro i; dsimp only; exact add_nonneg (mul_nonneg ha (hp0 i)) (mul_nonneg hb (hq0 i))
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hpsum, hqsum, mul_one, hab]
      · simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
  · rintro z ⟨p, hp0, hpsum, rfl⟩
    exact (convex_convexHull ℝ (Set.range d)).sum_mem (fun i _ => hp0 i) hpsum
      (fun i _ => subset_convexHull ℝ (Set.range d) ⟨i, rfl⟩)

/-- The numerical range `{⟨ψ | W | ψ⟩ : ‖ψ‖ = 1}` of a unitary matrix `W` equals the convex hull
of its eigenvalues (Eqs. (2)–(3), `main.tex:157-171`). -/
theorem numericalRange_eq_convexHull_spectrum {W : Matrix ι ι ℂ} (hW : W ∈ unitaryGroup ι ℂ) :
    { z : ℂ | ∃ ψ : EuclideanSpace ℂ ι, ‖ψ‖ = 1 ∧ z = inner ℂ ψ (W.toEuclideanLin ψ) } =
      convexHull ℝ (spectrum ℂ W) := by
  obtain ⟨Q, d, hQ, _, hW_eq, hspec⟩ := exists_unitary_diagonal_of_mem_unitaryGroup hW
  rw [hspec, convexHull_range_eq_probSum]
  have hQ_star : Qᴴ ∈ unitaryGroup ι ℂ := Unitary.star_mem hQ
  ext z
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    let v : EuclideanSpace ℂ ι := Qᴴ.toEuclideanLin ψ
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_toEuclideanLin_of_mem_unitaryGroup hQ_star, hψ]
    have hv_sum : ∑ i : ι, ‖v.ofLp i‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hv_norm, one_pow]
    refine ⟨fun i => ‖v.ofLp i‖ ^ 2, fun i => sq_nonneg _, hv_sum, ?_⟩
    rw [← inner_diagonal_toEuclideanLin d v]
    have hcomp : W.toEuclideanLin ψ = Q.toEuclideanLin ((diagonal d).toEuclideanLin v) := by
      rw [hW_eq]
      change Matrix.toLpLin 2 2 (Q * diagonal d * Qᴴ) ψ =
        Matrix.toLpLin 2 2 Q (Matrix.toLpLin 2 2 (diagonal d) (Matrix.toLpLin 2 2 Qᴴ ψ))
      simp only [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [hcomp, ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_conjTranspose]
  · rintro ⟨p, hp0, hpsum, rfl⟩
    let v : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i => (Real.sqrt (p i) : ℂ))
    let ψ : EuclideanSpace ℂ ι := Q.toEuclideanLin v
    have hv_norm : ‖v‖ = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [v, Complex.norm_real, Real.norm_eq_abs,
          sq_abs, Real.sq_sqrt (hp0 _), hpsum]
      nlinarith [norm_nonneg v]
    have hψ_norm : ‖ψ‖ = 1 := by
      rw [norm_toEuclideanLin_of_mem_unitaryGroup hQ, hv_norm]
    refine ⟨ψ, hψ_norm, ?_⟩
    have hQ'ψ : Qᴴ.toEuclideanLin ψ = v := by
      change Matrix.toLpLin 2 2 Qᴴ (Matrix.toLpLin 2 2 Q v) = v
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, ← Matrix.star_eq_conjTranspose,
        mem_unitaryGroup_iff'.mp hQ, Matrix.toLpLin_one, LinearMap.id_apply]
    have hWψ : W.toEuclideanLin ψ = Q.toEuclideanLin ((diagonal d).toEuclideanLin v) := by
      rw [hW_eq]
      change Matrix.toLpLin 2 2 (Q * diagonal d * Qᴴ) ψ = _
      simp only [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      exact congrArg (fun x => Q.toEuclideanLin ((diagonal d).toEuclideanLin x)) hQ'ψ
    rw [hWψ, inner_toEuclideanLin_of_mem_unitaryGroup hQ, inner_diagonal_toEuclideanLin]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [v, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hp0 i)]

/-- Unitary fidelity equals the Euclidean distance from the origin to the convex hull of the
spectrum of `U₁† U₂` (Eq. (4), `main.tex:169`). -/
theorem unitaryFidelity_eq_infDist_convexHull_spectrum [Nonempty ι]
    {U₁ U₂ : Matrix ι ι ℂ} (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ) :
    unitaryFidelity U₁ U₂ = Metric.infDist (0 : ℂ) (convexHull ℝ (spectrum ℂ (U₁ᴴ * U₂))) := by
  have hW : U₁ᴴ * U₂ ∈ unitaryGroup ι ℂ := Submonoid.mul_mem _ (Unitary.star_mem hU₁) hU₂
  have hS_ne : (convexHull ℝ (spectrum ℂ (U₁ᴴ * U₂))).Nonempty :=
    (nonempty_spectrum_of_mem_unitaryGroup hW).convexHull
  have hnum := numericalRange_eq_convexHull_spectrum hW
  apply le_antisymm
  · rw [Metric.infDist_eq_iInf]
    have : Nonempty (convexHull ℝ (spectrum ℂ (U₁ᴴ * U₂))) := hS_ne.to_subtype
    refine le_ciInf fun z => ?_
    rcases z with ⟨z_val, hz⟩
    rw [← hnum] at hz
    obtain ⟨ψ, hψ, hψ_eq⟩ := hz
    change unitaryFidelity U₁ U₂ ≤ dist (0 : ℂ) z_val
    rw [dist_zero_left, hψ_eq]
    exact unitaryFidelity_le_norm_inner U₁ U₂ hψ
  · refine le_unitaryFidelity U₁ U₂ fun ψ hψ => ?_
    have hz : inner ℂ ψ ((U₁ᴴ * U₂).toEuclideanLin ψ) ∈
        convexHull ℝ (spectrum ℂ (U₁ᴴ * U₂)) := by
      rw [← hnum]
      exact ⟨ψ, hψ, rfl⟩
    rw [← dist_zero_left]
    exact Metric.infDist_le_dist_of_mem hz

/-- Unitary fidelity is attained by some unit state `|ψ⟩`. -/
theorem exists_unit_vector_norm_inner_eq_unitaryFidelity [Nonempty ι]
    {U₁ U₂ : Matrix ι ι ℂ} (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ) :
    ∃ ψ : EuclideanSpace ℂ ι,
      ‖ψ‖ = 1 ∧ ‖inner ℂ ψ ((U₁ᴴ * U₂).toEuclideanLin ψ)‖ = unitaryFidelity U₁ U₂ := by
  have hW : U₁ᴴ * U₂ ∈ unitaryGroup ι ℂ := Submonoid.mul_mem _ (Unitary.star_mem hU₁) hU₂
  have hcomp : IsCompact (convexHull ℝ (spectrum ℂ (U₁ᴴ * U₂))) :=
    (finite_spectrum_of_mem_unitaryGroup hW).isCompact_convexHull (𝕜 := ℝ)
  have hne : (convexHull ℝ (spectrum ℂ (U₁ᴴ * U₂))).Nonempty :=
    (nonempty_spectrum_of_mem_unitaryGroup hW).convexHull
  obtain ⟨z, hz, hdist⟩ := hcomp.exists_infDist_eq_dist hne (0 : ℂ)
  rw [← unitaryFidelity_eq_infDist_convexHull_spectrum hU₁ hU₂, dist_zero_left] at hdist
  rw [← numericalRange_eq_convexHull_spectrum hW] at hz
  obtain ⟨ψ, hψ, rfl⟩ := hz
  exact ⟨ψ, hψ, hdist.symm⟩

/-- `unitaryFidelity` is nonnegative. -/
theorem unitaryFidelity_nonneg [Nonempty ι] {U₁ U₂ : Matrix ι ι ℂ}
    (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ) :
    0 ≤ unitaryFidelity U₁ U₂ := by
  rw [unitaryFidelity_eq_infDist_convexHull_spectrum hU₁ hU₂]
  exact Metric.infDist_nonneg

/-- `unitaryFidelity` is at most `1`. -/
theorem unitaryFidelity_le_one [Nonempty ι] {U₁ U₂ : Matrix ι ι ℂ}
    (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ) :
    unitaryFidelity U₁ U₂ ≤ 1 := by
  have hW : U₁ᴴ * U₂ ∈ unitaryGroup ι ℂ := Submonoid.mul_mem _ (Unitary.star_mem hU₁) hU₂
  obtain ⟨μ, hμ⟩ := nonempty_spectrum_of_mem_unitaryGroup hW
  rw [unitaryFidelity_eq_infDist_convexHull_spectrum hU₁ hU₂]
  calc Metric.infDist (0 : ℂ) (convexHull ℝ (spectrum ℂ (U₁ᴴ * U₂)))
      ≤ dist (0 : ℂ) μ := Metric.infDist_le_dist_of_mem (subset_convexHull ℝ _ hμ)
    _ = ‖μ‖ := dist_zero_left μ
    _ = 1 := norm_eq_one_of_mem_spectrum_unitary hW hμ

/-- `F(U₁, U₂) = 0` if and only if the origin lies in the convex hull of the spectrum of `U₁† U₂`
(Eq. (5), `main.tex:180-184`). -/
theorem unitaryFidelity_eq_zero_iff_zero_mem_convexHull [Nonempty ι]
    {U₁ U₂ : Matrix ι ι ℂ} (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ) :
    unitaryFidelity U₁ U₂ = 0 ↔ (0 : ℂ) ∈ convexHull ℝ (spectrum ℂ (U₁ᴴ * U₂)) := by
  have hW : U₁ᴴ * U₂ ∈ unitaryGroup ι ℂ := Submonoid.mul_mem _ (Unitary.star_mem hU₁) hU₂
  have hclosed : IsClosed (convexHull ℝ (spectrum ℂ (U₁ᴴ * U₂))) :=
    ((finite_spectrum_of_mem_unitaryGroup hW).isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hne : (convexHull ℝ (spectrum ℂ (U₁ᴴ * U₂))).Nonempty :=
    (nonempty_spectrum_of_mem_unitaryGroup hW).convexHull
  rw [unitaryFidelity_eq_infDist_convexHull_spectrum hU₁ hU₂,
    ← Metric.mem_closure_iff_infDist_zero hne, hclosed.closure_eq]

/-- Footnote 1 / Lemma 2 bound: for any finite ancilla space `ℂ^κ` and any unit state `|Φ⟩` on
`ℂ^(ι × κ)`, `F(U₁, U₂) ≤ |⟨Φ | (U₁† U₂ ⊗ I_κ) | Φ⟩|`. -/
theorem unitaryFidelity_le_norm_inner_kronecker_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    {U₁ U₂ : Matrix ι ι ℂ} (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ)
    {Φ : EuclideanSpace ℂ (ι × κ)} (hΦ : ‖Φ‖ = 1) :
    unitaryFidelity U₁ U₂ ≤
      ‖inner ℂ Φ (((U₁ᴴ * U₂) ⊗ₖ (1 : Matrix κ κ ℂ)).toEuclideanLin Φ)‖ := by
  have hne_prod : Nonempty (ι × κ) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : Φ = 0 := Subsingleton.elim Φ 0
    rw [h0, norm_zero] at hΦ
    exact zero_ne_one hΦ
  have : Nonempty ι := ⟨(Classical.arbitrary (ι × κ)).1⟩
  have hW : U₁ᴴ * U₂ ∈ unitaryGroup ι ℂ := Submonoid.mul_mem _ (Unitary.star_mem hU₁) hU₂
  obtain ⟨Q, d, hQ, _, hW_eq, hspec⟩ := exists_unitary_diagonal_of_mem_unitaryGroup hW
  have hQ_star : Qᴴ ∈ unitaryGroup ι ℂ := Unitary.star_mem hQ
  have hQ1 : (Q ⊗ₖ (1 : Matrix κ κ ℂ)) ∈ unitaryGroup (ι × κ) ℂ :=
    kronecker_one_mem_unitaryGroup hQ
  have hQ1_star : (Qᴴ ⊗ₖ (1 : Matrix κ κ ℂ)) ∈ unitaryGroup (ι × κ) ℂ :=
    kronecker_one_mem_unitaryGroup hQ_star
  let v : EuclideanSpace ℂ (ι × κ) := (Qᴴ ⊗ₖ (1 : Matrix κ κ ℂ)).toEuclideanLin Φ
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_toEuclideanLin_of_mem_unitaryGroup hQ1_star, hΦ]
  have hfact : (U₁ᴴ * U₂) ⊗ₖ (1 : Matrix κ κ ℂ) =
      (Q ⊗ₖ (1 : Matrix κ κ ℂ)) * (diagonal d ⊗ₖ (1 : Matrix κ κ ℂ)) *
        (Qᴴ ⊗ₖ (1 : Matrix κ κ ℂ)) := by
    rw [hW_eq, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one]
  have hdiag_kron : diagonal d ⊗ₖ (1 : Matrix κ κ ℂ) =
      diagonal (fun p : ι × κ => d p.1) := by
    ext p q
    by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2
    · have hpq : p = q := Prod.ext h1 h2
      subst hpq
      simp [Matrix.kroneckerMap_apply]
    · have hpq : p ≠ q := fun h => h2 (congrArg Prod.snd h)
      simp [Matrix.kroneckerMap_apply, h2, hpq]
    · have hpq : p ≠ q := fun h => h1 (congrArg Prod.fst h)
      simp [Matrix.kroneckerMap_apply, h1, hpq]
    · have hpq : p ≠ q := fun h => h1 (congrArg Prod.fst h)
      simp [Matrix.kroneckerMap_apply, h1, hpq]
  have hinner : inner ℂ Φ (((U₁ᴴ * U₂) ⊗ₖ (1 : Matrix κ κ ℂ)).toEuclideanLin Φ) =
      ∑ i : ι, (∑ j : κ, ‖v.ofLp (i, j)‖ ^ 2) • d i := by
    have hcomp : ((U₁ᴴ * U₂) ⊗ₖ (1 : Matrix κ κ ℂ)).toEuclideanLin Φ =
        (Q ⊗ₖ (1 : Matrix κ κ ℂ)).toEuclideanLin
          ((diagonal (fun p : ι × κ => d p.1)).toEuclideanLin v) := by
      rw [hfact, hdiag_kron]
      change Matrix.toLpLin 2 2 _ Φ = Matrix.toLpLin 2 2 _ (Matrix.toLpLin 2 2 _ _)
      simp only [Matrix.toLpLin_mul_same, LinearMap.comp_apply, v]
    have hadj : (Q ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ = Qᴴ ⊗ₖ (1 : Matrix κ κ ℂ) := by
      rw [conjTranspose_kronecker, conjTranspose_one]
    rw [hcomp, ← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      hadj]
    change inner ℂ v ((diagonal (fun p : ι × κ => d p.1)).toEuclideanLin v) = _
    rw [inner_diagonal_toEuclideanLin, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_smul]
  have hmem : inner ℂ Φ (((U₁ᴴ * U₂) ⊗ₖ (1 : Matrix κ κ ℂ)).toEuclideanLin Φ) ∈
      convexHull ℝ (spectrum ℂ (U₁ᴴ * U₂)) := by
    rw [hinner, hspec, convexHull_range_eq_probSum]
    refine ⟨fun i => ∑ j : κ, ‖v.ofLp (i, j)‖ ^ 2, ?_, ?_, rfl⟩
    · intro i; exact Finset.sum_nonneg fun j _ => sq_nonneg _
    · have hsum_prod : (∑ i : ι, ∑ j : κ, ‖v.ofLp (i, j)‖ ^ 2) =
          ∑ p : ι × κ, ‖v.ofLp p‖ ^ 2 :=
        (Fintype.sum_prod_type (fun p : ι × κ => ‖v.ofLp p‖ ^ 2)).symm
      rw [hsum_prod, ← EuclideanSpace.norm_sq_eq, hv_norm, one_pow]
  rw [unitaryFidelity_eq_infDist_convexHull_spectrum hU₁ hU₂, ← dist_zero_left]
  exact Metric.infDist_le_dist_of_mem hmem

/-- Footnote 1: adding any nonempty finite ancilla register leaves unitary fidelity unchanged. -/
theorem unitaryFidelityAncilla_eq_unitaryFidelity {κ : Type*} [Fintype κ] [Nonempty κ]
    [DecidableEq κ] [Nonempty ι] {U₁ U₂ : Matrix ι ι ℂ}
    (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ) :
    unitaryFidelityAncilla κ U₁ U₂ = unitaryFidelity U₁ U₂ := by
  let k₀ : κ := Classical.arbitrary κ
  apply le_antisymm
  · obtain ⟨ψ, hψ, hfid⟩ := exists_unit_vector_norm_inner_eq_unitaryFidelity hU₁ hU₂
    let Φ : EuclideanSpace ℂ (ι × κ) := prodState ψ (ket k₀)
    have hΦ : ‖Φ‖ = 1 := by
      rw [norm_prodState, hψ, norm_ket, mul_one]
    have hmul : ((U₁ᴴ * U₂) ⊗ₖ (1 : Matrix κ κ ℂ)).toEuclideanLin Φ =
        prodState ((U₁ᴴ * U₂).toEuclideanLin ψ) (ket k₀) := by
      ext p
      change (((U₁ᴴ * U₂) ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ (prodState ψ (ket k₀)).ofLp) p = _
      rw [kronecker_mulVec_prodState, Matrix.one_mulVec, prodState_apply]
      rfl
    have hinner : inner ℂ Φ (((U₁ᴴ * U₂) ⊗ₖ (1 : Matrix κ κ ℂ)).toEuclideanLin Φ) =
        inner ℂ ψ ((U₁ᴴ * U₂).toEuclideanLin ψ) := by
      rw [hmul, inner_prodState, inner_self_eq_norm_sq_to_K, norm_ket]
      simp
    calc unitaryFidelityAncilla κ U₁ U₂
        ≤ ‖inner ℂ Φ (((U₁ᴴ * U₂) ⊗ₖ (1 : Matrix κ κ ℂ)).toEuclideanLin Φ)‖ :=
          unitaryFidelityAncilla_le_norm_inner U₁ U₂ hΦ
      _ = unitaryFidelity U₁ U₂ := by rw [hinner, hfid]
  · exact le_unitaryFidelityAncilla U₁ U₂ fun Φ hΦ =>
      unitaryFidelity_le_norm_inner_kronecker_one hU₁ hU₂ hΦ

end SpectralDecomposition

section EigenArcLength

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Counterclockwise angular offset in `[0, 2π)` from `z₀` to `z` on the unit circle. -/
private noncomputable def arcOffset (z₀ z : ℂ) : ℝ :=
  if 0 ≤ Complex.arg (z / z₀) then Complex.arg (z / z₀)
  else Complex.arg (z / z₀) + 2 * Real.pi

private lemma arcOffset_nonneg (z₀ z : ℂ) : 0 ≤ arcOffset z₀ z := by
  unfold arcOffset
  have harg := Complex.arg_mem_Ioc (z / z₀)
  split_ifs with h
  · exact h
  · linarith [harg.1, Real.pi_pos]

private lemma arcOffset_lt_two_pi (z₀ z : ℂ) : arcOffset z₀ z < 2 * Real.pi := by
  unfold arcOffset
  have harg := Complex.arg_mem_Ioc (z / z₀)
  split_ifs with h
  · linarith [harg.2, Real.pi_pos]
  · linarith

private lemma arcOffset_self {z₀ : ℂ} (hz₀ : z₀ ≠ 0) : arcOffset z₀ z₀ = 0 := by
  unfold arcOffset
  simp [div_self hz₀]

private lemma mul_exp_arcOffset {z₀ z : ℂ} (hz₀ : ‖z₀‖ = 1) (hz : ‖z‖ = 1) :
    z₀ * Complex.exp (Complex.I * (arcOffset z₀ z : ℂ)) = z := by
  have hz₀_ne : z₀ ≠ 0 := by intro h; rw [h, norm_zero] at hz₀; exact zero_ne_one hz₀
  have hnorm : ‖z / z₀‖ = 1 := by rw [norm_div, hz, hz₀, div_one]
  have hexp : Complex.exp (Complex.I * (arcOffset z₀ z : ℂ)) =
      Complex.exp ((Complex.arg (z / z₀) : ℂ) * Complex.I) := by
    unfold arcOffset
    split_ifs with h
    · rw [mul_comm]
    · push_cast
      rw [mul_add, Complex.exp_add]
      have h2pi : Complex.exp (Complex.I * (2 * Real.pi : ℂ)) = 1 := by
        rw [mul_comm, Complex.exp_two_pi_mul_I]
      rw [h2pi, mul_one, mul_comm]
  rw [hexp]
  have hrepr := Complex.norm_mul_exp_arg_mul_I (z / z₀)
  rw [hnorm, Complex.ofReal_one, one_mul] at hrepr
  rw [hrepr, mul_div_cancel₀ _ hz₀_ne]

private lemma eq_arcOffset_of_mul_exp {z₀ z : ℂ} {t : ℝ}
    (hz₀ : ‖z₀‖ = 1) (hz : ‖z‖ = 1)
    (ht0 : 0 ≤ t) (ht2 : t < 2 * Real.pi)
    (heq : z = z₀ * Complex.exp (Complex.I * (t : ℂ))) :
    t = arcOffset z₀ z := by
  have hz₀_ne : z₀ ≠ 0 := by intro h; rw [h, norm_zero] at hz₀; exact zero_ne_one hz₀
  have h1 : Complex.exp (Complex.I * (t : ℂ)) = Complex.exp (Complex.I * (arcOffset z₀ z : ℂ)) := by
    apply mul_left_cancel₀ hz₀_ne
    rw [← heq, mul_exp_arcOffset hz₀ hz]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h1
  have hreal : t = arcOffset z₀ z + (n : ℝ) * (2 * Real.pi) := by
    have hmul : ((n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im = (n : ℝ) * (2 * Real.pi) := by
      have : (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
          (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.mul_I_im, Complex.ofReal_re]
    have hleft : (Complex.I * (t : ℂ)).im = t := by simp
    have hright : (Complex.I * (arcOffset z₀ z : ℂ)).im = arcOffset z₀ z := by simp
    have him2 := congrArg Complex.im hn
    rw [Complex.add_im, hleft, hright, hmul] at him2
    exact him2
  have hn0 : n = 0 := by
    have hlo : 0 ≤ arcOffset z₀ z := arcOffset_nonneg z₀ z
    have hhi : arcOffset z₀ z < 2 * Real.pi := arcOffset_lt_two_pi z₀ z
    have hpi : 0 < 2 * Real.pi := by positivity
    have h1 : -1 < (n : ℝ) := by nlinarith
    have h2 : (n : ℝ) < 1 := by nlinarith
    have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
    have h2' : n < (1 : ℤ) := by exact_mod_cast h2
    omega
  rw [hreal, hn0]
  simp

private lemma eq_exp_I_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) :
    z = Complex.exp (Complex.I * (Complex.arg z : ℂ)) := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul, mul_comm] at h
  exact h.symm

/-- For a unitary matrix `W` on a nonempty finite index type, `eigenArcLength W` is nonnegative,
strictly less than `2π`, and attained by a closed arc whose two endpoints both lie in
`spectrum ℂ W`. -/
theorem exists_minimal_arc_of_mem_unitaryGroup [Nonempty ι] {W : Matrix ι ι ℂ}
    (hW : W ∈ unitaryGroup ι ℂ) :
    0 ≤ eigenArcLength W ∧
    eigenArcLength W < 2 * Real.pi ∧
    ∃ α : ℝ,
      spectrum ℂ W ⊆ unitCircleArc α (eigenArcLength W) ∧
      Complex.exp (Complex.I * (α : ℂ)) ∈ spectrum ℂ W ∧
      Complex.exp (Complex.I * ((α + eigenArcLength W : ℝ) : ℂ)) ∈ spectrum ℂ W := by
  let S : Finset ℂ := (finite_spectrum_of_mem_unitaryGroup hW).toFinset
  have hS_mem : ∀ z, z ∈ S ↔ z ∈ spectrum ℂ W := fun z =>
    Set.Finite.mem_toFinset _
  have hS_ne : S.Nonempty := by
    obtain ⟨μ, hμ⟩ := nonempty_spectrum_of_mem_unitaryGroup hW
    exact ⟨μ, (hS_mem μ).mpr hμ⟩
  let maxOff (z₀ : ℂ) : ℝ := S.sup' hS_ne (fun z => arcOffset z₀ z)
  obtain ⟨z₀, hz₀S, hmin⟩ := S.exists_min_image maxOff hS_ne
  obtain ⟨z₁, hz₁S, hmax⟩ := S.exists_max_image (fun z => arcOffset z₀ z) hS_ne
  have hmax_eq : maxOff z₀ = arcOffset z₀ z₁ := by
    apply le_antisymm
    · exact Finset.sup'_le hS_ne _ fun z hz => hmax z hz
    · exact Finset.le_sup' (fun z => arcOffset z₀ z) hz₁S
  set L₀ : ℝ := maxOff z₀
  have hL₀_nn : 0 ≤ L₀ := by rw [hmax_eq]; exact arcOffset_nonneg z₀ z₁
  have hL₀_lt : L₀ < 2 * Real.pi := by rw [hmax_eq]; exact arcOffset_lt_two_pi z₀ z₁
  have hz₀_norm : ‖z₀‖ = 1 := norm_eq_one_of_mem_spectrum_unitary hW ((hS_mem z₀).mp hz₀S)
  have hz₁_norm : ‖z₁‖ = 1 := norm_eq_one_of_mem_spectrum_unitary hW ((hS_mem z₁).mp hz₁S)
  let α₀ : ℝ := Complex.arg z₀
  have hz₀_exp : Complex.exp (Complex.I * (α₀ : ℂ)) = z₀ := (eq_exp_I_of_norm_one hz₀_norm).symm
  have hz₁_exp : Complex.exp (Complex.I * ((α₀ + L₀ : ℝ) : ℂ)) = z₁ := by
    push_cast
    rw [mul_add, Complex.exp_add, hz₀_exp, hmax_eq, mul_exp_arcOffset hz₀_norm hz₁_norm]
  have hcover : spectrum ℂ W ⊆ unitCircleArc α₀ L₀ := by
    intro z hz
    rw [mem_unitCircleArc_iff]
    have hzS : z ∈ S := (hS_mem z).mpr hz
    have hz_norm : ‖z‖ = 1 := norm_eq_one_of_mem_spectrum_unitary hW hz
    refine ⟨α₀ + arcOffset z₀ z, ⟨by linarith [arcOffset_nonneg z₀ z], ?_⟩, ?_⟩
    · have hle : arcOffset z₀ z ≤ L₀ := Finset.le_sup' (fun w => arcOffset z₀ w) hzS
      linarith
    · push_cast
      rw [mul_add, Complex.exp_add, hz₀_exp, mul_exp_arcOffset hz₀_norm hz_norm]
  have hΘ_eq : eigenArcLength W = L₀ := by
    apply le_antisymm
    · exact eigenArcLength_le W hL₀_nn hcover
    · refine le_eigenArcLength W ⟨L₀, hL₀_nn, α₀, hcover⟩ ?_
      intro L hL0 α hα
      by_cases hL2 : 2 * Real.pi ≤ L
      · linarith
      · push Not at hL2
        have hangle : ∀ z ∈ S, ∃ t ∈ Set.Icc (0 : ℝ) L,
            z = Complex.exp (Complex.I * ((α + t : ℝ) : ℂ)) := by
          intro z hz
          obtain ⟨θ, ⟨h1, h2⟩, rfl⟩ := mem_unitCircleArc_iff.mp (hα ((hS_mem z).mp hz))
          exact ⟨θ - α, ⟨by linarith, by linarith⟩, by congr 2; push_cast; ring⟩
        let φ (z : ℂ) : ℝ := if h : z ∈ S then (hangle z h).choose else 0
        have hφ_mem : ∀ z (hz : z ∈ S), φ z ∈ Set.Icc (0 : ℝ) L := fun z hz => by
          simp only [φ, hz, ↓reduceDIte]
          exact (hangle z hz).choose_spec.1
        have hφ_eq : ∀ z (hz : z ∈ S),
            z = Complex.exp (Complex.I * ((α + φ z : ℝ) : ℂ)) := fun z hz => by
          simp only [φ, hz, ↓reduceDIte]
          exact (hangle z hz).choose_spec.2
        obtain ⟨w₀, hw₀S, hw₀_min⟩ := S.exists_min_image φ hS_ne
        have hw₀_norm : ‖w₀‖ = 1 :=
          norm_eq_one_of_mem_spectrum_unitary hW ((hS_mem w₀).mp hw₀S)
        have hmax_le : maxOff w₀ ≤ L := by
          refine Finset.sup'_le hS_ne _ fun z hz => ?_
          have hz_norm : ‖z‖ = 1 :=
            norm_eq_one_of_mem_spectrum_unitary hW ((hS_mem z).mp hz)
          have hdiff0 : 0 ≤ φ z - φ w₀ := sub_nonneg.mpr (hw₀_min z hz)
          have hdiffL : φ z - φ w₀ ≤ L := by
            linarith [(hφ_mem z hz).2, (hφ_mem w₀ hw₀S).1]
          have hdiff2 : φ z - φ w₀ < 2 * Real.pi := lt_of_le_of_lt hdiffL hL2
          have hmul : z = w₀ * Complex.exp (Complex.I * ((φ z - φ w₀ : ℝ) : ℂ)) := by
            set tz := φ z
            set tw := φ w₀
            calc z = Complex.exp (Complex.I * ((α + tz : ℝ) : ℂ)) := hφ_eq z hz
              _ = Complex.exp (Complex.I * ((α + tw : ℝ) : ℂ)) *
                    Complex.exp (Complex.I * ((tz - tw : ℝ) : ℂ)) := by
                    rw [← Complex.exp_add]; congr 1; push_cast; ring
              _ = w₀ * Complex.exp (Complex.I * ((tz - tw : ℝ) : ℂ)) := by
                    rw [← hφ_eq w₀ hw₀S]
          have hoff := eq_arcOffset_of_mul_exp hw₀_norm hz_norm hdiff0 hdiff2 hmul
          linarith
        exact (hmin w₀ hw₀S).trans hmax_le
  rw [hΘ_eq]
  exact ⟨hL₀_nn, hL₀_lt, α₀, hcover, hz₀_exp ▸ (hS_mem z₀).mp hz₀S,
    hz₁_exp ▸ (hS_mem z₁).mp hz₁S⟩

/-- `eigenArcLength W` is nonnegative for any unitary matrix `W` on a nonempty index type. -/
theorem eigenArcLength_nonneg [Nonempty ι] {W : Matrix ι ι ℂ} (hW : W ∈ unitaryGroup ι ℂ) :
    0 ≤ eigenArcLength W :=
  (exists_minimal_arc_of_mem_unitaryGroup hW).1

/-- `eigenArcLength W < 2π` for any unitary matrix `W` on a nonempty finite index type. -/
theorem eigenArcLength_lt_two_pi [Nonempty ι] {W : Matrix ι ι ℂ} (hW : W ∈ unitaryGroup ι ℂ) :
    eigenArcLength W < 2 * Real.pi :=
  (exists_minimal_arc_of_mem_unitaryGroup hW).2.1

/-- Eq. (6), Case 1: if `Θ(U₁† U₂) < π`, then `F(U₁, U₂) = cos(Θ(U₁† U₂) / 2)`. -/
theorem unitaryFidelity_eq_cos_half_eigenArcLength [Nonempty ι]
    {U₁ U₂ : Matrix ι ι ℂ} (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ)
    (hΘ : eigenArcLength (U₁ᴴ * U₂) < Real.pi) :
    unitaryFidelity U₁ U₂ = Real.cos (eigenArcLength (U₁ᴴ * U₂) / 2) := by
  have hW : U₁ᴴ * U₂ ∈ unitaryGroup ι ℂ := Submonoid.mul_mem _ (Unitary.star_mem hU₁) hU₂
  obtain ⟨hL0, _, α, hcover, hleft, hright⟩ := exists_minimal_arc_of_mem_unitaryGroup hW
  set L := eigenArcLength (U₁ᴴ * U₂)
  let β : ℝ := α + L / 2
  let rot : ℂ := Complex.exp (Complex.I * ((-β : ℝ) : ℂ))
  have hrot_norm : ‖rot‖ = 1 := by
    simpa [rot, mul_comm] using Complex.norm_exp_ofReal_mul_I (-β)
  have hcos_nn : 0 ≤ Real.cos (L / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  rw [unitaryFidelity_eq_infDist_convexHull_spectrum hU₁ hU₂]
  apply le_antisymm
  · let M : ℂ := ((1 / 2 : ℝ) • Complex.exp (Complex.I * (α : ℂ))) +
        ((1 / 2 : ℝ) • Complex.exp (Complex.I * ((α + L : ℝ) : ℂ)))
    have hM_mem : M ∈ convexHull ℝ (spectrum ℂ (U₁ᴴ * U₂)) :=
      (convex_convexHull ℝ (spectrum ℂ (U₁ᴴ * U₂)))
        (subset_convexHull ℝ _ hleft) (subset_convexHull ℝ _ hright)
        (by norm_num) (by norm_num) (by norm_num)
    have hrotM : rot * M = (Real.cos (L / 2) : ℂ) := by
      have h1 : rot * Complex.exp (Complex.I * (α : ℂ)) =
          Complex.exp (((-(L / 2) : ℝ) : ℂ) * Complex.I) := by
        dsimp only [rot, β]
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      have h2 : rot * Complex.exp (Complex.I * ((α + L : ℝ) : ℂ)) =
          Complex.exp (((L / 2 : ℝ) : ℂ) * Complex.I) := by
        dsimp only [rot, β]
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      dsimp only [M]
      rw [mul_add, Complex.real_smul, Complex.real_smul,
        mul_left_comm rot ((1 / 2 : ℝ) : ℂ), mul_left_comm rot ((1 / 2 : ℝ) : ℂ),
        h1, h2, Complex.ofReal_cos, Complex.cos]
      push_cast
      ring_nf
    have hM_norm : ‖M‖ = Real.cos (L / 2) := by
      calc ‖M‖ = ‖rot‖ * ‖M‖ := by rw [hrot_norm, one_mul]
        _ = ‖rot * M‖ := (norm_mul rot M).symm
        _ = ‖(Real.cos (L / 2) : ℂ)‖ := by rw [hrotM]
        _ = Real.cos (L / 2) := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcos_nn]
    calc Metric.infDist (0 : ℂ) (convexHull ℝ (spectrum ℂ (U₁ᴴ * U₂)))
        ≤ dist (0 : ℂ) M := Metric.infDist_le_dist_of_mem hM_mem
      _ = ‖M‖ := dist_zero_left M
      _ = Real.cos (L / 2) := hM_norm
  · have hre_ge : ∀ z ∈ convexHull ℝ (spectrum ℂ (U₁ᴴ * U₂)),
        Real.cos (L / 2) ≤ (rot * z).re := by
      have hsub : spectrum ℂ (U₁ᴴ * U₂) ⊆ { z : ℂ | Real.cos (L / 2) ≤ (rot * z).re } := by
        intro z hz
        obtain ⟨θ, ⟨hθ1, hθ2⟩, rfl⟩ := mem_unitCircleArc_iff.mp (hcover hz)
        have hmul : rot * Complex.exp (Complex.I * (θ : ℂ)) =
            Complex.exp (((θ - β : ℝ) : ℂ) * Complex.I) := by
          dsimp only [rot]
          rw [← Complex.exp_add]
          congr 1; push_cast; ring
        rw [Set.mem_ofPred_eq, hmul, Complex.exp_ofReal_mul_I_re]
        have habs : |θ - β| ≤ L / 2 := abs_le.mpr ⟨by dsimp [β]; linarith, by dsimp [β]; linarith⟩
        rw [← Real.cos_abs (θ - β)]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) habs
      have hconv : Convex ℝ { z : ℂ | Real.cos (L / 2) ≤ (rot * z).re } := by
        intro x hx y hy a b ha hb hab
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [mul_add, Complex.add_re, Complex.real_smul, Complex.real_smul,
          mul_left_comm rot (a : ℂ), mul_left_comm rot (b : ℂ),
          Complex.re_ofReal_mul, Complex.re_ofReal_mul]
        nlinarith
      exact convexHull_min hsub hconv
    rw [Metric.infDist_eq_iInf]
    have : Nonempty (convexHull ℝ (spectrum ℂ (U₁ᴴ * U₂))) :=
      (nonempty_spectrum_of_mem_unitaryGroup hW).convexHull.to_subtype
    refine le_ciInf fun z => ?_
    rw [dist_zero_left]
    calc Real.cos (L / 2) ≤ (rot * z.1).re := hre_ge z.1 z.2
      _ ≤ ‖rot * z.1‖ := Complex.re_le_norm _
      _ = ‖rot‖ * ‖z.1‖ := norm_mul _ _
      _ = ‖z.1‖ := by rw [hrot_norm, one_mul]

/-- Eq. (6), Case 2: if `π ≤ Θ(U₁† U₂)`, then `F(U₁, U₂) = 0`. -/
theorem unitaryFidelity_eq_zero_of_pi_le_eigenArcLength [Nonempty ι]
    {U₁ U₂ : Matrix ι ι ℂ} (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ)
    (hΘ : Real.pi ≤ eigenArcLength (U₁ᴴ * U₂)) :
    unitaryFidelity U₁ U₂ = 0 := by
  have hW : U₁ᴴ * U₂ ∈ unitaryGroup ι ℂ := Submonoid.mul_mem _ (Unitary.star_mem hU₁) hU₂
  rw [unitaryFidelity_eq_zero_iff_zero_mem_convexHull hU₁ hU₂]
  by_contra h0
  have hconv : Convex ℝ (convexHull ℝ (spectrum ℂ (U₁ᴴ * U₂))) := convex_convexHull ℝ _
  have hclosed : IsClosed (convexHull ℝ (spectrum ℂ (U₁ᴴ * U₂))) :=
    ((finite_spectrum_of_mem_unitaryGroup hW).isCompact_convexHull (𝕜 := ℝ)).isClosed
  obtain ⟨f, u, hfu0, hfu⟩ := RCLike.geometric_hahn_banach_point_closed (𝕜 := ℂ) hconv hclosed h0
  rw [map_zero] at hfu0
  have hu_pos : 0 < u := by simpa using hfu0
  let w : ℂ := f 1
  have hf_eq : ∀ z : ℂ, f z = z * w := fun z => by
    have h := f.map_smul z (1 : ℂ)
    simpa [smul_eq_mul, w] using h
  have hw_ne : w ≠ 0 := by
    intro hw
    obtain ⟨μ, hμ⟩ := nonempty_spectrum_of_mem_unitaryGroup hW
    have h1 := hfu μ (subset_convexHull ℝ _ hμ)
    rw [hf_eq, hw, mul_zero] at h1
    change u < (0 : ℂ).re at h1
    simp only [Complex.zero_re] at h1
    linarith
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let c : ℂ := w / (‖w‖ : ℂ)
  have hc_norm : ‖c‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw_pos, div_self hw_pos.ne']
  have hc_ne : c ≠ 0 := by intro h; rw [h, norm_zero] at hc_norm; exact zero_ne_one hc_norm
  let S : Finset ℂ := (finite_spectrum_of_mem_unitaryGroup hW).toFinset
  have hS_mem : ∀ z, z ∈ S ↔ z ∈ spectrum ℂ (U₁ᴴ * U₂) := fun z => Set.Finite.mem_toFinset _
  have hS_ne : S.Nonempty := by
    obtain ⟨μ, hμ⟩ := nonempty_spectrum_of_mem_unitaryGroup hW
    exact ⟨μ, (hS_mem μ).mpr hμ⟩
  have harg_lt : ∀ z ∈ S, |Complex.arg (z * c)| < Real.pi / 2 := by
    intro z hz
    have hre : 0 < (z * c).re := by
      have hfz : u < (z * w).re := by
        simpa [hf_eq] using hfu z (subset_convexHull ℝ _ ((hS_mem z).mp hz))
      have hmul : z * c = (z * w) / (‖w‖ : ℂ) := by dsimp only [c]; ring
      rw [hmul, Complex.div_ofReal_re]
      exact div_pos (lt_trans hu_pos hfz) hw_pos
    exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  obtain ⟨z_min, hz_minS, hmin⟩ := S.exists_min_image (fun z => Complex.arg (z * c)) hS_ne
  obtain ⟨z_max, hz_maxS, hmax⟩ := S.exists_max_image (fun z => Complex.arg (z * c)) hS_ne
  set a := Complex.arg (z_min * c)
  set b := Complex.arg (z_max * c)
  have ha_gt : -(Real.pi / 2) < a := (abs_lt.mp (harg_lt z_min hz_minS)).1
  have hb_lt : b < Real.pi / 2 := (abs_lt.mp (harg_lt z_max hz_maxS)).2
  have hab0 : 0 ≤ b - a := sub_nonneg.mpr (hmin z_max hz_maxS)
  have hab_lt : b - a < Real.pi := by linarith
  let γ : ℝ := Complex.arg c⁻¹
  have hc_inv_norm : ‖c⁻¹‖ = 1 := by rw [norm_inv, hc_norm, inv_one]
  have hcover : spectrum ℂ (U₁ᴴ * U₂) ⊆ unitCircleArc (γ + a) (b - a) := by
    intro z hz
    rw [mem_unitCircleArc_iff]
    have hzS : z ∈ S := (hS_mem z).mpr hz
    have hz_norm : ‖z‖ = 1 := norm_eq_one_of_mem_spectrum_unitary hW hz
    have hzc_norm : ‖z * c‖ = 1 := by rw [norm_mul, hz_norm, hc_norm, mul_one]
    refine ⟨γ + Complex.arg (z * c),
      ⟨by linarith [hmin z hzS], by linarith [hmax z hzS]⟩, ?_⟩
    push_cast
    rw [mul_add, Complex.exp_add, ← eq_exp_I_of_norm_one hc_inv_norm,
      ← eq_exp_I_of_norm_one hzc_norm]
    rw [mul_comm c⁻¹, mul_assoc, mul_inv_cancel₀ hc_ne, mul_one]
  have hΘ_le : eigenArcLength (U₁ᴴ * U₂) ≤ b - a :=
    eigenArcLength_le (U₁ᴴ * U₂) hab0 hcover
  linarith

/-- Unified Eq. (6): `F(U₁, U₂) = cos(Θ(U₁† U₂)/2)` if `Θ(U₁† U₂) < π`,
and `0` otherwise. -/
theorem unitaryFidelity_eq_piecewise [Nonempty ι]
    {U₁ U₂ : Matrix ι ι ℂ} (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ) :
    unitaryFidelity U₁ U₂ =
      if eigenArcLength (U₁ᴴ * U₂) < Real.pi then
        Real.cos (eigenArcLength (U₁ᴴ * U₂) / 2)
      else 0 := by
  split_ifs with h
  · exact unitaryFidelity_eq_cos_half_eigenArcLength hU₁ hU₂ h
  · exact unitaryFidelity_eq_zero_of_pi_le_eigenArcLength hU₁ hU₂ (not_lt.mp h)

/-- Eqs. (20)–(21) (`main.tex:337-338`): when `Θ(U₁† U₂) < π`,
`√(1 - F²(U₁, U₂)) = sin(Θ(U₁† U₂) / 2)`. -/
theorem sqrt_one_sub_unitaryFidelity_sq_eq_sin [Nonempty ι]
    {U₁ U₂ : Matrix ι ι ℂ} (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ)
    (hΘ : eigenArcLength (U₁ᴴ * U₂) < Real.pi) :
    Real.sqrt (1 - unitaryFidelity U₁ U₂ ^ 2) = Real.sin (eigenArcLength (U₁ᴴ * U₂) / 2) := by
  have hW : U₁ᴴ * U₂ ∈ unitaryGroup ι ℂ := Submonoid.mul_mem _ (Unitary.star_mem hU₁) hU₂
  have hnn : 0 ≤ eigenArcLength (U₁ᴴ * U₂) := eigenArcLength_nonneg hW
  rw [unitaryFidelity_eq_cos_half_eigenArcLength hU₁ hU₂ hΘ,
    ← Real.sin_sq (eigenArcLength (U₁ᴴ * U₂) / 2)]
  exact Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))

/-- Unconditional Eq. (22): for all unitaries `U₁, U₂`,
`√(1 - F²(U₁, U₂)) ≤ Θ(U₁† U₂) / 2`. -/
theorem sqrt_one_sub_unitaryFidelity_sq_le_half_eigenArcLength [Nonempty ι]
    {U₁ U₂ : Matrix ι ι ℂ} (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ) :
    Real.sqrt (1 - unitaryFidelity U₁ U₂ ^ 2) ≤ eigenArcLength (U₁ᴴ * U₂) / 2 := by
  have hW : U₁ᴴ * U₂ ∈ unitaryGroup ι ℂ := Submonoid.mul_mem _ (Unitary.star_mem hU₁) hU₂
  have hnn : 0 ≤ eigenArcLength (U₁ᴴ * U₂) := eigenArcLength_nonneg hW
  by_cases hΘ : eigenArcLength (U₁ᴴ * U₂) < Real.pi
  · rw [sqrt_one_sub_unitaryFidelity_sq_eq_sin hU₁ hU₂ hΘ]
    exact Real.sin_le (by linarith)
  · push Not at hΘ
    rw [unitaryFidelity_eq_zero_of_pi_le_eigenArcLength hU₁ hU₂ hΘ]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Real.sqrt_one]
    linarith [Real.pi_gt_three]

/-- Section 1 (`main.tex:118-122`): two unitaries `U₁, U₂` are perfectly distinguishable with a
single query (there exists a unit state `|ψ⟩` with `U₁|ψ⟩ ⊥ U₂|ψ⟩`) if and only if
`π ≤ Θ(U₁† U₂)`. -/
theorem exists_orthogonal_unitary_apply_iff [Nonempty ι]
    {U₁ U₂ : Matrix ι ι ℂ} (hU₁ : U₁ ∈ unitaryGroup ι ℂ) (hU₂ : U₂ ∈ unitaryGroup ι ℂ) :
    (∃ ψ : EuclideanSpace ℂ ι,
      ‖ψ‖ = 1 ∧ inner ℂ (U₁.toEuclideanLin ψ) (U₂.toEuclideanLin ψ) = 0) ↔
      Real.pi ≤ eigenArcLength (U₁ᴴ * U₂) := by
  have hW : U₁ᴴ * U₂ ∈ unitaryGroup ι ℂ := Submonoid.mul_mem _ (Unitary.star_mem hU₁) hU₂
  have hinner_eq : ∀ ψ : EuclideanSpace ℂ ι,
      inner ℂ (U₁.toEuclideanLin ψ) (U₂.toEuclideanLin ψ) =
        inner ℂ ψ ((U₁ᴴ * U₂).toEuclideanLin ψ) := fun ψ => by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change inner ℂ ψ (Matrix.toLpLin 2 2 U₁ᴴ (Matrix.toLpLin 2 2 U₂ ψ)) =
      inner ℂ ψ (Matrix.toLpLin 2 2 (U₁ᴴ * U₂) ψ)
    rw [Matrix.toLpLin_mul_same]
    rfl
  constructor
  · rintro ⟨ψ, hψ, horth⟩
    rw [hinner_eq] at horth
    have hfid0 : unitaryFidelity U₁ U₂ = 0 := by
      apply le_antisymm _ (unitaryFidelity_nonneg hU₁ hU₂)
      calc unitaryFidelity U₁ U₂
          ≤ ‖inner ℂ ψ ((U₁ᴴ * U₂).toEuclideanLin ψ)‖ :=
            unitaryFidelity_le_norm_inner U₁ U₂ hψ
        _ = 0 := by rw [horth, norm_zero]
    by_contra hlt
    push Not at hlt
    rw [unitaryFidelity_eq_cos_half_eigenArcLength hU₁ hU₂ hlt] at hfid0
    have hpos : 0 < Real.cos (eigenArcLength (U₁ᴴ * U₂) / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [eigenArcLength_nonneg hW], by linarith⟩
    linarith
  · intro hpi
    obtain ⟨ψ, hψ, hfid⟩ := exists_unit_vector_norm_inner_eq_unitaryFidelity hU₁ hU₂
    rw [unitaryFidelity_eq_zero_of_pi_le_eigenArcLength hU₁ hU₂ hpi, norm_eq_zero] at hfid
    exact ⟨ψ, hψ, by rw [hinner_eq, hfid]⟩

end EigenArcLength

section PureStateTraceDistance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
private lemma pureState_mul_pureState (φ ψ : EuclideanSpace ℂ ι) :
    pureState φ * pureState ψ = (inner ℂ φ ψ) • Matrix.vecMulVec φ.ofLp (star ψ.ofLp) := by
  ext i j
  simp only [Matrix.mul_apply, pureState_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.vecMulVec_apply, Pi.star_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

omit [DecidableEq ι] in
private lemma trace_pureState_eq_norm_sq (φ : EuclideanSpace ℂ ι) :
    (pureState φ).trace = (‖φ‖ ^ 2 : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, pureState_apply]
  have h := EuclideanSpace.star_dotProduct_self_eq_norm_sq φ
  simp only [dotProduct, Pi.star_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Eq. (7) (`main.tex:207`): for any two unit states `|φ⟩, |ψ⟩`, the trace-norm distance
`‖ |φ⟩⟨φ| - |ψ⟩⟨ψ| ‖_{tr}` equals `2 √(1 - |⟨φ | ψ⟩|²)`. -/
theorem pureStateTraceDist_eq_two_mul_sqrt_one_sub_norm_inner_sq
    {φ ψ : EuclideanSpace ℂ ι} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1) :
    pureStateTraceDist φ ψ = 2 * Real.sqrt (1 - ‖inner ℂ φ ψ‖ ^ 2) := by
  have hcs : ‖inner ℂ φ ψ‖ ≤ 1 := by
    calc ‖inner ℂ φ ψ‖ ≤ ‖φ‖ * ‖ψ‖ := norm_inner_le_norm φ ψ
      _ = 1 := by rw [hφ, hψ, mul_one]
  by_cases h1 : ‖inner ℂ φ ψ‖ = 1
  · have hφ0 : φ ≠ 0 := by intro h; rw [h, norm_zero] at hφ; exact zero_ne_one hφ
    have hψ0 : ψ ≠ 0 := by intro h; rw [h, norm_zero] at hψ; exact zero_ne_one hψ
    have hiff : ‖inner ℂ φ ψ‖ = ‖φ‖ * ‖ψ‖ := by rw [h1, hφ, hψ, mul_one]
    obtain ⟨c, _, rfl⟩ := (norm_inner_eq_norm_iff hφ0 hψ0).mp hiff
    have hc : ‖c‖ = 1 := by
      rw [norm_smul, hφ, mul_one] at hψ
      exact hψ
    rw [pureStateTraceDist_eq_traceNorm, pureState_smul_of_norm_eq_one c hc φ,
      ← pureStateTraceDist_eq_traceNorm, pureStateTraceDist_self, h1]
    norm_num
  · have hlt : ‖inner ℂ φ ψ‖ < 1 := lt_of_le_of_ne hcs h1
    let α : ℂ := inner ℂ φ ψ
    have hrad : 0 < 1 - ‖α‖ ^ 2 := by nlinarith [norm_nonneg α]
    let s : ℝ := Real.sqrt (1 - ‖α‖ ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hrad
    have hs_sq : s ^ 2 = 1 - ‖α‖ ^ 2 := Real.sq_sqrt hrad.le
    let e₁ : EuclideanSpace ℂ ι := φ
    let v : EuclideanSpace ℂ ι := ψ - α • φ
    have hv_orth : inner ℂ e₁ v = 0 := by
      simp only [e₁, v, α, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hφ]
      simp
    have hv_norm_sq : ‖v‖ ^ 2 = s ^ 2 := by
      have hre : (inner ℂ v v).re = ‖v‖ ^ 2 := by
        simpa using (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
      have hinner_conj : inner ℂ ψ φ = star α := (inner_conj_symm ψ φ).symm
      have hexp : inner ℂ v v = ((1 - ‖α‖ ^ 2 : ℝ) : ℂ) := by
        dsimp only [v]
        rw [inner_sub_left, inner_sub_right, inner_sub_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hφ, hψ, hinner_conj]
        change (1 : ℂ) ^ 2 - α * star α -
          (star α * α - star α * (α * (1 : ℂ) ^ 2)) = ((1 - ‖α‖ ^ 2 : ℝ) : ℂ)
        have h1 : α * star α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have h2 : star α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, h1]
        rw [one_pow, mul_one, h1, h2]
        push_cast; ring
      rw [← hre, hexp, Complex.ofReal_re, hs_sq]
    have hv_norm : ‖v‖ = s := by nlinarith [norm_nonneg v]
    let e₂ : EuclideanSpace ℂ ι := ((s : ℂ)⁻¹) • v
    have he₂_norm : ‖e₂‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos,
        hv_norm, inv_mul_cancel₀ hs_pos.ne']
    have he₁e₂ : inner ℂ e₁ e₂ = 0 := by
      rw [inner_smul_right, hv_orth, mul_zero]
    have he₂e₁ : inner ℂ e₂ e₁ = 0 := by
      rw [← inner_conj_symm, he₁e₂, map_zero]
    have hψ_decomp : ψ = α • e₁ + (s : ℂ) • e₂ := by
      dsimp only [e₁, e₂, v]
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs_pos.ne'), one_smul]
      abel
    let Δ : Matrix ι ι ℂ := pureState φ - pureState ψ
    let P : Matrix ι ι ℂ := pureState e₁ + pureState e₂
    have hΔ_herm : Δᴴ = Δ := by
      dsimp only [Δ]
      rw [conjTranspose_sub, (posSemidef_pureState φ).isHermitian.eq,
        (posSemidef_pureState ψ).isHermitian.eq]
    have hP_psd : P.PosSemidef := (posSemidef_pureState e₁).add (posSemidef_pureState e₂)
    have hP_nonneg : (0 : Matrix ι ι ℂ) ≤ P := Matrix.nonneg_iff_posSemidef.mpr hP_psd
    have hsP_nonneg : (0 : Matrix ι ι ℂ) ≤ (s : ℂ) • P := by
      have : (s : ℂ) • P = s • P := rfl
      rw [this]
      exact smul_nonneg hs_pos.le hP_nonneg
    have hP_sq : P * P = P := by
      dsimp only [P]
      rw [add_mul, mul_add, mul_add, pureState_mul_self_of_norm_eq_one e₁ hφ,
        pureState_mul_self_of_norm_eq_one e₂ he₂_norm,
        pureState_mul_pureState e₁ e₂, pureState_mul_pureState e₂ e₁,
        he₁e₂, he₂e₁, zero_smul, zero_smul, add_zero, zero_add]
    have hΔ_sq : Δᴴ * Δ = ((s : ℂ) • P) * ((s : ℂ) • P) := by
      rw [hΔ_herm, smul_mul_smul_comm, hP_sq]
      have hψ_ps : pureState ψ =
          (α * star α) • pureState e₁ +
          (α * (s : ℂ)) • Matrix.vecMulVec e₁.ofLp (star e₂.ofLp) +
          ((s : ℂ) * star α) • Matrix.vecMulVec e₂.ofLp (star e₁.ofLp) +
          ((s : ℂ) * (s : ℂ)) • pureState e₂ := by
        ext i j
        simp only [pureState_apply, hψ_decomp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
          star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
        ring
      have hΔ_sq_exp : Δ * Δ =
          pureState φ - pureState φ * pureState ψ - pureState ψ * pureState φ + pureState ψ := by
        dsimp only [Δ]
        rw [sub_mul, mul_sub, mul_sub, pureState_mul_self_of_norm_eq_one φ hφ,
          pureState_mul_self_of_norm_eq_one ψ hψ]
        abel
      have hφψ : pureState φ * pureState ψ =
          (α * star α) • pureState e₁ +
          (α * (s : ℂ)) • Matrix.vecMulVec e₁.ofLp (star e₂.ofLp) := by
        rw [pureState_mul_pureState φ ψ]
        change α • Matrix.vecMulVec e₁.ofLp (star ψ.ofLp) = _
        ext i j
        simp only [hψ_decomp, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
          Matrix.add_apply, pureState_apply, PiLp.add_apply, PiLp.smul_apply, Pi.star_apply,
          star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
        ring
      have hψφ : pureState ψ * pureState φ =
          (star α * α) • pureState e₁ +
          ((s : ℂ) * star α) • Matrix.vecMulVec e₂.ofLp (star e₁.ofLp) := by
        rw [pureState_mul_pureState ψ φ]
        have hba : inner ℂ ψ φ = star α := (inner_conj_symm ψ φ).symm
        rw [hba]
        change star α • Matrix.vecMulVec ψ.ofLp (star e₁.ofLp) = _
        ext i j
        simp only [hψ_decomp, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
          Matrix.add_apply, pureState_apply, PiLp.add_apply, PiLp.smul_apply, Pi.star_apply]
        ring
      have hs2_c : (s : ℂ) * (s : ℂ) = 1 - α * star α := by
        have h1 : (s : ℂ) * (s : ℂ) = ((s ^ 2 : ℝ) : ℂ) := by push_cast; ring
        rw [h1, hs_sq, ← Complex.normSq_eq_norm_sq]
        push_cast
        rw [Complex.normSq_eq_conj_mul_self, Complex.star_def]
        ring
      rw [hΔ_sq_exp, hφψ, hψφ, hψ_ps]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        P, e₁, hs2_c]
      ring
    have hsqrt : CFC.sqrt (Δᴴ * Δ) = (s : ℂ) • P :=
      CFC.sqrt_unique hΔ_sq.symm hsP_nonneg
    rw [pureStateTraceDist_eq_traceNorm]
    change (CFC.sqrt (Δᴴ * Δ)).trace.re = 2 * s
    rw [hsqrt, trace_smul, smul_eq_mul, trace_add, trace_pureState_eq_norm_sq e₁,
      trace_pureState_eq_norm_sq e₂, hφ, he₂_norm]
    simp only [one_pow, Complex.ofReal_one]
    have h2 : (1 : ℂ) + 1 = (2 : ℂ) := by norm_num
    rw [h2]
    norm_cast
    ring

end PureStateTraceDistance

end Papers.arxiv_2012_02944
