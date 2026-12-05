module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dimitra C. Antonopoulou, Marina Bitsaki, and Georgia Karali, "The multi-dimensional Stochastic
Stefan Financial Model for a portfolio of assets", arXiv:2012.13432 (v1),
https://arxiv.org/abs/2012.13432v1. Original paper copyright (c) 2020 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2012_13432.QuasiStaticSpheres

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall

/-!
# Approximating Mean-Field ODE Dynamics and Ostwald Coarsening

Deterministic `(I + 1)`-dimensional mean-field and radii ODE systems, cubed-radius and
volume-variable equivalences, Picard–Lindelöf local existence and uniqueness, mass and
quasi-static solid-volume conservation, Ostwald coarsening, surviving-ball and two-ball vanishing
maximum-spread formulas, and mean-field scaling benchmarks of `arXiv:2012.13432v1`, proved under
standard Lean axioms.

## Main declarations

* `initialMeanField`, `IsMeanFieldScaled`, `sum_lt_rpow_of_isMeanFieldScaled`, `radiiDrift`,
  `meanFieldDrift`, `SolvesDeterministicRadiiODE`, `SolvesCubedDerivativeODE`,
  `SolvesVolumeVarODE`: mean-field scaling and `(I + 1)`-dimensional ODE systems on `Set.Icc 0 T`
  (`0 < T`).
* `solvesDeterministicRadiiODE_iff_solvesCubedDerivativeODE`,
  `solvesDeterministicRadiiODE_iff_solvesVolumeVarODE`,
  `SolvesVolumeVarODE.solvesDeterministicRadiiODE`,
  `quasiStaticMulti_cube_rpow_of_solvesDeterministicRadiiODE`,
  `exists_solvesDeterministicRadiiODE`, `eqOn_of_solvesDeterministicRadiiODE`: formulation
  equivalences, density reconstruction, and Picard–Lindelöf local existence and uniqueness.
* `mass_conservation_of_solvesDeterministicRadiiODE`,
  `solid_volume_conservation_of_initialMeanField`, `surviving_ball_spread_eq`,
  `two_ball_max_spread_at_vanishing`, `solvesDeterministicRadiiODE_const_equal`,
  `strict_order_preserved_of_radiiDrift`, `strict_order_preserved_of_solvesDeterministicRadiiODE`,
  `two_ball_coarsening`: conservation laws, equilibria, order preservation, and coarsening.
* `isMeanFieldScaled_fourSphere`, `isMeanFieldScaled_hundredSphere`,
  `isMeanFieldScaled_twoSphere`, `isMeanFieldScaled_singleSphere_large`,
  `isMeanFieldScaled_singleSphere_small`, `not_isMeanFieldScaled_unit_alpha_fourSphere`:
  scaling benchmarks across all five parameter regimes and unit-liquidity sharpness.

## Source correspondence

* Section 2.3 (, Remarks 2.5–2.7, , lines 648–764) and Section 4.2
  (, , , , , ,
  , , Section 4.2.1, lines 1470–1686).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2012_13432

open Filter Function MeasureTheory Metric Set
open scoped NNReal Topology

/-! ### Mean-Field Initial Data, Scaling, and `(I + 1)`-Dimensional ODE Formulations -/

/-- Initial far-field mean-field value `v_∞(0) = I / ∑ i, R₀ i`. -/
def initialMeanField {I : ℕ} (R₀ : Fin I → ℝ) : ℝ := (I : ℝ) / ∑ i, R₀ i

/-- Unfolding identity for `initialMeanField`. -/
theorem initialMeanField_def {I : ℕ} (R₀ : Fin I → ℝ) :
    initialMeanField R₀ = (I : ℝ) / ∑ i, R₀ i := (rfl)

@[simp, grind =]
theorem initialMeanField_zero (R₀ : Fin 0 → ℝ) : initialMeanField R₀ = 0 := by
  simp [initialMeanField_def]

/-- For positive initial radii (`I ≠ 0`), `initialMeanField R₀` is strictly positive. -/
theorem initialMeanField_pos {I : ℕ} [NeZero I] {R₀ : Fin I → ℝ} (hR₀ : ∀ i, 0 < R₀ i) :
    0 < initialMeanField R₀ := by
  have hI : 0 < I := NeZero.pos I
  rw [initialMeanField_def]
  exact div_pos (Nat.cast_pos.mpr hI)
    (Finset.sum_pos (fun i _ ↦ hR₀ i) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hI⟩⟩))

/-- When all `I` initial radii equal `r₀` (`I ≠ 0`), `initialMeanField` equals `1 / r₀`. -/
theorem initialMeanField_const {I : ℕ} [NeZero I] (r₀ : ℝ) :
    initialMeanField (fun _ : Fin I ↦ r₀) = 1 / r₀ := by
  have hI : (I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne I)
  rw [initialMeanField_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_one (I : ℝ), mul_assoc, one_mul, mul_div_mul_left 1 r₀ hI]

/-- Mean-field volume-fraction scaling `0 < α`, `∀ i, 0 < R₀ i`, and
`I * max_i R₀ i < α ^ (4 / 9)`. -/
def IsMeanFieldScaled {I : ℕ} [NeZero I] (α : ℝ) (R₀ : Fin I → ℝ) : Prop :=
  0 < α ∧ (∀ i, 0 < R₀ i) ∧
    (I : ℝ) * Finset.univ.sup' Finset.univ_nonempty R₀ < α ^ (4 / 9 : ℝ)

@[simp, grind =]
theorem isMeanFieldScaled_iff {I : ℕ} [NeZero I] {α : ℝ} {R₀ : Fin I → ℝ} :
    IsMeanFieldScaled α R₀ ↔ 0 < α ∧ (∀ i, 0 < R₀ i) ∧
      (I : ℝ) * Finset.univ.sup' Finset.univ_nonempty R₀ < α ^ (4 / 9 : ℝ) := (Iff.rfl)

/-- Under `IsMeanFieldScaled α R₀`, the sum of initial radii satisfies `∑ i, R₀ i < α ^ (4 / 9)`. -/
theorem sum_lt_rpow_of_isMeanFieldScaled {I : ℕ} [NeZero I] {α : ℝ} {R₀ : Fin I → ℝ}
    (h : IsMeanFieldScaled α R₀) : ∑ i, R₀ i < α ^ (4 / 9 : ℝ) := by
  rw [isMeanFieldScaled_iff] at h
  calc ∑ i, R₀ i ≤ ∑ _i : Fin I, Finset.univ.sup' Finset.univ_nonempty R₀ :=
        Finset.sum_le_sum fun i _ ↦ Finset.le_sup' R₀ (Finset.mem_univ i)
    _ = (I : ℝ) * Finset.univ.sup' Finset.univ_nonempty R₀ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ < α ^ (4 / 9 : ℝ) := h.2.2

/-- Approximating radial velocity drift `v_∞ / r - 1 / r²`. -/
def radiiDrift (vInf r : ℝ) : ℝ := vInf / r - 1 / r ^ 2

/-- Unfolding identity for `radiiDrift`. -/
theorem radiiDrift_def (vInf r : ℝ) : radiiDrift vInf r = vInf / r - 1 / r ^ 2 := (rfl)

/-- At the matching Gibbs–Thomson curvature `vInf = r⁻¹` (`r ≠ 0`), `radiiDrift` vanishes. -/
@[simp, grind =]
theorem radiiDrift_inv_self {r : ℝ} (hr : r ≠ 0) : radiiDrift r⁻¹ r = 0 := by
  rw [radiiDrift_def]; field_simp; ring

/-- Approximating far-field mean-field drift `4π α^{-1/3} ∑ i, (1 - R_i v_∞)`. -/
def meanFieldDrift {I : ℕ} (α : ℝ) (R : Fin I → ℝ) (vInf : ℝ) : ℝ :=
  4 * Real.pi * α ^ (-1 / 3 : ℝ) * ∑ i, (1 - R i * vInf)

/-- Unfolding identity for `meanFieldDrift`. -/
theorem meanFieldDrift_def {I : ℕ} (α : ℝ) (R : Fin I → ℝ) (vInf : ℝ) :
    meanFieldDrift α R vInf = 4 * Real.pi * α ^ (-1 / 3 : ℝ) * ∑ i, (1 - R i * vInf) := (rfl)

@[simp, grind =]
theorem meanFieldDrift_zero (α : ℝ) (R : Fin 0 → ℝ) (vInf : ℝ) : meanFieldDrift α R vInf = 0 := by
  simp [meanFieldDrift_def]

/-- Solution predicate on `Set.Icc 0 T` (`0 < T`) for the deterministic `(I + 1)`-dimensional
radii and mean-field ODE system with positive radii `R_i > 0`. -/
def SolvesDeterministicRadiiODE {I : ℕ} (α : ℝ) (R : ℝ → Fin I → ℝ) (vInf : ℝ → ℝ) (T : ℝ) :
    Prop :=
  0 < T ∧ (∀ t ∈ Set.Icc 0 T, ∀ i, 0 < R t i) ∧
    (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt vInf (meanFieldDrift α (R t) (vInf t)) (Set.Icc 0 T) t) ∧
    ∀ i, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ R s i) (radiiDrift (vInf t) (R t i)) (Set.Icc 0 T) t

@[simp, grind =]
theorem solvesDeterministicRadiiODE_iff {I : ℕ} {α : ℝ} {R : ℝ → Fin I → ℝ} {vInf : ℝ → ℝ}
    {T : ℝ} : SolvesDeterministicRadiiODE α R vInf T ↔
      0 < T ∧ (∀ t ∈ Set.Icc 0 T, ∀ i, 0 < R t i) ∧
        (∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt vInf (meanFieldDrift α (R t) (vInf t)) (Set.Icc 0 T) t) ∧
        ∀ i, ∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt (fun s ↦ R s i)
            (radiiDrift (vInf t) (R t i)) (Set.Icc 0 T) t := (Iff.rfl)

/-- Cubed-radius formulation of the deterministic `(I + 1)`-dimensional ODE system on `Set.Icc 0 T`
(`0 < T`), with `(d/dt)(R_i³) = 3 v_∞ R_i - 3`. -/
def SolvesCubedDerivativeODE {I : ℕ} (α : ℝ) (R : ℝ → Fin I → ℝ) (vInf : ℝ → ℝ) (T : ℝ) : Prop :=
  0 < T ∧ (∀ t ∈ Set.Icc 0 T, ∀ i, 0 < R t i) ∧
    (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt vInf (meanFieldDrift α (R t) (vInf t)) (Set.Icc 0 T) t) ∧
    ∀ i, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ (R s i) ^ 3) (3 * vInf t * R t i - 3) (Set.Icc 0 T) t

@[simp, grind =]
theorem solvesCubedDerivativeODE_iff {I : ℕ} {α : ℝ} {R : ℝ → Fin I → ℝ} {vInf : ℝ → ℝ}
    {T : ℝ} : SolvesCubedDerivativeODE α R vInf T ↔
      0 < T ∧ (∀ t ∈ Set.Icc 0 T, ∀ i, 0 < R t i) ∧
        (∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt vInf (meanFieldDrift α (R t) (vInf t)) (Set.Icc 0 T) t) ∧
        ∀ i, ∀ t ∈ Set.Icc 0 T,
          HasDerivWithinAt (fun s ↦ (R s i) ^ 3)
            (3 * vInf t * R t i - 3) (Set.Icc 0 T) t := (Iff.rfl)

/-- Volume-variable formulation `z_i = R_i³ > 0` of the deterministic `(I + 1)`-dimensional ODE
system on `Set.Icc 0 T` (`0 < T`). -/
def SolvesVolumeVarODE {I : ℕ} (α : ℝ) (z : ℝ → Fin I → ℝ) (vInf : ℝ → ℝ) (T : ℝ) : Prop :=
  0 < T ∧ (∀ t ∈ Set.Icc 0 T, ∀ i, 0 < z t i) ∧
    (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt vInf
      (4 * Real.pi * α ^ (-1 / 3 : ℝ) * ∑ i, (1 - (z t i) ^ (1 / 3 : ℝ) * vInf t))
      (Set.Icc 0 T) t) ∧
    ∀ i, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s ↦ z s i) (3 * vInf t * (z t i) ^ (1 / 3 : ℝ) - 3) (Set.Icc 0 T) t

@[simp, grind =]
theorem solvesVolumeVarODE_iff {I : ℕ} {α : ℝ} {z : ℝ → Fin I → ℝ} {vInf : ℝ → ℝ} {T : ℝ} :
    SolvesVolumeVarODE α z vInf T ↔
      0 < T ∧ (∀ t ∈ Set.Icc 0 T, ∀ i, 0 < z t i) ∧
        (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt vInf
          (4 * Real.pi * α ^ (-1 / 3 : ℝ) * ∑ i, (1 - (z t i) ^ (1 / 3 : ℝ) * vInf t))
          (Set.Icc 0 T) t) ∧
        ∀ i, ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (fun s ↦ z s i)
          (3 * vInf t * (z t i) ^ (1 / 3 : ℝ) - 3) (Set.Icc 0 T) t := (Iff.rfl)

private lemma rpow_one_third_pow_three {r : ℝ} (hr : 0 ≤ r) : (r ^ 3) ^ (1 / 3 : ℝ) = r := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr]; norm_num

private lemma pow_three_rpow_one_third {z : ℝ} (hz : 0 ≤ z) : (z ^ (1 / 3 : ℝ)) ^ 3 = z := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hz]; norm_num

private lemma hasDerivWithinAt_radiiDrift_iff_cubed {r : ℝ → ℝ} {s : Set ℝ} {t v : ℝ}
    (hpos : ∀ τ ∈ s, 0 < r τ) (ht : t ∈ s) :
    HasDerivWithinAt r (radiiDrift v (r t)) s t ↔
      HasDerivWithinAt (fun τ ↦ (r τ) ^ 3) (3 * v * r t - 3) s t := by
  have hrt : 0 < r t := hpos t ht
  have hrt_ne : r t ≠ 0 := hrt.ne'
  refine ⟨fun hd ↦ (hd.pow 3).congr_deriv (by rw [radiiDrift_def]; field_simp; ring), fun hd ↦ ?_⟩
  have hd_root : HasDerivAt (fun w : ℝ ↦ w ^ (1 / 3 : ℝ))
      ((1 / 3 : ℝ) * ((r t) ^ 3) ^ ((1 / 3 : ℝ) - 1)) ((r t) ^ 3) :=
    Real.hasDerivAt_rpow_const (Or.inl (pow_pos hrt 3).ne')
  have hpow_neg : ((r t) ^ 3) ^ ((1 / 3 : ℝ) - 1) = 1 / (r t) ^ 2 := by
    rw [← Real.rpow_natCast (r t) 3, ← Real.rpow_mul hrt.le,
      show (3 : ℕ) * ((1 / 3 : ℝ) - 1) = -(2 : ℕ) by norm_num,
      Real.rpow_neg hrt.le, Real.rpow_natCast, one_div]
  refine ((hd_root.comp_hasDerivWithinAt t hd).congr
    (fun τ hτ ↦ (rpow_one_third_pow_three (hpos τ hτ).le).symm)
    (rpow_one_third_pow_three hrt.le).symm).congr_deriv ?_
  rw [hpow_neg, radiiDrift_def]; field_simp

/-- Equivalence of `SolvesDeterministicRadiiODE` and `SolvesCubedDerivativeODE`. -/
theorem solvesDeterministicRadiiODE_iff_solvesCubedDerivativeODE {I : ℕ} {α : ℝ}
    {R : ℝ → Fin I → ℝ} {vInf : ℝ → ℝ} {T : ℝ} :
    SolvesDeterministicRadiiODE α R vInf T ↔ SolvesCubedDerivativeODE α R vInf T := by
  rw [solvesDeterministicRadiiODE_iff, solvesCubedDerivativeODE_iff]
  exact ⟨fun ⟨hT, hpos, hv, hR⟩ ↦ ⟨hT, hpos, hv, fun i t ht ↦
      (hasDerivWithinAt_radiiDrift_iff_cubed (fun τ hτ ↦ hpos τ hτ i) ht).mp (hR i t ht)⟩,
    fun ⟨hT, hpos, hv, hR3⟩ ↦ ⟨hT, hpos, hv, fun i t ht ↦
      (hasDerivWithinAt_radiiDrift_iff_cubed (fun τ hτ ↦ hpos τ hτ i) ht).mpr (hR3 i t ht)⟩⟩

/-- Equivalence of `SolvesDeterministicRadiiODE` and `SolvesVolumeVarODE` under `z_i = R_i ^ 3`. -/
theorem solvesDeterministicRadiiODE_iff_solvesVolumeVarODE {I : ℕ} {α : ℝ}
    {R : ℝ → Fin I → ℝ} {vInf : ℝ → ℝ} {T : ℝ} :
    SolvesDeterministicRadiiODE α R vInf T ↔
      SolvesVolumeVarODE α (fun t i ↦ (R t i) ^ 3) vInf T := by
  rw [solvesDeterministicRadiiODE_iff_solvesCubedDerivativeODE,
    solvesCubedDerivativeODE_iff, solvesVolumeVarODE_iff]
  have hpos_iff : (∀ t ∈ Set.Icc 0 T, ∀ i, 0 < R t i) ↔
      ∀ t ∈ Set.Icc 0 T, ∀ i, 0 < (R t i) ^ 3 := by
    refine forall₂_congr fun t _ ↦ forall_congr' fun i ↦ ⟨fun h ↦ pow_pos h 3, fun h ↦ ?_⟩
    by_contra hle
    linarith [mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg (R t i)) (le_of_not_gt hle),
      show (R t i) ^ 3 = R t i * R t i * R t i by ring]
  have hmf_eq : ∀ {t : ℝ}, (∀ i, 0 < R t i) →
      4 * Real.pi * α ^ (-1 / 3 : ℝ) * ∑ i, (1 - ((R t i) ^ 3) ^ (1 / 3 : ℝ) * vInf t) =
        meanFieldDrift α (R t) (vInf t) := fun hRt ↦ by
    rw [meanFieldDrift_def]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [rpow_one_third_pow_three (hRt i).le])
  refine ⟨fun ⟨hT, hpos, hv, hR3⟩ ↦ ⟨hT, hpos_iff.mp hpos,
      fun t ht ↦ by rw [hmf_eq (hpos t ht)]; exact hv t ht,
      fun i t ht ↦ by rw [rpow_one_third_pow_three (hpos t ht i).le]; exact hR3 i t ht⟩,
    fun ⟨hT, hzpos, hv, hz⟩ ↦ ?_⟩
  have hpos := hpos_iff.mpr hzpos
  exact ⟨hT, hpos, fun t ht ↦ by have hvt := hv t ht; rwa [hmf_eq (hpos t ht)] at hvt,
    fun i t ht ↦ by have hzt := hz i t ht; rwa [rpow_one_third_pow_three (hpos t ht i).le] at hzt⟩

/-- Reconstructing `R_i(t) = z_i(t) ^ (1 / 3)` from any solution `(z, vInf)` of
`SolvesVolumeVarODE` produces a solution of `SolvesDeterministicRadiiODE`. -/
theorem SolvesVolumeVarODE.solvesDeterministicRadiiODE {I : ℕ} {α : ℝ}
    {z : ℝ → Fin I → ℝ} {vInf : ℝ → ℝ} {T : ℝ} (hz : SolvesVolumeVarODE α z vInf T) :
    SolvesDeterministicRadiiODE α (fun t i ↦ (z t i) ^ (1 / 3 : ℝ)) vInf T := by
  rw [solvesDeterministicRadiiODE_iff_solvesVolumeVarODE, solvesVolumeVarODE_iff]
  obtain ⟨hT, hzpos, hv, hzd⟩ := solvesVolumeVarODE_iff.mp hz
  refine ⟨hT, fun t ht i ↦ ?_, fun t ht ↦ ?_, fun i t ht ↦ ?_⟩
  · rw [pow_three_rpow_one_third (hzpos t ht i).le]; exact hzpos t ht i
  · rw [show (∑ i, (1 - (((z t i) ^ (1 / 3 : ℝ)) ^ 3) ^ (1 / 3 : ℝ) * vInf t)) =
      ∑ i, (1 - (z t i) ^ (1 / 3 : ℝ) * vInf t) from
      Finset.sum_congr rfl fun i _ ↦ by rw [pow_three_rpow_one_third (hzpos t ht i).le]]
    exact hv t ht
  · rw [pow_three_rpow_one_third (hzpos t ht i).le]
    exact (hzd i t ht).congr (fun s hs ↦ pow_three_rpow_one_third (hzpos s hs i).le)
      (pow_three_rpow_one_third (hzpos t ht i).le)

/-- Along any solution of `SolvesDeterministicRadiiODE`, reconstructing the spatial density from
`z_i(t) = (R t i) ^ 3` recovers `quasiStaticMulti xc (R t) (vInf t)` at every `t ∈ Set.Icc 0 T`. -/
theorem quasiStaticMulti_cube_rpow_of_solvesDeterministicRadiiODE {I : ℕ} {α : ℝ}
    {R : ℝ → Fin I → ℝ} {vInf : ℝ → ℝ} {T : ℝ}
    (hsol : SolvesDeterministicRadiiODE α R vInf T)
    (xc : Fin I → EuclideanSpace ℝ (Fin 3)) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (x : EuclideanSpace ℝ (Fin 3)) :
    quasiStaticMulti xc (fun i ↦ ((R t i) ^ 3) ^ (1 / 3 : ℝ)) (vInf t) x =
      quasiStaticMulti xc (R t) (vInf t) x := by
  have hpos := (solvesDeterministicRadiiODE_iff.mp hsol).2.1 t ht
  rw [show (fun i ↦ ((R t i) ^ 3) ^ (1 / 3 : ℝ)) = R t from
    funext fun i ↦ rpow_one_third_pow_three (hpos i).le]

/-! ### Autonomous Vector Field, Local Existence, and Uniqueness -/

private def deterministicVectorField {I : ℕ} (α : ℝ) (p : ℝ × (Fin I → ℝ)) : ℝ × (Fin I → ℝ) :=
  (meanFieldDrift α p.2 p.1, fun i ↦ radiiDrift p.1 (p.2 i))

private def boundedPositiveRadiiSet (I : ℕ) (M δ : ℝ) : Set (ℝ × (Fin I → ℝ)) :=
  {p | ‖p‖ ≤ M ∧ ∀ i, δ ≤ p.2 i}

private lemma exists_pos_forall_le {I : ℕ} {v : Fin I → ℝ} (hv : ∀ i, 0 < v i) :
    ∃ m > 0, ∀ i, m ≤ v i := by
  by_cases hI : 0 < I
  · exact ⟨Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hI⟩⟩) v,
      (Finset.lt_inf'_iff _).mpr fun i _ ↦ hv i, fun i ↦ Finset.inf'_le v (Finset.mem_univ i)⟩
  · exact ⟨1, zero_lt_one, fun i ↦ absurd (lt_of_le_of_lt (Nat.zero_le i.1) i.2) hI⟩

private lemma lipschitzOnWith_deterministicVectorField {I : ℕ} {α M δ : ℝ}
    (hα : 0 < α) (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∃ K : ℝ≥0,
      LipschitzOnWith K (deterministicVectorField α) (boundedPositiveRadiiSet I M δ) := by
  let K₁ : ℝ := 4 * Real.pi * α ^ (-1 / 3 : ℝ) * ((I : ℝ) * (2 * M))
  let K₂ : ℝ := 1 / δ + M / δ ^ 2 + 2 / δ ^ 3
  have hα_pow : 0 < α ^ (-1 / 3 : ℝ) := Real.rpow_pos_of_pos hα _
  have hK₁ : 0 ≤ K₁ := by positivity
  refine ⟨(max K₁ K₂).toNNReal, LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_⟩
  rw [Real.coe_toNNReal _ (le_max_of_le_left hK₁), dist_eq_norm, dist_eq_norm, Prod.norm_def]
  have hd1 : |p.1 - q.1| ≤ ‖p - q‖ := by
    simpa [Prod.fst_sub, Real.norm_eq_abs] using norm_fst_le (p - q)
  have hd2 : ∀ i, |p.2 i - q.2 i| ≤ ‖p - q‖ := fun i ↦
    (norm_le_pi_norm (p.2 - q.2) i).trans (norm_snd_le (p - q))
  have hp1 : |p.1| ≤ M := (norm_fst_le p).trans hp.1
  have hq1 : |q.1| ≤ M := (norm_fst_le q).trans hq.1
  have hq2_abs : ∀ i, |q.2 i| ≤ M := fun i ↦
    (norm_le_pi_norm q.2 i).trans ((norm_snd_le q).trans hq.1)
  refine max_le ?_ ?_
  · have hsub_mf : (deterministicVectorField α p).1 - (deterministicVectorField α q).1 =
        4 * Real.pi * α ^ (-1 / 3 : ℝ) *
          ∑ i : Fin I, (q.2 i * (q.1 - p.1) + (q.2 i - p.2 i) * p.1) := by
      simp only [deterministicVectorField, meanFieldDrift_def, ← mul_sub, ← Finset.sum_sub_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [Prod.fst_sub, Real.norm_eq_abs, hsub_mf, abs_mul,
      abs_of_pos (by positivity : 0 < 4 * Real.pi * α ^ (-1 / 3 : ℝ))]
    have hsum_le : |∑ i : Fin I, (q.2 i * (q.1 - p.1) + (q.2 i - p.2 i) * p.1)| ≤
        (I : ℝ) * (2 * M * ‖p - q‖) := by
      calc _ ≤ ∑ i : Fin I, |q.2 i * (q.1 - p.1) + (q.2 i - p.2 i) * p.1| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin I, (2 * M * ‖p - q‖) := Finset.sum_le_sum fun i _ ↦ by
            have h1 : |q.2 i * (q.1 - p.1)| ≤ M * ‖p - q‖ := by
              rw [abs_mul, abs_sub_comm]; exact mul_le_mul (hq2_abs i) hd1 (abs_nonneg _) hM
            have h2 : |(q.2 i - p.2 i) * p.1| ≤ ‖p - q‖ * M := by
              rw [abs_mul, abs_sub_comm]
              exact mul_le_mul (hd2 i) hp1 (abs_nonneg _) (norm_nonneg _)
            linarith [abs_add_le (q.2 i * (q.1 - p.1)) ((q.2 i - p.2 i) * p.1)]
        _ = (I : ℝ) * (2 * M * ‖p - q‖) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc 4 * Real.pi * α ^ (-1 / 3 : ℝ) *
          |∑ i : Fin I, (q.2 i * (q.1 - p.1) + (q.2 i - p.2 i) * p.1)|
        ≤ 4 * Real.pi * α ^ (-1 / 3 : ℝ) * ((I : ℝ) * (2 * M * ‖p - q‖)) := by gcongr
      _ = K₁ * ‖p - q‖ := by ring
      _ ≤ max K₁ K₂ * ‖p - q‖ := mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) (norm_nonneg _)
  · rw [Prod.snd_sub,
      pi_norm_le_iff_of_nonneg (mul_nonneg (le_max_of_le_left hK₁) (norm_nonneg _))]
    intro i
    have hpi : 0 < p.2 i := lt_of_lt_of_le hδ (hp.2 i)
    have hqi : 0 < q.2 i := lt_of_lt_of_le hδ (hq.2 i)
    have hpi_ne : p.2 i ≠ 0 := hpi.ne'
    have hqi_ne : q.2 i ≠ 0 := hqi.ne'
    rw [Pi.sub_apply, Real.norm_eq_abs]
    change |radiiDrift p.1 (p.2 i) - radiiDrift q.1 (q.2 i)| ≤ max K₁ K₂ * ‖p - q‖
    rw [show radiiDrift p.1 (p.2 i) - radiiDrift q.1 (q.2 i) =
        (p.1 - q.1) / p.2 i + q.1 * (q.2 i - p.2 i) / (p.2 i * q.2 i) -
          ((q.2 i - p.2 i) / ((p.2 i) ^ 2 * q.2 i) +
            (q.2 i - p.2 i) / (p.2 i * (q.2 i) ^ 2)) by
      rw [radiiDrift_def, radiiDrift_def]; field_simp; ring]
    have ht1 : |(p.1 - q.1) / p.2 i| ≤ ‖p - q‖ / δ := by
      rw [abs_div, abs_of_pos hpi]; exact div_le_div₀ (norm_nonneg _) hd1 hδ (hp.2 i)
    have ht2 : |q.1 * (q.2 i - p.2 i) / (p.2 i * q.2 i)| ≤ M * ‖p - q‖ / δ ^ 2 := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hpi hqi), abs_sub_comm]
      exact div_le_div₀ (mul_nonneg hM (norm_nonneg _))
        (mul_le_mul hq1 (hd2 i) (abs_nonneg _) hM) (pow_pos hδ 2)
        (by rw [sq]; exact mul_le_mul (hp.2 i) (hq.2 i) hδ.le hpi.le)
    have ht3 : |(q.2 i - p.2 i) / ((p.2 i) ^ 2 * q.2 i)| ≤ ‖p - q‖ / δ ^ 3 := by
      rw [abs_div, abs_of_pos (mul_pos (pow_pos hpi 2) hqi), abs_sub_comm]
      exact div_le_div₀ (norm_nonneg _) (hd2 i) (pow_pos hδ 3) (by
        rw [pow_succ]
        exact mul_le_mul (pow_le_pow_left₀ hδ.le (hp.2 i) 2) (hq.2 i) hδ.le (pow_nonneg hpi.le 2))
    have ht4 : |(q.2 i - p.2 i) / (p.2 i * (q.2 i) ^ 2)| ≤ ‖p - q‖ / δ ^ 3 := by
      rw [abs_div, abs_of_pos (mul_pos hpi (pow_pos hqi 2)), abs_sub_comm]
      exact div_le_div₀ (norm_nonneg _) (hd2 i) (pow_pos hδ 3) (by
        rw [pow_succ']
        exact mul_le_mul (hp.2 i) (pow_le_pow_left₀ hδ.le (hq.2 i) 2) (pow_nonneg hδ.le 2) hpi.le)
    have habs : |(p.1 - q.1) / p.2 i + q.1 * (q.2 i - p.2 i) / (p.2 i * q.2 i) -
        ((q.2 i - p.2 i) / ((p.2 i) ^ 2 * q.2 i) + (q.2 i - p.2 i) / (p.2 i * (q.2 i) ^ 2))| ≤
        (|(p.1 - q.1) / p.2 i| + |q.1 * (q.2 i - p.2 i) / (p.2 i * q.2 i)|) +
          (|(q.2 i - p.2 i) / ((p.2 i) ^ 2 * q.2 i)| +
            |(q.2 i - p.2 i) / (p.2 i * (q.2 i) ^ 2)|) := by
      refine (abs_sub_le _ 0 _).trans ?_
      rw [sub_zero, zero_sub, abs_neg]; exact add_le_add (abs_add_le _ _) (abs_add_le _ _)
    have hK₂_eq : ‖p - q‖ / δ + M * ‖p - q‖ / δ ^ 2 +
        (‖p - q‖ / δ ^ 3 + ‖p - q‖ / δ ^ 3) = K₂ * ‖p - q‖ := by simp only [K₂]; ring
    exact (by linarith : _ ≤ K₂ * ‖p - q‖).trans
      (mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) (norm_nonneg _))

/-- **Local Picard–Lindelöf existence** for the `(I + 1)`-dimensional deterministic radii and
mean-field ODE system. -/
theorem exists_solvesDeterministicRadiiODE {I : ℕ} {α : ℝ} (hα : 0 < α)
    {R₀ : Fin I → ℝ} (hR₀ : ∀ i, 0 < R₀ i) (vInf₀ : ℝ) :
    ∃ τ > 0, ∃ R : ℝ → Fin I → ℝ, ∃ vInf : ℝ → ℝ,
      R 0 = R₀ ∧ vInf 0 = vInf₀ ∧ SolvesDeterministicRadiiODE α R vInf τ := by
  let x₀ : ℝ × (Fin I → ℝ) := (vInf₀, R₀)
  obtain ⟨rMin, hrMin_pos, hrMin_le⟩ := exists_pos_forall_le hR₀
  let δ : ℝ := rMin / 2
  have hδ : 0 < δ := half_pos hrMin_pos
  let a : ℝ≥0 := δ.toNNReal
  have ha_coe : (a : ℝ) = δ := Real.coe_toNNReal δ hδ.le
  let M : ℝ := ‖x₀‖ + δ
  have hsub : closedBall x₀ a ⊆ boundedPositiveRadiiSet I M δ := fun p hp ↦ by
    rw [mem_closedBall, dist_eq_norm, ha_coe] at hp
    refine ⟨(norm_le_norm_sub_add p x₀).trans (by linarith), fun i ↦ ?_⟩
    have hi : |p.2 i - R₀ i| ≤ δ :=
      ((norm_le_pi_norm (p.2 - R₀) i).trans (norm_snd_le (p - x₀))).trans hp
    linarith [(abs_le.mp hi).1, hrMin_le i, show δ = rMin / 2 from rfl]
  obtain ⟨K, hLip⟩ :=
    lipschitzOnWith_deterministicVectorField (I := I) hα (by positivity : 0 ≤ M) hδ
  have hLip_ball : LipschitzOnWith K (deterministicVectorField α) (closedBall x₀ a) :=
    hLip.mono hsub
  let L : ℝ≥0 := ((K : ℝ) * δ + ‖deterministicVectorField α x₀‖).toNNReal
  have hL_coe : (L : ℝ) = (K : ℝ) * δ + ‖deterministicVectorField α x₀‖ :=
    Real.coe_toNNReal _ (by positivity)
  have hBound : ∀ p ∈ closedBall x₀ a, ‖deterministicVectorField α p‖ ≤ L := fun p hp ↦ by
    rw [hL_coe]
    have hdist := hLip_ball.dist_le_mul p hp x₀ (mem_closedBall_self a.2)
    rw [dist_eq_norm, dist_eq_norm] at hdist
    have hp' : ‖p - x₀‖ ≤ δ := by simpa [mem_closedBall, dist_eq_norm, ha_coe] using hp
    linarith [norm_le_norm_sub_add (deterministicVectorField α p) (deterministicVectorField α x₀),
      mul_le_mul_of_nonneg_left hp' (NNReal.coe_nonneg K)]
  let τ : ℝ := δ / ((L : ℝ) + 1)
  have hτ : 0 < τ := div_pos hδ (by positivity)
  let t₀ : Set.Icc (0 : ℝ) τ := ⟨0, ⟨le_rfl, hτ.le⟩⟩
  have hPL : IsPicardLindelof (fun _ ↦ deterministicVectorField α) t₀ x₀ a 0 L K := by
    refine IsPicardLindelof.of_time_independent hBound hLip_ball ?_
    simp only [t₀, NNReal.coe_zero, sub_zero, max_eq_left hτ.le, ha_coe]
    calc (L : ℝ) * τ = ((L : ℝ) / ((L : ℝ) + 1)) * δ := by simp [τ]; ring
      _ ≤ 1 * δ := by gcongr; rw [div_le_one (by positivity)]; linarith
      _ = δ := one_mul δ
  obtain ⟨γ, hγ0, hγderiv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hnhds : γ ⁻¹' Metric.ball x₀ δ ∈ 𝓝[Set.Icc 0 τ] 0 :=
    ((hγderiv 0 ⟨le_rfl, hτ.le⟩).continuousWithinAt).preimage_mem_nhdsWithin
      (hγ0.symm ▸ Metric.ball_mem_nhds x₀ hδ)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
  let τ' : ℝ := min τ (ε / 2)
  have hτ' : 0 < τ' := lt_min hτ (half_pos hε)
  have hIcc_sub : Set.Icc 0 τ' ⊆ Set.Icc 0 τ := Set.Icc_subset_Icc_right (min_le_left _ _)
  refine ⟨τ', hτ', fun t ↦ (γ t).2, fun t ↦ (γ t).1,
    congrArg Prod.snd hγ0, congrArg Prod.fst hγ0, ?_⟩
  rw [solvesDeterministicRadiiODE_iff]
  refine ⟨hτ', fun t ht i ↦ ?_, fun t ht ↦ ?_, fun i t ht ↦ ?_⟩
  · have ht_dist : t ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt (ht.2.trans (min_le_right τ (ε / 2))) (half_lt_self hε)
    exact lt_of_lt_of_le hδ
      ((hsub ((ball_subset_closedBall.trans (by rw [ha_coe])) (hball ⟨ht_dist, hIcc_sub ht⟩))).2 i)
  · exact (ContinuousLinearMap.fst ℝ ℝ (Fin I → ℝ)).hasFDerivAt.comp_hasDerivWithinAt t
      ((hγderiv t (hIcc_sub ht)).mono hIcc_sub)
  · exact ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin I → ℝ))).hasFDerivAt.comp_hasDerivWithinAt t
      ((hγderiv t (hIcc_sub ht)).mono hIcc_sub)

private lemma hasDerivWithinAt_pair_of_solvesDeterministicRadiiODE {I : ℕ} {α T : ℝ}
    {R : ℝ → Fin I → ℝ} {vInf : ℝ → ℝ}
    (hsol : SolvesDeterministicRadiiODE α R vInf T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun s ↦ (vInf s, R s))
      (deterministicVectorField α (vInf t, R t)) (Set.Icc 0 T) t := by
  rw [solvesDeterministicRadiiODE_iff] at hsol
  exact (hsol.2.2.1 t ht).prodMk (hasDerivWithinAt_pi.mpr fun i ↦ hsol.2.2.2 i t ht)

private lemma hasDerivWithinAt_Ici_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {t T : ℝ}
    (hf : HasDerivWithinAt f f' (Set.Icc 0 T) t) (ht : t ∈ Set.Ico 0 T) :
    HasDerivWithinAt f f' (Set.Ici t) t :=
  hf.mono_of_mem_nhdsWithin
    (mem_of_superset (Ico_mem_nhdsGE ht.2) fun _ hu ↦ ⟨ht.1.trans hu.1, hu.2.le⟩)

/-- **Uniqueness on `Set.Icc 0 T`** for the `(I + 1)`-dimensional deterministic radii and
mean-field ODE system with `0 < α`. -/
theorem eqOn_of_solvesDeterministicRadiiODE {I : ℕ} {α T : ℝ} (hα : 0 < α)
    {R₁ R₂ : ℝ → Fin I → ℝ} {vInf₁ vInf₂ : ℝ → ℝ}
    (hsol₁ : SolvesDeterministicRadiiODE α R₁ vInf₁ T)
    (hsol₂ : SolvesDeterministicRadiiODE α R₂ vInf₂ T)
    (hR₀ : R₁ 0 = R₂ 0) (hv₀ : vInf₁ 0 = vInf₂ 0) :
    Set.EqOn R₁ R₂ (Set.Icc 0 T) ∧ Set.EqOn vInf₁ vInf₂ (Set.Icc 0 T) := by
  have hT : 0 ≤ T := (solvesDeterministicRadiiODE_iff.mp hsol₁).1.le
  let γ₁ : ℝ → ℝ × (Fin I → ℝ) := fun t ↦ (vInf₁ t, R₁ t)
  let γ₂ : ℝ → ℝ × (Fin I → ℝ) := fun t ↦ (vInf₂ t, R₂ t)
  have hd₁ := fun t (ht : t ∈ Set.Icc 0 T) ↦
    hasDerivWithinAt_pair_of_solvesDeterministicRadiiODE hsol₁ ht
  have hd₂ := fun t (ht : t ∈ Set.Icc 0 T) ↦
    hasDerivWithinAt_pair_of_solvesDeterministicRadiiODE hsol₂ ht
  have hc₁ : ContinuousOn γ₁ (Set.Icc 0 T) := HasDerivWithinAt.continuousOn hd₁
  have hc₂ : ContinuousOn γ₂ (Set.Icc 0 T) := HasDerivWithinAt.continuousOn hd₂
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₁
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₂
  have hpos₁ := (solvesDeterministicRadiiODE_iff.mp hsol₁).2.1
  have hpos₂ := (solvesDeterministicRadiiODE_iff.mp hsol₂).2.1
  have hex_min : ∀ i : Fin I, ∃ m > 0, ∀ t ∈ Set.Icc 0 T, m ≤ R₁ t i ∧ m ≤ R₂ t i := fun i ↦ by
    have hproj : Continuous fun p : ℝ × (Fin I → ℝ) ↦ p.2 i :=
      (continuous_apply i).comp continuous_snd
    obtain ⟨tm, htm, hmin_all⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hT⟩
      ((hproj.comp_continuousOn hc₁).inf (hproj.comp_continuousOn hc₂))
    refine ⟨min (R₁ tm i) (R₂ tm i), lt_min (hpos₁ tm htm i) (hpos₂ tm htm i), fun t ht ↦ ?_⟩
    have hle : min (R₁ tm i) (R₂ tm i) ≤ min (R₁ t i) (R₂ t i) := hmin_all ht
    exact ⟨hle.trans (min_le_left _ _), hle.trans (min_le_right _ _)⟩
  choose mVal hm_pos hm_le using hex_min
  obtain ⟨δ, hδ, hδ_le⟩ := exists_pos_forall_le hm_pos
  obtain ⟨K, hLip⟩ :=
    lipschitzOnWith_deterministicVectorField (I := I) hα (le_max_left 0 (max M₁ M₂)) hδ
  have heq : Set.EqOn γ₁ γ₂ (Set.Icc 0 T) :=
    ODE_solution_unique_of_mem_Icc_right (fun _ _ ↦ hLip) hc₁
      (fun t ht ↦ hasDerivWithinAt_Ici_of_Icc (hd₁ t ⟨ht.1, ht.2.le⟩) ht)
      (fun t ht ↦ ⟨(hM₁ t ⟨ht.1, ht.2.le⟩).trans ((le_max_left M₁ M₂).trans (le_max_right 0 _)),
        fun i ↦ (hδ_le i).trans (hm_le i t ⟨ht.1, ht.2.le⟩).1⟩)
      hc₂ (fun t ht ↦ hasDerivWithinAt_Ici_of_Icc (hd₂ t ⟨ht.1, ht.2.le⟩) ht)
      (fun t ht ↦ ⟨(hM₂ t ⟨ht.1, ht.2.le⟩).trans ((le_max_right M₁ M₂).trans (le_max_right 0 _)),
        fun i ↦ (hδ_le i).trans (hm_le i t ⟨ht.1, ht.2.le⟩).2⟩)
      (Prod.ext hv₀ hR₀)
  exact ⟨fun t ht ↦ congrArg Prod.snd (heq ht), fun t ht ↦ congrArg Prod.fst (heq ht)⟩

/-! ### Conservation Laws, Equilibria, and Ostwald Coarsening -/

private lemma eq_of_hasDerivWithinAt_zero_Icc {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt f 0 (Set.Icc 0 T) s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : f t = f 0 := by
  refine (convex_Icc 0 T).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hf s hs).differentiableWithinAt) (fun s hs ↦ ?_) ht (left_mem_Icc.mpr hT.le)
  have hfd : HasFDerivWithinAt f (0 : ℝ →L[ℝ] ℝ) (Set.Icc 0 T) s := by
    simpa using (hf s hs).hasFDerivWithinAt
  exact hfd.fderivWithin (uniqueDiffOn_Icc hT s hs)

/-- **Exact finite-`α` mass conservation**: for `0 < α`, along any solution `(R, vInf)` of
`SolvesDeterministicRadiiODE α R vInf T`, `α ^ (1 / 3) * vInf t + (4π / 3) * ∑ i, (R t i) ^ 3`
is constant on `Set.Icc 0 T`. -/
theorem mass_conservation_of_solvesDeterministicRadiiODE {I : ℕ} {α T : ℝ} (hα : 0 < α)
    {R : ℝ → Fin I → ℝ} {vInf : ℝ → ℝ}
    (hsol : SolvesDeterministicRadiiODE α R vInf T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    α ^ (1 / 3 : ℝ) * vInf t + (4 * Real.pi / 3) * ∑ i, (R t i) ^ 3 =
      α ^ (1 / 3 : ℝ) * vInf 0 + (4 * Real.pi / 3) * ∑ i, (R 0 i) ^ 3 := by
  obtain ⟨hT, _, hv, hR3⟩ := solvesCubedDerivativeODE_iff.mp
    (solvesDeterministicRadiiODE_iff_solvesCubedDerivativeODE.mp hsol)
  have hα_mul : α ^ (1 / 3 : ℝ) * α ^ (-1 / 3 : ℝ) = 1 := by rw [← Real.rpow_add hα]; norm_num
  refine eq_of_hasDerivWithinAt_zero_Icc hT
    (f := fun s ↦ α ^ (1 / 3 : ℝ) * vInf s + (4 * Real.pi / 3) * ∑ i, (R s i) ^ 3)
    (fun s hs ↦ ?_) ht
  refine (((hv s hs).const_mul (α ^ (1 / 3 : ℝ))).add
    ((HasDerivWithinAt.fun_sum fun i _ ↦ hR3 i s hs).const_mul (4 * Real.pi / 3))).congr_deriv ?_
  rw [meanFieldDrift_def, show α ^ (1 / 3 : ℝ) *
      (4 * Real.pi * α ^ (-1 / 3 : ℝ) * ∑ i, (1 - R s i * vInf s)) =
      4 * Real.pi * ∑ i, (1 - R s i * vInf s) by
    rw [show α ^ (1 / 3 : ℝ) * (4 * Real.pi * α ^ (-1 / 3 : ℝ) * ∑ i, (1 - R s i * vInf s)) =
      4 * Real.pi * (α ^ (1 / 3 : ℝ) * α ^ (-1 / 3 : ℝ)) * ∑ i, (1 - R s i * vInf s) by ring,
      hα_mul, mul_one],
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun _ _ ↦ by ring

/-- **Quasi-static solid-volume conservation**: on `Set.Icc 0 T` (`0 < T`), when positive radii
evolve by `Ṙ_i = radiiDrift (vInf t) (R_i t)` with `vInf t = initialMeanField (R t)`, the
cubed-radius sum `∑ i, (R t i) ^ 3` is conserved. -/
theorem solid_volume_conservation_of_initialMeanField {I : ℕ} {T : ℝ} (hT : 0 < T)
    {R : ℝ → Fin I → ℝ} {vInf : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc 0 T, ∀ i,
      HasDerivWithinAt (fun s ↦ R s i) (radiiDrift (vInf t) (R t i)) (Set.Icc 0 T) t)
    (hpos : ∀ t ∈ Set.Icc 0 T, ∀ i, 0 < R t i)
    (hmean : ∀ t ∈ Set.Icc 0 T, vInf t = initialMeanField (R t))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∑ i, (R t i) ^ 3 = ∑ i, (R 0 i) ^ 3 := by
  refine eq_of_hasDerivWithinAt_zero_Icc hT (f := fun s ↦ ∑ i, (R s i) ^ 3) (fun s hs ↦ ?_) ht
  refine (HasDerivWithinAt.fun_sum fun i _ ↦
    (hasDerivWithinAt_radiiDrift_iff_cubed (fun τ hτ ↦ hpos τ hτ i) hs).mp
      (hderiv s hs i)).congr_deriv ?_
  rcases Nat.eq_zero_or_pos I with rfl | hI
  · simp
  · have hsum_ne : ∑ i, R s i ≠ 0 :=
      (Finset.sum_pos (fun i _ ↦ hpos s hs i) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hI⟩⟩)).ne'
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, hmean s hs, initialMeanField_def, nsmul_eq_mul]
    field_simp; ring

/-- **Terminal surviving-ball spread formula**: if solid volume is conserved at `R_end` where only
`i₀` survives (`0 ≤ R_end i₀` and `R_end j = 0` for `j ≠ i₀`), then
`2 * R_end i₀ = 2 * (∑ i, (R₀ i) ^ 3) ^ (1 / 3)`. -/
theorem surviving_ball_spread_eq {I : ℕ} {R₀ R_end : Fin I → ℝ} {i₀ : Fin I}
    (hvol : ∑ i, (R_end i) ^ 3 = ∑ i, (R₀ i) ^ 3) (hi₀ : 0 ≤ R_end i₀)
    (hvanish : ∀ j, j ≠ i₀ → R_end j = 0) :
    2 * R_end i₀ = 2 * (∑ i, (R₀ i) ^ 3) ^ (1 / 3 : ℝ) := by
  have hsingle : ∑ i, (R_end i) ^ 3 = (R_end i₀) ^ 3 :=
    Fintype.sum_eq_single i₀ fun j hj ↦ by rw [hvanish j hj, zero_pow (by norm_num)]
  rw [← hvol, hsingle, rpow_one_third_pow_three hi₀]

/-- **Two-ball vanishing maximum-spread theorem**: for a two-sphere trajectory
`R : ℝ → Fin 2 → ℝ` on `Set.Icc 0 tv` (`0 ≤ tv`) with conserved cubed-radius sum, nonnegative
radii, and vanishing first ball `R tv 0 = 0`, `2 * R tv 1` bounds both spreads on `Set.Icc 0 tv`
and equals `2 * ((R 0 0) ^ 3 + (R 0 1) ^ 3) ^ (1 / 3)`. -/
theorem two_ball_max_spread_at_vanishing {tv : ℝ} (htv : 0 ≤ tv) {R : ℝ → Fin 2 → ℝ}
    (hvol : ∀ t ∈ Set.Icc 0 tv, (R t 0) ^ 3 + (R t 1) ^ 3 = (R 0 0) ^ 3 + (R 0 1) ^ 3)
    (hnonneg : ∀ t ∈ Set.Icc 0 tv, 0 ≤ R t 0 ∧ 0 ≤ R t 1)
    (hvanish : R tv 0 = 0) {t : ℝ} (ht : t ∈ Set.Icc 0 tv) :
    2 * R t 0 ≤ 2 * R tv 1 ∧ 2 * R t 1 ≤ 2 * R tv 1 ∧
      2 * R tv 1 = 2 * ((R 0 0) ^ 3 + (R 0 1) ^ 3) ^ (1 / 3 : ℝ) := by
  have htv_mem : tv ∈ Set.Icc 0 tv := ⟨htv, le_rfl⟩
  have htv_nonneg : 0 ≤ R tv 1 := (hnonneg tv htv_mem).2
  have htv_cube : (R tv 1) ^ 3 = (R 0 0) ^ 3 + (R 0 1) ^ 3 := by
    have hv := hvol tv htv_mem; rwa [hvanish, zero_pow (by norm_num), zero_add] at hv
  have hsum_t : (R t 0) ^ 3 + (R t 1) ^ 3 = (R tv 1) ^ 3 := (hvol t ht).trans htv_cube.symm
  have hle_of_cube : ∀ {r : ℝ}, r ^ 3 ≤ (R tv 1) ^ 3 → r ≤ R tv 1 := fun {r} hcube ↦ by
    by_contra hlt
    linarith [pow_lt_pow_left₀ (lt_of_not_ge hlt) htv_nonneg (by norm_num : 3 ≠ 0)]
  have h0_le : R t 0 ≤ R tv 1 := hle_of_cube (by linarith [pow_nonneg (hnonneg t ht).2 3])
  have h1_le : R t 1 ≤ R tv 1 := hle_of_cube (by linarith [pow_nonneg (hnonneg t ht).1 3])
  refine ⟨by linarith, by linarith, ?_⟩
  rw [← htv_cube, rpow_one_third_pow_three htv_nonneg]

/-- **Equal-radii stationary equilibrium**: for `0 < α`, `0 < r₀`, and `0 < T`, the constant
configuration `R t i = r₀` with `vInf t = 1 / r₀` solves `SolvesDeterministicRadiiODE` on
`Set.Icc 0 T` and is the unique solution starting from `(fun _ ↦ r₀, 1 / r₀)`. -/
theorem solvesDeterministicRadiiODE_const_equal {I : ℕ} {α : ℝ} (hα : 0 < α) {r₀ : ℝ}
    (hr₀ : 0 < r₀) {T : ℝ} (hT : 0 < T) :
    SolvesDeterministicRadiiODE α (fun _ (_ : Fin I) ↦ r₀) (fun _ ↦ 1 / r₀) T ∧
      ∀ (R : ℝ → Fin I → ℝ) (vInf : ℝ → ℝ), SolvesDeterministicRadiiODE α R vInf T →
        R 0 = (fun _ ↦ r₀) → vInf 0 = 1 / r₀ →
        Set.EqOn R (fun _ _ ↦ r₀) (Set.Icc 0 T) ∧
          Set.EqOn vInf (fun _ ↦ 1 / r₀) (Set.Icc 0 T) := by
  have hconst : SolvesDeterministicRadiiODE α (fun _ (_ : Fin I) ↦ r₀) (fun _ ↦ 1 / r₀) T := by
    rw [solvesDeterministicRadiiODE_iff]
    have hr₀_ne : r₀ ≠ 0 := hr₀.ne'
    refine ⟨hT, fun _ _ _ ↦ hr₀, fun t _ ↦ ?_, fun _ t _ ↦ ?_⟩
    · rw [meanFieldDrift_def, show ∑ _i : Fin I, (1 - r₀ * (1 / r₀)) = 0 from
        Finset.sum_eq_zero fun _ _ ↦ by field_simp; ring, mul_zero]
      exact hasDerivWithinAt_const t (Set.Icc 0 T) (1 / r₀)
    · rw [one_div, radiiDrift_inv_self hr₀_ne]
      exact hasDerivWithinAt_const t (Set.Icc 0 T) r₀
  exact ⟨hconst, fun R vInf hsol hR₀ hv₀ ↦
    eqOn_of_solvesDeterministicRadiiODE hα hsol hconst hR₀ hv₀⟩

/-- **Strict order preservation under `radiiDrift`**: on `Set.Icc 0 T` (`0 < T`), positive radius
trajectories `R₁, R₂` evolving under continuous `vInf` with `R₁ 0 < R₂ 0` satisfy `R₁ t < R₂ t`. -/
theorem strict_order_preserved_of_radiiDrift {T : ℝ} (hT : 0 < T) {R₁ R₂ vInf : ℝ → ℝ}
    (hpos₁ : ∀ t ∈ Set.Icc 0 T, 0 < R₁ t) (hpos₂ : ∀ t ∈ Set.Icc 0 T, 0 < R₂ t)
    (hderiv₁ : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt R₁ (radiiDrift (vInf t) (R₁ t)) (Set.Icc 0 T) t)
    (hderiv₂ : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt R₂ (radiiDrift (vInf t) (R₂ t)) (Set.Icc 0 T) t)
    (hvInf : ContinuousOn vInf (Set.Icc 0 T))
    (h0 : R₁ 0 < R₂ 0) {t : ℝ} (ht : t ∈ Set.Icc 0 T) : R₁ t < R₂ t := by
  have ht0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
  let denom : ℝ → ℝ := fun s ↦ (R₂ s) ^ 2 + R₂ s * R₁ s + (R₁ s) ^ 2
  have hdenom_pos : ∀ s ∈ Set.Icc 0 T, 0 < denom s := fun s hs ↦ by
    have h1 := hpos₁ s hs; have h2 := hpos₂ s hs; dsimp [denom]; positivity
  let g : ℝ → ℝ := fun s ↦ 3 * vInf s / denom s
  have hc₁ : ContinuousOn R₁ (Set.Icc 0 T) := HasDerivWithinAt.continuousOn hderiv₁
  have hc₂ : ContinuousOn R₂ (Set.Icc 0 T) := HasDerivWithinAt.continuousOn hderiv₂
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    (continuousOn_const.mul hvInf).div (((hc₂.pow 2).add (hc₂.mul hc₁)).add (hc₁.pow 2))
      fun s hs ↦ (hdenom_pos s hs).ne'
  let G : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, g τ
  have hG_deriv : ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt G (g s) (Set.Icc 0 T) s := fun s hs ↦ by
    have : Fact (s ∈ Set.Icc 0 T) := ⟨hs⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right
      (hg_cont.mono (uIcc_subset_Icc ht0 hs)).intervalIntegrable
      (hg_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s) (hg_cont s hs)
  let H : ℝ → ℝ := fun s ↦ Real.exp (-G s) * ((R₂ s) ^ 3 - (R₁ s) ^ 3)
  have hH_const : H t = H 0 := by
    refine eq_of_hasDerivWithinAt_zero_Icc hT (fun s hs ↦ ?_) ht
    have hd1 := (hasDerivWithinAt_radiiDrift_iff_cubed hpos₁ hs).mp (hderiv₁ s hs)
    have hd2 := (hasDerivWithinAt_radiiDrift_iff_cubed hpos₂ hs).mp (hderiv₂ s hs)
    have hexp : HasDerivWithinAt (fun τ ↦ Real.exp (-G τ))
        (Real.exp (-G s) * (-g s)) (Set.Icc 0 T) s := by
      simpa [mul_comm] using (hG_deriv s hs).neg.exp
    refine (hexp.mul (hd2.sub hd1)).congr_deriv ?_
    have hden_ne : denom s ≠ 0 := (hdenom_pos s hs).ne'
    dsimp [g]
    rw [show (R₂ s) ^ 3 - (R₁ s) ^ 3 = (R₂ s - R₁ s) * denom s by dsimp [denom]; ring]
    field_simp; ring
  have hH0_pos : 0 < H 0 := by
    dsimp [H, G]; rw [intervalIntegral.integral_same, neg_zero, Real.exp_zero, one_mul]
    linarith [pow_lt_pow_left₀ h0 (hpos₁ 0 ht0).le (by norm_num : 3 ≠ 0)]
  have hHt_pos : 0 < H t := hH_const.symm ▸ hH0_pos
  have hdiff_pos := pos_of_mul_pos_right hHt_pos (Real.exp_pos (-G t)).le
  by_contra hge; linarith [pow_le_pow_left₀ (hpos₂ t ht).le (le_of_not_gt hge) 3]

/-- Along any solution of `SolvesDeterministicRadiiODE`, initial strict ordering `R 0 i < R 0 j`
is preserved at all times `t ∈ Set.Icc 0 T`. -/
theorem strict_order_preserved_of_solvesDeterministicRadiiODE {I : ℕ} {α T : ℝ}
    {R : ℝ → Fin I → ℝ} {vInf : ℝ → ℝ} (hsol : SolvesDeterministicRadiiODE α R vInf T)
    {i j : Fin I} (hij : R 0 i < R 0 j) {t : ℝ} (ht : t ∈ Set.Icc 0 T) : R t i < R t j := by
  rw [solvesDeterministicRadiiODE_iff] at hsol
  exact strict_order_preserved_of_radiiDrift hsol.1
    (fun s hs ↦ hsol.2.1 s hs i) (fun s hs ↦ hsol.2.1 s hs j)
    (hsol.2.2.2 i) (hsol.2.2.2 j) (HasDerivWithinAt.continuousOn hsol.2.2.1) hij ht

/-- **Two-ball Ostwald coarsening**: for `0 < r₁ < r₂` at `vInf = 2 / (r₁ + r₂)`, the smaller ball
has higher curvature (`1 / r₂ < 1 / r₁`) and shrinks while the larger ball grows. -/
theorem two_ball_coarsening {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    1 / r₂ < 1 / r₁ ∧ radiiDrift (2 / (r₁ + r₂)) r₁ < 0 ∧ 0 < radiiDrift (2 / (r₁ + r₂)) r₂ := by
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr₁₂
  have hr₁_ne : r₁ ≠ 0 := hr₁.ne'; have hr₂_ne : r₂ ≠ 0 := hr₂.ne'
  have hsum_ne : r₁ + r₂ ≠ 0 := (add_pos hr₁ hr₂).ne'
  refine ⟨one_div_lt_one_div_of_lt hr₁ hr₁₂, ?_, ?_⟩
  · rw [show radiiDrift (2 / (r₁ + r₂)) r₁ = (r₁ - r₂) / (r₁ ^ 2 * (r₁ + r₂)) by
      rw [radiiDrift_def]; field_simp; ring]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hr₁₂) (by positivity)
  · rw [show radiiDrift (2 / (r₁ + r₂)) r₂ = (r₂ - r₁) / (r₂ ^ 2 * (r₁ + r₂)) by
      rw [radiiDrift_def]; field_simp; ring]
    exact div_pos (sub_pos.mpr hr₁₂) (by positivity)

/-! ### Mean-Field Volume-Scaling Benchmarks -/

private lemma isMeanFieldScaled_of_ub {I : ℕ} [NeZero I] {α M : ℝ} {R₀ : Fin I → ℝ}
    (hα : 0 < α) (hpos : ∀ i, 0 < R₀ i) (hle : ∀ i, R₀ i ≤ M)
    (hpow : ((I : ℝ) * M) ^ 9 < α ^ 4) : IsMeanFieldScaled α R₀ := by
  have hM : 0 ≤ (I : ℝ) * M := mul_nonneg (Nat.cast_nonneg I)
    ((hpos ⟨0, NeZero.pos I⟩).le.trans (hle ⟨0, NeZero.pos I⟩))
  refine isMeanFieldScaled_iff.mpr ⟨hα, hpos, (mul_le_mul_of_nonneg_left
    (Finset.sup'_le _ _ fun i _ ↦ hle i) (Nat.cast_nonneg I)).trans_lt ?_⟩
  rw [← pow_lt_pow_iff_left₀ hM (Real.rpow_nonneg hα.le _) (by norm_num : 9 ≠ 0)]
  rwa [← Real.rpow_natCast (α ^ (4 / 9 : ℝ)) 9, ← Real.rpow_mul hα.le,
    show (4 / 9 : ℝ) * (9 : ℕ) = (4 : ℕ) by norm_num, Real.rpow_natCast]

/-- Mean-field volume scaling holds for `R₀ = ![1, 2, 3, 8]` at `α = 10000`. -/
theorem isMeanFieldScaled_fourSphere : IsMeanFieldScaled 10000 ![(1 : ℝ), 2, 3, 8] :=
  isMeanFieldScaled_of_ub (I := 4) (M := 8) (by norm_num) (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num) (by rw [Nat.cast_ofNat]; norm_num)

/-- Mean-field volume scaling holds for `100` balls with comparative radii
`R_i(0) = (25 / 100) * ‖p_i • xIntr‖` (`0 < p_i ≤ 1`, `‖xIntr‖ = 15`) at `α = 10000000`. -/
theorem isMeanFieldScaled_hundredSphere {xIntr : EuclideanSpace ℝ (Fin 3)} (hx : ‖xIntr‖ = 15)
    {p : Fin 100 → ℝ} (hp : ∀ i, 0 < p i ∧ p i ≤ 1) :
    IsMeanFieldScaled 10000000 (fun i : Fin 100 ↦ (25 / 100) * ‖p i • xIntr‖) := by
  have hnorm : ∀ i, ‖p i • xIntr‖ = p i * 15 := fun i ↦ by
    rw [norm_smul, Real.norm_of_nonneg (hp i).1.le, hx]
  exact isMeanFieldScaled_of_ub (M := 15 / 4) (by norm_num)
    (fun i ↦ by rw [hnorm i]; linarith [(hp i).1])
    (fun i ↦ by rw [hnorm i]; linarith [(hp i).2]) (by rw [Nat.cast_ofNat]; norm_num)

/-- Mean-field volume scaling holds for `R₀ = ![5 / 2, 3 / 2]` at `α = 1000`. -/
theorem isMeanFieldScaled_twoSphere : IsMeanFieldScaled 1000 ![(5 / 2 : ℝ), 3 / 2] :=
  isMeanFieldScaled_of_ub (I := 2) (M := 5 / 2) (by norm_num)
    (fun i ↦ by fin_cases i <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num) (by rw [Nat.cast_ofNat]; norm_num)

private lemma isMeanFieldScaled_singleSphere_of_factor {k : ℝ} (hk0 : 0 < k)
    (hk : k ≤ 250 / 100) :
    IsMeanFieldScaled 100 (fun _ : Fin 1 ↦
      ‖(WithLp.toLp 2 ![3 / 1000, 7 / 1000, 15 / 1000] : EuclideanSpace ℝ (Fin 3))‖ * k) := by
  let x₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3 / 1000, 7 / 1000, 15 / 1000]
  have hnorm : ‖x₁‖ = √(283 / 1000000) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num [x₁]
  have hpos : 0 < ‖x₁‖ := hnorm ▸ Real.sqrt_pos.mpr (by norm_num)
  have hlt : ‖x₁‖ < 17 / 1000 := hnorm ▸ (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact isMeanFieldScaled_of_ub (I := 1) (M := 1) (by norm_num) (fun _ ↦ mul_pos hpos hk0)
    (fun _ ↦ by change ‖x₁‖ * k ≤ 1; nlinarith) (by norm_num)

/-- Mean-field volume scaling holds for the single-sphere large-spread benchmark centered at
`x₁ = (3 / 1000, 7 / 1000, 15 / 1000)` with initial radius `‖x₁‖ * (250 / 100)` and `α = 100`. -/
theorem isMeanFieldScaled_singleSphere_large :
    IsMeanFieldScaled 100 (fun _ : Fin 1 ↦
      ‖(WithLp.toLp 2 ![3 / 1000, 7 / 1000, 15 / 1000] : EuclideanSpace ℝ (Fin 3))‖ *
        (250 / 100)) :=
  isMeanFieldScaled_singleSphere_of_factor (by norm_num) le_rfl

/-- Mean-field volume scaling holds for the single-sphere small-spread benchmark centered at
`x₁ = (3 / 1000, 7 / 1000, 15 / 1000)` with initial radius `‖x₁‖ * (25 / 100)` and `α = 100`. -/
theorem isMeanFieldScaled_singleSphere_small :
    IsMeanFieldScaled 100 (fun _ : Fin 1 ↦
      ‖(WithLp.toLp 2 ![3 / 1000, 7 / 1000, 15 / 1000] : EuclideanSpace ℝ (Fin 3))‖ *
        (25 / 100)) :=
  isMeanFieldScaled_singleSphere_of_factor (by norm_num) (by norm_num)

/-- Negative benchmark showing `IsMeanFieldScaled` excludes `α = 1` for `R₀ = ![1, 2, 3, 8]`. -/
theorem not_isMeanFieldScaled_unit_alpha_fourSphere :
    ¬ IsMeanFieldScaled 1 ![(1 : ℝ), 2, 3, 8] := by
  rw [isMeanFieldScaled_iff]; rintro ⟨_, _, hlt⟩
  let R₀ : Fin 4 → ℝ := ![(1 : ℝ), 2, 3, 8]
  have hge : R₀ 3 ≤ Finset.univ.sup' Finset.univ_nonempty R₀ :=
    Finset.le_sup' R₀ (Finset.mem_univ (3 : Fin 4))
  have hR3 : R₀ 3 = 8 := rfl
  have hcast : ((4 : ℕ) : ℝ) = 4 := Nat.cast_ofNat
  rw [Real.one_rpow, hcast] at hlt; linarith

end Papers.arxiv_2012_13432

end
