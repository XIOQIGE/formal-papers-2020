module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Osetrin, Evgeny Osetrin, Altair
   Filippov, "Exact models of pure radiation in R2 gravity for spatially homogeneous wave-like
   Shapovalov spacetimes type II", arXiv:2012.08470, https://arxiv.org/abs/2012.08470v1, DOI:
   https://doi.org/10.1063/5.0054684. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2012_08470.B1Geometry

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Model Type B1: Curvature, Weyl Conformal Flatness, Petrov Type N, and $R^2$ Field Solutions

This module formalizes the curvature tensors, Petrov type N classification, conformal-flatness
criterion, and exact Starobinsky $R^2$ pure-radiation field equations for the spatially
homogeneous wave-like Shapovalov type II model **B1** (`arXiv:2012.08470`).

Note that `PseudoRiemannian.riemannTensor` and `PseudoRiemannian.weylTensor` in `UnifiedShapovalov`
follow Lee's sign convention, opposite in overall sign to the coordinate tensor components
$R_{ijkl}$ and $C_{ijkl}$ in the source paper; `b1RiemannComponent` and `b1WeylComponent` expose
the paper's sign convention explicitly.

## Main declarations

- `Papers.arxiv_2012_08470.waveProfileQ_b1Profile`: wave-profile curvature invariant
  `Q(t) = -α² (1 - β²) / (t² - α²)²`.
- `Papers.arxiv_2012_08470.riemannTensor_b1Metric_apply`, `b1RiemannComponent`,
  `b1RiemannComponent_def`, `b1RiemannComponent_0101`, `b1RiemannComponent_0101_ne_zero`,
  `b1RiemannComponent_0313`, `b1RiemannComponent_0212`, `b1RiemannComponent_2323`,
  `b1RiemannComponent_0202`, `b1RiemannComponent_eq_zero_of_other`: explicit Riemann tensor formula,
  the omitted nonzero component `R_{0101} = 1 / (x³)⁴ ≠ 0`, and all independent components.
- `Papers.arxiv_2012_08470.ricciTensor_b1Metric_apply`, `b1RicciComponent`,
  `b1RicciComponent_def`, `b1RicciComponent_00`, `b1RicciComponent_01`, `b1RicciComponent_22`,
  `b1RicciComponent_33`, `b1RicciComponent_eq_zero_of_other`, `scalarCurvature_b1Metric_eq`:
  Ricci tensor components and constant negative scalar curvature `R = -12`.
- `Papers.arxiv_2012_08470.weylTensor_b1Metric_apply`, `b1WeylComponent`,
  `b1WeylComponent_def`, `b1WeylComponent_0202`, `b1WeylComponent_0303`,
  `b1WeylComponent_eq_zero_of_other`, `weylTensor_b1Metric_eq_zero_iff_at`,
  `weylTensor_b1Metric_eq_zero_iff`, `isPetrovTypeNAt_b1Metric_iff`,
  `isPetrovTypeN_b1Metric_iff`, `b1Metric_curvature_nonzero`,
  `b1_not_conformally_flat_iff`: Weyl components, conformal flatness iff `α = 0 ∨ β = 1 ∨ β = -1`,
  Petrov type N iff `α ≠ 0 ∧ β ≠ 1 ∧ β ≠ -1`, and non-flatness everywhere on `b1Domain α`.
- `Papers.arxiv_2012_08470.b1NullWaveVector_null`, `b1NullWaveVector_covector`,
  `isR2FieldEq_b1Metric_pureRadiation_iff`, `b1_r2FieldEq_pureRadiation_deduction`,
  `b1_radiation_vanishes_of_degen`, `b1_beta_mem_Icc_of_isR2FieldEq`,
  `b1_beta_mem_Ioo_of_standing`, `b1_beta_mem_Ioo_of_pos_radiation`,
  `b1Metric_exists_pos_pureRadiation_solution`: exact Starobinsky $R^2$ pure-radiation
  equivalence, wave-vector/covector deduction, parameter bounds `-1 ≤ β ≤ 1` and `-1 < β < 1`,
  and explicit non-vacuous smooth solution witness.

## Source correspondence

- `main.tex` (`arXiv:2012.08470`): Section 2 (lines 162–231,
  Equations (9)–(17)).

## Formalization notes

- Printed Eq. (9) (lines 162–171) omits the nonzero Riemann component `R_{0101} = 1 / (x³)⁴` from
  the list of nonzero components of $R_{ijkl}$ (compare Section 3's B2 formula, line 395, which
  explicitly includes `R_{0101} = 1 / (x³)⁴`). As proved in `b1RiemannComponent_0101` and
  `b1RiemannComponent_0101_ne_zero`, `R_{0101}` is nonzero at every point of `b1Domain α` for all
  `α, β : ℝ`, including `α = 0` or `β = ±1`.
- Printed Eq. (14) (line 202) writes `ε κ² (L¹)² = α² (1 - β²) (1 - 24 γ) ((x³)² / ((x⁰)² - α²))²`,
  which uses `κ²` consistently (unlike B2's Eq. (29)).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module PseudoRiemannian Set
  TauCeti.Manifold TopologicalSpace VectorField
open scoped BigOperators ContDiff Manifold Matrix Topology

noncomputable section

namespace Papers.arxiv_2012_08470

/-! ### 1. Wave-Profile Curvature Invariant for Model B1 -/

/-- Exact wave-profile invariant `Q(t) = -α² (1 - β²) / (t² - α²)²` for `b1Profile α β`
on `|α| < t`. -/
theorem waveProfileQ_b1Profile {α β t : ℝ} (ht : |α| < t) :
    waveProfileQ (b1Profile α β) t = -α ^ 2 * (1 - β ^ 2) / (t ^ 2 - α ^ 2) ^ 2 := by
  rw [waveProfileQ_eq_deriv_logDeriv (contDiffAt_b1Profile ht) (b1Profile_pos ht).ne']
  have hsq_pos : 0 < t ^ 2 - α ^ 2 := by
    have hm : 0 < t - α := sub_pos.mpr (lt_of_le_of_lt (le_abs_self α) ht)
    have hp : 0 < t + α := by linarith [lt_of_le_of_lt (neg_le_abs α) ht]
    nlinarith
  have hlog : (fun s : ℝ ↦ deriv (b1Profile α β) s / b1Profile α β s) =ᶠ[𝓝 t]
      fun s : ℝ ↦ 2 * (s - α * β) / (s ^ 2 - α ^ 2) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s (hs : |α| < s)
    rw [deriv_b1Profile hs]
    have hfp : b1Profile α β s ≠ 0 := (b1Profile_pos hs).ne'
    field_simp [hfp]
  have hd_num : HasDerivAt (fun s : ℝ ↦ 2 * (s - α * β)) 2 t := by
    refine (((hasDerivAt_id t).sub_const (α * β)).const_mul 2).congr_deriv ?_
    ring
  have hd_den : HasDerivAt (fun s : ℝ ↦ s ^ 2 - α ^ 2) (2 * t) t := by
    refine (((hasDerivAt_pow 2 t).sub_const (α ^ 2)).congr_deriv ?_)
    simp
  have hd_quot : HasDerivAt (fun s : ℝ ↦ 2 * (s - α * β) / (s ^ 2 - α ^ 2))
      ((2 * (t ^ 2 - α ^ 2) - 2 * (t - α * β) * (2 * t)) / (t ^ 2 - α ^ 2) ^ 2) t :=
    hd_num.div hd_den hsq_pos.ne'
  rw [hlog.deriv_eq, hd_quot.deriv, deriv_b1Profile ht]
  have hfp : b1Profile α β t ≠ 0 := (b1Profile_pos ht).ne'
  field_simp [hfp, hsq_pos.ne']
  ring

/-! ### 2. Riemann Tensor, Omitted `R_{0101}` Component, Ricci Tensor, and Scalar Curvature -/

private theorem rpow_sub_two_b1 {u r : ℝ} (hu : 0 < u) : u ^ r / u ^ 2 = u ^ (r - 2) := by
  simpa only [Real.rpow_two] using (Real.rpow_sub hu r 2).symm

private theorem b1Metric_tangent_apply (α β : ℝ) (x : b1Domain α)
    (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    b1Metric α β x u v =
      (u 0 * v 1 + u 1 * v 0 +
          ((x : Fin 4 → ℝ) 0 - α) ^ (1 - β) * ((x : Fin 4 → ℝ) 0 + α) ^ (1 + β) * (u 2 * v 2) +
          u 3 * v 3) / ((x : Fin 4 → ℝ) 3) ^ 2 :=
  b1Metric_apply α β x u v

private def b1BasisVec {α : ℝ} (x : b1Domain α) (i : Fin 4) : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x :=
  Pi.single i 1

private theorem b1BasisVec_coord {α : ℝ} (x : b1Domain α) (i j : Fin 4) :
    (b1BasisVec x i : Fin 4 → ℝ) j = if i = j then 1 else 0 := by
  change (Pi.single i (1 : ℝ) : Fin 4 → ℝ) j = _; rw [Pi.single_apply]; simp only [eq_comm]

private theorem b1Matrix_eq_ite (α β : ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) :
    b1Matrix α β x i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 3 ∧ j = 3) then (x 3)⁻¹ ^ 2
      else if i = 2 ∧ j = 2 then
        (x 0 - α) ^ (1 - β) * (x 0 + α) ^ (1 + β) / (x 3) ^ 2 else 0 := by
  rw [b1Matrix_def]
  fin_cases i <;> fin_cases j
  all_goals first | rfl | (dsimp only; rw [← b1Profile_apply]; rfl)

private theorem b1Metric_tangent_single (α β : ℝ) (x : b1Domain α) (i j : Fin 4) :
    b1Metric α β x (b1BasisVec x i) (b1BasisVec x j) = b1Matrix α β (x : Fin 4 → ℝ) i j := by
  rw [b1Metric_tangent_apply, b1Matrix_eq_ite]; simp only [b1BasisVec_coord]
  fin_cases i <;> fin_cases j <;> simp

private theorem riemannTensor_congr_b1 (α β : ℝ)
    {hf : ∀ x ∈ b1Domain α, ContDiffAt ℝ ∞ (b1Profile α β) (x 0)}
    {hf_pos : ∀ x ∈ b1Domain α, 0 < b1Profile α β (x 0)}
    {hx3 : ∀ x ∈ b1Domain α, x 3 ≠ 0}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := b1Domain α))
    [ContMDiffCovariantDerivative g.leviCivitaConnection ∞]
    (hg : g = waveMetric (b1Domain α) (b1Profile α β) hf hf_pos hx3)
    (x : b1Domain α) (a c w z : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    riemannTensor g g.leviCivitaConnection x a c w z =
      riemannTensor (waveMetric (b1Domain α) (b1Profile α β) hf hf_pos hx3)
        (waveMetric (b1Domain α) (b1Profile α β) hf hf_pos hx3).leviCivitaConnection
        x a c w z := by
  subst hg; congr!

private theorem ricciTensor_congr_b1 (α β : ℝ)
    {hf : ∀ x ∈ b1Domain α, ContDiffAt ℝ ∞ (b1Profile α β) (x 0)}
    {hf_pos : ∀ x ∈ b1Domain α, 0 < b1Profile α β (x 0)}
    {hx3 : ∀ x ∈ b1Domain α, x 3 ≠ 0}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := b1Domain α))
    [ContMDiffCovariantDerivative g.leviCivitaConnection ∞]
    (hg : g = waveMetric (b1Domain α) (b1Profile α β) hf hf_pos hx3)
    (x : b1Domain α) (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    g.leviCivitaConnection.ricciTensor x u v =
      (waveMetric (b1Domain α) (b1Profile α β) hf hf_pos hx3).leviCivitaConnection.ricciTensor
        x u v := by
  subst hg; congr!

private theorem scalarCurvature_congr_b1 (α β : ℝ)
    {hf : ∀ x ∈ b1Domain α, ContDiffAt ℝ ∞ (b1Profile α β) (x 0)}
    {hf_pos : ∀ x ∈ b1Domain α, 0 < b1Profile α β (x 0)}
    {hx3 : ∀ x ∈ b1Domain α, x 3 ≠ 0}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := b1Domain α))
    [ContMDiffCovariantDerivative g.leviCivitaConnection ∞]
    (hg : g = waveMetric (b1Domain α) (b1Profile α β) hf hf_pos hx3)
    (x : b1Domain α) :
    g.scalarCurvature g.leviCivitaConnection x =
      (waveMetric (b1Domain α) (b1Profile α β) hf hf_pos hx3).scalarCurvature
        (waveMetric (b1Domain α) (b1Profile α β) hf hf_pos hx3).leviCivitaConnection x := by
  subst hg; congr!

private theorem weylTensor_congr_b1 (α β : ℝ)
    {hf : ∀ x ∈ b1Domain α, ContDiffAt ℝ ∞ (b1Profile α β) (x 0)}
    {hf_pos : ∀ x ∈ b1Domain α, 0 < b1Profile α β (x 0)}
    {hx3 : ∀ x ∈ b1Domain α, x 3 ≠ 0}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := b1Domain α))
    [ContMDiffCovariantDerivative g.leviCivitaConnection ∞]
    (hg : g = waveMetric (b1Domain α) (b1Profile α β) hf hf_pos hx3)
    (x : b1Domain α) (a c w z : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    weylTensor g g.leviCivitaConnection x a c w z =
      weylTensor (waveMetric (b1Domain α) (b1Profile α β) hf hf_pos hx3)
        (waveMetric (b1Domain α) (b1Profile α β) hf hf_pos hx3).leviCivitaConnection
        x a c w z := by
  subst hg; congr!

private theorem isPetrovTypeNAt_congr_b1 (α β : ℝ)
    {hf : ∀ x ∈ b1Domain α, ContDiffAt ℝ ∞ (b1Profile α β) (x 0)}
    {hf_pos : ∀ x ∈ b1Domain α, 0 < b1Profile α β (x 0)}
    {hx3 : ∀ x ∈ b1Domain α, x 3 ≠ 0}
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := b1Domain α))
    [hcov : ContMDiffCovariantDerivative g.leviCivitaConnection ∞]
    (hg : g = waveMetric (b1Domain α) (b1Profile α β) hf hf_pos hx3)
    (x : b1Domain α) :
    g.IsPetrovTypeNAt g.leviCivitaConnection x ↔
      (waveMetric (b1Domain α) (b1Profile α β) hf hf_pos hx3).IsPetrovTypeNAt
        (waveMetric (b1Domain α) (b1Profile α β) hf hf_pos hx3).leviCivitaConnection x := by
  subst hg
  have hsub : hcov =
      instContMDiffCovariantDerivativeWaveMetric (b1Domain α) (b1Profile α β) hf hf_pos hx3 :=
    Subsingleton.elim _ _
  rw [hsub]

private theorem b1Profile_div_sq_sq {α β t : ℝ} (ht : |α| < t) :
    b1Profile α β t / (t ^ 2 - α ^ 2) ^ 2 = (t - α) ^ (-1 - β) * (t + α) ^ (-1 + β) := by
  have hm : 0 < t - α := sub_pos.mpr (lt_of_le_of_lt (le_abs_self α) ht)
  have hp : 0 < t + α := by linarith [lt_of_le_of_lt (neg_le_abs α) ht]
  have hsq : t ^ 2 - α ^ 2 = (t - α) * (t + α) := by ring
  rw [b1Profile_apply, hsq, mul_pow, div_eq_mul_inv, mul_inv]
  have h1 : (t - α) ^ (1 - β) * ((t - α) ^ 2)⁻¹ = (t - α) ^ (-1 - β) := by
    rw [← div_eq_mul_inv, rpow_sub_two_b1 hm]; ring_nf
  have h2 : (t + α) ^ (1 + β) * ((t + α) ^ 2)⁻¹ = (t + α) ^ (-1 + β) := by
    rw [← div_eq_mul_inv, rpow_sub_two_b1 hp]; ring_nf
  calc (t - α) ^ (1 - β) * (t + α) ^ (1 + β) * (((t - α) ^ 2)⁻¹ * ((t + α) ^ 2)⁻¹)
      = ((t - α) ^ (1 - β) * ((t - α) ^ 2)⁻¹) * ((t + α) ^ (1 + β) * ((t + α) ^ 2)⁻¹) := by ring
    _ = (t - α) ^ (-1 - β) * (t + α) ^ (-1 + β) := by rw [h1, h2]

/-- Explicit Riemann 4-tensor `Rm(a, c, w, z)` of `b1Metric α β` in Lee's sign convention
(opposite in sign to the paper's coordinate tensor `R_{ijkl}`). -/
theorem riemannTensor_b1Metric_apply (α β : ℝ) (x : b1Domain α)
    (a c w z : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    riemannTensor (b1Metric α β) (b1Metric α β).leviCivitaConnection x a c w z =
      -(b1Metric α β x c w * b1Metric α β x a z -
          b1Metric α β x a w * b1Metric α β x c z) -
        (α ^ 2 * (1 - β ^ 2) * ((x : Fin 4 → ℝ) 0 - α) ^ (-1 - β) *
            ((x : Fin 4 → ℝ) 0 + α) ^ (-1 + β) / ((x : Fin 4 → ℝ) 3) ^ 2) *
          (a 0 * c 2 - a 2 * c 0) * (w 0 * z 2 - w 2 * z 0) := by
  have hx0 : |α| < (x : Fin 4 → ℝ) 0 := (mem_b1Domain.mp x.2).1
  have hx3 : (x : Fin 4 → ℝ) 3 ≠ 0 := (mem_b1Domain.mp x.2).2
  have hrm := riemannTensor_waveMetric_apply (U := b1Domain α) (f := b1Profile α β)
    (fun _ hx ↦ contDiffAt_b1Profile (mem_b1Domain.mp hx).1)
    (fun _ hx ↦ b1Profile_pos (mem_b1Domain.mp hx).1)
    (fun _ hx ↦ (mem_b1Domain.mp hx).2) x a c w z
  have hm : ∀ u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x,
      waveMetric (b1Domain α) (b1Profile α β)
          (fun _ hx ↦ contDiffAt_b1Profile (mem_b1Domain.mp hx).1)
          (fun _ hx ↦ b1Profile_pos (mem_b1Domain.mp hx).1)
          (fun _ hx ↦ (mem_b1Domain.mp hx).2) x u v =
        b1Metric α β x u v := fun u v ↦ by rw [b1Metric_def]
  rw [riemannTensor_congr_b1 α β (b1Metric α β) (b1Metric_def α β) x a c w z,
    hrm, hm, hm, hm, hm, waveProfileQ_b1Profile hx0]
  have hpow := b1Profile_div_sq_sq (β := β) hx0
  have hden : ((x : Fin 4 → ℝ) 0 ^ 2 - α ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (b1Domain_x0_sq_sub_pos x.2).ne'
  have hcoef : (-α ^ 2 * (1 - β ^ 2) / ((x : Fin 4 → ℝ) 0 ^ 2 - α ^ 2) ^ 2) *
        b1Profile α β ((x : Fin 4 → ℝ) 0) / ((x : Fin 4 → ℝ) 3) ^ 2 =
      -(α ^ 2 * (1 - β ^ 2) * ((x : Fin 4 → ℝ) 0 - α) ^ (-1 - β) *
          ((x : Fin 4 → ℝ) 0 + α) ^ (-1 + β) / ((x : Fin 4 → ℝ) 3) ^ 2) := by
    calc (-α ^ 2 * (1 - β ^ 2) / ((x : Fin 4 → ℝ) 0 ^ 2 - α ^ 2) ^ 2) *
            b1Profile α β ((x : Fin 4 → ℝ) 0) / ((x : Fin 4 → ℝ) 3) ^ 2
        = -(α ^ 2 * (1 - β ^ 2) *
            (b1Profile α β ((x : Fin 4 → ℝ) 0) / ((x : Fin 4 → ℝ) 0 ^ 2 - α ^ 2) ^ 2) /
            ((x : Fin 4 → ℝ) 3) ^ 2) := by
          field_simp [hx3, hden]
      _ = -(α ^ 2 * (1 - β ^ 2) * ((x : Fin 4 → ℝ) 0 - α) ^ (-1 - β) *
            ((x : Fin 4 → ℝ) 0 + α) ^ (-1 + β) / ((x : Fin 4 → ℝ) 3) ^ 2) := by
          rw [hpow]; ring
  rw [hcoef]; ring

/-- Paper-convention covariant Riemann tensor component `R_{ijkl}` (`-Rm(e_i, e_j, e_k, e_l)`). -/
def b1RiemannComponent (α β : ℝ) (x : b1Domain α) (i j k l : Fin 4) : ℝ :=
  -(riemannTensor (b1Metric α β) (b1Metric α β).leviCivitaConnection x
    (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (Pi.single l 1))

theorem b1RiemannComponent_def (α β : ℝ) (x : b1Domain α) (i j k l : Fin 4) :
    b1RiemannComponent α β x i j k l =
      -(riemannTensor (b1Metric α β) (b1Metric α β).leviCivitaConnection x
        (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (Pi.single l 1)) := by
  rw [b1RiemannComponent]

@[simp] theorem b1RiemannComponent_apply (α β : ℝ) (x : b1Domain α) (i j k l : Fin 4) :
    b1RiemannComponent α β x i j k l =
      (b1Matrix α β x j k * b1Matrix α β x i l - b1Matrix α β x i k * b1Matrix α β x j l) +
        (α ^ 2 * (1 - β ^ 2) * ((x : Fin 4 → ℝ) 0 - α) ^ (-1 - β) *
            ((x : Fin 4 → ℝ) 0 + α) ^ (-1 + β) / ((x : Fin 4 → ℝ) 3) ^ 2) *
          (((if i = 0 then (1 : ℝ) else 0) * (if j = 2 then 1 else 0) -
              (if i = 2 then 1 else 0) * (if j = 0 then 1 else 0)) *
            ((if k = 0 then (1 : ℝ) else 0) * (if l = 2 then 1 else 0) -
              (if k = 2 then 1 else 0) * (if l = 0 then 1 else 0))) := by
  rw [b1RiemannComponent_def]
  change -(riemannTensor (b1Metric α β) (b1Metric α β).leviCivitaConnection x
    (b1BasisVec x i) (b1BasisVec x j) (b1BasisVec x k) (b1BasisVec x l)) = _
  rw [riemannTensor_b1Metric_apply, b1Metric_tangent_single, b1Metric_tangent_single,
    b1Metric_tangent_single, b1Metric_tangent_single]
  simp only [b1BasisVec_coord]
  ring

theorem b1RiemannComponent_0101 (α β : ℝ) (x : b1Domain α) :
    b1RiemannComponent α β x 0 1 0 1 = 1 / ((x : Fin 4 → ℝ) 3) ^ 4 := by
  rw [b1RiemannComponent_apply]
  simp [b1Matrix_eq_ite]; ring

/-- The Riemann component `R_{0101} = 1 / (x³)⁴` is everywhere nonzero on `b1Domain α` for all
parameters `α, β : ℝ`, witnessing its omission from the paper's list of nonzero Riemann
components of model B1. -/
theorem b1RiemannComponent_0101_ne_zero (α β : ℝ) (x : b1Domain α) :
    b1RiemannComponent α β x 0 1 0 1 ≠ 0 := by
  rw [b1RiemannComponent_0101]
  exact div_ne_zero one_ne_zero (pow_ne_zero 4 (mem_b1Domain.mp x.2).2)

theorem b1RiemannComponent_0313 (α β : ℝ) (x : b1Domain α) :
    b1RiemannComponent α β x 0 3 1 3 = -1 / ((x : Fin 4 → ℝ) 3) ^ 4 := by
  rw [b1RiemannComponent_apply]
  simp [b1Matrix_eq_ite]; ring

theorem b1RiemannComponent_0212 (α β : ℝ) (x : b1Domain α) :
    b1RiemannComponent α β x 0 2 1 2 =
      -((x : Fin 4 → ℝ) 0 - α) ^ (1 - β) * ((x : Fin 4 → ℝ) 0 + α) ^ (1 + β) /
        ((x : Fin 4 → ℝ) 3) ^ 4 := by
  rw [b1RiemannComponent_apply]
  simp [b1Matrix_eq_ite]; ring

theorem b1RiemannComponent_2323 (α β : ℝ) (x : b1Domain α) :
    b1RiemannComponent α β x 2 3 2 3 =
      -((x : Fin 4 → ℝ) 0 - α) ^ (1 - β) * ((x : Fin 4 → ℝ) 0 + α) ^ (1 + β) /
        ((x : Fin 4 → ℝ) 3) ^ 4 := by
  rw [b1RiemannComponent_apply]
  simp [b1Matrix_eq_ite]; ring

theorem b1RiemannComponent_0202 (α β : ℝ) (x : b1Domain α) :
    b1RiemannComponent α β x 0 2 0 2 =
      α ^ 2 * (1 - β ^ 2) * ((x : Fin 4 → ℝ) 0 - α) ^ (-1 - β) *
        ((x : Fin 4 → ℝ) 0 + α) ^ (-1 + β) / ((x : Fin 4 → ℝ) 3) ^ 2 := by
  rw [b1RiemannComponent_apply]
  simp [b1Matrix_eq_ite]

/-- Complete vanishing characterization for all remaining ordered Riemann component pairs
`(i < j, k < l)` distinct from `(0,1,0,1)`, `(0,3,1,3)`, `(1,3,0,3)`, `(0,2,1,2)`,
`(1,2,0,2)`, `(2,3,2,3)`, and `(0,2,0,2)`. -/
theorem b1RiemannComponent_eq_zero_of_other (α β : ℝ) (x : b1Domain α) {i j k l : Fin 4}
    (hij : i < j) (hkl : k < l)
    (h1 : ¬ (i = 0 ∧ j = 1 ∧ k = 0 ∧ l = 1))
    (h2 : ¬ (i = 0 ∧ j = 3 ∧ k = 1 ∧ l = 3))
    (h2' : ¬ (i = 1 ∧ j = 3 ∧ k = 0 ∧ l = 3))
    (h3 : ¬ (i = 0 ∧ j = 2 ∧ k = 1 ∧ l = 2))
    (h3' : ¬ (i = 1 ∧ j = 2 ∧ k = 0 ∧ l = 2))
    (h4 : ¬ (i = 2 ∧ j = 3 ∧ k = 2 ∧ l = 3))
    (h5 : ¬ (i = 0 ∧ j = 2 ∧ k = 0 ∧ l = 2)) :
    b1RiemannComponent α β x i j k l = 0 := by
  rw [b1RiemannComponent_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp_all [b1Matrix_eq_ite]

/-- Explicit Ricci tensor `Ric(u, v)` of `b1Metric α β`. -/
theorem ricciTensor_b1Metric_apply (α β : ℝ) (x : b1Domain α)
    (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (b1Metric α β).leviCivitaConnection.ricciTensor x u v =
      -3 * b1Metric α β x u v +
        (α ^ 2 * (1 - β ^ 2) / (((x : Fin 4 → ℝ) 0) ^ 2 - α ^ 2) ^ 2) * (u 0 * v 0) := by
  have hx0 : |α| < (x : Fin 4 → ℝ) 0 := (mem_b1Domain.mp x.2).1
  have hric := ricciTensor_waveMetric_apply (U := b1Domain α) (f := b1Profile α β)
    (fun _ hx ↦ contDiffAt_b1Profile (mem_b1Domain.mp hx).1)
    (fun _ hx ↦ b1Profile_pos (mem_b1Domain.mp hx).1)
    (fun _ hx ↦ (mem_b1Domain.mp hx).2) x u v
  rw [ricciTensor_congr_b1 α β (b1Metric α β) (b1Metric_def α β) x u v, hric,
    waveProfileQ_b1Profile hx0, ← b1Metric_def]
  ring

/-- Covariant Ricci tensor component `R_{ij}` of `b1Metric α β`. -/
def b1RicciComponent (α β : ℝ) (x : b1Domain α) (i j : Fin 4) : ℝ :=
  (b1Metric α β).leviCivitaConnection.ricciTensor x (Pi.single i 1) (Pi.single j 1)

theorem b1RicciComponent_def (α β : ℝ) (x : b1Domain α) (i j : Fin 4) :
    b1RicciComponent α β x i j =
      (b1Metric α β).leviCivitaConnection.ricciTensor x (Pi.single i 1) (Pi.single j 1) := by
  rw [b1RicciComponent]

@[simp] theorem b1RicciComponent_apply (α β : ℝ) (x : b1Domain α) (i j : Fin 4) :
    b1RicciComponent α β x i j =
      -3 * b1Matrix α β x i j +
        (α ^ 2 * (1 - β ^ 2) / (((x : Fin 4 → ℝ) 0) ^ 2 - α ^ 2) ^ 2) *
          ((if i = 0 then (1 : ℝ) else 0) * (if j = 0 then 1 else 0)) := by
  rw [b1RicciComponent_def]
  change (b1Metric α β).leviCivitaConnection.ricciTensor x (b1BasisVec x i) (b1BasisVec x j) = _
  rw [ricciTensor_b1Metric_apply, b1Metric_tangent_single]
  simp only [b1BasisVec_coord]

theorem b1RicciComponent_00 (α β : ℝ) (x : b1Domain α) :
    b1RicciComponent α β x 0 0 =
      α ^ 2 * (1 - β ^ 2) / (((x : Fin 4 → ℝ) 0) ^ 2 - α ^ 2) ^ 2 := by
  rw [b1RicciComponent_apply]; simp [b1Matrix_eq_ite]

theorem b1RicciComponent_01 (α β : ℝ) (x : b1Domain α) :
    b1RicciComponent α β x 0 1 = -3 / ((x : Fin 4 → ℝ) 3) ^ 2 := by
  rw [b1RicciComponent_apply]; simp [b1Matrix_eq_ite]; ring

theorem b1RicciComponent_22 (α β : ℝ) (x : b1Domain α) :
    b1RicciComponent α β x 2 2 =
      -3 * ((x : Fin 4 → ℝ) 0 - α) ^ (1 - β) * ((x : Fin 4 → ℝ) 0 + α) ^ (1 + β) /
        ((x : Fin 4 → ℝ) 3) ^ 2 := by
  rw [b1RicciComponent_apply]; simp [b1Matrix_eq_ite]; ring

theorem b1RicciComponent_33 (α β : ℝ) (x : b1Domain α) :
    b1RicciComponent α β x 3 3 = -3 / ((x : Fin 4 → ℝ) 3) ^ 2 := by
  rw [b1RicciComponent_apply]; simp [b1Matrix_eq_ite]; ring

/-- Vanishing of all remaining Ricci components (`i ≤ j`) outside `(0,0)`, `(0,1)`, `(2,2)`,
and `(3,3)`. -/
theorem b1RicciComponent_eq_zero_of_other (α β : ℝ) (x : b1Domain α) {i j : Fin 4} (hij : i ≤ j)
    (h00 : ¬ (i = 0 ∧ j = 0)) (h01 : ¬ (i = 0 ∧ j = 1))
    (h22 : ¬ (i = 2 ∧ j = 2)) (h33 : ¬ (i = 3 ∧ j = 3)) :
    b1RicciComponent α β x i j = 0 := by
  rw [b1RicciComponent_apply]
  fin_cases i <;> fin_cases j <;> simp_all [b1Matrix_eq_ite]

/-- Constant negative scalar curvature `R = -12` for every model B1 spacetime. -/
theorem scalarCurvature_b1Metric_eq (α β : ℝ) (x : b1Domain α) :
    (b1Metric α β).scalarCurvature (b1Metric α β).leviCivitaConnection x = -12 := by
  rw [scalarCurvature_congr_b1 α β (b1Metric α β) (b1Metric_def α β) x]
  exact scalarCurvature_waveMetric_eq (U := b1Domain α) (f := b1Profile α β)
    (fun _ hx ↦ contDiffAt_b1Profile (mem_b1Domain.mp hx).1)
    (fun _ hx ↦ b1Profile_pos (mem_b1Domain.mp hx).1)
    (fun _ hx ↦ (mem_b1Domain.mp hx).2) x

/-! ### 3. Weyl Tensor, Conformal Flatness, Petrov Type N, and Non-Flatness -/

/-- Explicit Weyl conformal curvature tensor `W(a, c, w, z)` of `b1Metric α β` in Lee's sign
convention (opposite in sign to the paper's `C_{ijkl}`). -/
theorem weylTensor_b1Metric_apply (α β : ℝ) (x : b1Domain α)
    (a c w z : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    weylTensor (b1Metric α β) (b1Metric α β).leviCivitaConnection x a c w z =
      -(α ^ 2 * (1 - β ^ 2) /
          (2 * ((x : Fin 4 → ℝ) 3) ^ 2 * ((x : Fin 4 → ℝ) 0 - α) ^ 2 *
            ((x : Fin 4 → ℝ) 0 + α) ^ 2)) *
        (((x : Fin 4 → ℝ) 0 - α) ^ (1 - β) * ((x : Fin 4 → ℝ) 0 + α) ^ (1 + β) *
            (a 0 * c 2 - a 2 * c 0) * (w 0 * z 2 - w 2 * z 0) -
          (a 0 * c 3 - a 3 * c 0) * (w 0 * z 3 - w 3 * z 0)) := by
  have hx0 : |α| < (x : Fin 4 → ℝ) 0 := (mem_b1Domain.mp x.2).1
  have hx3 : (x : Fin 4 → ℝ) 3 ≠ 0 := (mem_b1Domain.mp x.2).2
  have hsq : ((x : Fin 4 → ℝ) 0) ^ 2 - α ^ 2 =
      ((x : Fin 4 → ℝ) 0 - α) * ((x : Fin 4 → ℝ) 0 + α) := by ring
  have hm : (x : Fin 4 → ℝ) 0 - α ≠ 0 := (b1Domain_x0_sub_pos x.2).ne'
  have hp : (x : Fin 4 → ℝ) 0 + α ≠ 0 := (b1Domain_x0_add_pos x.2).ne'
  have hweyl := weylTensor_waveMetric_apply (U := b1Domain α) (f := b1Profile α β)
    (fun _ hx ↦ contDiffAt_b1Profile (mem_b1Domain.mp hx).1)
    (fun _ hx ↦ b1Profile_pos (mem_b1Domain.mp hx).1)
    (fun _ hx ↦ (mem_b1Domain.mp hx).2) x a c w z
  rw [weylTensor_congr_b1 α β (b1Metric α β) (b1Metric_def α β) x a c w z,
    hweyl, waveProfileQ_b1Profile hx0, b1Profile_apply, hsq]
  field_simp [hx3, hm, hp]

/-- Paper-convention Weyl tensor component `C_{ijkl}` (`-W(e_i, e_j, e_k, e_l)`). -/
def b1WeylComponent (α β : ℝ) (x : b1Domain α) (i j k l : Fin 4) : ℝ :=
  -(weylTensor (b1Metric α β) (b1Metric α β).leviCivitaConnection x
    (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (Pi.single l 1))

theorem b1WeylComponent_def (α β : ℝ) (x : b1Domain α) (i j k l : Fin 4) :
    b1WeylComponent α β x i j k l =
      -(weylTensor (b1Metric α β) (b1Metric α β).leviCivitaConnection x
        (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (Pi.single l 1)) := by
  rw [b1WeylComponent]

@[simp] theorem b1WeylComponent_apply (α β : ℝ) (x : b1Domain α) (i j k l : Fin 4) :
    b1WeylComponent α β x i j k l =
      (α ^ 2 * (1 - β ^ 2) /
          (2 * ((x : Fin 4 → ℝ) 3) ^ 2 * ((x : Fin 4 → ℝ) 0 - α) ^ 2 *
            ((x : Fin 4 → ℝ) 0 + α) ^ 2)) *
        (((x : Fin 4 → ℝ) 0 - α) ^ (1 - β) * ((x : Fin 4 → ℝ) 0 + α) ^ (1 + β) *
            (((if i = 0 then (1 : ℝ) else 0) * (if j = 2 then 1 else 0) -
                (if i = 2 then 1 else 0) * (if j = 0 then 1 else 0)) *
              ((if k = 0 then (1 : ℝ) else 0) * (if l = 2 then 1 else 0) -
                (if k = 2 then 1 else 0) * (if l = 0 then 1 else 0))) -
          ((if i = 0 then (1 : ℝ) else 0) * (if j = 3 then 1 else 0) -
              (if i = 3 then 1 else 0) * (if j = 0 then 1 else 0)) *
            ((if k = 0 then (1 : ℝ) else 0) * (if l = 3 then 1 else 0) -
              (if k = 3 then 1 else 0) * (if l = 0 then 1 else 0))) := by
  rw [b1WeylComponent_def]
  change -(weylTensor (b1Metric α β) (b1Metric α β).leviCivitaConnection x
    (b1BasisVec x i) (b1BasisVec x j) (b1BasisVec x k) (b1BasisVec x l)) = _
  rw [weylTensor_b1Metric_apply]; simp only [b1BasisVec_coord]; ring

theorem b1WeylComponent_0202 (α β : ℝ) (x : b1Domain α) :
    b1WeylComponent α β x 0 2 0 2 =
      α ^ 2 * (1 - β ^ 2) * ((x : Fin 4 → ℝ) 0 - α) ^ (-β - 1) *
        ((x : Fin 4 → ℝ) 0 + α) ^ (β - 1) / (2 * ((x : Fin 4 → ℝ) 3) ^ 2) := by
  have hx0 : |α| < (x : Fin 4 → ℝ) 0 := (mem_b1Domain.mp x.2).1
  have hx3 : (x : Fin 4 → ℝ) 3 ≠ 0 := (mem_b1Domain.mp x.2).2
  have hm : 0 < (x : Fin 4 → ℝ) 0 - α := b1Domain_x0_sub_pos x.2
  have hp : 0 < (x : Fin 4 → ℝ) 0 + α := b1Domain_x0_add_pos x.2
  have hsq : ((x : Fin 4 → ℝ) 0) ^ 2 - α ^ 2 =
      ((x : Fin 4 → ℝ) 0 - α) * ((x : Fin 4 → ℝ) 0 + α) := by ring
  have hpow₁ : ((x : Fin 4 → ℝ) 0 - α) ^ (-β - 1) =
      ((x : Fin 4 → ℝ) 0 - α) ^ (1 - β) / ((x : Fin 4 → ℝ) 0 - α) ^ 2 := by
    rw [show -β - 1 = (1 - β) - 2 by ring, Real.rpow_sub hm, Real.rpow_two]
  have hpow₂ : ((x : Fin 4 → ℝ) 0 + α) ^ (β - 1) =
      ((x : Fin 4 → ℝ) 0 + α) ^ (1 + β) / ((x : Fin 4 → ℝ) 0 + α) ^ 2 := by
    rw [show β - 1 = (1 + β) - 2 by ring, Real.rpow_sub hp, Real.rpow_two]
  rw [b1WeylComponent_apply]
  simp only [Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, sub_zero]
  rw [hpow₁, hpow₂]
  field_simp [hx3, hm.ne', hp.ne']

theorem b1WeylComponent_0303 (α β : ℝ) (x : b1Domain α) :
    b1WeylComponent α β x 0 3 0 3 =
      -(α ^ 2 * (1 - β ^ 2)) /
        (2 * ((x : Fin 4 → ℝ) 3) ^ 2 * ((x : Fin 4 → ℝ) 0 - α) ^ 2 *
          ((x : Fin 4 → ℝ) 0 + α) ^ 2) := by
  rw [b1WeylComponent_apply]
  simp only [Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, sub_zero, zero_sub]; ring

/-- Complete vanishing characterization for all remaining ordered Weyl component pairs
`(i < j, k < l)` distinct from `(0,2,0,2)` and `(0,3,0,3)`. -/
theorem b1WeylComponent_eq_zero_of_other (α β : ℝ) (x : b1Domain α) {i j k l : Fin 4}
    (hij : i < j) (hkl : k < l)
    (h02 : ¬ (i = 0 ∧ j = 2 ∧ k = 0 ∧ l = 2))
    (h03 : ¬ (i = 0 ∧ j = 3 ∧ k = 0 ∧ l = 3)) :
    b1WeylComponent α β x i j k l = 0 := by
  rw [b1WeylComponent_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all

private theorem mul_one_sub_sq_eq_zero_iff (α β : ℝ) :
    α ^ 2 * (1 - β ^ 2) = 0 ↔ α = 0 ∨ β = 1 ∨ β = -1 := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with ha | hb
    · exact Or.inl (sq_eq_zero_iff.mp ha)
    · have hfac : (1 - β) * (1 + β) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact Or.inr (Or.inl (by linarith))
      · exact Or.inr (Or.inr (by linarith))
  · rintro (rfl | rfl | rfl) <;> norm_num

/-- Pointwise conformal flatness criterion: the Weyl tensor of `b1Metric α β` vanishes at `x` if
and only if `α = 0 ∨ β = 1 ∨ β = -1`. -/
theorem weylTensor_b1Metric_eq_zero_iff_at (α β : ℝ) (x : b1Domain α) :
    weylTensor (b1Metric α β) (b1Metric α β).leviCivitaConnection x = 0 ↔
      α = 0 ∨ β = 1 ∨ β = -1 := by
  constructor
  · intro hW
    have hx3 : (x : Fin 4 → ℝ) 3 ≠ 0 := (mem_b1Domain.mp x.2).2
    have hm : (x : Fin 4 → ℝ) 0 - α ≠ 0 := (b1Domain_x0_sub_pos x.2).ne'
    have hp : (x : Fin 4 → ℝ) 0 + α ≠ 0 := (b1Domain_x0_add_pos x.2).ne'
    have h03 : b1WeylComponent α β x 0 3 0 3 = 0 := by
      rw [b1WeylComponent_def]
      change -(weylTensor (b1Metric α β) (b1Metric α β).leviCivitaConnection x
        (b1BasisVec x 0) (b1BasisVec x 3) (b1BasisVec x 0) (b1BasisVec x 3)) = 0
      rw [hW]; simp
    rw [b1WeylComponent_0303] at h03
    have hden : 2 * ((x : Fin 4 → ℝ) 3) ^ 2 * ((x : Fin 4 → ℝ) 0 - α) ^ 2 *
        ((x : Fin 4 → ℝ) 0 + α) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx3)) (pow_ne_zero 2 hm))
        (pow_ne_zero 2 hp)
    exact (mul_one_sub_sq_eq_zero_iff α β).mp
      (neg_eq_zero.mp ((div_eq_zero_iff.mp h03).resolve_right hden))
  · intro hdeg
    ext a c w z
    rw [weylTensor_b1Metric_apply, (mul_one_sub_sq_eq_zero_iff α β).mpr hdeg]; simp

/-- Global conformal flatness equivalence: `b1Metric α β` is conformally flat on `b1Domain α` if
and only if `α = 0 ∨ β = 1 ∨ β = -1`. -/
theorem weylTensor_b1Metric_eq_zero_iff (α β : ℝ) :
    (∀ x : b1Domain α, weylTensor (b1Metric α β) (b1Metric α β).leviCivitaConnection x = 0) ↔
      α = 0 ∨ β = 1 ∨ β = -1 := by
  constructor
  · intro h; obtain ⟨pt, hpt⟩ := b1Domain_nonempty α
    exact (weylTensor_b1Metric_eq_zero_iff_at α β ⟨pt, hpt⟩).mp (h ⟨pt, hpt⟩)
  · intro hdeg x; exact (weylTensor_b1Metric_eq_zero_iff_at α β x).mpr hdeg

/-- Non-conformal-flatness characterization: `b1Metric α β` has nonvanishing Weyl tensor
everywhere on `b1Domain α` if and only if `α ≠ 0 ∧ β ≠ 1 ∧ β ≠ -1`. -/
theorem b1_not_conformally_flat_iff (α β : ℝ) :
    (∀ x : b1Domain α, weylTensor (b1Metric α β) (b1Metric α β).leviCivitaConnection x ≠ 0) ↔
      α ≠ 0 ∧ β ≠ 1 ∧ β ≠ -1 := by
  constructor
  · intro h; obtain ⟨pt, hpt⟩ := b1Domain_nonempty α
    have hne := h ⟨pt, hpt⟩; rw [ne_eq, weylTensor_b1Metric_eq_zero_iff_at] at hne
    push Not at hne; exact hne
  · intro hnd x hW; rw [weylTensor_b1Metric_eq_zero_iff_at] at hW
    rcases hW with rfl | rfl | rfl
    · exact hnd.1 rfl
    · exact hnd.2.1 rfl
    · exact hnd.2.2 rfl

/-- Even when `α = 0` or `β = ±1` (so the Weyl tensor vanishes), the Riemann tensor, Ricci tensor,
and scalar curvature `R = -12` of `b1Metric α β` never vanish anywhere on `b1Domain α`. -/
theorem b1Metric_curvature_nonzero (α β : ℝ) (x : b1Domain α) :
    riemannTensor (b1Metric α β) (b1Metric α β).leviCivitaConnection x ≠ 0 ∧
      (b1Metric α β).leviCivitaConnection.ricciTensor x ≠ 0 ∧
      (b1Metric α β).scalarCurvature (b1Metric α β).leviCivitaConnection x ≠ 0 := by
  have hx := mem_b1Domain.mp x.2
  refine ⟨?_, ?_, ?_⟩
  · intro hRm
    have h01 : b1RiemannComponent α β x 0 1 0 1 = 0 := by
      rw [b1RiemannComponent_def]
      change -(riemannTensor (b1Metric α β) (b1Metric α β).leviCivitaConnection x
        (b1BasisVec x 0) (b1BasisVec x 1) (b1BasisVec x 0) (b1BasisVec x 1)) = 0
      rw [hRm]; simp
    exact b1RiemannComponent_0101_ne_zero α β x h01
  · intro hRic
    have h01 : b1RicciComponent α β x 0 1 = 0 := by
      rw [b1RicciComponent_def]
      change (b1Metric α β).leviCivitaConnection.ricciTensor x
        (b1BasisVec x 0) (b1BasisVec x 1) = 0
      rw [hRic]; simp
    rw [b1RicciComponent_01] at h01
    have hnum : (-3 : ℝ) = 0 := (div_eq_zero_iff.mp h01).resolve_right (pow_ne_zero 2 hx.2)
    norm_num at hnum
  · rw [scalarCurvature_b1Metric_eq]; norm_num

/-- **Petrov Type N criterion for model B1**: `b1Metric α β` has Petrov type N at `x` if and only
if `α ≠ 0 ∧ β ≠ 1 ∧ β ≠ -1`. -/
theorem isPetrovTypeNAt_b1Metric_iff (α β : ℝ) (x : b1Domain α) :
    (b1Metric α β).IsPetrovTypeNAt (b1Metric α β).leviCivitaConnection x ↔
      α ≠ 0 ∧ β ≠ 1 ∧ β ≠ -1 := by
  have hx0 : |α| < (x : Fin 4 → ℝ) 0 := (mem_b1Domain.mp x.2).1
  have hpet := isPetrovTypeNAt_waveMetric_iff (U := b1Domain α) (f := b1Profile α β)
    (fun _ hx ↦ contDiffAt_b1Profile (mem_b1Domain.mp hx).1)
    (fun _ hx ↦ b1Profile_pos (mem_b1Domain.mp hx).1)
    (fun _ hx ↦ (mem_b1Domain.mp hx).2) x
  rw [isPetrovTypeNAt_congr_b1 α β (b1Metric α β) (b1Metric_def α β) x, hpet,
    waveProfileQ_b1Profile hx0]
  have hden : (((x : Fin 4 → ℝ) 0) ^ 2 - α ^ 2) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (b1Domain_x0_sq_sub_pos x.2).ne'
  constructor
  · intro hQ
    have hmul : α ^ 2 * (1 - β ^ 2) ≠ 0 := fun h ↦ hQ (by simp [h])
    rw [ne_eq, mul_one_sub_sq_eq_zero_iff] at hmul; push Not at hmul; exact hmul
  · intro hnd hQ
    have hnum : -α ^ 2 * (1 - β ^ 2) = 0 := (div_eq_zero_iff.mp hQ).resolve_right hden
    have hmul : α ^ 2 * (1 - β ^ 2) = 0 := by linarith
    rcases (mul_one_sub_sq_eq_zero_iff α β).mp hmul with rfl | rfl | rfl
    · exact hnd.1 rfl
    · exact hnd.2.1 rfl
    · exact hnd.2.2 rfl

/-- Global Petrov Type N characterization: `b1Metric α β` is everywhere of Petrov type N on
`b1Domain α` if and only if `α ≠ 0 ∧ β ≠ 1 ∧ β ≠ -1`. -/
theorem isPetrovTypeN_b1Metric_iff (α β : ℝ) :
    (b1Metric α β).IsPetrovTypeN (b1Metric α β).leviCivitaConnection ↔
      α ≠ 0 ∧ β ≠ 1 ∧ β ≠ -1 := by
  rw [ContMDiffNondegenerateMetric.isPetrovTypeN_iff]
  constructor
  · intro h; obtain ⟨pt, hpt⟩ := b1Domain_nonempty α
    exact (isPetrovTypeNAt_b1Metric_iff α β ⟨pt, hpt⟩).mp (h ⟨pt, hpt⟩)
  · intro hnd x; exact (isPetrovTypeNAt_b1Metric_iff α β x).mpr hnd

/-! ### 4. Starobinsky $R^2$ Pure-Radiation Field Equations and Parameter Bounds -/

/-- Nullity `L^k L_k = 0` of the pure-radiation wave vector `L^k = (0, L¹, 0, 0)` in
`b1Metric α β`. -/
theorem b1NullWaveVector_null (α β : ℝ) (L₁ : (Fin 4 → ℝ) → ℝ) (x : b1Domain α) :
    b1Metric α β x
      (openVectorField (b1Domain α) (waveNullWaveVector L₁) x)
      (openVectorField (b1Domain α) (waveNullWaveVector L₁) x) = 0 := by
  rw [b1Metric_def]
  exact waveMetric_waveNullWaveVector_self (b1Domain α) (b1Profile α β)
    (fun _ hx ↦ contDiffAt_b1Profile (mem_b1Domain.mp hx).1)
    (fun _ hx ↦ b1Profile_pos (mem_b1Domain.mp hx).1)
    (fun _ hx ↦ (mem_b1Domain.mp hx).2) L₁ x

/-- Covariant wave covector relation `L_k = (L_0, 0, 0, 0)` with `L_0 = L¹ / (x³)²`. -/
theorem b1NullWaveVector_covector (α β : ℝ) (L₁ : (Fin 4 → ℝ) → ℝ) (x : b1Domain α)
    (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    b1Metric α β x (openVectorField (b1Domain α) (waveNullWaveVector L₁) x) v =
      (L₁ (x : Fin 4 → ℝ) / ((x : Fin 4 → ℝ) 3) ^ 2) * v 0 := by
  rw [b1Metric_def]
  exact waveMetric_waveNullWaveVector_covector (b1Domain α) (b1Profile α β)
    (fun _ hx ↦ contDiffAt_b1Profile (mem_b1Domain.mp hx).1)
    (fun _ hx ↦ b1Profile_pos (mem_b1Domain.mp hx).1)
    (fun _ hx ↦ (mem_b1Domain.mp hx).2) L₁ x v

/-- **Exact Starobinsky $R^2$ pure-radiation field equation equivalence for model B1**:
`b1Metric α β` solves `IsR2FieldEq Λ γ κ` with arbitrary null pure radiation `(ε, L)` if and only
if `Λ = 3`, every non-degenerate source point (`κ ≠ 0`, `ε x ≠ 0`) forces `L^k = (0, L¹, 0, 0)`
and `L_k = (L¹ / (x³)², 0, 0, 0)`, and
`ε(x) κ² (L¹(x))² = α² (1 - β²) (1 - 24 γ) ((x³)² / ((x⁰)² - α²))²` everywhere on `b1Domain α`.
-/
theorem isR2FieldEq_b1Metric_pureRadiation_iff (α β Λ γ κ : ℝ) (ε : b1Domain α → ℝ)
    {L : Π x : b1Domain α, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x}
    (hnull : ∀ x : b1Domain α, b1Metric α β x (L x) (L x) = 0) :
    (b1Metric α β).IsR2FieldEq Λ γ κ ((b1Metric α β).pureRadiationTensor ε L) ↔
      Λ = 3 ∧
        ∀ x : b1Domain α,
          (κ ≠ 0 → ε x ≠ 0 →
            (L x) 0 = 0 ∧ (L x) 2 = 0 ∧ (L x) 3 = 0 ∧
            ∀ v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x,
              b1Metric α β x (L x) v = ((L x) 1 / ((x : Fin 4 → ℝ) 3) ^ 2) * v 0) ∧
          ε x * κ ^ 2 * ((L x) 1) ^ 2 =
            α ^ 2 * (1 - β ^ 2) * (1 - 24 * γ) *
              (((x : Fin 4 → ℝ) 3) ^ 2 / (((x : Fin 4 → ℝ) 0) ^ 2 - α ^ 2)) ^ 2 := by
  have hnull' : ∀ x : b1Domain α,
      waveMetric (b1Domain α) (b1Profile α β)
        (fun _ hx ↦ contDiffAt_b1Profile (mem_b1Domain.mp hx).1)
        (fun _ hx ↦ b1Profile_pos (mem_b1Domain.mp hx).1)
        (fun _ hx ↦ (mem_b1Domain.mp hx).2) x (L x) (L x) = 0 := by
    simpa only [← b1Metric_def] using hnull
  have hr2 := isR2FieldEq_waveMetric_pureRadiation_iff (b1Domain_nonempty α) (b1Profile α β)
    (fun _ hx ↦ contDiffAt_b1Profile (mem_b1Domain.mp hx).1)
    (fun _ hx ↦ b1Profile_pos (mem_b1Domain.mp hx).1)
    (fun _ hx ↦ (mem_b1Domain.mp hx).2) Λ γ κ ε hnull'
  dsimp only at hr2
  simp only [b1Metric_def, hr2]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ and_congr_right fun _ ↦ ?_
  rw [waveProfileQ_b1Profile (mem_b1Domain.mp x.2).1]
  have hsq : ((x : Fin 4 → ℝ) 0) ^ 2 - α ^ 2 ≠ 0 := (b1Domain_x0_sq_sub_pos x.2).ne'
  rw [div_pow, show (((x : Fin 4 → ℝ) 3) ^ 2) ^ 2 = ((x : Fin 4 → ℝ) 3) ^ 4 by ring]
  constructor <;> intro h <;> · field_simp [hsq] at h ⊢; linarith

/-- **Wave-vector and covector deduction for model B1 (Eqs. (13)–(14))**:
given an arbitrary null vector field `L` solving the Starobinsky $R^2$ pure-radiation equation on
`b1Metric α β`, we deduce `Λ = 3`, `L^k = (0, L¹, 0, 0)`, `L_k = (L₀, 0, 0, 0)` with
`L¹ = (x³)² L₀` wherever `κ ≠ 0` and `ε x ≠ 0`, and the radiation balance condition Eq. (14). -/
theorem b1_r2FieldEq_pureRadiation_deduction {α β Λ γ κ : ℝ} {ε : b1Domain α → ℝ}
    {L : Π x : b1Domain α, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x}
    (hnull : ∀ x : b1Domain α, b1Metric α β x (L x) (L x) = 0)
    (hsol : (b1Metric α β).IsR2FieldEq Λ γ κ ((b1Metric α β).pureRadiationTensor ε L)) :
    Λ = 3 ∧
      ∀ x : b1Domain α,
        (κ ≠ 0 → ε x ≠ 0 →
          L x = (![0, (L x) 1, 0, 0] : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) ∧
          (∀ v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x,
            b1Metric α β x (L x) v = ((L x) 1 / ((x : Fin 4 → ℝ) 3) ^ 2) * v 0) ∧
          (L x) 1 = ((x : Fin 4 → ℝ) 3) ^ 2 * b1Metric α β x (L x) ![1, 0, 0, 0]) ∧
        ε x * κ ^ 2 * ((L x) 1) ^ 2 =
          α ^ 2 * (1 - β ^ 2) * (1 - 24 * γ) *
            (((x : Fin 4 → ℝ) 3) ^ 2 / (((x : Fin 4 → ℝ) 0) ^ 2 - α ^ 2)) ^ 2 := by
  have ⟨hΛ, hrad⟩ :=
    (isR2FieldEq_b1Metric_pureRadiation_iff α β Λ γ κ ε hnull).mp hsol
  refine ⟨hΛ, fun x ↦ ⟨fun hκ hε ↦ ?_, (hrad x).2⟩⟩
  obtain ⟨hL0, hL2, hL3, hcov⟩ := (hrad x).1 hκ hε
  refine ⟨?_, hcov, ?_⟩
  · funext i
    fin_cases i <;> simp [hL0, hL2, hL3]
  · rw [hcov ![1, 0, 0, 0]]
    simp only [Matrix.cons_val_zero, mul_one]
    have hx3p : (x : Fin 4 → ℝ) 3 ≠ 0 := b1Domain_x3_ne_zero x.2
    field_simp [hx3p]

/-- At the conformally flat parameter locus `α = 0 ∨ β = 1 ∨ β = -1`, any pure-radiation
solution with `κ ≠ 0` and arbitrary null `L` forces vanishing stress-energy (`ε x = 0` or
`L x = 0`, hence `T(x) = 0`). -/
theorem b1_radiation_vanishes_of_degen {α β Λ γ κ : ℝ} {ε : b1Domain α → ℝ}
    {L : Π y : b1Domain α, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y}
    (hdeg : α = 0 ∨ β = 1 ∨ β = -1) (hκ : κ ≠ 0)
    (hnull : ∀ y : b1Domain α, b1Metric α β y (L y) (L y) = 0) (x : b1Domain α)
    (hsol : (b1Metric α β).IsR2FieldEq Λ γ κ ((b1Metric α β).pureRadiationTensor ε L)) :
    (ε x = 0 ∨ L x = 0) ∧ (b1Metric α β).pureRadiationTensor ε L x = 0 := by
  have ⟨_, hrad⟩ :=
    (isR2FieldEq_b1Metric_pureRadiation_iff α β Λ γ κ ε hnull).mp hsol
  obtain ⟨hvec, hbal⟩ := hrad x
  have hmul : α ^ 2 * (1 - β ^ 2) = 0 := (mul_one_sub_sq_eq_zero_iff α β).mpr hdeg
  rw [hmul] at hbal
  simp only [zero_mul] at hbal
  by_cases hε : ε x = 0
  · refine ⟨Or.inl hε, ?_⟩
    ext u v
    rw [ContMDiffNondegenerateMetric.pureRadiationTensor_apply, hε]
    simp
  · obtain ⟨hL0, hL2, hL3, _⟩ := hvec hκ hε
    have hL1 : (L x) 1 = 0 := by
      have hεk : ε x * κ ^ 2 ≠ 0 := mul_ne_zero hε (pow_ne_zero 2 hκ)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hbal).resolve_left hεk)
    have hLx : L x = 0 := by
      change (L x : Fin 4 → ℝ) = (0 : Fin 4 → ℝ)
      funext i
      fin_cases i <;> simp [hL0, hL1, hL2, hL3]
    refine ⟨Or.inr hLx, ?_⟩
    ext u v
    rw [ContMDiffNondegenerateMetric.pureRadiationTensor_apply, hLx, map_zero]
    simp

/-- Non-strict parameter bound `-1 ≤ β ∧ β ≤ 1` implied by the Starobinsky $R^2$ pure-radiation
field equation with arbitrary null `L` whenever `α ≠ 0`, `ε x ≥ 0`, and `1 - 24 γ > 0` at some
point `x : b1Domain α` (without requiring `κ ≠ 0`, `L x ≠ 0`, or `β ≠ ±1`). -/
theorem b1_beta_mem_Icc_of_isR2FieldEq {α β Λ γ κ : ℝ} {ε : b1Domain α → ℝ}
    {L : Π y : b1Domain α, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y}
    {x : b1Domain α} (hα : α ≠ 0) (hε : 0 ≤ ε x) (hγ : 0 < 1 - 24 * γ)
    (hnull : ∀ y : b1Domain α, b1Metric α β y (L y) (L y) = 0)
    (hsol : (b1Metric α β).IsR2FieldEq Λ γ κ ((b1Metric α β).pureRadiationTensor ε L)) :
    -1 ≤ β ∧ β ≤ 1 := by
  have hx0 : ((x : Fin 4 → ℝ) 0) ^ 2 - α ^ 2 ≠ 0 := (b1Domain_x0_sq_sub_pos x.2).ne'
  have hx3 : (x : Fin 4 → ℝ) 3 ≠ 0 := b1Domain_x3_ne_zero x.2
  have ⟨_, hrad⟩ :=
    (isR2FieldEq_b1Metric_pureRadiation_iff α β Λ γ κ ε hnull).mp hsol
  have hbal := (hrad x).2
  have hlhs : 0 ≤ ε x * κ ^ 2 * ((L x) 1) ^ 2 :=
    mul_nonneg (mul_nonneg hε (sq_nonneg κ)) (sq_nonneg ((L x) 1))
  rw [hbal] at hlhs
  have hfac_pos : 0 < (((x : Fin 4 → ℝ) 3) ^ 2 / (((x : Fin 4 → ℝ) 0) ^ 2 - α ^ 2)) ^ 2 :=
    sq_pos_of_ne_zero (div_ne_zero (pow_ne_zero 2 hx3) hx0)
  have hmul : 0 ≤ α ^ 2 * (1 - β ^ 2) := by
    by_contra hlt
    push Not at hlt
    have : α ^ 2 * (1 - β ^ 2) * (1 - 24 * γ) *
        (((x : Fin 4 → ℝ) 3) ^ 2 / (((x : Fin 4 → ℝ) 0) ^ 2 - α ^ 2)) ^ 2 < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hlt hγ) hfac_pos
    linarith
  have hαsq : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  have hβ : 0 ≤ 1 - β ^ 2 := by
    by_contra hlt
    push Not at hlt
    have : α ^ 2 * (1 - β ^ 2) < 0 := mul_neg_of_pos_of_neg hαsq hlt
    linarith
  exact ⟨by nlinarith [sq_nonneg (β + 1)], by nlinarith [sq_nonneg (1 - β)]⟩

/-- Under model B1's standing assumptions (`α ≠ 0`, `β ≠ 1`, `β ≠ -1`), any Starobinsky $R^2$
pure-radiation solution with `ε x ≥ 0` and `1 - 24 γ > 0` at some point `x : b1Domain α` forces
the strict parameter bound `-1 < β ∧ β < 1` together with non-degenerate positive radiation
`0 < ε x ∧ κ ≠ 0 ∧ L x ≠ 0` at `x` (without assuming `κ ≠ 0` or `L x ≠ 0` a priori). -/
theorem b1_beta_mem_Ioo_of_standing {α β Λ γ κ : ℝ} {ε : b1Domain α → ℝ}
    {L : Π y : b1Domain α, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y}
    {x : b1Domain α} (hα : α ≠ 0) (hβ1 : β ≠ 1) (hβm1 : β ≠ -1)
    (hε : 0 ≤ ε x) (hγ : 0 < 1 - 24 * γ)
    (hnull : ∀ y : b1Domain α, b1Metric α β y (L y) (L y) = 0)
    (hsol : (b1Metric α β).IsR2FieldEq Λ γ κ ((b1Metric α β).pureRadiationTensor ε L)) :
    -1 < β ∧ β < 1 ∧ 0 < ε x ∧ κ ≠ 0 ∧ L x ≠ 0 := by
  obtain ⟨hβm_le, hβp_le⟩ := b1_beta_mem_Icc_of_isR2FieldEq hα hε hγ hnull hsol
  have hβm : -1 < β := lt_of_le_of_ne hβm_le (Ne.symm hβm1)
  have hβp : β < 1 := lt_of_le_of_ne hβp_le hβ1
  have hx0 : ((x : Fin 4 → ℝ) 0) ^ 2 - α ^ 2 ≠ 0 := (b1Domain_x0_sq_sub_pos x.2).ne'
  have hx3 : (x : Fin 4 → ℝ) 3 ≠ 0 := b1Domain_x3_ne_zero x.2
  have ⟨_, hrad⟩ :=
    (isR2FieldEq_b1Metric_pureRadiation_iff α β Λ γ κ ε hnull).mp hsol
  have hbal := (hrad x).2
  have hαsq : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  have hβsq : 0 < 1 - β ^ 2 := by nlinarith
  have hfac_pos : 0 < (((x : Fin 4 → ℝ) 3) ^ 2 / (((x : Fin 4 → ℝ) 0) ^ 2 - α ^ 2)) ^ 2 :=
    sq_pos_of_ne_zero (div_ne_zero (pow_ne_zero 2 hx3) hx0)
  have hrhs_pos : 0 < α ^ 2 * (1 - β ^ 2) * (1 - 24 * γ) *
      (((x : Fin 4 → ℝ) 3) ^ 2 / (((x : Fin 4 → ℝ) 0) ^ 2 - α ^ 2)) ^ 2 :=
    mul_pos (mul_pos (mul_pos hαsq hβsq) hγ) hfac_pos
  have hlhs_ne : ε x * κ ^ 2 * ((L x) 1) ^ 2 ≠ 0 := by rw [hbal]; exact hrhs_pos.ne'
  have hε_ne : ε x ≠ 0 := fun h ↦ hlhs_ne (by simp [h])
  have hκ_ne : κ ≠ 0 := fun h ↦ hlhs_ne (by simp [h])
  have hL_ne : L x ≠ 0 := fun h ↦ hlhs_ne (by
    have h1 : (L x) 1 = 0 := by rw [h]; rfl
    rw [h1]; ring)
  exact ⟨hβm, hβp, lt_of_le_of_ne hε (Ne.symm hε_ne), hκ_ne, hL_ne⟩

/-- Strict parameter bound `α ≠ 0 ∧ -1 < β ∧ β < 1` for genuine non-vacuum pure radiation
(`ε > 0`, `κ ≠ 0`, `L x ≠ 0`) with arbitrary null `L` and `1 - 24 γ > 0`. -/
theorem b1_beta_mem_Ioo_of_pos_radiation {α β Λ γ κ : ℝ} {ε : b1Domain α → ℝ}
    {L : Π y : b1Domain α, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y}
    {x : b1Domain α} (hε : 0 < ε x) (hκ : κ ≠ 0) (hL : L x ≠ 0) (hγ : 0 < 1 - 24 * γ)
    (hnull : ∀ y : b1Domain α, b1Metric α β y (L y) (L y) = 0)
    (hsol : (b1Metric α β).IsR2FieldEq Λ γ κ ((b1Metric α β).pureRadiationTensor ε L)) :
    α ≠ 0 ∧ -1 < β ∧ β < 1 := by
  have hx0 : ((x : Fin 4 → ℝ) 0) ^ 2 - α ^ 2 ≠ 0 := (b1Domain_x0_sq_sub_pos x.2).ne'
  have hx3 : (x : Fin 4 → ℝ) 3 ≠ 0 := b1Domain_x3_ne_zero x.2
  have ⟨_, hrad⟩ :=
    (isR2FieldEq_b1Metric_pureRadiation_iff α β Λ γ κ ε hnull).mp hsol
  obtain ⟨hvec, hbal⟩ := hrad x
  obtain ⟨hL0, hL2, hL3, _⟩ := hvec hκ hε.ne'
  have hL1 : (L x) 1 ≠ 0 := by
    intro h1
    apply hL
    change (L x : Fin 4 → ℝ) = (0 : Fin 4 → ℝ)
    funext i
    fin_cases i <;> simp [hL0, h1, hL2, hL3]
  have hlhs : 0 < ε x * κ ^ 2 * ((L x) 1) ^ 2 :=
    mul_pos (mul_pos hε (sq_pos_of_ne_zero hκ)) (sq_pos_of_ne_zero hL1)
  rw [hbal] at hlhs
  have hfac_pos : 0 < (((x : Fin 4 → ℝ) 3) ^ 2 / (((x : Fin 4 → ℝ) 0) ^ 2 - α ^ 2)) ^ 2 :=
    sq_pos_of_ne_zero (div_ne_zero (pow_ne_zero 2 hx3) hx0)
  have hmul : 0 < α ^ 2 * (1 - β ^ 2) := by
    by_contra hle; push Not at hle
    have : α ^ 2 * (1 - β ^ 2) * (1 - 24 * γ) *
        (((x : Fin 4 → ℝ) 3) ^ 2 / (((x : Fin 4 → ℝ) 0) ^ 2 - α ^ 2)) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hle hγ.le) hfac_pos.le
    linarith
  have hα : α ≠ 0 := by rintro rfl; simp at hmul
  have hβ : 0 < 1 - β ^ 2 := by
    by_contra hle; push Not at hle
    have : α ^ 2 * (1 - β ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg α) hle
    linarith
  have hβsq : β ^ 2 < 1 := by linarith
  have hmulβ : 0 < (1 - β) * (1 + β) := by linarith
  exact ⟨hα, by constructor <;> nlinarith [sq_nonneg (β + 1), sq_nonneg (1 - β)]⟩

/-- **Joint non-vacuity witness**: for every `α ≠ 0`, `-1 < β < 1`, `γ < 1 / 24`, and `κ ≠ 0`,
there exists an explicit non-vacuum positive pure-radiation solution (`Λ = 3`, `ε > 0`, `L¹ ≠ 0`,
`T ≠ 0`) to the Starobinsky $R^2$ field equations on `b1Metric α β`. -/
theorem b1Metric_exists_pos_pureRadiation_solution {α β γ κ : ℝ}
    (hα : α ≠ 0) (hβm : -1 < β) (hβp : β < 1) (hγ : γ < 1 / 24) (hκ : κ ≠ 0) :
    let L₁ : (Fin 4 → ℝ) → ℝ := fun _ ↦ 1
    let ε : (Fin 4 → ℝ) → ℝ := fun x ↦
      α ^ 2 * (1 - β ^ 2) * (1 - 24 * γ) * ((x 3) ^ 2 / ((x 0) ^ 2 - α ^ 2)) ^ 2 / κ ^ 2
    (∀ x ∈ b1Domain α, 0 < ε x ∧ L₁ x ≠ 0) ∧
      (∀ x : b1Domain α,
        (b1Metric α β).pureRadiationTensor (fun y : b1Domain α ↦ ε (y : Fin 4 → ℝ))
          (openVectorField (b1Domain α) (waveNullWaveVector L₁)) x ≠ 0) ∧
      (b1Metric α β).IsR2FieldEq 3 γ κ
        ((b1Metric α β).pureRadiationTensor (fun y : b1Domain α ↦ ε (y : Fin 4 → ℝ))
          (openVectorField (b1Domain α) (waveNullWaveVector L₁))) := by
  intro L₁ ε
  have hαsq : 0 < α ^ 2 := sq_pos_of_ne_zero hα
  have hβsq : 0 < 1 - β ^ 2 := by nlinarith
  have hγpos : 0 < 1 - 24 * γ := by linarith
  have hκsq : 0 < κ ^ 2 := sq_pos_of_ne_zero hκ
  have hε_pos : ∀ x ∈ b1Domain α, 0 < ε x := fun x hx ↦ by
    have hfac : 0 < ((x 3) ^ 2 / ((x 0) ^ 2 - α ^ 2)) ^ 2 :=
      sq_pos_of_ne_zero (div_ne_zero (pow_ne_zero 2 (b1Domain_x3_ne_zero hx))
        (b1Domain_x0_sq_sub_pos hx).ne')
    exact div_pos (mul_pos (mul_pos (mul_pos hαsq hβsq) hγpos) hfac) hκsq
  refine ⟨fun x hx ↦ ⟨hε_pos x hx, one_ne_zero⟩, fun x hT ↦ ?_, ?_⟩
  · let e0 : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x := b1BasisVec x 0
    have h00 := congrArg (fun B ↦ B e0 e0) hT
    rw [ContMDiffNondegenerateMetric.pureRadiationTensor_apply, b1NullWaveVector_covector] at h00
    have he0 : e0 0 = 1 := by simp [e0, b1BasisVec_coord]
    rw [he0] at h00
    simp only [zero_apply] at h00
    have he := (hε_pos x.1 x.2).ne'
    have hdiv : L₁ x.1 / ((x : Fin 4 → ℝ) 3) ^ 2 ≠ 0 :=
      div_ne_zero one_ne_zero (pow_ne_zero 2 (b1Domain_x3_ne_zero x.2))
    exact hdiv (mul_self_eq_zero.mp ((mul_eq_zero.mp (by simpa using h00)).resolve_left he))
  · rw [isR2FieldEq_b1Metric_pureRadiation_iff α β 3 γ κ _ (b1NullWaveVector_null α β L₁)]
    refine ⟨rfl, fun x ↦ ⟨fun _ _ ↦ ?_, ?_⟩⟩
    · refine ⟨by rw [openVectorField_apply, waveNullWaveVector_apply]; simp,
        by rw [openVectorField_apply, waveNullWaveVector_apply]; simp,
        by rw [openVectorField_apply, waveNullWaveVector_apply]; simp,
        fun v ↦ by
          rw [b1NullWaveVector_covector, openVectorField_apply, waveNullWaveVector_apply]
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero]⟩
    · dsimp only [ε, L₁]
      rw [openVectorField_apply, waveNullWaveVector_apply]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp [hκ]

end Papers.arxiv_2012_08470

end
