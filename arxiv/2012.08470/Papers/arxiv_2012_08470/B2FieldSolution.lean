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

public import Papers.arxiv_2012_08470.B2Geometry

/-!
# Model Type B2: Curvature, Weyl Conformal Flatness, Petrov Type N, and $R^2$ Field Solutions

This module formalizes the curvature tensors, Petrov type N classification, conformal-flatness
criterion, and exact Starobinsky $R^2$ pure-radiation field equations for the spatially
homogeneous wave-like Shapovalov type II model **B2** (`arXiv:2012.08470`).

Note that `PseudoRiemannian.riemannTensor` and `PseudoRiemannian.weylTensor` in `UnifiedShapovalov`
follow Lee's sign convention, opposite in overall sign to the coordinate tensor components
$R_{ijkl}$ and $C_{ijkl}$ in the source paper; `b2RiemannComponent` and `b2WeylComponent` expose
the paper's sign convention explicitly.

## Main declarations

- `Papers.arxiv_2012_08470.waveProfileQ_b2Profile`: wave-profile curvature invariant
  `Q(t) = -α (2 - α) / (4 t²)`.
- `Papers.arxiv_2012_08470.riemannTensor_b2Metric_apply`, `b2RiemannComponent`,
  `b2RiemannComponent_0101`, `b2RiemannComponent_0313`, `b2RiemannComponent_0212`,
  `b2RiemannComponent_2323`, `b2RiemannComponent_0202`, `b2RiemannComponent_eq_zero_of_other`:
  explicit Riemann tensor formula and all independent coordinate components.
- `Papers.arxiv_2012_08470.ricciTensor_b2Metric_apply`, `b2RicciComponent`,
  `b2RicciComponent_00`, `b2RicciComponent_01`, `b2RicciComponent_22`, `b2RicciComponent_33`,
  `scalarCurvature_b2Metric_eq`: Ricci components and constant scalar curvature `R = -12`.
- `Papers.arxiv_2012_08470.weylTensor_b2Metric_apply`, `b2WeylComponent`,
  `b2WeylComponent_0202`, `b2WeylComponent_0303`, `b2WeylComponent_eq_zero_of_other`,
  `weylTensor_b2Metric_eq_zero_iff`, `isPetrovTypeN_b2Metric_iff`, `b2Metric_curvature_nonzero`,
  `b2_conformal_flatness_disjunctive_counterexample`: Weyl tensor components, conformal flatness
  iff `α = 0 ∨ α = 2`, Petrov type N iff `α ≠ 0 ∧ α ≠ 2`, non-flatness at `α ∈ {0, 2}`, and
  counterexample to the disjunctive non-flatness claim.
- `Papers.arxiv_2012_08470.isR2FieldEq_b2Metric_pureRadiation_iff`,
  `b2_r2FieldEq_pureRadiation_deduction`, `b2_r2FieldEq_printed_eq29_counterexample`,
  `b2_alpha_mem_Icc_of_isR2FieldEq`, `b2_alpha_mem_Ioo_of_pos_radiation`,
  `b2_alpha_mem_Ioo_of_standing`, `b2_radiation_vanishes_of_alpha_eq_zero_or_two`,
  `b2_pureRadiation_solution_witness`: exact Starobinsky $R^2$ pure-radiation equivalence,
  wave-vector/covector deduction, counterexample to the missing `κ` square in printed equations,
  parameter bounds `0 ≤ α ≤ 2` / `0 < α < 2`, and non-vacuous solution construction.

## Source correspondence

- `main.tex` (`arXiv:2012.08470`): Section 3 (lines 393–439,
  Equations (27)–(31)).

## Formalization notes

- Printed Eq. (28) (line 408) writes a five-component tuple `L^k = (0, L^1, 0, 0, 0)` on a
  four-dimensional spacetime instead of the four-component null vector `L^k = (0, L^1, 0, 0)`.
- Printed Eq. (29) (line 414) omits the square on `κ`, writing `κ ε (L¹)² = ...` instead of
  `κ² ε (L¹)² = α (2 - α) (1 - 24 γ) (x³)⁴ / (4 (x⁰)²)`; a compiling counterexample on
  `b2Metric 1` is given in `b2_r2FieldEq_printed_eq29_counterexample`.
- Line 426 states *"If `α ≠ 0` or `α ≠ 2` the resulting solution cannot be conformally flat"*:
  the disjunction `α ≠ 0 ∨ α ≠ 2` holds for all `α : ℝ` (including `α = 0` and `α = 2`, where
  the Weyl tensor vanishes identically). The repaired condition is `α ≠ 0 ∧ α ≠ 2`; a compiling
  counterexample at `α = 0` is given in `b2_conformal_flatness_disjunctive_counterexample`.
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Module PseudoRiemannian Set
  TauCeti.Manifold TopologicalSpace VectorField
open scoped BigOperators ContDiff Manifold Matrix Topology

noncomputable section

namespace Papers.arxiv_2012_08470

/-! ### 1. Wave-Profile Invariant for Model B2 -/

/-- Exact wave-profile invariant `Q(t) = -α (2 - α) / (4 t²)` for `b2Profile α` on `t > 0`. -/
theorem waveProfileQ_b2Profile {α t : ℝ} (ht : 0 < t) :
    waveProfileQ (b2Profile α) t = -α * (2 - α) / (4 * t ^ 2) := by
  rw [waveProfileQ_eq_deriv_logDeriv (contDiffAt_b2Profile ht) (b2Profile_ne_zero ht)]
  have hlog : (fun s : ℝ ↦ deriv (b2Profile α) s / b2Profile α s) =ᶠ[𝓝 t]
      fun s : ℝ ↦ α * s⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s (hs : 0 < s)
    rw [deriv_b2Profile, b2Profile_apply]
    have hsub : s ^ (α - 1) = s ^ α / s := by
      simpa only [Real.rpow_one] using Real.rpow_sub hs α 1
    have hs_pow : s ^ α ≠ 0 := (Real.rpow_pos_of_pos hs α).ne'
    rw [hsub]
    field_simp [hs.ne', hs_pow]
  have hd_inv : HasDerivAt (fun s : ℝ ↦ α * s⁻¹) (-(α / t ^ 2)) t := by
    refine ((hasDerivAt_inv ht.ne').const_mul α).congr_deriv ?_
    ring
  rw [hlog.deriv_eq, hd_inv.deriv, deriv_b2Profile, b2Profile_apply]
  have hsubt : t ^ (α - 1) = t ^ α / t := by
    simpa only [Real.rpow_one] using Real.rpow_sub ht α 1
  have ht_pow : t ^ α ≠ 0 := (Real.rpow_pos_of_pos ht α).ne'
  rw [hsubt]
  field_simp [ht.ne', ht_pow]
  ring

/-! ### 2. Riemann Tensor, Ricci Tensor, and Constant Scalar Curvature `R = -12` -/

private theorem rpow_sub_two_inv {t α : ℝ} (ht : 0 < t) :
    t ^ α / t ^ 2 = (t ^ (2 - α))⁻¹ := by
  have h1 : t ^ (2 - α) = t ^ 2 / t ^ α := by
    simpa only [Real.rpow_two] using Real.rpow_sub ht 2 α
  rw [h1, inv_div]

private theorem rpow_sub_two_eq {t α : ℝ} (ht : 0 < t) :
    t ^ α / t ^ 2 = t ^ (α - 2) := by
  simpa only [Real.rpow_two] using (Real.rpow_sub ht α 2).symm

private theorem b2Metric_tangent_apply (α : ℝ) (x : b2Domain)
    (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    b2Metric α x u v =
      (u 0 * v 1 + u 1 * v 0 + ((x : Fin 4 → ℝ) 0) ^ α * (u 2 * v 2) + u 3 * v 3) /
        ((x : Fin 4 → ℝ) 3) ^ 2 :=
  b2Metric_apply α x u v

private def b2BasisVec (x : b2Domain) (i : Fin 4) : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x :=
  Pi.single i 1

private theorem b2BasisVec_coord (x : b2Domain) (i j : Fin 4) :
    (b2BasisVec x i : Fin 4 → ℝ) j = if i = j then 1 else 0 := by
  change (Pi.single i (1 : ℝ) : Fin 4 → ℝ) j = _
  rw [Pi.single_apply]; simp only [eq_comm]

private theorem b2Matrix_eq_ite (α : ℝ) (x : Fin 4 → ℝ) (i j : Fin 4) :
    b2Matrix α x i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 3 ∧ j = 3) then (x 3)⁻¹ ^ 2
      else if i = 2 ∧ j = 2 then (x 0) ^ α / (x 3) ^ 2 else 0 := by
  rw [b2Matrix_apply]
  fin_cases i <;> fin_cases j <;>
    first | rfl | (change b2Profile α (x 0) / (x 3) ^ 2 = _; rw [b2Profile_apply]; rfl)

private theorem b2Metric_tangent_single (α : ℝ) (x : b2Domain) (i j : Fin 4) :
    b2Metric α x (b2BasisVec x i) (b2BasisVec x j) = b2Matrix α (x : Fin 4 → ℝ) i j := by
  rw [b2Metric_tangent_apply, b2Matrix_eq_ite]
  simp only [b2BasisVec_coord]
  fin_cases i <;> fin_cases j <;> simp

private theorem riemannTensor_congr_b2 (α : ℝ)
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := b2Domain))
    [ContMDiffCovariantDerivative g.leviCivitaConnection ∞]
    (hg : g = waveMetric b2Domain (b2Profile α)
      (fun _ hx ↦ contDiffAt_b2Profile (mem_b2Domain_iff.mp hx).1)
      (fun _ hx ↦ b2Profile_pos (mem_b2Domain_iff.mp hx).1)
      (fun _ hx ↦ (mem_b2Domain_iff.mp hx).2))
    (x : b2Domain) (a c w z : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    riemannTensor g g.leviCivitaConnection x a c w z =
      riemannTensor (waveMetric b2Domain (b2Profile α)
        (fun _ hx ↦ contDiffAt_b2Profile (mem_b2Domain_iff.mp hx).1)
        (fun _ hx ↦ b2Profile_pos (mem_b2Domain_iff.mp hx).1)
        (fun _ hx ↦ (mem_b2Domain_iff.mp hx).2))
        (waveMetric b2Domain (b2Profile α)
          (fun _ hx ↦ contDiffAt_b2Profile (mem_b2Domain_iff.mp hx).1)
          (fun _ hx ↦ b2Profile_pos (mem_b2Domain_iff.mp hx).1)
          (fun _ hx ↦ (mem_b2Domain_iff.mp hx).2)).leviCivitaConnection x a c w z := by
  subst hg; congr!

private theorem ricciTensor_congr_b2 (α : ℝ)
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := b2Domain))
    [ContMDiffCovariantDerivative g.leviCivitaConnection ∞]
    (hg : g = waveMetric b2Domain (b2Profile α)
      (fun _ hx ↦ contDiffAt_b2Profile (mem_b2Domain_iff.mp hx).1)
      (fun _ hx ↦ b2Profile_pos (mem_b2Domain_iff.mp hx).1)
      (fun _ hx ↦ (mem_b2Domain_iff.mp hx).2))
    (x : b2Domain) (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    g.leviCivitaConnection.ricciTensor x u v =
      (waveMetric b2Domain (b2Profile α)
        (fun _ hx ↦ contDiffAt_b2Profile (mem_b2Domain_iff.mp hx).1)
        (fun _ hx ↦ b2Profile_pos (mem_b2Domain_iff.mp hx).1)
        (fun _ hx ↦ (mem_b2Domain_iff.mp hx).2)).leviCivitaConnection.ricciTensor x u v := by
  subst hg; congr!

private theorem scalarCurvature_congr_b2 (α : ℝ)
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := b2Domain))
    [ContMDiffCovariantDerivative g.leviCivitaConnection ∞]
    (hg : g = waveMetric b2Domain (b2Profile α)
      (fun _ hx ↦ contDiffAt_b2Profile (mem_b2Domain_iff.mp hx).1)
      (fun _ hx ↦ b2Profile_pos (mem_b2Domain_iff.mp hx).1)
      (fun _ hx ↦ (mem_b2Domain_iff.mp hx).2))
    (x : b2Domain) :
    g.scalarCurvature g.leviCivitaConnection x =
      (waveMetric b2Domain (b2Profile α)
        (fun _ hx ↦ contDiffAt_b2Profile (mem_b2Domain_iff.mp hx).1)
        (fun _ hx ↦ b2Profile_pos (mem_b2Domain_iff.mp hx).1)
        (fun _ hx ↦ (mem_b2Domain_iff.mp hx).2)).scalarCurvature
          (waveMetric b2Domain (b2Profile α)
            (fun _ hx ↦ contDiffAt_b2Profile (mem_b2Domain_iff.mp hx).1)
            (fun _ hx ↦ b2Profile_pos (mem_b2Domain_iff.mp hx).1)
            (fun _ hx ↦ (mem_b2Domain_iff.mp hx).2)).leviCivitaConnection x := by
  subst hg; congr!

private theorem weylTensor_congr_b2 (α : ℝ)
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := b2Domain))
    [ContMDiffCovariantDerivative g.leviCivitaConnection ∞]
    (hg : g = waveMetric b2Domain (b2Profile α)
      (fun _ hx ↦ contDiffAt_b2Profile (mem_b2Domain_iff.mp hx).1)
      (fun _ hx ↦ b2Profile_pos (mem_b2Domain_iff.mp hx).1)
      (fun _ hx ↦ (mem_b2Domain_iff.mp hx).2))
    (x : b2Domain) (a c w z : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    weylTensor g g.leviCivitaConnection x a c w z =
      weylTensor (waveMetric b2Domain (b2Profile α)
        (fun _ hx ↦ contDiffAt_b2Profile (mem_b2Domain_iff.mp hx).1)
        (fun _ hx ↦ b2Profile_pos (mem_b2Domain_iff.mp hx).1)
        (fun _ hx ↦ (mem_b2Domain_iff.mp hx).2))
        (waveMetric b2Domain (b2Profile α)
          (fun _ hx ↦ contDiffAt_b2Profile (mem_b2Domain_iff.mp hx).1)
          (fun _ hx ↦ b2Profile_pos (mem_b2Domain_iff.mp hx).1)
          (fun _ hx ↦ (mem_b2Domain_iff.mp hx).2)).leviCivitaConnection x a c w z := by
  subst hg; congr!

private theorem isPetrovTypeNAt_congr_b2 (α : ℝ)
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := b2Domain))
    [hcov : ContMDiffCovariantDerivative g.leviCivitaConnection ∞]
    (hg : g = waveMetric b2Domain (b2Profile α)
      (fun _ hx ↦ contDiffAt_b2Profile (mem_b2Domain_iff.mp hx).1)
      (fun _ hx ↦ b2Profile_pos (mem_b2Domain_iff.mp hx).1)
      (fun _ hx ↦ (mem_b2Domain_iff.mp hx).2))
    (x : b2Domain) :
    g.IsPetrovTypeNAt g.leviCivitaConnection x ↔
      (waveMetric b2Domain (b2Profile α)
        (fun _ hx ↦ contDiffAt_b2Profile (mem_b2Domain_iff.mp hx).1)
        (fun _ hx ↦ b2Profile_pos (mem_b2Domain_iff.mp hx).1)
        (fun _ hx ↦ (mem_b2Domain_iff.mp hx).2)).IsPetrovTypeNAt
          (waveMetric b2Domain (b2Profile α)
            (fun _ hx ↦ contDiffAt_b2Profile (mem_b2Domain_iff.mp hx).1)
            (fun _ hx ↦ b2Profile_pos (mem_b2Domain_iff.mp hx).1)
            (fun _ hx ↦ (mem_b2Domain_iff.mp hx).2)).leviCivitaConnection x := by
  subst hg
  have hsub : hcov = instContMDiffCovariantDerivativeWaveMetric b2Domain (b2Profile α) _ _ _ :=
    Subsingleton.elim _ _
  rw [hsub]

/-- Explicit Riemann 4-tensor `Rm(a, c, w, z)` of `b2Metric α` in Lee's sign convention
(opposite in sign to the paper's coordinate tensor `R_{ijkl}`). -/
theorem riemannTensor_b2Metric_apply (α : ℝ) (x : b2Domain)
    (a c w z : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    riemannTensor (b2Metric α) (b2Metric α).leviCivitaConnection x a c w z =
      -(b2Metric α x c w * b2Metric α x a z - b2Metric α x a w * b2Metric α x c z) -
        (α * (2 - α) / (4 * ((x : Fin 4 → ℝ) 3) ^ 2 * ((x : Fin 4 → ℝ) 0) ^ (2 - α))) *
          (a 0 * c 2 - a 2 * c 0) * (w 0 * z 2 - w 2 * z 0) := by
  have hx0 : 0 < (x : Fin 4 → ℝ) 0 := (mem_b2Domain_iff.mp x.2).1
  have hx3 : (x : Fin 4 → ℝ) 3 ≠ 0 := (mem_b2Domain_iff.mp x.2).2
  have hrm := riemannTensor_waveMetric_apply (U := b2Domain) (f := b2Profile α)
    (fun _ hx ↦ contDiffAt_b2Profile (mem_b2Domain_iff.mp hx).1)
    (fun _ hx ↦ b2Profile_pos (mem_b2Domain_iff.mp hx).1)
    (fun _ hx ↦ (mem_b2Domain_iff.mp hx).2) x a c w z
  have hm : ∀ u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x,
      waveMetric b2Domain (b2Profile α)
          (fun _ hx ↦ contDiffAt_b2Profile (mem_b2Domain_iff.mp hx).1)
          (fun _ hx ↦ b2Profile_pos (mem_b2Domain_iff.mp hx).1)
          (fun _ hx ↦ (mem_b2Domain_iff.mp hx).2) x u v =
        b2Metric α x u v := fun u v ↦ by rw [b2Metric_def]
  rw [riemannTensor_congr_b2 α (b2Metric α) (b2Metric_def α) x a c w z,
    hrm, hm, hm, hm, hm, waveProfileQ_b2Profile hx0, b2Profile_apply]
  have hrpow_pos : 0 < ((x : Fin 4 → ℝ) 0) ^ (2 - α) := Real.rpow_pos_of_pos hx0 (2 - α)
  have hcoef : (-α * (2 - α) / (4 * ((x : Fin 4 → ℝ) 0) ^ 2)) * ((x : Fin 4 → ℝ) 0) ^ α /
      ((x : Fin 4 → ℝ) 3) ^ 2 =
      -(α * (2 - α) / (4 * ((x : Fin 4 → ℝ) 3) ^ 2 * ((x : Fin 4 → ℝ) 0) ^ (2 - α))) := by
    have hdiv : ((x : Fin 4 → ℝ) 0) ^ α / ((x : Fin 4 → ℝ) 0) ^ 2 =
        (((x : Fin 4 → ℝ) 0) ^ (2 - α))⁻¹ := rpow_sub_two_inv hx0
    calc
      (-α * (2 - α) / (4 * ((x : Fin 4 → ℝ) 0) ^ 2)) * ((x : Fin 4 → ℝ) 0) ^ α /
          ((x : Fin 4 → ℝ) 3) ^ 2
        = (-α * (2 - α) / (4 * ((x : Fin 4 → ℝ) 3) ^ 2)) *
            (((x : Fin 4 → ℝ) 0) ^ α / ((x : Fin 4 → ℝ) 0) ^ 2) := by
          field_simp [hx0.ne', hx3]
      _ = (-α * (2 - α) / (4 * ((x : Fin 4 → ℝ) 3) ^ 2)) *
            (((x : Fin 4 → ℝ) 0) ^ (2 - α))⁻¹ := by rw [hdiv]
      _ = -(α * (2 - α) / (4 * ((x : Fin 4 → ℝ) 3) ^ 2 * ((x : Fin 4 → ℝ) 0) ^ (2 - α))) := by
          field_simp [hx3, hrpow_pos.ne']
  rw [hcoef]; ring

/-- Paper-convention covariant Riemann tensor component `R_{ijkl}` (`-Rm(e_i, e_j, e_k, e_l)`). -/
def b2RiemannComponent (α : ℝ) (x : b2Domain) (i j k l : Fin 4) : ℝ :=
  -(riemannTensor (b2Metric α) (b2Metric α).leviCivitaConnection x
    (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (Pi.single l 1))

theorem b2RiemannComponent_def (α : ℝ) (x : b2Domain) (i j k l : Fin 4) :
    b2RiemannComponent α x i j k l =
      -(riemannTensor (b2Metric α) (b2Metric α).leviCivitaConnection x
        (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (Pi.single l 1)) := by
  rw [b2RiemannComponent]

@[simp] theorem b2RiemannComponent_apply (α : ℝ) (x : b2Domain) (i j k l : Fin 4) :
    b2RiemannComponent α x i j k l =
      (b2Matrix α x j k * b2Matrix α x i l - b2Matrix α x i k * b2Matrix α x j l) +
        (α * (2 - α) / (4 * ((x : Fin 4 → ℝ) 3) ^ 2 * ((x : Fin 4 → ℝ) 0) ^ (2 - α))) *
          (((if i = 0 then (1 : ℝ) else 0) * (if j = 2 then 1 else 0) -
              (if i = 2 then 1 else 0) * (if j = 0 then 1 else 0)) *
            ((if k = 0 then (1 : ℝ) else 0) * (if l = 2 then 1 else 0) -
              (if k = 2 then 1 else 0) * (if l = 0 then 1 else 0))) := by
  rw [b2RiemannComponent_def]
  change -(riemannTensor (b2Metric α) (b2Metric α).leviCivitaConnection x
    (b2BasisVec x i) (b2BasisVec x j) (b2BasisVec x k) (b2BasisVec x l)) = _
  rw [riemannTensor_b2Metric_apply, b2Metric_tangent_single, b2Metric_tangent_single,
    b2Metric_tangent_single, b2Metric_tangent_single]
  simp only [b2BasisVec_coord]
  ring

theorem b2RiemannComponent_0101 (α : ℝ) (x : b2Domain) :
    b2RiemannComponent α x 0 1 0 1 = 1 / ((x : Fin 4 → ℝ) 3) ^ 4 := by
  rw [b2RiemannComponent_apply]
  simp [-b2Matrix_apply, b2Matrix_eq_ite]; ring

theorem b2RiemannComponent_0313 (α : ℝ) (x : b2Domain) :
    b2RiemannComponent α x 0 3 1 3 = -1 / ((x : Fin 4 → ℝ) 3) ^ 4 := by
  rw [b2RiemannComponent_apply]
  simp [-b2Matrix_apply, b2Matrix_eq_ite]; ring

theorem b2RiemannComponent_0212 (α : ℝ) (x : b2Domain) :
    b2RiemannComponent α x 0 2 1 2 =
      -((x : Fin 4 → ℝ) 0) ^ α / ((x : Fin 4 → ℝ) 3) ^ 4 := by
  rw [b2RiemannComponent_apply]
  simp [-b2Matrix_apply, b2Matrix_eq_ite]; ring

theorem b2RiemannComponent_2323 (α : ℝ) (x : b2Domain) :
    b2RiemannComponent α x 2 3 2 3 =
      -((x : Fin 4 → ℝ) 0) ^ α / ((x : Fin 4 → ℝ) 3) ^ 4 := by
  rw [b2RiemannComponent_apply]
  simp [-b2Matrix_apply, b2Matrix_eq_ite]; ring

theorem b2RiemannComponent_0202 (α : ℝ) (x : b2Domain) :
    b2RiemannComponent α x 0 2 0 2 =
      α * (2 - α) / (4 * ((x : Fin 4 → ℝ) 3) ^ 2 * ((x : Fin 4 → ℝ) 0) ^ (2 - α)) := by
  rw [b2RiemannComponent_apply]
  simp [-b2Matrix_apply, b2Matrix_eq_ite]

/-- Complete vanishing characterization for all remaining ordered Riemann component pairs
`(i < j, k < l)` distinct from `(0,1,0,1)`, `(0,3,1,3)`, `(1,3,0,3)`, `(0,2,1,2)`,
`(1,2,0,2)`, `(2,3,2,3)`, and `(0,2,0,2)`. -/
theorem b2RiemannComponent_eq_zero_of_other (α : ℝ) (x : b2Domain) {i j k l : Fin 4}
    (hij : i < j) (hkl : k < l)
    (h1 : ¬ (i = 0 ∧ j = 1 ∧ k = 0 ∧ l = 1))
    (h2 : ¬ (i = 0 ∧ j = 3 ∧ k = 1 ∧ l = 3))
    (h2' : ¬ (i = 1 ∧ j = 3 ∧ k = 0 ∧ l = 3))
    (h3 : ¬ (i = 0 ∧ j = 2 ∧ k = 1 ∧ l = 2))
    (h3' : ¬ (i = 1 ∧ j = 2 ∧ k = 0 ∧ l = 2))
    (h4 : ¬ (i = 2 ∧ j = 3 ∧ k = 2 ∧ l = 3))
    (h5 : ¬ (i = 0 ∧ j = 2 ∧ k = 0 ∧ l = 2)) :
    b2RiemannComponent α x i j k l = 0 := by
  rw [b2RiemannComponent_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp_all [-b2Matrix_apply, b2Matrix_eq_ite]

/-- Explicit Ricci tensor `Ric(u, v)` of `b2Metric α`. -/
theorem ricciTensor_b2Metric_apply (α : ℝ) (x : b2Domain)
    (u v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    (b2Metric α).leviCivitaConnection.ricciTensor x u v =
      -3 * b2Metric α x u v +
        (α * (2 - α) / (4 * ((x : Fin 4 → ℝ) 0) ^ 2)) * (u 0 * v 0) := by
  have hx0 : 0 < (x : Fin 4 → ℝ) 0 := (mem_b2Domain_iff.mp x.2).1
  have hric := ricciTensor_waveMetric_apply (U := b2Domain) (f := b2Profile α)
    (fun _ hx ↦ contDiffAt_b2Profile (mem_b2Domain_iff.mp hx).1)
    (fun _ hx ↦ b2Profile_pos (mem_b2Domain_iff.mp hx).1)
    (fun _ hx ↦ (mem_b2Domain_iff.mp hx).2) x u v
  rw [ricciTensor_congr_b2 α (b2Metric α) (b2Metric_def α) x u v, hric,
    waveProfileQ_b2Profile hx0, ← b2Metric_def]
  ring

/-- Covariant Ricci tensor component `R_{ij}` of `b2Metric α`. -/
def b2RicciComponent (α : ℝ) (x : b2Domain) (i j : Fin 4) : ℝ :=
  (b2Metric α).leviCivitaConnection.ricciTensor x (Pi.single i 1) (Pi.single j 1)

theorem b2RicciComponent_def (α : ℝ) (x : b2Domain) (i j : Fin 4) :
    b2RicciComponent α x i j =
      (b2Metric α).leviCivitaConnection.ricciTensor x (Pi.single i 1) (Pi.single j 1) := by
  rw [b2RicciComponent]

@[simp] theorem b2RicciComponent_apply (α : ℝ) (x : b2Domain) (i j : Fin 4) :
    b2RicciComponent α x i j =
      -3 * b2Matrix α x i j +
        (α * (2 - α) / (4 * ((x : Fin 4 → ℝ) 0) ^ 2)) *
          ((if i = 0 then (1 : ℝ) else 0) * (if j = 0 then 1 else 0)) := by
  rw [b2RicciComponent_def]
  change (b2Metric α).leviCivitaConnection.ricciTensor x (b2BasisVec x i) (b2BasisVec x j) = _
  rw [ricciTensor_b2Metric_apply, b2Metric_tangent_single]
  simp only [b2BasisVec_coord]

theorem b2RicciComponent_00 (α : ℝ) (x : b2Domain) :
    b2RicciComponent α x 0 0 = α * (2 - α) / (4 * ((x : Fin 4 → ℝ) 0) ^ 2) := by
  rw [b2RicciComponent_apply]; simp [-b2Matrix_apply, b2Matrix_eq_ite]

theorem b2RicciComponent_01 (α : ℝ) (x : b2Domain) :
    b2RicciComponent α x 0 1 = -3 / ((x : Fin 4 → ℝ) 3) ^ 2 := by
  rw [b2RicciComponent_apply]; simp [-b2Matrix_apply, b2Matrix_eq_ite]; ring

theorem b2RicciComponent_22 (α : ℝ) (x : b2Domain) :
    b2RicciComponent α x 2 2 = -3 * ((x : Fin 4 → ℝ) 0) ^ α / ((x : Fin 4 → ℝ) 3) ^ 2 := by
  rw [b2RicciComponent_apply]; simp [-b2Matrix_apply, b2Matrix_eq_ite]; ring

theorem b2RicciComponent_33 (α : ℝ) (x : b2Domain) :
    b2RicciComponent α x 3 3 = -3 / ((x : Fin 4 → ℝ) 3) ^ 2 := by
  rw [b2RicciComponent_apply]; simp [-b2Matrix_apply, b2Matrix_eq_ite]; ring

/-- Vanishing of all remaining Ricci components (`i ≤ j`) outside `(0,0)`, `(0,1)`, `(2,2)`,
and `(3,3)`. -/
theorem b2RicciComponent_eq_zero_of_other (α : ℝ) (x : b2Domain) {i j : Fin 4} (hij : i ≤ j)
    (h00 : ¬ (i = 0 ∧ j = 0)) (h01 : ¬ (i = 0 ∧ j = 1))
    (h22 : ¬ (i = 2 ∧ j = 2)) (h33 : ¬ (i = 3 ∧ j = 3)) :
    b2RicciComponent α x i j = 0 := by
  rw [b2RicciComponent_apply]
  fin_cases i <;> fin_cases j <;> simp_all [-b2Matrix_apply, b2Matrix_eq_ite]

/-- Constant negative scalar curvature `R = -12` for every model B2 spacetime. -/
theorem scalarCurvature_b2Metric_eq (α : ℝ) (x : b2Domain) :
    (b2Metric α).scalarCurvature (b2Metric α).leviCivitaConnection x = -12 := by
  rw [scalarCurvature_congr_b2 α (b2Metric α) (b2Metric_def α) x]
  exact scalarCurvature_waveMetric_eq (U := b2Domain) (f := b2Profile α)
    (fun _ hx ↦ contDiffAt_b2Profile (mem_b2Domain_iff.mp hx).1)
    (fun _ hx ↦ b2Profile_pos (mem_b2Domain_iff.mp hx).1)
    (fun _ hx ↦ (mem_b2Domain_iff.mp hx).2) x

/-! ### 3. Weyl Tensor, Conformal Flatness, Petrov Type N, and Non-Flatness -/

/-- Explicit Weyl conformal curvature tensor `W(a, c, w, z)` of `b2Metric α` in Lee's sign
convention (opposite in sign to the paper's `C_{ijkl}`). -/
theorem weylTensor_b2Metric_apply (α : ℝ) (x : b2Domain)
    (a c w z : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    weylTensor (b2Metric α) (b2Metric α).leviCivitaConnection x a c w z =
      -(α * (2 - α) / (8 * ((x : Fin 4 → ℝ) 0) ^ 2 * ((x : Fin 4 → ℝ) 3) ^ 2)) *
        (((x : Fin 4 → ℝ) 0) ^ α * (a 0 * c 2 - a 2 * c 0) * (w 0 * z 2 - w 2 * z 0) -
          (a 0 * c 3 - a 3 * c 0) * (w 0 * z 3 - w 3 * z 0)) := by
  have hx0p : 0 < (x : Fin 4 → ℝ) 0 := (mem_b2Domain_iff.mp x.2).1
  have hx0 : (x : Fin 4 → ℝ) 0 ≠ 0 := hx0p.ne'
  have hx3 : (x : Fin 4 → ℝ) 3 ≠ 0 := (mem_b2Domain_iff.mp x.2).2
  have hweyl := weylTensor_waveMetric_apply (U := b2Domain) (f := b2Profile α)
    (fun _ hx ↦ contDiffAt_b2Profile (mem_b2Domain_iff.mp hx).1)
    (fun _ hx ↦ b2Profile_pos (mem_b2Domain_iff.mp hx).1)
    (fun _ hx ↦ (mem_b2Domain_iff.mp hx).2) x a c w z
  rw [weylTensor_congr_b2 α (b2Metric α) (b2Metric_def α) x a c w z,
    hweyl, waveProfileQ_b2Profile hx0p, b2Profile_apply]
  field_simp [hx0, hx3]; ring

/-- Paper-convention Weyl tensor component `C_{ijkl}` (`-W(e_i, e_j, e_k, e_l)`). -/
def b2WeylComponent (α : ℝ) (x : b2Domain) (i j k l : Fin 4) : ℝ :=
  -(weylTensor (b2Metric α) (b2Metric α).leviCivitaConnection x
    (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (Pi.single l 1))

theorem b2WeylComponent_def (α : ℝ) (x : b2Domain) (i j k l : Fin 4) :
    b2WeylComponent α x i j k l =
      -(weylTensor (b2Metric α) (b2Metric α).leviCivitaConnection x
        (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) (Pi.single l 1)) := by
  rw [b2WeylComponent]

@[simp] theorem b2WeylComponent_apply (α : ℝ) (x : b2Domain) (i j k l : Fin 4) :
    b2WeylComponent α x i j k l =
      (α * (2 - α) / (8 * ((x : Fin 4 → ℝ) 0) ^ 2 * ((x : Fin 4 → ℝ) 3) ^ 2)) *
        (((x : Fin 4 → ℝ) 0) ^ α *
            (((if i = 0 then (1 : ℝ) else 0) * (if j = 2 then 1 else 0) -
                (if i = 2 then 1 else 0) * (if j = 0 then 1 else 0)) *
              ((if k = 0 then (1 : ℝ) else 0) * (if l = 2 then 1 else 0) -
                (if k = 2 then 1 else 0) * (if l = 0 then 1 else 0))) -
          ((if i = 0 then (1 : ℝ) else 0) * (if j = 3 then 1 else 0) -
              (if i = 3 then 1 else 0) * (if j = 0 then 1 else 0)) *
            ((if k = 0 then (1 : ℝ) else 0) * (if l = 3 then 1 else 0) -
              (if k = 3 then 1 else 0) * (if l = 0 then 1 else 0))) := by
  rw [b2WeylComponent_def]
  change -(weylTensor (b2Metric α) (b2Metric α).leviCivitaConnection x
    (b2BasisVec x i) (b2BasisVec x j) (b2BasisVec x k) (b2BasisVec x l)) = _
  rw [weylTensor_b2Metric_apply]
  simp only [b2BasisVec_coord]
  ring

theorem b2WeylComponent_0202 (α : ℝ) (x : b2Domain) :
    b2WeylComponent α x 0 2 0 2 =
      α * (2 - α) * ((x : Fin 4 → ℝ) 0) ^ (α - 2) / (8 * ((x : Fin 4 → ℝ) 3) ^ 2) := by
  rw [b2WeylComponent_apply]
  simp only [Fin.reduceEq, ↓reduceIte,
    mul_one, mul_zero, sub_zero]
  have hx0p : 0 < (x : Fin 4 → ℝ) 0 := (mem_b2Domain_iff.mp x.2).1
  have hx0 : (x : Fin 4 → ℝ) 0 ≠ 0 := hx0p.ne'
  have hx3 : (x : Fin 4 → ℝ) 3 ≠ 0 := (mem_b2Domain_iff.mp x.2).2
  rw [← rpow_sub_two_eq hx0p]; field_simp [hx0, hx3]

theorem b2WeylComponent_0303 (α : ℝ) (x : b2Domain) :
    b2WeylComponent α x 0 3 0 3 =
      -(α * (2 - α)) / (8 * ((x : Fin 4 → ℝ) 0) ^ 2 * ((x : Fin 4 → ℝ) 3) ^ 2) := by
  rw [b2WeylComponent_apply]
  simp only [Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, sub_zero, zero_sub]
  ring

/-- Vanishing of all remaining ordered Weyl tensor components `(i < j, k < l)` distinct from
`(0, 2, 0, 2)` and `(0, 3, 0, 3)`. -/
theorem b2WeylComponent_eq_zero_of_other (α : ℝ) (x : b2Domain) {i j k l : Fin 4}
    (hij : i < j) (hkl : k < l)
    (h1 : ¬ (i = 0 ∧ j = 2 ∧ k = 0 ∧ l = 2))
    (h2 : ¬ (i = 0 ∧ j = 3 ∧ k = 0 ∧ l = 3)) :
    b2WeylComponent α x i j k l = 0 := by
  rw [b2WeylComponent_apply]
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hij (by decide)
    | (fin_cases k <;> fin_cases l <;>
        first
        | exact absurd hkl (by decide)
        | simp_all)

/-- Pointwise conformal flatness criterion: the Weyl tensor of `b2Metric α` vanishes at `x` if
and only if `α = 0 ∨ α = 2`. -/
theorem weylTensor_b2Metric_eq_zero_iff_at (α : ℝ) (x : b2Domain) :
    weylTensor (b2Metric α) (b2Metric α).leviCivitaConnection x = 0 ↔ α = 0 ∨ α = 2 := by
  constructor
  · intro hW
    have hx := mem_b2Domain_iff.mp x.2
    have h03 : b2WeylComponent α x 0 3 0 3 = 0 := by
      rw [b2WeylComponent_def]
      change -(weylTensor (b2Metric α) (b2Metric α).leviCivitaConnection x
        (b2BasisVec x 0) (b2BasisVec x 3) (b2BasisVec x 0) (b2BasisVec x 3)) = 0
      rw [hW]; simp
    rw [b2WeylComponent_0303] at h03
    have hden : 8 * ((x : Fin 4 → ℝ) 0) ^ 2 * ((x : Fin 4 → ℝ) 3) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx.1.ne')) (pow_ne_zero 2 hx.2)
    have hnum : α * (2 - α) = 0 :=
      neg_eq_zero.mp ((div_eq_zero_iff.mp h03).resolve_right hden)
    rcases mul_eq_zero.mp hnum with h0 | h2
    · exact Or.inl h0
    · exact Or.inr (by linarith)
  · intro hα
    have hmul : α * (2 - α) = 0 := by rcases hα with rfl | rfl <;> norm_num
    ext a c w z; rw [weylTensor_b2Metric_apply, hmul]; simp

/-- Global conformal flatness equivalence: `b2Metric α` is conformally flat on `b2Domain` if and
only if `α = 0 ∨ α = 2`. -/
theorem weylTensor_b2Metric_eq_zero_iff (α : ℝ) :
    (∀ x : b2Domain, weylTensor (b2Metric α) (b2Metric α).leviCivitaConnection x = 0) ↔
      α = 0 ∨ α = 2 := by
  constructor
  · intro h; obtain ⟨pt, hpt⟩ := b2Domain_nonempty
    exact (weylTensor_b2Metric_eq_zero_iff_at α ⟨pt, hpt⟩).mp (h ⟨pt, hpt⟩)
  · intro hα x; exact (weylTensor_b2Metric_eq_zero_iff_at α x).mpr hα

/-- Even when `α = 0` or `α = 2` (so the Weyl tensor vanishes), the Riemann tensor, Ricci tensor,
and scalar curvature `R = -12` of `b2Metric α` never vanish anywhere on `b2Domain`. -/
theorem b2Metric_curvature_nonzero (α : ℝ) (x : b2Domain) :
    riemannTensor (b2Metric α) (b2Metric α).leviCivitaConnection x ≠ 0 ∧
      (b2Metric α).leviCivitaConnection.ricciTensor x ≠ 0 ∧
      (b2Metric α).scalarCurvature (b2Metric α).leviCivitaConnection x ≠ 0 := by
  have hx := mem_b2Domain_iff.mp x.2
  refine ⟨?_, ?_, ?_⟩
  · intro hRm
    have h01 : b2RiemannComponent α x 0 1 0 1 = 0 := by
      rw [b2RiemannComponent_def]
      change -(riemannTensor (b2Metric α) (b2Metric α).leviCivitaConnection x
        (b2BasisVec x 0) (b2BasisVec x 1) (b2BasisVec x 0) (b2BasisVec x 1)) = 0
      rw [hRm]; simp
    rw [b2RiemannComponent_0101] at h01
    exact one_ne_zero ((div_eq_zero_iff.mp h01).resolve_right (pow_ne_zero 4 hx.2))
  · intro hRic
    have h01 : b2RicciComponent α x 0 1 = 0 := by
      rw [b2RicciComponent_def]
      change (b2Metric α).leviCivitaConnection.ricciTensor x
        (b2BasisVec x 0) (b2BasisVec x 1) = 0
      rw [hRic]; simp
    rw [b2RicciComponent_01] at h01
    have hnum : (-3 : ℝ) = 0 := (div_eq_zero_iff.mp h01).resolve_right (pow_ne_zero 2 hx.2)
    norm_num at hnum
  · rw [scalarCurvature_b2Metric_eq]; norm_num

/-- **Petrov Type N criterion for model B2**: `b2Metric α` has Petrov type N at `x` if and only
if `α ≠ 0 ∧ α ≠ 2`. -/
theorem isPetrovTypeNAt_b2Metric_iff (α : ℝ) (x : b2Domain) :
    (b2Metric α).IsPetrovTypeNAt (b2Metric α).leviCivitaConnection x ↔ α ≠ 0 ∧ α ≠ 2 := by
  have hx0p : 0 < (x : Fin 4 → ℝ) 0 := (mem_b2Domain_iff.mp x.2).1
  have hpet := isPetrovTypeNAt_waveMetric_iff (U := b2Domain) (f := b2Profile α)
    (fun _ hx ↦ contDiffAt_b2Profile (mem_b2Domain_iff.mp hx).1)
    (fun _ hx ↦ b2Profile_pos (mem_b2Domain_iff.mp hx).1)
    (fun _ hx ↦ (mem_b2Domain_iff.mp hx).2) x
  rw [isPetrovTypeNAt_congr_b2 α (b2Metric α) (b2Metric_def α) x, hpet, waveProfileQ_b2Profile hx0p]
  have hden : 4 * ((x : Fin 4 → ℝ) 0) ^ 2 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero 2 hx0p.ne')
  constructor
  · intro hQ
    have hmul : α * (2 - α) ≠ 0 := fun h ↦ hQ (by simp [h])
    exact ⟨left_ne_zero_of_mul hmul, fun h2 ↦ hmul (by rw [h2]; norm_num)⟩
  · rintro ⟨h0, h2⟩ hQ
    have hnum : -α * (2 - α) = 0 := (div_eq_zero_iff.mp hQ).resolve_right hden
    have hmul : α * (2 - α) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h | h
    · exact h0 h
    · exact h2 (by linarith)

/-- Global Petrov Type N characterization: `b2Metric α` is everywhere of Petrov type N on
`b2Domain` if and only if `α ≠ 0 ∧ α ≠ 2`. -/
theorem isPetrovTypeN_b2Metric_iff (α : ℝ) :
    (b2Metric α).IsPetrovTypeN (b2Metric α).leviCivitaConnection ↔ α ≠ 0 ∧ α ≠ 2 := by
  rw [ContMDiffNondegenerateMetric.isPetrovTypeN_iff]
  constructor
  · intro h; obtain ⟨pt, hpt⟩ := b2Domain_nonempty
    exact (isPetrovTypeNAt_b2Metric_iff α ⟨pt, hpt⟩).mp (h ⟨pt, hpt⟩)
  · intro hα x; exact (isPetrovTypeNAt_b2Metric_iff α x).mpr hα

/-- **Genuine-carrier counterexample to the disjunctive non-flatness claim**: `α = 0` satisfies
`α ≠ 0 ∨ α ≠ 2`, yet `b2Metric 0` has identically vanishing Weyl tensor everywhere on `b2Domain`.
-/
theorem b2_conformal_flatness_disjunctive_counterexample :
    ∃ α : ℝ, (α ≠ 0 ∨ α ≠ 2) ∧
      (∀ x : b2Domain,
        weylTensor (b2Metric α) (b2Metric α).leviCivitaConnection x = 0) ∧
      (∀ x : b2Domain, b2WeylComponent α x 0 2 0 2 = 0 ∧ b2WeylComponent α x 0 3 0 3 = 0) :=
  ⟨0, Or.inr (by norm_num),
    (weylTensor_b2Metric_eq_zero_iff 0).mpr (Or.inl rfl),
    fun x ↦ ⟨by rw [b2WeylComponent_0202]; simp, by rw [b2WeylComponent_0303]; simp⟩⟩

/-- Repaired non-conformal-flatness characterization: `b2Metric α` has nonvanishing Weyl tensor
everywhere on `b2Domain` if and only if `α ≠ 0 ∧ α ≠ 2`. -/
theorem b2_not_conformally_flat_iff (α : ℝ) :
    (∀ x : b2Domain, weylTensor (b2Metric α) (b2Metric α).leviCivitaConnection x ≠ 0) ↔
      α ≠ 0 ∧ α ≠ 2 := by
  constructor
  · intro h; obtain ⟨pt, hpt⟩ := b2Domain_nonempty
    have hne := h ⟨pt, hpt⟩
    rw [ne_eq, weylTensor_b2Metric_eq_zero_iff_at] at hne
    push Not at hne; exact hne
  · intro hα x hW
    rw [weylTensor_b2Metric_eq_zero_iff_at] at hW
    rcases hW with rfl | rfl
    · exact hα.1 rfl
    · exact hα.2 rfl

/-! ### 4. Starobinsky $R^2$ Pure-Radiation Field Equations and Parameter Bounds -/

/-- Nullity `L^k L_k = 0` of the pure-radiation wave vector `L^k = (0, L¹, 0, 0)` in `b2Metric α`.
-/
theorem b2NullWaveVector_null (α : ℝ) (L₁ : (Fin 4 → ℝ) → ℝ) (x : b2Domain) :
    b2Metric α x
      (openVectorField b2Domain (waveNullWaveVector L₁) x)
      (openVectorField b2Domain (waveNullWaveVector L₁) x) = 0 := by
  rw [b2Metric_def]
  exact waveMetric_waveNullWaveVector_self b2Domain (b2Profile α)
    (fun _ hx ↦ contDiffAt_b2Profile (mem_b2Domain_iff.mp hx).1)
    (fun _ hx ↦ b2Profile_pos (mem_b2Domain_iff.mp hx).1)
    (fun _ hx ↦ (mem_b2Domain_iff.mp hx).2) L₁ x

/-- Covariant wave covector relation `L_k = (L_0, 0, 0, 0)` with `L¹ = (x³)² L₀`. -/
theorem b2NullWaveVector_covector (α : ℝ) (L₁ : (Fin 4 → ℝ) → ℝ) (x : b2Domain)
    (v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    b2Metric α x (openVectorField b2Domain (waveNullWaveVector L₁) x) v =
      (L₁ (x : Fin 4 → ℝ) / ((x : Fin 4 → ℝ) 3) ^ 2) * v 0 := by
  rw [b2Metric_def]
  exact waveMetric_waveNullWaveVector_covector b2Domain (b2Profile α)
    (fun _ hx ↦ contDiffAt_b2Profile (mem_b2Domain_iff.mp hx).1)
    (fun _ hx ↦ b2Profile_pos (mem_b2Domain_iff.mp hx).1)
    (fun _ hx ↦ (mem_b2Domain_iff.mp hx).2) L₁ x v

/-- **Exact Starobinsky $R^2$ pure-radiation field equation equivalence for model B2**:
`b2Metric α` solves `IsR2FieldEq Λ γ κ` with arbitrary null pure radiation `(ε, L)` if and only if
`Λ = 3`, every non-degenerate source point (`κ ≠ 0`, `ε x ≠ 0`) forces `L^k = (0, L¹, 0, 0)` and
`L_k = (L¹ / (x³)², 0, 0, 0)`, and
`κ² ε(x) (L¹(x))² = α (2 - α) (1 - 24 γ) (x³)⁴ / (4 (x⁰)²)` everywhere on `b2Domain`. -/
theorem isR2FieldEq_b2Metric_pureRadiation_iff (α Λ γ κ : ℝ) (ε : b2Domain → ℝ)
    {L : Π x : b2Domain, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x}
    (hnull : ∀ x : b2Domain, b2Metric α x (L x) (L x) = 0) :
    (b2Metric α).IsR2FieldEq Λ γ κ ((b2Metric α).pureRadiationTensor ε L) ↔
      Λ = 3 ∧
        ∀ x : b2Domain,
          (κ ≠ 0 → ε x ≠ 0 →
            (L x) 0 = 0 ∧ (L x) 2 = 0 ∧ (L x) 3 = 0 ∧
            ∀ v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x,
              b2Metric α x (L x) v = ((L x) 1 / ((x : Fin 4 → ℝ) 3) ^ 2) * v 0) ∧
          κ ^ 2 * ε x * ((L x) 1) ^ 2 =
            α * (2 - α) * (1 - 24 * γ) * ((x : Fin 4 → ℝ) 3) ^ 4 /
              (4 * ((x : Fin 4 → ℝ) 0) ^ 2) := by
  have hnull' : ∀ x : b2Domain,
      waveMetric b2Domain (b2Profile α)
        (fun _ hx ↦ contDiffAt_b2Profile (mem_b2Domain_iff.mp hx).1)
        (fun _ hx ↦ b2Profile_pos (mem_b2Domain_iff.mp hx).1)
        (fun _ hx ↦ (mem_b2Domain_iff.mp hx).2) x (L x) (L x) = 0 := by
    simpa only [← b2Metric_def] using hnull
  have hr2 := isR2FieldEq_waveMetric_pureRadiation_iff b2Domain_nonempty (b2Profile α)
    (fun _ hx ↦ contDiffAt_b2Profile (mem_b2Domain_iff.mp hx).1)
    (fun _ hx ↦ b2Profile_pos (mem_b2Domain_iff.mp hx).1)
    (fun _ hx ↦ (mem_b2Domain_iff.mp hx).2) Λ γ κ ε hnull'
  dsimp only at hr2
  simp only [b2Metric_def, hr2]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ and_congr_right fun _ ↦ ?_
  rw [waveProfileQ_b2Profile (mem_b2Domain_iff.mp x.2).1]
  have hx0 : (x : Fin 4 → ℝ) 0 ≠ 0 := (mem_b2Domain_iff.mp x.2).1.ne'
  constructor <;> intro h <;> · field_simp [hx0] at h ⊢; linarith

/-- **Wave-vector and covector deduction for model B2 (Eqs. (28)–(29))**:
given an arbitrary null vector field `L` solving the Starobinsky $R^2$ pure-radiation equation on
`b2Metric α`, we deduce `Λ = 3`, `L^k = (0, L¹, 0, 0)`, `L_k = (L₀, 0, 0, 0)` with
`L¹ = (x³)² L₀` wherever `κ ≠ 0` and `ε x ≠ 0`, and the radiation balance condition Eq. (29). -/
theorem b2_r2FieldEq_pureRadiation_deduction {α Λ γ κ : ℝ} {ε : b2Domain → ℝ}
    {L : Π x : b2Domain, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x}
    (hnull : ∀ x : b2Domain, b2Metric α x (L x) (L x) = 0)
    (hsol : (b2Metric α).IsR2FieldEq Λ γ κ ((b2Metric α).pureRadiationTensor ε L)) :
    Λ = 3 ∧
      ∀ x : b2Domain,
        (κ ≠ 0 → ε x ≠ 0 →
          L x = (![0, (L x) 1, 0, 0] : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) ∧
          (∀ v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x,
            b2Metric α x (L x) v = ((L x) 1 / ((x : Fin 4 → ℝ) 3) ^ 2) * v 0) ∧
          (L x) 1 = ((x : Fin 4 → ℝ) 3) ^ 2 * b2Metric α x (L x) ![1, 0, 0, 0]) ∧
        κ ^ 2 * ε x * ((L x) 1) ^ 2 =
          α * (2 - α) * (1 - 24 * γ) * ((x : Fin 4 → ℝ) 3) ^ 4 /
            (4 * ((x : Fin 4 → ℝ) 0) ^ 2) := by
  have ⟨hΛ, hrad⟩ :=
    (isR2FieldEq_b2Metric_pureRadiation_iff α Λ γ κ ε hnull).mp hsol
  refine ⟨hΛ, fun x ↦ ⟨fun hκ hε ↦ ?_, (hrad x).2⟩⟩
  obtain ⟨hL0, hL2, hL3, hcov⟩ := (hrad x).1 hκ hε
  refine ⟨?_, hcov, ?_⟩
  · funext i
    fin_cases i <;> simp [hL0, hL2, hL3]
  · rw [hcov ![1, 0, 0, 0]]
    simp only [Matrix.cons_val_zero, mul_one]
    have hx3p : (x : Fin 4 → ℝ) 3 ≠ 0 := (mem_b2Domain_iff.mp x.2).2
    field_simp [hx3p]

/-- **Genuine-carrier counterexample to the missing `κ` square in the printed field equation**:
for `α = 1`, `Λ = 3`, `γ = 0`, `κ = 2`, `ε = 1/8 > 0`, and `L¹(x) = (x³)² / x⁰`, the printed
linear-in-`κ` equation `κ ε (L¹)² = α (2 - α) (1 - 24 γ) (x³)⁴ / (4 (x⁰)²)` holds everywhere on
`b2Domain`, whereas `b2Metric 1` does NOT satisfy the Starobinsky $R^2$ field equation. -/
theorem b2_r2FieldEq_printed_eq29_counterexample :
    let ε : (Fin 4 → ℝ) → ℝ := fun _ ↦ (1 / 8 : ℝ)
    let L₁ : (Fin 4 → ℝ) → ℝ := fun x ↦ (x 3) ^ 2 / x 0
    (∀ x ∈ b2Domain, 0 < ε x ∧ L₁ x ≠ 0) ∧
      (∀ x ∈ b2Domain,
        (2 : ℝ) * ε x * (L₁ x) ^ 2 =
          (1 : ℝ) * (2 - 1) * (1 - 24 * 0) * (x 3) ^ 4 / (4 * (x 0) ^ 2)) ∧
      ¬ (b2Metric 1).IsR2FieldEq 3 0 2
        ((b2Metric 1).pureRadiationTensor (fun x : b2Domain ↦ ε (x : Fin 4 → ℝ))
          (openVectorField b2Domain (waveNullWaveVector L₁))) := by
  intro ε L₁
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · have hxm := mem_b2Domain_iff.mp hx
    exact ⟨by norm_num [ε], div_ne_zero (pow_ne_zero 2 hxm.2) hxm.1.ne'⟩
  · have hx0 : x 0 ≠ 0 := (mem_b2Domain_iff.mp hx).1.ne'
    dsimp only [ε, L₁]; field_simp [hx0]; ring
  · rw [isR2FieldEq_b2Metric_pureRadiation_iff 1 3 0 2 _ (b2NullWaveVector_null 1 L₁)]
    rintro ⟨_, hcond⟩
    have hpt := (hcond ⟨![1, 0, 0, 1], by simp⟩).2
    rw [openVectorField_apply, waveNullWaveVector_apply] at hpt
    norm_num [ε, L₁] at hpt

private theorem b2Domain_four_x0_sq_pos (x : b2Domain) :
    0 < 4 * ((x : Fin 4 → ℝ) 0) ^ 2 :=
  mul_pos (by norm_num) (pow_pos (mem_b2Domain_iff.mp x.2).1 2)

private theorem b2Domain_x3_pow4_pos (x : b2Domain) :
    0 < ((x : Fin 4 → ℝ) 3) ^ 4 := by
  have hsq : 0 < ((x : Fin 4 → ℝ) 3) ^ 2 := sq_pos_of_ne_zero (mem_b2Domain_iff.mp x.2).2
  nlinarith [show ((x : Fin 4 → ℝ) 3) ^ 4 = (((x : Fin 4 → ℝ) 3) ^ 2) ^ 2 by ring]

private theorem b2_alpha_mul_sub_nonneg_of_bal {α γ : ℝ} {x : b2Domain} {lhs : ℝ}
    (hlhs : 0 ≤ lhs) (hγ : 0 < 1 - 24 * γ)
    (hbal : lhs = α * (2 - α) * (1 - 24 * γ) * ((x : Fin 4 → ℝ) 3) ^ 4 /
      (4 * ((x : Fin 4 → ℝ) 0) ^ 2)) :
    0 ≤ α * (2 - α) := by
  rw [hbal] at hlhs
  have hden := b2Domain_four_x0_sq_pos x
  have hx3 := b2Domain_x3_pow4_pos x
  have hprod : 0 ≤ α * (2 - α) * (1 - 24 * γ) * ((x : Fin 4 → ℝ) 3) ^ 4 :=
    (div_nonneg_iff.mp hlhs).elim (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_le_of_gt hden))
  nlinarith [mul_pos hγ hx3]

/-- Non-strict parameter bound `0 ≤ α ≤ 2` implied by the $R^2$ pure-radiation field equation
with arbitrary null `L` whenever `ε x > 0` and `1 - 24 γ > 0` at some point `x : b2Domain`. -/
theorem b2_alpha_mem_Icc_of_isR2FieldEq {α Λ γ κ : ℝ} {ε : b2Domain → ℝ}
    {L : Π y : b2Domain, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y}
    {x : b2Domain} (hε : 0 < ε x) (hγ : 0 < 1 - 24 * γ)
    (hnull : ∀ y : b2Domain, b2Metric α y (L y) (L y) = 0)
    (hsol : (b2Metric α).IsR2FieldEq Λ γ κ ((b2Metric α).pureRadiationTensor ε L)) :
    0 ≤ α ∧ α ≤ 2 := by
  have ⟨_, hrad⟩ :=
    (isR2FieldEq_b2Metric_pureRadiation_iff α Λ γ κ ε hnull).mp hsol
  have hlhs : 0 ≤ κ ^ 2 * ε x * ((L x) 1) ^ 2 := by positivity
  have hmul : 0 ≤ α * (2 - α) := b2_alpha_mul_sub_nonneg_of_bal hlhs hγ (hrad x).2
  constructor <;> nlinarith

/-- Strict parameter bound `0 < α < 2` for genuine non-vacuum pure radiation (`κ ≠ 0`,
`L x ≠ 0`) with arbitrary null `L`, `ε x > 0`, and `1 - 24 γ > 0`. -/
theorem b2_alpha_mem_Ioo_of_pos_radiation {α Λ γ κ : ℝ} {ε : b2Domain → ℝ}
    {L : Π y : b2Domain, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y}
    {x : b2Domain} (hε : 0 < ε x) (hγ : 0 < 1 - 24 * γ) (hκ : κ ≠ 0) (hL : L x ≠ 0)
    (hnull : ∀ y : b2Domain, b2Metric α y (L y) (L y) = 0)
    (hsol : (b2Metric α).IsR2FieldEq Λ γ κ ((b2Metric α).pureRadiationTensor ε L)) :
    0 < α ∧ α < 2 := by
  have ⟨_, hrad⟩ :=
    (isR2FieldEq_b2Metric_pureRadiation_iff α Λ γ κ ε hnull).mp hsol
  obtain ⟨hvec, hbal⟩ := hrad x
  obtain ⟨hL0, hL2, hL3, _⟩ := hvec hκ hε.ne'
  have hL1 : (L x) 1 ≠ 0 := by
    intro h1
    apply hL
    change (L x : Fin 4 → ℝ) = (0 : Fin 4 → ℝ)
    funext i
    fin_cases i <;> simp [hL0, h1, hL2, hL3]
  have hlhs : 0 < κ ^ 2 * ε x * ((L x) 1) ^ 2 :=
    mul_pos (mul_pos (sq_pos_of_ne_zero hκ) hε) (sq_pos_of_ne_zero hL1)
  have hmul_nonneg : 0 ≤ α * (2 - α) := b2_alpha_mul_sub_nonneg_of_bal hlhs.le hγ hbal
  have hmul_ne : α * (2 - α) ≠ 0 := fun h0 ↦ by
    rw [h0] at hbal
    simp only [zero_mul, zero_div] at hbal
    linarith
  have hmul : 0 < α * (2 - α) := lt_of_le_of_ne hmul_nonneg hmul_ne.symm
  constructor <;> nlinarith

/-- Under the non-conformally-flat standing hypotheses `α ≠ 0` and `α ≠ 2` together with
`0 ≤ ε x` and `0 < 1 - 24 * γ`, any $R^2$ pure-radiation solution forces the strict bound
`0 < α ∧ α < 2` as well as genuine non-vacuum positive radiation (`0 < ε x ∧ κ ≠ 0 ∧ L x ≠ 0`). -/
theorem b2_alpha_mem_Ioo_of_standing {α Λ γ κ : ℝ} {ε : b2Domain → ℝ}
    {L : Π y : b2Domain, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y}
    {x : b2Domain} (hα0 : α ≠ 0) (hα2 : α ≠ 2) (hε : 0 ≤ ε x) (hγ : 0 < 1 - 24 * γ)
    (hnull : ∀ y : b2Domain, b2Metric α y (L y) (L y) = 0)
    (hsol : (b2Metric α).IsR2FieldEq Λ γ κ ((b2Metric α).pureRadiationTensor ε L)) :
    (0 < α ∧ α < 2) ∧ (0 < ε x ∧ κ ≠ 0 ∧ L x ≠ 0) := by
  have ⟨_, hrad⟩ :=
    (isR2FieldEq_b2Metric_pureRadiation_iff α Λ γ κ ε hnull).mp hsol
  have hbal := (hrad x).2
  have hlhs : 0 ≤ κ ^ 2 * ε x * ((L x) 1) ^ 2 := by positivity
  have hmul_nonneg : 0 ≤ α * (2 - α) := b2_alpha_mul_sub_nonneg_of_bal hlhs hγ hbal
  have hmul_ne : α * (2 - α) ≠ 0 := mul_ne_zero hα0 (sub_ne_zero.mpr hα2.symm)
  have hmul_pos : 0 < α * (2 - α) := lt_of_le_of_ne hmul_nonneg hmul_ne.symm
  have hα_pos : 0 < α ∧ α < 2 := ⟨by nlinarith, by nlinarith⟩
  have hrhs_pos :
      0 < α * (2 - α) * (1 - 24 * γ) * ((x : Fin 4 → ℝ) 3) ^ 4 /
        (4 * ((x : Fin 4 → ℝ) 0) ^ 2) :=
    div_pos (mul_pos (mul_pos hmul_pos hγ) (b2Domain_x3_pow4_pos x)) (b2Domain_four_x0_sq_pos x)
  rw [← hbal] at hrhs_pos
  have hκ : κ ≠ 0 := fun h0 ↦ by rw [h0] at hrhs_pos; simp at hrhs_pos
  have hε_ne : ε x ≠ 0 := fun h0 ↦ by rw [h0] at hrhs_pos; simp at hrhs_pos
  have hL1 : (L x) 1 ≠ 0 := fun h0 ↦ by rw [h0] at hrhs_pos; simp at hrhs_pos
  have hL : L x ≠ 0 := fun h0 ↦ by
    apply hL1
    rw [h0]
    rfl
  exact ⟨hα_pos, ⟨lt_of_le_of_ne hε hε_ne.symm, hκ, hL⟩⟩

/-- At the conformally flat endpoints `α = 0` and `α = 2`, any pure-radiation solution with
`κ ≠ 0` and arbitrary null `L` forces vanishing stress-energy (`ε x = 0` or `L x = 0`, hence
`T(x) = 0`). -/
theorem b2_radiation_vanishes_of_alpha_eq_zero_or_two {α Λ γ κ : ℝ} {ε : b2Domain → ℝ}
    {L : Π y : b2Domain, TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y}
    (hα : α = 0 ∨ α = 2) (hκ : κ ≠ 0)
    (hnull : ∀ y : b2Domain, b2Metric α y (L y) (L y) = 0) (x : b2Domain)
    (hsol : (b2Metric α).IsR2FieldEq Λ γ κ ((b2Metric α).pureRadiationTensor ε L)) :
    (ε x = 0 ∨ L x = 0) ∧ (b2Metric α).pureRadiationTensor ε L x = 0 := by
  have ⟨_, hrad⟩ :=
    (isR2FieldEq_b2Metric_pureRadiation_iff α Λ γ κ ε hnull).mp hsol
  obtain ⟨hvec, hbal⟩ := hrad x
  have hnum : α * (2 - α) = 0 := by rcases hα with rfl | rfl <;> norm_num
  rw [hnum] at hbal
  simp only [zero_mul, zero_div] at hbal
  by_cases hε : ε x = 0
  · refine ⟨Or.inl hε, ?_⟩
    ext u v
    rw [ContMDiffNondegenerateMetric.pureRadiationTensor_apply, hε]
    simp
  · obtain ⟨hL0, hL2, hL3, _⟩ := hvec hκ hε
    have hL1 : (L x) 1 = 0 := by
      have hk : (κ ^ 2 * ε x) * ((L x) 1) ^ 2 = 0 := by linarith
      have hkε : κ ^ 2 * ε x ≠ 0 := mul_ne_zero (pow_ne_zero 2 hκ) hε
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hk).resolve_left hkε)
    have hLx : L x = 0 := by
      change (L x : Fin 4 → ℝ) = (0 : Fin 4 → ℝ)
      funext i
      fin_cases i <;> simp [hL0, hL1, hL2, hL3]
    refine ⟨Or.inr hLx, ?_⟩
    ext u v
    rw [ContMDiffNondegenerateMetric.pureRadiationTensor_apply, hLx, map_zero]
    simp

/-- **Joint non-vacuity witness**: for every `0 < α < 2`, `γ < 1 / 24`, and `κ ≠ 0`, there
exists an explicit non-vacuum positive pure-radiation solution (`Λ = 3`, `ε > 0`, `L¹ ≠ 0`,
`T ≠ 0`) to the Starobinsky $R^2$ field equations on `b2Metric α`. -/
theorem b2_pureRadiation_solution_witness {α γ κ : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hγ : γ < 1 / 24) (hκ : κ ≠ 0) :
    let ε : (Fin 4 → ℝ) → ℝ := fun _ ↦ α * (2 - α) * (1 - 24 * γ) / (4 * κ ^ 2)
    let L₁ : (Fin 4 → ℝ) → ℝ := fun x ↦ (x 3) ^ 2 / x 0
    (∀ x ∈ b2Domain, 0 < ε x ∧ L₁ x ≠ 0) ∧
      (∀ x : b2Domain,
        (b2Metric α).pureRadiationTensor (fun y : b2Domain ↦ ε (y : Fin 4 → ℝ))
          (openVectorField b2Domain (waveNullWaveVector L₁)) x ≠ 0) ∧
      (b2Metric α).IsR2FieldEq 3 γ κ
        ((b2Metric α).pureRadiationTensor (fun y : b2Domain ↦ ε (y : Fin 4 → ℝ))
          (openVectorField b2Domain (waveNullWaveVector L₁))) := by
  intro ε L₁
  have hε_pos : ∀ x ∈ b2Domain, 0 < ε x := fun _ _ ↦ by
    have h1 : 0 < 2 - α := sub_pos.mpr hα2
    have h2 : 0 < 1 - 24 * γ := by linarith
    have h3 : 0 < 4 * κ ^ 2 := mul_pos (by norm_num) (sq_pos_of_ne_zero hκ)
    exact div_pos (mul_pos (mul_pos hα0 h1) h2) h3
  have hL₁_ne : ∀ x ∈ b2Domain, L₁ x ≠ 0 := fun x hx ↦ by
    have hxm := mem_b2Domain_iff.mp hx
    exact div_ne_zero (pow_ne_zero 2 hxm.2) hxm.1.ne'
  refine ⟨fun x hx ↦ ⟨hε_pos x hx, hL₁_ne x hx⟩, fun x hT ↦ ?_, ?_⟩
  · let e0 : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x := b2BasisVec x 0
    have h00 := congrArg (fun B ↦ B e0 e0) hT
    rw [ContMDiffNondegenerateMetric.pureRadiationTensor_apply, b2NullWaveVector_covector] at h00
    have he0 : e0 0 = 1 := by simp [e0, b2BasisVec_coord]
    rw [he0] at h00
    simp only [zero_apply] at h00
    have hxm := mem_b2Domain_iff.mp x.2
    have he := (hε_pos x.1 x.2).ne'
    have hdiv : L₁ x.1 / ((x : Fin 4 → ℝ) 3) ^ 2 ≠ 0 :=
      div_ne_zero (hL₁_ne x.1 x.2) (pow_ne_zero 2 hxm.2)
    exact hdiv (mul_self_eq_zero.mp ((mul_eq_zero.mp (by simpa using h00)).resolve_left he))
  · rw [isR2FieldEq_b2Metric_pureRadiation_iff α 3 γ κ _ (b2NullWaveVector_null α L₁)]
    refine ⟨rfl, fun x ↦ ⟨fun _ _ ↦ ?_, ?_⟩⟩
    · refine ⟨by rw [openVectorField_apply, waveNullWaveVector_apply]; simp,
        by rw [openVectorField_apply, waveNullWaveVector_apply]; simp,
        by rw [openVectorField_apply, waveNullWaveVector_apply]; simp,
        fun v ↦ by
          rw [b2NullWaveVector_covector, openVectorField_apply, waveNullWaveVector_apply]
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero]⟩
    · have hx0 : (x : Fin 4 → ℝ) 0 ≠ 0 := (mem_b2Domain_iff.mp x.2).1.ne'
      dsimp only [ε, L₁]
      rw [openVectorField_apply, waveNullWaveVector_apply]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp [hκ, hx0]

end Papers.arxiv_2012_08470

end
