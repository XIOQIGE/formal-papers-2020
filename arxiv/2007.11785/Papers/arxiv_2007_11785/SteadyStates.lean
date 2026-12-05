module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Honghu Liu, "Optimal
   management of harvested population at the edge of extinction", arXiv:2007.11785v1,
   https://arxiv.org/abs/2007.11785v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.PDE.NeumannSemigroup.Basic
public import Papers.arxiv_2007_11785.Defs
public import TauCeti.Analysis.Sobolev.W1p.ChainRule

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# KPPH Stationary Solutions and Monotone Iteration

Weak elliptic analysis of the stationary harvested Kolmogorov–Petrovsky–Piskunov (KPPH) equation
with homogeneous Neumann boundary conditions on a domain `Ω ⊂ ℝᵈ` in `W^{1,2}(Ω)`:

1. Weak elliptic sub- and supersolutions (`IsWeakKPPHSubsolution`, `IsWeakKPPHSupersolution`),
   including `δ`-monotonicity of subsolutions and constant supersolutions.
2. Clamped shifted reaction Nemytskii operator (`clamp0M`, `clampedReact`) and `L²`-convergence of
   bounded monotone sequences (`ae_antitone_tendsto_L2`).
3. Monotone Neumann-resolvent iteration yielding existence and maximality of stationary solutions
   between ordered sub- and supersolutions (`exists_maximal_weakStationaryKPPH_between`).
4. Universal `L∞` a priori upper bound `p ≤ max (M_μ / ν_min) 0`, existence and uniqueness of the
   maximal nonnegative bounded stationary solution `p_δ`, and `δ`-antitonicity
   (`maximalStationaryKPPH_antitone`).

## Main declarations

- `IsHarvestingFunc.eps_pos`, `IsWeakKPPHSubsolution`, `IsWeakKPPHSupersolution`,
  `IsWeakStationaryKPPH.isWeakKPPHSubsolution`, `IsWeakStationaryKPPH.isWeakKPPHSupersolution`,
  `isWeakStationaryKPPH_zero`, `integrable_kpphRhs_mul`, `isWeakKPPHSubsolution_of_le_delta`,
  `isWeakKPPHSupersolution_const`: weak elliptic sub- and supersolutions.
- `clamp0M`, `clampedReact`, `memLp_clampedReact`, `norm_clampedReactLp_sub_le`,
  `ae_antitone_tendsto_L2`: clamped shifted reaction operator and monotone `L²` convergence.
- `exists_maximal_weakStationaryKPPH_between`, `ae_le_const_of_isWeakKPPHSubsolution`,
  `ae_le_const_of_isWeakStationaryKPPH`, `exists_unique_maximal_weakStationaryKPPH`,
  `maximalStationaryKPPH_antitone`: monotone iteration, a priori upper bound, and maximal
  nonnegative stationary solutions.

## Source correspondence

Formalizes the elliptic monotone-iteration and maximal steady-state framework supporting
Section 2.2 (Theorem 2.1, eq. (2.9)) of `arXiv:2007.11785v1`
(`KPP_optimal_control_arXiv.tex`).

-/

@[expose] public section

namespace Papers.arxiv_2007_11785

open MeasureTheory Set Filter TopologicalSpace TauCeti TauCeti.PDE
open scoped InnerProductSpace NNReal ENNReal Topology

/-! ### Weak elliptic sub- and supersolutions and monotone iteration -/

section MonotoneIteration

variable {d : ℕ}

/-- Every harvesting function has strictly positive transition threshold `ε > 0`. -/
theorem IsHarvestingFunc.eps_pos {ε : ℝ} {ρ : ℝ → ℝ} (hρ : IsHarvestingFunc ε ρ) : 0 < ε := by
  by_contra h
  have h0 : ρ 0 = 0 := hρ.2.2.1 0 le_rfl
  have h1 : ρ 0 = 1 := hρ.2.2.2 0 (not_lt.mp h)
  linarith

/-- Weak Neumann elliptic subsolution of the stationary KPPH equation in `W^{1,2}(Ω)`:
`D ⟪∇u, ∇v⟫ ≤ ∫_Ω (μ u - ν u² - δ ρ(u)) v` for every nonnegative `v ∈ W^{1,2}(Ω)`. -/
def IsWeakKPPHSubsolution (Ω : Opens (EuclideanSpace ℝ (Fin d))) (D : ℝ)
    (μ ν : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) (ρ : ℝ → ℝ) (u : W1p volume Ω 2) : Prop :=
  ∀ v : W1p volume Ω 2,
    (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ (W1p.value v : EuclideanSpace ℝ (Fin d) → ℝ) x) →
    D * ⟪W1p.gradient u, W1p.gradient v⟫_ℝ ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (μ x * (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) x -
          ν x * ((W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 -
          δ * ρ ((W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) x)) *
          (W1p.value v : EuclideanSpace ℝ (Fin d) → ℝ) x

theorem isWeakKPPHSubsolution_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (D : ℝ)
    (μ ν : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) (ρ : ℝ → ℝ) (u : W1p volume Ω 2) :
    IsWeakKPPHSubsolution Ω D μ ν δ ρ u ↔
      ∀ v : W1p volume Ω 2,
        (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          0 ≤ (W1p.value v : EuclideanSpace ℝ (Fin d) → ℝ) x) →
        D * ⟪W1p.gradient u, W1p.gradient v⟫_ℝ ≤
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (μ x * (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) x -
              ν x * ((W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 -
              δ * ρ ((W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) x)) *
              (W1p.value v : EuclideanSpace ℝ (Fin d) → ℝ) x := Iff.rfl

/-- Weak Neumann elliptic supersolution of the stationary KPPH equation in `W^{1,2}(Ω)`:
`∫_Ω (μ u - ν u² - δ ρ(u)) v ≤ D ⟪∇u, ∇v⟫` for every nonnegative `v ∈ W^{1,2}(Ω)`. -/
def IsWeakKPPHSupersolution (Ω : Opens (EuclideanSpace ℝ (Fin d))) (D : ℝ)
    (μ ν : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) (ρ : ℝ → ℝ) (u : W1p volume Ω 2) : Prop :=
  ∀ v : W1p volume Ω 2,
    (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ (W1p.value v : EuclideanSpace ℝ (Fin d) → ℝ) x) →
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (μ x * (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) x -
          ν x * ((W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 -
          δ * ρ ((W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) x)) *
          (W1p.value v : EuclideanSpace ℝ (Fin d) → ℝ) x ≤
      D * ⟪W1p.gradient u, W1p.gradient v⟫_ℝ

theorem isWeakKPPHSupersolution_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (D : ℝ)
    (μ ν : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) (ρ : ℝ → ℝ) (u : W1p volume Ω 2) :
    IsWeakKPPHSupersolution Ω D μ ν δ ρ u ↔
      ∀ v : W1p volume Ω 2,
        (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          0 ≤ (W1p.value v : EuclideanSpace ℝ (Fin d) → ℝ) x) →
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (μ x * (W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) x -
              ν x * ((W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 -
              δ * ρ ((W1p.value u : EuclideanSpace ℝ (Fin d) → ℝ) x)) *
              (W1p.value v : EuclideanSpace ℝ (Fin d) → ℝ) x ≤
          D * ⟪W1p.gradient u, W1p.gradient v⟫_ℝ := Iff.rfl

/-- Every weak stationary KPPH solution is a weak KPPH subsolution. -/
theorem IsWeakStationaryKPPH.isWeakKPPHSubsolution {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {D : ℝ} {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ} {ρ : ℝ → ℝ} {p : W1p volume Ω 2}
    (hp : IsWeakStationaryKPPH Ω D μ ν δ ρ p) : IsWeakKPPHSubsolution Ω D μ ν δ ρ p :=
  fun v _ ↦ (hp v).le

/-- Every weak stationary KPPH solution is a weak KPPH supersolution. -/
theorem IsWeakStationaryKPPH.isWeakKPPHSupersolution {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {D : ℝ} {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ} {ρ : ℝ → ℝ} {p : W1p volume Ω 2}
    (hp : IsWeakStationaryKPPH Ω D μ ν δ ρ p) : IsWeakKPPHSupersolution Ω D μ ν δ ρ p :=
  fun v _ ↦ (hp v).ge

/-- The zero function is a weak stationary KPPH solution for any harvesting function. -/
theorem isWeakStationaryKPPH_zero (Ω : Opens (EuclideanSpace ℝ (Fin d))) (D : ℝ)
    (μ ν : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) {ε : ℝ} {ρ : ℝ → ℝ}
    (hρ : IsHarvestingFunc ε ρ) : IsWeakStationaryKPPH Ω D μ ν δ ρ 0 := by
  intro v
  have hval0 : W1p.value (0 : W1p volume Ω 2) = 0 := by
    rw [← W1p.valueL_apply, map_zero]
  have hgrad0 : W1p.gradient (0 : W1p volume Ω 2) = 0 := by
    rw [← W1p.gradientL_apply, map_zero]
  rw [hgrad0, inner_zero_left, mul_zero]
  symm
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with
    x hx
  rw [hval0, hx, Pi.zero_apply, hρ.2.2.1 0 le_rfl]
  ring

/-- The weak KPPH reaction integrand `(μ u - ν u² - δ ρ(u)) v` is integrable on `Ω` whenever
`μ`, `ν`, and `u` are essentially bounded and `u, v ∈ W^{1,2}(Ω)`. -/
theorem integrable_kpphRhs_mul {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {Mμ nuMax δ ε B : ℝ} {ρ : ℝ → ℝ}
    (hμm : AEStronglyMeasurable μ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hμb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |μ x| ≤ Mμ)
    (hνm : AEStronglyMeasurable ν (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hνb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |ν x| ≤ nuMax)
    (hρ : IsHarvestingFunc ε ρ) {u : W1p volume Ω 2}
    (huB : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |W1p.value u x| ≤ B)
    (v : W1p volume Ω 2) :
    Integrable (fun x ↦
      (μ x * W1p.value u x - ν x * (W1p.value u x) ^ 2 - δ * ρ (W1p.value u x)) *
        W1p.value v x)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  obtain ⟨Lρ, hLρ⟩ := hρ.exists_lipschitzWith hρ.eps_pos.le
  set C : ℝ := max Mμ 0 + max nuMax 0 * max B 0 + |δ| * (Lρ : ℝ)
  have hbase : Integrable (fun x ↦ C * (‖W1p.value u x‖ * ‖W1p.value v x‖))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    ((Lp.memLp (W1p.value u)).norm.integrable_mul (Lp.memLp (W1p.value v)).norm).const_mul C
  refine hbase.mono' ?_ ?_
  · have hu : AEStronglyMeasurable (fun x ↦ W1p.value u x)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := Lp.aestronglyMeasurable _
    have hv : AEStronglyMeasurable (fun x ↦ W1p.value v x)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := Lp.aestronglyMeasurable _
    exact (((hμm.mul hu).sub (hνm.mul (hu.pow 2))).sub
      ((hρ.1.continuous.comp_aestronglyMeasurable hu).const_mul δ)).mul hv
  · filter_upwards [hμb, hνb, huB] with x hμx hνx hux
    have hρx : |ρ (W1p.value u x)| ≤ (Lρ : ℝ) * |W1p.value u x| := by
      have hdist := hLρ.dist_le_mul (W1p.value u x) 0
      simpa [Real.dist_eq, hρ.2.2.1 0 le_rfl] using hdist
    have hMμ : |μ x| ≤ max Mμ 0 := hμx.trans (le_max_left _ _)
    have hnu : |ν x| ≤ max nuMax 0 := hνx.trans (le_max_left _ _)
    have hB : |W1p.value u x| ≤ max B 0 := hux.trans (le_max_left _ _)
    have htri : |μ x * W1p.value u x - ν x * (W1p.value u x) ^ 2 - δ * ρ (W1p.value u x)| ≤
        C * |W1p.value u x| := by
      calc |μ x * W1p.value u x - ν x * (W1p.value u x) ^ 2 - δ * ρ (W1p.value u x)|
          ≤ |μ x * W1p.value u x - ν x * (W1p.value u x) ^ 2| + |δ * ρ (W1p.value u x)| :=
            abs_sub _ _
        _ ≤ |μ x * W1p.value u x| + |ν x * (W1p.value u x) ^ 2| + |δ * ρ (W1p.value u x)| := by
            linarith [abs_sub (μ x * W1p.value u x) (ν x * (W1p.value u x) ^ 2)]
        _ = |μ x| * |W1p.value u x| + |ν x| * |W1p.value u x| * |W1p.value u x| +
              |δ| * |ρ (W1p.value u x)| := by
            rw [abs_mul, abs_mul, abs_pow, sq, abs_mul]; ring
        _ ≤ max Mμ 0 * |W1p.value u x| +
              max nuMax 0 * max B 0 * |W1p.value u x| +
              |δ| * ((Lρ : ℝ) * |W1p.value u x|) := by
            have h1 : |μ x| * |W1p.value u x| ≤ max Mμ 0 * |W1p.value u x| :=
              mul_le_mul_of_nonneg_right hMμ (abs_nonneg _)
            have h2 : |ν x| * |W1p.value u x| ≤ max nuMax 0 * max B 0 :=
              mul_le_mul hnu hB (abs_nonneg _) (le_max_right _ _)
            have h2' : |ν x| * |W1p.value u x| * |W1p.value u x| ≤
                max nuMax 0 * max B 0 * |W1p.value u x| :=
              mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
            have h3 : |δ| * |ρ (W1p.value u x)| ≤ |δ| * ((Lρ : ℝ) * |W1p.value u x|) :=
              mul_le_mul_of_nonneg_left hρx (abs_nonneg _)
            linarith
        _ = C * |W1p.value u x| := by ring
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |μ x * W1p.value u x - ν x * (W1p.value u x) ^ 2 - δ * ρ (W1p.value u x)| *
            |W1p.value v x|
        ≤ C * |W1p.value u x| * |W1p.value v x| :=
          mul_le_mul_of_nonneg_right htri (abs_nonneg _)
      _ = C * (|W1p.value u x| * |W1p.value v x|) := by ring

/-- Lowering the harvesting intensity preserves bounded weak KPPH subsolutions. -/
theorem isWeakKPPHSubsolution_of_le_delta {Ω : Opens (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {Mμ nuMax δ₁ δ₂ ε B : ℝ} {ρ : ℝ → ℝ}
    (hμm : AEStronglyMeasurable μ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hμb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |μ x| ≤ Mμ)
    (hνm : AEStronglyMeasurable ν (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hνb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |ν x| ≤ nuMax)
    (hρ : IsHarvestingFunc ε ρ) (hδ : δ₁ ≤ δ₂) {u : W1p volume Ω 2}
    (huB : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |W1p.value u x| ≤ B)
    (hsub : IsWeakKPPHSubsolution Ω D μ ν δ₂ ρ u) :
    IsWeakKPPHSubsolution Ω D μ ν δ₁ ρ u := by
  intro v hv
  refine (hsub v hv).trans (integral_mono_ae
    (integrable_kpphRhs_mul hμm hμb hνm hνb hρ huB v)
    (integrable_kpphRhs_mul hμm hμb hνm hνb hρ huB v) ?_)
  filter_upwards [hv] with x hvx
  have hρ0 : 0 ≤ ρ (W1p.value u x) := (hρ.mem_Icc_zero_one _).1
  have hρδ : δ₁ * ρ (W1p.value u x) ≤ δ₂ * ρ (W1p.value u x) :=
    mul_le_mul_of_nonneg_right hδ hρ0
  exact mul_le_mul_of_nonneg_right (by linarith) hvx

/-- On a finite-measure domain, a sufficiently large nonnegative constant `M` with `M_μ ≤ ν_min M`
is a weak KPPH supersolution for every `δ ≥ 0`. -/
theorem isWeakKPPHSupersolution_const {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤) {D : ℝ}
    {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {Mμ nuMin δ ε M : ℝ} {ρ : ℝ → ℝ}
    (hμb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |μ x| ≤ Mμ)
    (hνlo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), nuMin ≤ ν x)
    (hδ : 0 ≤ δ) (hρ : IsHarvestingFunc ε ρ)
    (hM0 : 0 ≤ M) (hM : Mμ ≤ nuMin * M) :
    have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      isFiniteMeasure_restrict.mpr hΩfin
    IsWeakKPPHSupersolution Ω D μ ν δ ρ (W1p.const M) := by
  dsimp only
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr hΩfin
  intro v hv
  rw [W1p.gradient_const, inner_zero_left, mul_zero]
  have hconst : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value (W1p.const M : W1p volume Ω 2) x = M := by
    rw [W1p.value_const]; exact Lp.coeFn_const 2 _ M
  refine integral_nonpos_of_ae (E := ℝ) ?_
  filter_upwards [hμb, hνlo, hconst, hv] with x hμx hνx hc hvx
  rw [hc]
  have hμle : μ x ≤ Mμ := (le_abs_self _).trans hμx
  have hρ0 : 0 ≤ ρ M := (hρ.mem_Icc_zero_one M).1
  have hfac : μ x * M - ν x * M ^ 2 - δ * ρ M ≤ 0 := by
    nlinarith [mul_nonneg hδ hρ0]
  exact mul_nonpos_of_nonpos_of_nonneg hfac hvx

/-- Weak comparison principle for the shifted Neumann bilinear form: if
`D ⟪∇z, ∇v⟫ + α ⟪z, v⟫ ≤ 0` for all nonnegative `v ∈ W^{1,2}(Ω)` with `D > 0`, `α > 0`, then
`z ≤ 0` almost everywhere on `Ω`. -/
private lemma ae_le_zero_of_weak_neumann_le_zero {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {D α : ℝ} (hD : 0 < D) (hα : 0 < α) {z : W1p volume Ω 2}
    (hz : ∀ v : W1p volume Ω 2,
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ W1p.value v x) →
      D * ⟪W1p.gradient z, W1p.gradient v⟫_ℝ + α * ⟪W1p.value z, W1p.value v⟫_ℝ ≤ 0) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value z x ≤ 0 := by
  let v := W1p.posPart ENNReal.ofNat_ne_top z
  have hv0 : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ W1p.value v x := by
    rw [W1p.value_posPart]
    filter_upwards [Lp.coeFn_posPart (W1p.value z)] with x hx
    rw [hx]; exact le_max_right _ _
  have hle := hz v hv0
  have hgrad : ⟪W1p.gradient z, W1p.gradient v⟫_ℝ = ‖W1p.gradient v‖ ^ 2 := by
    rw [L2.inner_def, ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq v]
    refine integral_congr_ae ?_
    filter_upwards [W1p.gradient_posPart_ae ENNReal.ofNat_ne_top z] with x hx
    rw [hx]
    by_cases hpos : 0 < W1p.value z x
    · rw [Set.indicator_of_mem (show x ∈ {y | 0 < W1p.value z y} from hpos),
        real_inner_self_eq_norm_sq]
    · rw [Set.indicator_of_notMem (show x ∉ {y | 0 < W1p.value z y} from hpos),
        inner_zero_right, norm_zero, sq, zero_mul]
  have hval : ⟪W1p.value z, W1p.value v⟫_ℝ = ‖W1p.value v‖ ^ 2 := by
    rw [W1p.inner_value_eq_setIntegral, ← W1p.integral_value_sq_eq_norm_value_sq v]
    refine integral_congr_ae ?_
    rw [W1p.value_posPart]
    filter_upwards [Lp.coeFn_posPart (W1p.value z)] with x hx
    rw [hx]
    rcases le_or_gt (W1p.value z x) 0 with h | h
    · rw [max_eq_right h]; ring
    · rw [max_eq_left h.le, sq]
  rw [hgrad, hval] at hle
  have hvzero : W1p.value v = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    nlinarith [sq_nonneg ‖W1p.gradient v‖, sq_nonneg ‖W1p.value v‖]
  filter_upwards [Lp.coeFn_posPart (W1p.value z),
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx h0
  rw [W1p.value_posPart] at hvzero
  rw [hvzero, h0, Pi.zero_apply] at hx
  exact le_of_max_le_left hx.symm.le

/-- Pointwise clamp onto `[0, M]` for constructing globally bounded, Lipschitz Nemytskii maps. -/
def clamp0M (M s : ℝ) : ℝ := max 0 (min s M)

theorem clamp0M_def (M s : ℝ) : clamp0M M s = max 0 (min s M) := rfl

private lemma clamp0M_mem {M : ℝ} (hM : 0 ≤ M) (s : ℝ) :
    0 ≤ clamp0M M s ∧ clamp0M M s ≤ M :=
  ⟨le_max_left _ _, max_le hM (min_le_right _ _)⟩

/-- The clamp `clamp0M M` acts as the identity on `[0, M]`. -/
theorem clamp0M_eq_self {M s : ℝ} (h0 : 0 ≤ s) (hM : s ≤ M) : clamp0M M s = s := by
  rw [clamp0M, min_eq_left hM, max_eq_right h0]

private lemma clamp0M_mono (M : ℝ) : Monotone (clamp0M M) := fun _ _ h ↦
  max_le_max le_rfl (min_le_min h le_rfl)

private lemma abs_clamp0M_sub_le (M s₁ s₂ : ℝ) : |clamp0M M s₁ - clamp0M M s₂| ≤ |s₁ - s₂| := by
  unfold clamp0M
  have h1 : |max (0 : ℝ) (min s₁ M) - max 0 (min s₂ M)| ≤ |min s₁ M - min s₂ M| := by
    rw [abs_le]
    rcases le_total 0 (min s₁ M) with a | a <;> rcases le_total 0 (min s₂ M) with b | b <;>
      simp only [max_eq_right, max_eq_left, a, b] <;>
      constructor <;>
      linarith [le_abs_self (min s₁ M - min s₂ M), neg_le_abs (min s₁ M - min s₂ M)]
  have h2 : |min s₁ M - min s₂ M| ≤ |s₁ - s₂| := by
    rw [abs_le]
    rcases le_total s₁ M with a | a <;> rcases le_total s₂ M with b | b <;>
      simp only [min_eq_left, min_eq_right, a, b] <;>
      constructor <;> linarith [le_abs_self (s₁ - s₂), neg_le_abs (s₁ - s₂)]
  exact h1.trans h2

private lemma continuous_clamp0M (M : ℝ) : Continuous (clamp0M M) :=
  continuous_const.max (continuous_id.min continuous_const)

/-- Clamped shifted reaction function `α s̃ + μ(x) s̃ - ν(x) s̃² - δ ρ(s̃)` with
`s̃ = clamp0M M s`. -/
noncomputable def clampedReact (α M : ℝ) (μ ν : EuclideanSpace ℝ (Fin d) → ℝ)
    (δ : ℝ) (ρ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) : ℝ :=
  let t := clamp0M M s
  α * t + μ x * t - ν x * t ^ 2 - δ * ρ t

theorem clampedReact_def (α M : ℝ) (μ ν : EuclideanSpace ℝ (Fin d) → ℝ)
    (δ : ℝ) (ρ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    clampedReact α M μ ν δ ρ x s =
      let t := clamp0M M s
      α * t + μ x * t - ν x * t ^ 2 - δ * ρ t := rfl

/-- The clamped shifted reaction Nemytskii operator maps `L²(Ω)` into `L²(Ω)` on any
finite-measure domain `Ω`. -/
theorem memLp_clampedReact {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤)
    {α M Mμ nuMax δ ε : ℝ} (hM : 0 ≤ M)
    {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ → ℝ}
    (hμm : AEStronglyMeasurable μ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hμb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |μ x| ≤ Mμ)
    (hνm : AEStronglyMeasurable ν (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hνb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |ν x| ≤ nuMax)
    (hρ : IsHarvestingFunc ε ρ)
    (w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    MemLp (fun x ↦ clampedReact α M μ ν δ ρ x (w x)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr hΩfin
  have ht : AEStronglyMeasurable (fun x ↦ clamp0M M (w x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (continuous_clamp0M M).comp_aestronglyMeasurable (Lp.aestronglyMeasurable w)
  have hmeas : AEStronglyMeasurable (fun x ↦ clampedReact α M μ ν δ ρ x (w x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (((ht.const_mul α).add (hμm.mul ht)).sub (hνm.mul (ht.pow 2))).sub
      ((hρ.1.continuous.comp_aestronglyMeasurable ht).const_mul δ)
  refine MemLp.of_bound hmeas (|α| * M + max Mμ 0 * M + max nuMax 0 * M ^ 2 + |δ|) ?_
  filter_upwards [hμb, hνb] with x hμx hνx
  have htm := clamp0M_mem hM (w x)
  have htabs : |clamp0M M (w x)| ≤ M := by rw [abs_of_nonneg htm.1]; exact htm.2
  have hsq : |clamp0M M (w x)| ^ 2 ≤ M ^ 2 := by nlinarith [htm.1, htm.2, abs_of_nonneg htm.1]
  rw [Real.norm_eq_abs, clampedReact]
  have h1 : |α * clamp0M M (w x)| ≤ |α| * M := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left htabs (abs_nonneg _)
  have h2 : |μ x * clamp0M M (w x)| ≤ max Mμ 0 * M := by
    rw [abs_mul]; exact mul_le_mul (hμx.trans (le_max_left _ _)) htabs (abs_nonneg _)
      (le_max_right _ _)
  have h3 : |ν x * clamp0M M (w x) ^ 2| ≤ max nuMax 0 * M ^ 2 := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul (hνx.trans (le_max_left _ _)) hsq (sq_nonneg _) (le_max_right _ _)
  have h4 : |δ * ρ (clamp0M M (w x))| ≤ |δ| := by
    rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left (hρ.abs_le_one _) (abs_nonneg δ)
  have habs : ∀ a b c e : ℝ, |a + b - c - e| ≤ |a| + |b| + |c| + |e| := fun a b c e ↦ by
    linarith [abs_sub (a + b - c) e, abs_sub (a + b) c, abs_add_le a b]
  linarith [habs (α * clamp0M M (w x)) (μ x * clamp0M M (w x))
    (ν x * clamp0M M (w x) ^ 2) (δ * ρ (clamp0M M (w x)))]

/-- Global `L²(Ω)` Lipschitz estimate for the clamped shifted reaction Nemytskii operator. -/
theorem norm_clampedReactLp_sub_le {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {α M Mμ nuMax δ : ℝ} {Lρ : ℝ≥0} {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ → ℝ}
    (hM : 0 ≤ M) (hμb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |μ x| ≤ Mμ)
    (hνb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |ν x| ≤ nuMax)
    (hLρ : LipschitzWith Lρ ρ)
    {w₁ w₂ f₁ f₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf₁ : f₁ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ clampedReact α M μ ν δ ρ x (w₁ x))
    (hf₂ : f₂ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ clampedReact α M μ ν δ ρ x (w₂ x)) :
    ‖f₁ - f₂‖ ≤ (|α| + max Mμ 0 + 2 * max nuMax 0 * M + |δ| * (Lρ : ℝ)) * ‖w₁ - w₂‖ := by
  set L : ℝ := |α| + max Mμ 0 + 2 * max nuMax 0 * M + |δ| * (Lρ : ℝ)
  have hL0 : 0 ≤ L := by positivity
  have hle : ‖f₁ - f₂‖ ≤ ‖L • (w₁ - w₂)‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hf₁, hf₂, hμb, hνb, Lp.coeFn_sub f₁ f₂, Lp.coeFn_sub w₁ w₂,
      Lp.coeFn_smul L (w₁ - w₂)] with x h1 h2 hμx hνx hsubf hsubw hsmul
    rw [hsubf, Pi.sub_apply, h1, h2, hsmul, Pi.smul_apply, smul_eq_mul, hsubw, Pi.sub_apply]
    set t₁ := clamp0M M (w₁ x)
    set t₂ := clamp0M M (w₂ x)
    have ht₁ := clamp0M_mem hM (w₁ x)
    have ht₂ := clamp0M_mem hM (w₂ x)
    have hdiff : clampedReact α M μ ν δ ρ x (w₁ x) - clampedReact α M μ ν δ ρ x (w₂ x) =
        α * (t₁ - t₂) + μ x * (t₁ - t₂) - ν x * (t₁ + t₂) * (t₁ - t₂) - δ * (ρ t₁ - ρ t₂) := by
      simp only [clampedReact, t₁, t₂]; ring
    have hρlip : |ρ t₁ - ρ t₂| ≤ (Lρ : ℝ) * |t₁ - t₂| := by
      simpa [Real.dist_eq] using hLρ.dist_le_mul t₁ t₂
    have hsum : |t₁ + t₂| ≤ 2 * M := by rw [abs_of_nonneg (by linarith [ht₁.1, ht₂.1])]; linarith
    have habs : ∀ a b c e : ℝ, |a + b - c - e| ≤ |a| + |b| + |c| + |e| := fun a b c e ↦ by
      linarith [abs_sub (a + b - c) e, abs_sub (a + b) c, abs_add_le a b]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hL0, hdiff]
    have hstep1 : |α * (t₁ - t₂) + μ x * (t₁ - t₂) - ν x * (t₁ + t₂) * (t₁ - t₂) -
        δ * (ρ t₁ - ρ t₂)| ≤ L * |t₁ - t₂| := by
      have hA := habs (α * (t₁ - t₂)) (μ x * (t₁ - t₂)) (ν x * (t₁ + t₂) * (t₁ - t₂))
        (δ * (ρ t₁ - ρ t₂))
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul] at hA
      have hc1 : |μ x| * |t₁ - t₂| ≤ max Mμ 0 * |t₁ - t₂| :=
        mul_le_mul_of_nonneg_right (hμx.trans (le_max_left _ _)) (abs_nonneg _)
      have hc2 : |ν x| * |t₁ + t₂| ≤ max nuMax 0 * (2 * M) :=
        mul_le_mul (hνx.trans (le_max_left _ _)) hsum (abs_nonneg _) (le_max_right _ _)
      have hc2' : |ν x| * |t₁ + t₂| * |t₁ - t₂| ≤ 2 * max nuMax 0 * M * |t₁ - t₂| := by
        have := mul_le_mul_of_nonneg_right hc2 (abs_nonneg (t₁ - t₂)); linarith
      have hc3 : |δ| * |ρ t₁ - ρ t₂| ≤ |δ| * ((Lρ : ℝ) * |t₁ - t₂|) :=
        mul_le_mul_of_nonneg_left hρlip (abs_nonneg _)
      linarith
    exact hstep1.trans (mul_le_mul_of_nonneg_left (abs_clamp0M_sub_le M (w₁ x) (w₂ x)) hL0)
  exact hle.trans_eq (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hL0])

private lemma clampedReact_mono {α M Mμ nuMax δ : ℝ} {Lρ : ℝ≥0}
    {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ → ℝ}
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hLρ : LipschitzWith Lρ ρ)
    (hα : max Mμ 0 + 2 * max nuMax 0 * M + δ * (Lρ : ℝ) ≤ α)
    {x : EuclideanSpace ℝ (Fin d)} (hμx : |μ x| ≤ Mμ) (hνx : |ν x| ≤ nuMax)
    {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    clampedReact α M μ ν δ ρ x s₁ ≤ clampedReact α M μ ν δ ρ x s₂ := by
  set t₁ := clamp0M M s₁
  set t₂ := clamp0M M s₂
  have ht : t₁ ≤ t₂ := clamp0M_mono M hs
  have ht₁ := clamp0M_mem hM s₁
  have ht₂ := clamp0M_mem hM s₂
  have hρlip : ρ t₂ - ρ t₁ ≤ (Lρ : ℝ) * (t₂ - t₁) := by
    have h1 : |ρ t₂ - ρ t₁| ≤ (Lρ : ℝ) * |t₂ - t₁| := by
      simpa [Real.dist_eq] using hLρ.dist_le_mul t₂ t₁
    rw [abs_of_nonneg (sub_nonneg.mpr ht)] at h1
    exact (le_abs_self _).trans h1
  have hμlo : -max Mμ 0 ≤ μ x := by linarith [(neg_le_abs (μ x)), le_max_left Mμ 0]
  have hνhi : ν x ≤ max nuMax 0 := (le_abs_self _).trans (hνx.trans (le_max_left _ _))
  have hdiff : clampedReact α M μ ν δ ρ x s₂ - clampedReact α M μ ν δ ρ x s₁ =
      (α + μ x - ν x * (t₁ + t₂)) * (t₂ - t₁) - δ * (ρ t₂ - ρ t₁) := by
    simp only [clampedReact, t₁, t₂]; ring
  have hsum : 0 ≤ t₁ + t₂ ∧ t₁ + t₂ ≤ 2 * M :=
    ⟨by linarith [ht₁.1, ht₂.1], by linarith [ht₁.2, ht₂.2]⟩
  have hνterm : ν x * (t₁ + t₂) ≤ 2 * max nuMax 0 * M := by
    calc ν x * (t₁ + t₂) ≤ max nuMax 0 * (t₁ + t₂) :=
          mul_le_mul_of_nonneg_right hνhi hsum.1
      _ ≤ max nuMax 0 * (2 * M) := mul_le_mul_of_nonneg_left hsum.2 (le_max_right _ _)
      _ = 2 * max nuMax 0 * M := by ring
  have hcoef : δ * (Lρ : ℝ) ≤ α + μ x - ν x * (t₁ + t₂) := by linarith
  have h1 : δ * (ρ t₂ - ρ t₁) ≤ (α + μ x - ν x * (t₁ + t₂)) * (t₂ - t₁) := by
    calc δ * (ρ t₂ - ρ t₁) ≤ δ * ((Lρ : ℝ) * (t₂ - t₁)) :=
          mul_le_mul_of_nonneg_left hρlip hδ
      _ = (δ * (Lρ : ℝ)) * (t₂ - t₁) := by ring
      _ ≤ (α + μ x - ν x * (t₁ + t₂)) * (t₂ - t₁) :=
          mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr ht)
  linarith

/-- Monotone decreasing bounded sequences in `L²(Ω)` on a finite-measure domain converge strongly
in `L²(Ω)` and almost everywhere pointwise. -/
theorem ae_antitone_tendsto_L2 {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤)
    {M : ℝ}
    {u : ℕ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hlo : ∀ n, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ u n x)
    (hhi : ∀ n, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), u n x ≤ M)
    (hanti : ∀ n, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), u (n + 1) x ≤ u n x) :
    ∃ w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      Tendsto u atTop (𝓝 w) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        Tendsto (fun n ↦ u n x) atTop (𝓝 (w x))) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr hΩfin
  let wFun : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ⨅ n, u n x
  have hpt : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      Tendsto (fun n ↦ u n x) atTop (𝓝 (wFun x)) ∧ 0 ≤ wFun x ∧ wFun x ≤ M := by
    filter_upwards [ae_all_iff.mpr hlo, ae_all_iff.mpr hhi, ae_all_iff.mpr hanti] with
      x h0x hMx hax
    have hA : Antitone fun n ↦ u n x := antitone_nat_of_succ_le hax
    have hbdd : BddBelow (Set.range fun n ↦ u n x) := ⟨0, by rintro _ ⟨n, rfl⟩; exact h0x n⟩
    refine ⟨tendsto_atTop_ciInf hA hbdd, le_ciInf h0x, (ciInf_le hbdd 0).trans (hMx 0)⟩
  have hwMeas : AEStronglyMeasurable wFun
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ Lp.aestronglyMeasurable (u n))
      (hpt.mono fun _ h ↦ h.1)
  have hwMem : MemLp wFun 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    MemLp.of_bound hwMeas M (hpt.mono fun x h ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg h.2.1]; exact h.2.2)
  let w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := hwMem.toLp wFun
  have hwAe : w =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] wFun := hwMem.coeFn_toLp
  refine ⟨w, ?_, ?_⟩
  · have hsq : Tendsto (fun n ↦ ‖u n - w‖ ^ 2) atTop (𝓝 0) := by
      have heq : ∀ n, ‖u n - w‖ ^ 2 =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (u n x - wFun x) ^ 2 := fun n ↦ by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (u n) w, hwAe] with x hsub hw'
        simp only [RCLike.inner_apply, conj_trivial, hsub, Pi.sub_apply, hw', sq]
      simp_rw [heq]
      have hlim := MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ M ^ 2)
        (fun n ↦ ((Lp.aestronglyMeasurable (u n)).sub hwMeas).pow 2)
        (integrable_const (M ^ 2))
        (fun n ↦ by
          filter_upwards [hlo n, hhi n, hpt] with x h0x hMx hptx
          simp only [Pi.pow_apply, Pi.sub_apply, Real.norm_eq_abs]
          rw [abs_of_nonneg (sq_nonneg _)]
          nlinarith [hptx.2.1, hptx.2.2])
        (hpt.mono fun x h ↦ by
          simpa using (h.1.sub_const (wFun x)).pow 2)
      simpa using hlim
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsqrt : Tendsto (fun n ↦ Real.sqrt (‖u n - w‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  · filter_upwards [hpt, hwAe] with x hptx hwx
    rw [hwx]
    exact hptx.1

/-- **Monotone iteration existence and maximality for the stationary KPPH equation.**
Given ordered weak sub- and supersolutions `0 ≤ uSub ≤ uSup ≤ M` a.e. in `W^{1,2}(Ω)` on a
finite-measure domain `Ω`, iterating the shifted Neumann resolvent downward from `uSup` produces a
weak stationary solution `p ∈ W^{1,2}(Ω)` satisfying `uSub ≤ p ≤ uSup` a.e. that dominates every
weak KPPH subsolution (in particular every weak stationary solution) `q` with `0 ≤ q ≤ uSup` a.e.
-/
theorem exists_maximal_weakStationaryKPPH_between {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤) {D : ℝ} (hD : 0 < D)
    {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {Mμ nuMax δ ε M : ℝ} {ρ : ℝ → ℝ}
    (hμm : AEStronglyMeasurable μ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hμb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |μ x| ≤ Mμ)
    (hνm : AEStronglyMeasurable ν (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hνb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |ν x| ≤ nuMax)
    (hδ : 0 ≤ δ) (hρ : IsHarvestingFunc ε ρ)
    {uSub uSup : W1p volume Ω 2}
    (hSub : IsWeakKPPHSubsolution Ω D μ ν δ ρ uSub)
    (hSup : IsWeakKPPHSupersolution Ω D μ ν δ ρ uSup)
    (h0 : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ W1p.value uSub x)
    (hSubSup : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value uSub x ≤ W1p.value uSup x)
    (hM : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value uSup x ≤ M) :
    ∃ p : W1p volume Ω 2,
      IsWeakStationaryKPPH Ω D μ ν δ ρ p ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value uSub x ≤ W1p.value p x) ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value p x ≤ W1p.value uSup x) ∧
      (∀ q : W1p volume Ω 2, IsWeakKPPHSubsolution Ω D μ ν δ ρ q →
        (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ W1p.value q x) →
        (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          W1p.value q x ≤ W1p.value uSup x) →
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          W1p.value q x ≤ W1p.value p x) := by
  obtain ⟨Lρ, hLρ⟩ := hρ.exists_lipschitzWith hρ.eps_pos.le
  set M' : ℝ := max M 0
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hM' : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value uSup x ≤ M' := hM.mono fun _ hx ↦ hx.trans (le_max_left _ _)
  set α : ℝ := max Mμ 0 + 2 * max nuMax 0 * M' + δ * (Lρ : ℝ) + 1
  have hαge : max Mμ 0 + 2 * max nuMax 0 * M' + δ * (Lρ : ℝ) ≤ α := by linarith
  have hα : 0 < α := by positivity
  have hlam : 0 < α / D := div_pos hα hD
  let N : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun w ↦ (memLp_clampedReact hΩfin (α := α) (δ := δ) hM'0 hμm hμb hνm hνb hρ w).toLp
      (fun x ↦ clampedReact α M' μ ν δ ρ x (w x))
  have hNae : ∀ w, N w =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ clampedReact α M' μ ν δ ρ x (w x) := fun w ↦ MemLp.coeFn_toLp _
  let T : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) → W1p volume Ω 2 :=
    fun w ↦ neumannResolventW1p Ω hlam (D⁻¹ • N w)
  have hTeq : ∀ (w : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
      (v : W1p volume Ω 2),
      D * ⟪W1p.gradient (T w), W1p.gradient v⟫_ℝ + α * ⟪W1p.value (T w), W1p.value v⟫_ℝ =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          clampedReact α M' μ ν δ ρ x (w x) * W1p.value v x := fun w v ↦ by
    have hnf := neumannForm_neumannResolventW1p Ω hlam (D⁻¹ • N w) v
    rw [neumannForm_apply, real_inner_smul_left] at hnf
    have hmul : D * (⟪W1p.gradient (T w), W1p.gradient v⟫_ℝ +
        (α / D) * ⟪W1p.value (T w), W1p.value v⟫_ℝ) = D * (D⁻¹ * ⟪N w, W1p.value v⟫_ℝ) :=
      congrArg (D * ·) hnf
    have hLHS : D * (⟪W1p.gradient (T w), W1p.gradient v⟫_ℝ +
        (α / D) * ⟪W1p.value (T w), W1p.value v⟫_ℝ) =
        D * ⟪W1p.gradient (T w), W1p.gradient v⟫_ℝ + α * ⟪W1p.value (T w), W1p.value v⟫_ℝ := by
      have hDne := hD.ne'; field_simp [hDne]
    have hRHS : D * (D⁻¹ * ⟪N w, W1p.value v⟫_ℝ) = ⟪N w, W1p.value v⟫_ℝ := by
      rw [← mul_assoc, mul_inv_cancel₀ hD.ne', one_mul]
    rw [hLHS, hRHS] at hmul
    rw [hmul, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hNae w] with x hx
    simp only [RCLike.inner_apply, conj_trivial, hx, mul_comm]
  have hTmono : ∀ {w₁ w₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))},
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), w₁ x ≤ w₂ x) →
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value (T w₁) x ≤ W1p.value (T w₂) x := by
    intro w₁ w₂ hw
    have hNle : 0 ≤ D⁻¹ • (N w₂ - N w₁) := by
      refine smul_nonneg (inv_nonneg.mpr hD.le) ?_
      rw [← Lp.coeFn_nonneg]
      filter_upwards [Lp.coeFn_sub (N w₂) (N w₁), hNae w₁, hNae w₂, hμb, hνb, hw] with
        x hsub h1 h2 hμx hνx hwx
      rw [Pi.zero_apply, hsub, Pi.sub_apply, h1, h2]
      exact sub_nonneg.mpr (clampedReact_mono hM'0 hδ hLρ hαge hμx hνx hwx)
    have hpos := neumannResolventL2_nonneg Ω hlam hNle
    rw [← Lp.coeFn_nonneg, map_smul, map_sub, smul_sub, ← map_smul, ← map_smul,
      neumannResolventL2_apply, neumannResolventL2_apply] at hpos
    filter_upwards [hpos, Lp.coeFn_sub (W1p.value (T w₂)) (W1p.value (T w₁))] with x hx hsub
    rw [Pi.zero_apply, hsub, Pi.sub_apply] at hx
    linarith
  have hSub_le_T : ∀ {q : W1p volume Ω 2}, IsWeakKPPHSubsolution Ω D μ ν δ ρ q →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ W1p.value q x) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value q x ≤ M') →
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value q x ≤ W1p.value (T (W1p.value q)) x := by
    intro q hq hq0 hqM
    have hqB : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        |W1p.value q x| ≤ M' := by
      filter_upwards [hq0, hqM] with x h1 h2; rw [abs_of_nonneg h1]; exact h2
    have hle0 := ae_le_zero_of_weak_neumann_le_zero hD hα (z := q - T (W1p.value q)) fun v hv ↦ by
      have hgrad : ⟪W1p.gradient (q - T (W1p.value q)), W1p.gradient v⟫_ℝ =
          ⟪W1p.gradient q, W1p.gradient v⟫_ℝ - ⟪W1p.gradient (T (W1p.value q)), W1p.gradient v⟫_ℝ :=
        by rw [W1p.gradient_sub, inner_sub_left]
      have hval : ⟪W1p.value (q - T (W1p.value q)), W1p.value v⟫_ℝ =
          ⟪W1p.value q, W1p.value v⟫_ℝ - ⟪W1p.value (T (W1p.value q)), W1p.value v⟫_ℝ := by
        rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply, inner_sub_left]
      have hint1 : Integrable (fun x ↦ α * (W1p.value q x * W1p.value v x))
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
        ((Lp.memLp (W1p.value q)).integrable_mul (Lp.memLp (W1p.value v))).const_mul α
      have hint2 := integrable_kpphRhs_mul (δ := δ) hμm hμb hνm hνb hρ hqB v
      have hsum : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            clampedReact α M' μ ν δ ρ x (W1p.value q x) * W1p.value v x =
          α * ⟪W1p.value q, W1p.value v⟫_ℝ +
            ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              (μ x * W1p.value q x - ν x * (W1p.value q x) ^ 2 -
                δ * ρ (W1p.value q x)) * W1p.value v x := by
        rw [W1p.inner_value_eq_setIntegral, ← integral_const_mul, ← integral_add hint1 hint2]
        refine integral_congr_ae ?_
        filter_upwards [hq0, hqM] with x h1 h2
        simp only [clampedReact, clamp0M_eq_self h1 h2]; ring
      rw [hgrad, hval]
      linarith [hq v hv, hTeq (W1p.value q) v, hsum]
    filter_upwards [hle0, W1p.value_sub_ae q (T (W1p.value q))] with x hx hsub
    rw [hsub, Pi.sub_apply] at hx; linarith
  have hT_le_Sup : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value (T (W1p.value uSup)) x ≤ W1p.value uSup x := by
    have hSup0 : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        0 ≤ W1p.value uSup x := by
      filter_upwards [h0, hSubSup] with x h1 h2; exact h1.trans h2
    have hSupB : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        |W1p.value uSup x| ≤ M' := by
      filter_upwards [hSup0, hM'] with x h1 h2; rw [abs_of_nonneg h1]; exact h2
    have hle0 := ae_le_zero_of_weak_neumann_le_zero hD hα (z := T (W1p.value uSup) - uSup)
      fun v hv ↦ by
        have hgrad : ⟪W1p.gradient (T (W1p.value uSup) - uSup), W1p.gradient v⟫_ℝ =
            ⟪W1p.gradient (T (W1p.value uSup)), W1p.gradient v⟫_ℝ -
              ⟪W1p.gradient uSup, W1p.gradient v⟫_ℝ := by rw [W1p.gradient_sub, inner_sub_left]
        have hval : ⟪W1p.value (T (W1p.value uSup) - uSup), W1p.value v⟫_ℝ =
            ⟪W1p.value (T (W1p.value uSup)), W1p.value v⟫_ℝ -
              ⟪W1p.value uSup, W1p.value v⟫_ℝ := by
          rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply, inner_sub_left]
        have hint1 : Integrable (fun x ↦ α * (W1p.value uSup x * W1p.value v x))
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
          ((Lp.memLp (W1p.value uSup)).integrable_mul (Lp.memLp (W1p.value v))).const_mul α
        have hint2 := integrable_kpphRhs_mul (δ := δ) hμm hμb hνm hνb hρ hSupB v
        have hsum : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
              clampedReact α M' μ ν δ ρ x (W1p.value uSup x) * W1p.value v x =
            α * ⟪W1p.value uSup, W1p.value v⟫_ℝ +
              ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
                (μ x * W1p.value uSup x - ν x * (W1p.value uSup x) ^ 2 -
                  δ * ρ (W1p.value uSup x)) * W1p.value v x := by
          rw [W1p.inner_value_eq_setIntegral, ← integral_const_mul, ← integral_add hint1 hint2]
          refine integral_congr_ae ?_
          filter_upwards [hSup0, hM'] with x h1 h2
          simp only [clampedReact, clamp0M_eq_self h1 h2]; ring
        rw [hgrad, hval]
        linarith [hSup v hv, hTeq (W1p.value uSup) v, hsum]
    filter_upwards [hle0, W1p.value_sub_ae (T (W1p.value uSup)) uSup] with x hx hsub
    rw [hsub, Pi.sub_apply] at hx; linarith
  -- Iterate downward from `uSup`
  let seq : ℕ → W1p volume Ω 2 := Nat.rec uSup fun _ u ↦ T (W1p.value u)
  have hseq_anti : ∀ n, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value (seq (n + 1)) x ≤ W1p.value (seq n) x := by
    intro n
    induction n with
    | zero => exact hT_le_Sup
    | succ n ih => exact hTmono ih
  have hseq_le_Sup : ∀ n, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value (seq n) x ≤ W1p.value uSup x := by
    intro n
    induction n with
    | zero => exact Eventually.of_forall fun _ ↦ le_rfl
    | succ n ih =>
      filter_upwards [hseq_anti n, ih] with x h1 h2; exact h1.trans h2
  have hq_le_seq : ∀ {q : W1p volume Ω 2}, IsWeakKPPHSubsolution Ω D μ ν δ ρ q →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ W1p.value q x) →
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value q x ≤ W1p.value uSup x) →
      ∀ n, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value q x ≤ W1p.value (seq n) x := by
    intro q hq hq0 hqSup n
    have hqM : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value q x ≤ M' := by
      filter_upwards [hqSup, hM'] with x h1 h2; exact h1.trans h2
    induction n with
    | zero => exact hqSup
    | succ n ih =>
      filter_upwards [hSub_le_T hq hq0 hqM, hTmono ih] with x h1 h2; exact h1.trans h2
  have hseq_ge_0 : ∀ n, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ W1p.value (seq n) x := fun n ↦ by
    filter_upwards [h0, hq_le_seq hSub h0 hSubSup n] with x h1 h2; exact h1.trans h2
  have hseq_le_M : ∀ n, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value (seq n) x ≤ M' := fun n ↦ by
    filter_upwards [hseq_le_Sup n, hM'] with x h1 h2; exact h1.trans h2
  obtain ⟨w, hwL2, hwPt⟩ :=
    ae_antitone_tendsto_L2 hΩfin hseq_ge_0 hseq_le_M hseq_anti
  -- Continuity of `N` and `T` yields `seq (n+1) → T w` in `W1p`, so `W1p.value (T w) = w`.
  have hNlim : Tendsto (fun n ↦ N (W1p.value (seq n))) atTop (𝓝 (N w)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hwL2 ⊢
    set L : ℝ := |α| + max Mμ 0 + 2 * max nuMax 0 * M' + |δ| * (Lρ : ℝ)
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_clampedReactLp_sub_le hM'0 hμb hνb hLρ (hNae _) (hNae _))
      (by simpa using hwL2.const_mul L)
  have hTlim : Tendsto (fun n ↦ W1p.value (seq (n + 1))) atTop (𝓝 (W1p.value (T w))) := by
    have hcont : Continuous (fun f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) ↦
        W1p.value (neumannResolventW1p Ω hlam (D⁻¹ • f))) := by
      simp only [← W1p.valueL_apply]
      exact W1p.valueL.continuous.comp ((neumannResolventW1p Ω hlam).continuous.comp
        ((continuous_const (y := D⁻¹)).smul continuous_id))
    exact (hcont.tendsto (N w)).comp hNlim
  have hshift : Tendsto (fun n ↦ W1p.value (seq (n + 1))) atTop (𝓝 w) :=
    hwL2.comp (tendsto_add_atTop_nat 1)
  have hpVal : W1p.value (T w) = w := tendsto_nhds_unique hTlim hshift
  let p : W1p volume Ω 2 := T w
  have hp_ge : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value uSub x ≤ W1p.value p x := by
    filter_upwards [hwPt, ae_all_iff.mpr (hq_le_seq hSub h0 hSubSup)] with x hpt hle
    rw [show W1p.value p = w from hpVal]
    exact ge_of_tendsto hpt (Eventually.of_forall hle)
  have hp_le : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value p x ≤ W1p.value uSup x := by
    filter_upwards [hwPt, ae_all_iff.mpr hseq_le_Sup] with x hpt hle
    rw [show W1p.value p = w from hpVal]
    exact le_of_tendsto hpt (Eventually.of_forall hle)
  have hp0 : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ W1p.value p x := by
    filter_upwards [h0, hp_ge] with x h1 h2; exact h1.trans h2
  have hpM : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), W1p.value p x ≤ M' := by
    filter_upwards [hp_le, hM'] with x h1 h2; exact h1.trans h2
  have hpB : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |W1p.value p x| ≤ M' := by
    filter_upwards [hp0, hpM] with x h1 h2; rw [abs_of_nonneg h1]; exact h2
  refine ⟨p, ?_, hp_ge, hp_le, fun q hq hq0 hqSup ↦ ?_⟩
  · intro v
    have hEq := hTeq w v
    rw [show T w = p from rfl, ← hpVal] at hEq
    have hint1 : Integrable (fun x ↦ α * (W1p.value p x * W1p.value v x))
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      ((Lp.memLp (W1p.value p)).integrable_mul (Lp.memLp (W1p.value v))).const_mul α
    have hint2 := integrable_kpphRhs_mul (δ := δ) hμm hμb hνm hνb hρ hpB v
    have hsum : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          clampedReact α M' μ ν δ ρ x (W1p.value p x) * W1p.value v x =
        α * ⟪W1p.value p, W1p.value v⟫_ℝ +
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (μ x * W1p.value p x - ν x * (W1p.value p x) ^ 2 -
              δ * ρ (W1p.value p x)) * W1p.value v x := by
      rw [W1p.inner_value_eq_setIntegral, ← integral_const_mul, ← integral_add hint1 hint2]
      refine integral_congr_ae ?_
      filter_upwards [hp0, hpM] with x h1 h2
      simp only [clampedReact, clamp0M_eq_self h1 h2]; ring
    linarith
  · filter_upwards [hwPt, ae_all_iff.mpr (hq_le_seq hq hq0 hqSup)] with x hpt hle
    rw [show W1p.value p = w from hpVal]
    exact ge_of_tendsto hpt (Eventually.of_forall hle)

/-- **Universal `L∞` a priori upper bound for bounded weak KPPH subsolutions.**
Every bounded weak KPPH subsolution satisfies `u ≤ max (M_μ / ν_min) 0` almost everywhere on `Ω`.
-/
theorem ae_le_const_of_isWeakKPPHSubsolution {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {D : ℝ} (hD : 0 < D) {μ ν : EuclideanSpace ℝ (Fin d) → ℝ}
    {Mμ nuMin nuMax δ ε B : ℝ} {ρ : ℝ → ℝ}
    (hμm : AEStronglyMeasurable μ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hμb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |μ x| ≤ Mμ)
    (hνm : AEStronglyMeasurable ν (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hνlo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), nuMin ≤ ν x)
    (hνhi : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ν x ≤ nuMax)
    (hnuMin : 0 < nuMin) (hδ : 0 ≤ δ) (hρ : IsHarvestingFunc ε ρ)
    {u : W1p volume Ω 2}
    (huB : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |W1p.value u x| ≤ B)
    (hsub : IsWeakKPPHSubsolution Ω D μ ν δ ρ u) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value u x ≤ max (Mμ / nuMin) 0 := by
  set M₀ : ℝ := max (Mμ / nuMin) 0
  have hM₀0 : 0 ≤ M₀ := le_max_right _ _
  have hMμle : Mμ ≤ nuMin * M₀ := by
    have := le_max_left (Mμ / nuMin) 0
    rwa [div_le_iff₀ hnuMin, mul_comm] at this
  have hνb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |ν x| ≤ nuMax := by
    filter_upwards [hνlo, hνhi] with x h1 h2
    rw [abs_of_nonneg (hnuMin.le.trans h1)]; exact h2
  let v := W1p.posPartAbove ENNReal.ofNat_ne_top hM₀0 u
  have hv0 : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), 0 ≤ W1p.value v x := by
    filter_upwards [W1p.value_posPartAbove_ae ENNReal.ofNat_ne_top hM₀0 u] with x hx
    rw [hx]; exact le_max_right _ _
  have hgrad : ⟪W1p.gradient u, W1p.gradient v⟫_ℝ = ‖W1p.gradient v‖ ^ 2 := by
    rw [L2.inner_def, ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq v]
    refine integral_congr_ae ?_
    filter_upwards [W1p.gradient_posPartAbove_ae ENNReal.ofNat_ne_top hM₀0 u] with x hx
    rw [hx]
    by_cases hgt : M₀ < W1p.value u x
    · rw [Set.indicator_of_mem (show x ∈ {y | M₀ < W1p.value u y} from hgt),
        real_inner_self_eq_norm_sq]
    · rw [Set.indicator_of_notMem (show x ∉ {y | M₀ < W1p.value u y} from hgt),
        inner_zero_right, norm_zero, sq, zero_mul]
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    -((μ x * W1p.value u x - ν x * (W1p.value u x) ^ 2 - δ * ρ (W1p.value u x)) *
      W1p.value v x)
  have hgInt : Integrable g (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (integrable_kpphRhs_mul hμm hμb hνm hνb hρ huB v).neg
  have hgPos : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ g x ∧ (M₀ < W1p.value u x → 0 < g x) := by
    filter_upwards [hμb, hνlo, W1p.value_posPartAbove_ae ENNReal.ofNat_ne_top hM₀0 u] with
      x hμx hνx hvx
    have hμle : μ x ≤ Mμ := (le_abs_self _).trans hμx
    have hρ0 : 0 ≤ ρ (W1p.value u x) := (hρ.mem_Icc_zero_one _).1
    by_cases hgt : M₀ < W1p.value u x
    · have hvpos : 0 < W1p.value v x := by rw [hvx, max_eq_left (sub_nonneg.mpr hgt.le)]; linarith
      have hupos : 0 < W1p.value u x := lt_of_le_of_lt hM₀0 hgt
      have hneg : μ x * W1p.value u x - ν x * (W1p.value u x) ^ 2 - δ * ρ (W1p.value u x) < 0 := by
        have h1 : μ x < ν x * W1p.value u x := by nlinarith
        have h2 : μ x * W1p.value u x < ν x * (W1p.value u x) ^ 2 := by nlinarith
        nlinarith [mul_nonneg hδ hρ0]
      have hgx : 0 < g x := by
        change 0 < -((μ x * W1p.value u x - ν x * (W1p.value u x) ^ 2 -
          δ * ρ (W1p.value u x)) * W1p.value v x)
        nlinarith [mul_neg_of_neg_of_pos hneg hvpos]
      exact ⟨hgx.le, fun _ ↦ hgx⟩
    · have hvzero : W1p.value v x = 0 := by
        rw [hvx, max_eq_right (sub_nonpos.mpr (not_lt.mp hgt))]
      have hgx : g x = 0 := by simp [g, hvzero]
      exact ⟨hgx.ge, fun h ↦ absurd h hgt⟩
  have hint0 : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), g x = 0 := by
    have hle : 0 ≤ D * ‖W1p.gradient v‖ ^ 2 := by positivity
    have hsubv := hsub v hv0
    rw [hgrad] at hsubv
    have hneg : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), g x ≤ 0 := by
      have : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), g x =
          -(∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            (μ x * W1p.value u x - ν x * (W1p.value u x) ^ 2 - δ * ρ (W1p.value u x)) *
              W1p.value v x) := integral_neg _
      linarith
    exact le_antisymm hneg (integral_nonneg_of_ae (hgPos.mono fun _ h ↦ h.1))
  have hgZero := (integral_eq_zero_iff_of_nonneg_ae (hgPos.mono fun _ h ↦ h.1) hgInt).mp hint0
  filter_upwards [hgPos, hgZero] with x hpx hz
  by_contra hgt
  have h1 : 0 < g x := hpx.2 (not_le.mp hgt)
  rw [hz] at h1
  exact lt_irrefl 0 h1

/-- Universal `L∞` a priori upper bound for bounded weak stationary KPPH solutions. -/
theorem ae_le_const_of_isWeakStationaryKPPH {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {D : ℝ} (hD : 0 < D) {μ ν : EuclideanSpace ℝ (Fin d) → ℝ}
    {Mμ nuMin nuMax δ ε B : ℝ} {ρ : ℝ → ℝ}
    (hμm : AEStronglyMeasurable μ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hμb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |μ x| ≤ Mμ)
    (hνm : AEStronglyMeasurable ν (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hνlo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), nuMin ≤ ν x)
    (hνhi : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ν x ≤ nuMax)
    (hnuMin : 0 < nuMin) (hδ : 0 ≤ δ) (hρ : IsHarvestingFunc ε ρ)
    {p : W1p volume Ω 2}
    (hpB : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |W1p.value p x| ≤ B)
    (hp : IsWeakStationaryKPPH Ω D μ ν δ ρ p) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value p x ≤ max (Mμ / nuMin) 0 :=
  ae_le_const_of_isWeakKPPHSubsolution hD hμm hμb hνm hνlo hνhi hnuMin hδ hρ hpB
    hp.isWeakKPPHSubsolution

/-- **Existence and uniqueness of the maximal nonnegative bounded weak stationary KPPH solution.**
For every `δ ≥ 0`, there exists a unique `p_δ ∈ W^{1,2}(Ω)` solving `IsWeakStationaryKPPH` with
`0 ≤ p_δ ≤ max (M_μ / ν_min) 0` a.e. that dominates every bounded nonnegative weak KPPH subsolution
(and hence every bounded nonnegative weak stationary solution). -/
theorem exists_unique_maximal_weakStationaryKPPH {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤) {D : ℝ} (hD : 0 < D)
    {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {Mμ nuMin nuMax δ ε : ℝ} {ρ : ℝ → ℝ}
    (hμm : AEStronglyMeasurable μ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hμb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |μ x| ≤ Mμ)
    (hνm : AEStronglyMeasurable ν (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hνlo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), nuMin ≤ ν x)
    (hνhi : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ν x ≤ nuMax)
    (hnuMin : 0 < nuMin) (hδ : 0 ≤ δ) (hρ : IsHarvestingFunc ε ρ) :
    ∃! p : W1p volume Ω 2,
      IsWeakStationaryKPPH Ω D μ ν δ ρ p ∧
      (∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        0 ≤ W1p.value p x ∧ W1p.value p x ≤ max (Mμ / nuMin) 0) ∧
      (∀ q : W1p volume Ω 2, IsWeakKPPHSubsolution Ω D μ ν δ ρ q →
        (∃ M, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          0 ≤ W1p.value q x ∧ W1p.value q x ≤ M) →
        ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
          W1p.value q x ≤ W1p.value p x) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr hΩfin
  set M₀ : ℝ := max (Mμ / nuMin) 0
  have hM₀0 : 0 ≤ M₀ := le_max_right _ _
  have hMμle : Mμ ≤ nuMin * M₀ := by
    have := le_max_left (Mμ / nuMin) 0
    rwa [div_le_iff₀ hnuMin, mul_comm] at this
  have hνb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |ν x| ≤ nuMax := by
    filter_upwards [hνlo, hνhi] with x h1 h2
    rw [abs_of_nonneg (hnuMin.le.trans h1)]; exact h2
  have h0ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value (0 : W1p volume Ω 2) x = 0 := by
    have hval0 : W1p.value (0 : W1p volume Ω 2) = 0 := by
      rw [← W1p.valueL_apply, map_zero]
    rw [hval0]
    exact Lp.coeFn_zero ℝ 2 _
  have hcae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value (W1p.const M₀ : W1p volume Ω 2) x = M₀ := by
    rw [W1p.value_const]; exact Lp.coeFn_const 2 _ M₀
  have hSup : IsWeakKPPHSupersolution Ω D μ ν δ ρ (W1p.const M₀) :=
    isWeakKPPHSupersolution_const hΩfin hμb hνlo hδ hρ hM₀0 hMμle
  obtain ⟨p, hpSol, hpGe, hpLe, hpMax⟩ := exists_maximal_weakStationaryKPPH_between
    hΩfin hD hμm hμb hνm hνb hδ hρ
    (isWeakStationaryKPPH_zero Ω D μ ν δ hρ).isWeakKPPHSubsolution hSup
    (h0ae.mono fun _ hx ↦ by rw [hx])
    (by filter_upwards [h0ae, hcae] with x h1 h2; rw [h1, h2]; exact hM₀0)
    (hcae.mono fun _ hx ↦ hx.le)
  have hpBnd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ W1p.value p x ∧ W1p.value p x ≤ M₀ := by
    filter_upwards [h0ae, hcae, hpGe, hpLe] with x h0x hcx h1 h2
    exact ⟨by rwa [h0x] at h1, by rwa [hcx] at h2⟩
  refine ⟨p, ⟨hpSol, hpBnd, fun q hq ⟨Mq, hqB⟩ ↦ ?_⟩, fun p' ⟨hp'Sol, hp'Bnd, hp'Max⟩ ↦ ?_⟩
  · have hqAbs : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        |W1p.value q x| ≤ Mq :=
      hqB.mono fun _ hx ↦ by rw [abs_of_nonneg hx.1]; exact hx.2
    have hqM₀ := ae_le_const_of_isWeakKPPHSubsolution hD hμm hμb hνm hνlo hνhi hnuMin hδ hρ
      hqAbs hq
    exact hpMax q hq (hqB.mono fun _ h ↦ h.1)
      (by filter_upwards [hqM₀, hcae] with x h1 h2; rwa [h2])
  · have h1 := hpMax p' hp'Sol.isWeakKPPHSubsolution (hp'Bnd.mono fun _ h ↦ h.1)
      (by filter_upwards [hp'Bnd, hcae] with x h1 h2; rw [h2]; exact h1.2)
    have h2 := hp'Max p hpSol.isWeakKPPHSubsolution ⟨M₀, hpBnd⟩
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [h1, h2] with x hx1 hx2; exact le_antisymm hx1 hx2

/-- **Antitonicity of maximal stationary solutions in harvesting intensity `δ`.**
If `0 ≤ δ₁ ≤ δ₂`, `p₁` dominates all bounded nonnegative subsolutions at `δ₁`, and `p₂` is a
bounded nonnegative weak stationary solution at `δ₂`, then `p₂ ≤ p₁` a.e. on `Ω`. In particular,
every nonnegative bounded stationary solution at `δ ≥ 0` satisfies `0 ≤ p_δ ≤ p₀` a.e. -/
theorem maximalStationaryKPPH_antitone {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {D : ℝ} {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {Mμ nuMax δ₁ δ₂ ε M : ℝ} {ρ : ℝ → ℝ}
    (hμm : AEStronglyMeasurable μ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hμb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |μ x| ≤ Mμ)
    (hνm : AEStronglyMeasurable ν (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hνb : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), |ν x| ≤ nuMax)
    (hρ : IsHarvestingFunc ε ρ) (hδ : δ₁ ≤ δ₂)
    {p₁ p₂ : W1p volume Ω 2}
    (hp₁Max : ∀ q : W1p volume Ω 2, IsWeakKPPHSubsolution Ω D μ ν δ₁ ρ q →
      (∃ Mq, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        0 ≤ W1p.value q x ∧ W1p.value q x ≤ Mq) →
      ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
        W1p.value q x ≤ W1p.value p₁ x)
    (hp₂Bnd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      0 ≤ W1p.value p₂ x ∧ W1p.value p₂ x ≤ M)
    (hp₂Sol : IsWeakStationaryKPPH Ω D μ ν δ₂ ρ p₂) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value p₂ x ≤ W1p.value p₁ x := by
  have hp₂Abs : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      |W1p.value p₂ x| ≤ M :=
    hp₂Bnd.mono fun _ h ↦ by rw [abs_of_nonneg h.1]; exact h.2
  have hsub1 : IsWeakKPPHSubsolution Ω D μ ν δ₁ ρ p₂ :=
    isWeakKPPHSubsolution_of_le_delta hμm hμb hνm hνb hρ hδ hp₂Abs
      hp₂Sol.isWeakKPPHSubsolution
  exact hp₁Max p₂ hsub1 ⟨M, hp₂Bnd⟩

end MonotoneIteration

end Papers.arxiv_2007_11785
