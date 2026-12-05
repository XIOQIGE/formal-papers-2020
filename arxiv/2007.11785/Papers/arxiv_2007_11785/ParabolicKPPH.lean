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

public import PaperLib.Analysis.PDE.NeumannEvolution.Semilinear
public import Papers.arxiv_2007_11785.SteadyStates

import PaperLib.Analysis.PDE.NeumannEvolution.Compactness
import PaperLib.Analysis.PrimitiveEquations.IntegralGronwall
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# KPPH Parabolic Evolution, Comparison, and Global Well-Posedness

Parabolic well-posedness, comparison, and time-monotonicity for the harvested
Kolmogorov–Petrovsky–Piskunov (KPPH) equation with homogeneous Neumann boundary conditions on a
domain `Ω ⊂ ℝᵈ` in `W^{1,2}(Ω)`:

1. Weak parabolic KPPH solutions on `[0, T]` (`IsWeakParabolicKPPH`) and `[0, ∞)`
   (`IsGlobalWeakParabolicKPPH`), equivalence with rescaled linear Neumann parabolic problems,
   horizon monotonicity, time-shift invariance, and constant solutions from stationary states.
2. Stampacchia–Grönwall parabolic comparison principle (`parabolic_comparison_kpph`), uniqueness of
   bounded weak solutions (`eqOn_and_ae_eq_of_isWeakParabolicKPPH`), global existence and
   uniqueness on smooth bounded domains (`existsUnique_global_weakParabolicKPPH`), and
   time-monotonicity and sandwiching from `p₀` (`weakParabolicKPPH_antitone_from_p0`).

## Source correspondence

Formalizes the parabolic evolution framework and asymptotic monotonicity component of
eq. (2.1) and Theorem 2.1 in `arXiv:2007.11785v1`
(`KPP_optimal_control_arXiv.tex`):

- Weak parabolic KPPH evolution: `IsWeakParabolicKPPH`, `IsGlobalWeakParabolicKPPH`,
  `isWeakParabolicKPPH_iff_exists_linear`, `isWeakParabolicKPPH_weak_eq`,
  `isWeakParabolicKPPH_const_of_stationary`.
- Comparison, global well-posedness, and monotonicity from `p₀`: `parabolic_comparison_kpph`,
  `eqOn_and_ae_eq_of_isWeakParabolicKPPH`, `existsUnique_global_weakParabolicKPPH`,
  `weakParabolicKPPH_antitone_from_p0`.

-/

@[expose] public section

namespace Papers.arxiv_2007_11785

open MeasureTheory Set Filter TopologicalSpace TauCeti TauCeti.PDE
open scoped InnerProductSpace NNReal ENNReal Topology

/-! ### Weak parabolic KPPH solutions and structural properties -/

section WeakParabolic

variable {d : ℕ}

private lemma isFiniteMeasure_Ioo_local (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma integrable_sq_of_lp {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    Integrable (fun x ↦ (u x) ^ 2) (volume.restrict ↑Ω) :=
  ((Lp.memLp u).integrable_mul (Lp.memLp u)).congr (Eventually.of_forall fun _ ↦ (sq _).symm)

private lemma semilinear_mono_horizon {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {κ T₁ T₂ : ℝ} {g : EuclideanSpace ℝ (Fin d) × ℝ → ℝ → ℝ}
    {y₀ : W1p volume Ω 2} {y : ℝ → W1p volume Ω 2}
    {y' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hT : T₁ ≤ T₂) (hsol : IsSemilinearNeumannParabolicSolution Ω T₂ κ y₀ g y y') :
    IsSemilinearNeumannParabolicSolution Ω T₁ κ y₀ g y y' := by
  rcases isSemilinearNeumannParabolicSolution_iff.mp hsol with ⟨hc, h0, hm, hftc, hpde⟩
  exact isSemilinearNeumannParabolicSolution_iff.mpr
    ⟨hc.mono (Icc_subset_Icc_right hT), h0,
      hm.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right hT) le_rfl),
      fun t ht ↦ hftc t ⟨ht.1, ht.2.trans hT⟩,
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hT) hpde⟩

/-- Weak parabolic KPPH solution on `[0, T]` with diffusivity parameter `κ = D⁻¹` and rescaled
reaction `D⁻¹ (μ y - ν y² - δ ρ(y))` in `H¹(0, T; L²(Ω)) ∩ C⁰([0, T]; W^{1,2}(Ω))`. -/
def IsWeakParabolicKPPH (Ω : Opens (EuclideanSpace ℝ (Fin d))) (D : ℝ)
    (μ ν : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) (ρ : ℝ → ℝ) (T : ℝ)
    (y₀ : W1p volume Ω 2) (y : ℝ → W1p volume Ω 2)
    (y' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : Prop :=
  IsSemilinearNeumannParabolicSolution Ω T D⁻¹ y₀
    (fun z s ↦ D⁻¹ * (μ z.1 * s - ν z.1 * s ^ 2 - δ * ρ s)) y y'

theorem isWeakParabolicKPPH_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (D : ℝ)
    (μ ν : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) (ρ : ℝ → ℝ) (T : ℝ)
    (y₀ : W1p volume Ω 2) (y : ℝ → W1p volume Ω 2)
    (y' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    IsWeakParabolicKPPH Ω D μ ν δ ρ T y₀ y y' ↔
      IsSemilinearNeumannParabolicSolution Ω T D⁻¹ y₀
        (fun z s ↦ D⁻¹ * (μ z.1 * s - ν z.1 * s ^ 2 - δ * ρ s)) y y' := Iff.rfl

/-- Global weak parabolic KPPH solution on `[0, ∞)`: `(y, y')` solves `IsWeakParabolicKPPH` on
`[0, T]` for every `T > 0`. -/
def IsGlobalWeakParabolicKPPH (Ω : Opens (EuclideanSpace ℝ (Fin d))) (D : ℝ)
    (μ ν : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) (ρ : ℝ → ℝ)
    (y₀ : W1p volume Ω 2) (y : ℝ → W1p volume Ω 2)
    (y' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : Prop :=
  ∀ T : ℝ, 0 < T → IsWeakParabolicKPPH Ω D μ ν δ ρ T y₀ y y'

theorem isGlobalWeakParabolicKPPH_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (D : ℝ)
    (μ ν : EuclideanSpace ℝ (Fin d) → ℝ) (δ : ℝ) (ρ : ℝ → ℝ)
    (y₀ : W1p volume Ω 2) (y : ℝ → W1p volume Ω 2)
    (y' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    IsGlobalWeakParabolicKPPH Ω D μ ν δ ρ y₀ y y' ↔
      ∀ T : ℝ, 0 < T → IsWeakParabolicKPPH Ω D μ ν δ ρ T y₀ y y' := Iff.rfl

variable {Ω : Opens (EuclideanSpace ℝ (Fin d))} {D : ℝ}
  {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {δ : ℝ} {ρ : ℝ → ℝ}
  {y₀ : W1p volume Ω 2} {y : ℝ → W1p volume Ω 2}
  {y' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}

/-- Equivalence between `IsWeakParabolicKPPH` and a rescaled linear Neumann parabolic solution
whose forcing `h` equals `D⁻¹ (μ y - ν y² - δ ρ(y))` a.e. on `(0, T)`. -/
theorem isWeakParabolicKPPH_iff_exists_linear {T : ℝ} :
    IsWeakParabolicKPPH Ω D μ ν δ ρ T y₀ y y' ↔
      ∃ h : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
        IsLinearNeumannParabolicSolution Ω T D⁻¹ y₀ h y y' ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 T), (h t : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict ↑Ω]
          fun x ↦ D⁻¹ * (μ x * (W1p.value (y t) : _ → ℝ) x -
            ν x * ((W1p.value (y t) : _ → ℝ) x) ^ 2 - δ * ρ ((W1p.value (y t) : _ → ℝ) x)) := by
  classical
  refine ⟨fun hsol ↦ ?_,
    fun ⟨h, hlin, hhae⟩ ↦ isSemilinearNeumannParabolicSolution_of_linear hlin hhae⟩
  rcases isSemilinearNeumannParabolicSolution_iff.mp hsol with ⟨hc, h0, hm, hftc, hpde⟩
  let rFun (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
    D⁻¹ * (μ x * (W1p.value (y t) : _ → ℝ) x -
      ν x * ((W1p.value (y t) : _ → ℝ) x) ^ 2 - δ * ρ ((W1p.value (y t) : _ → ℝ) x))
  let h (t : ℝ) : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    if hmt : MemLp (rFun t) 2 (volume.restrict ↑Ω) then hmt.toLp (rFun t) else 0
  have hhae : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      (h t : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict ↑Ω] rFun t := by
    filter_upwards [hpde] with t ht
    dsimp only [h]; split_ifs with hmt
    · exact MemLp.coeFn_toLp hmt
    · exact (hmt ht.1).elim
  refine ⟨h, isLinearNeumannParabolicSolution_iff.mpr ⟨hc, h0, hm, hftc, ?_⟩, hhae⟩
  filter_upwards [hpde, hhae] with t ht hht v
  refine (ht.2 v).trans ?_; rw [L2.inner_def]
  refine integral_congr_ae (hht.mono fun x hx ↦ ?_)
  change rFun t x * (W1p.value v : _ → ℝ) x = ⟪(h t : _ → ℝ) x, (W1p.value v : _ → ℝ) x⟫_ℝ
  rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Unrescaled weak parabolic KPPH identity for `D ≠ 0`: for a.e. `t ∈ (0, T)` and all
`v ∈ W^{1,2}(Ω)`, `⟪y'(t), v⟫ + D ⟪∇y(t), ∇v⟫ = ∫_Ω (μ y(t) - ν y(t)² - δ ρ(y(t))) v dx`. -/
theorem isWeakParabolicKPPH_weak_eq (hD : D ≠ 0) {T : ℝ}
    (hsol : IsWeakParabolicKPPH Ω D μ ν δ ρ T y₀ y y') :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ v : W1p volume Ω 2,
      ⟪y' t, W1p.value v⟫_ℝ + D * ⟪W1p.gradient (y t), W1p.gradient v⟫_ℝ =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (μ x * (W1p.value (y t) : _ → ℝ) x - ν x * ((W1p.value (y t) : _ → ℝ) x) ^ 2 -
            δ * ρ ((W1p.value (y t) : _ → ℝ) x)) * (W1p.value v : _ → ℝ) x := by
  filter_upwards [(isSemilinearNeumannParabolicSolution_iff.mp hsol).2.2.2.2] with t ht v
  have h1 := congrArg (D * ·) (ht.2 v)
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hD, one_mul, ← integral_const_mul] at h1
  exact h1.trans (integral_congr_ae (Eventually.of_forall fun _ ↦ by field_simp [hD]))

/-- Restricting a weak parabolic KPPH solution from `[0, T₂]` to any smaller horizon `[0, T₁]`. -/
theorem IsWeakParabolicKPPH.mono_horizon {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂)
    (hsol : IsWeakParabolicKPPH Ω D μ ν δ ρ T₂ y₀ y y') :
    IsWeakParabolicKPPH Ω D μ ν δ ρ T₁ y₀ y y' := semilinear_mono_horizon hT hsol

/-- Time-shift invariance of autonomous weak parabolic KPPH solutions on `[0, T + h]`. -/
theorem IsWeakParabolicKPPH.shift {T h : ℝ} (hT : 0 ≤ T) (hh : 0 ≤ h)
    (hsol : IsWeakParabolicKPPH Ω D μ ν δ ρ (T + h) y₀ y y') :
    IsWeakParabolicKPPH Ω D μ ν δ ρ T (y h) (fun t ↦ y (t + h)) (fun t ↦ y' (t + h)) := by
  have := isFiniteMeasure_Ioo_local 0 (T + h)
  rcases isSemilinearNeumannParabolicSolution_iff.mp hsol with ⟨hc, _, hmem, hftc, hpde⟩
  have hmp : MeasurePreserving (fun s : ℝ ↦ s + h) (volume.restrict (Ioo 0 T))
      (volume.restrict (Ioo h (T + h))) := by
    have hpre : (fun s : ℝ ↦ s + h) ⁻¹' Ioo h (T + h) = Ioo 0 T := by
      ext s; simp only [mem_preimage, mem_Ioo]
      constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
    rw [← hpre]; exact (measurePreserving_add_right volume h).restrict_preimage measurableSet_Ioo
  have hsub : Ioo h (T + h) ⊆ Ioo 0 (T + h) := fun _ hs ↦ ⟨lt_of_le_of_lt hh hs.1, hs.2⟩
  refine isSemilinearNeumannParabolicSolution_iff.mpr ⟨?_, by simp, ?_, ?_, ?_⟩
  · exact hc.comp (continuous_id.add continuous_const).continuousOn
      fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · exact (hmem.mono_measure (Measure.restrict_mono hsub le_rfl)).comp_measurePreserving hmp
  · intro t ht
    have hy'Int : IntegrableOn y' (Ioo 0 (T + h)) volume := hmem.integrable one_le_two
    have hi0h : IntervalIntegrable y' volume 0 h :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hh).mpr
        (hy'Int.mono_set (Ioo_subset_Ioo_right (by linarith)))
    have hiht : IntervalIntegrable y' volume h (t + h) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith [ht.1])).mpr
        (hy'Int.mono_set fun _ hs ↦
          ⟨lt_of_le_of_lt hh hs.1, lt_of_lt_of_le hs.2 (by linarith [ht.2])⟩)
    rw [hftc (t + h) ⟨by linarith [ht.1], by linarith [ht.2]⟩, hftc h ⟨hh, by linarith⟩,
      add_assoc, intervalIntegral.integral_comp_add_right (f := y') (a := 0) (b := t) (d := h),
      zero_add, intervalIntegral.integral_add_adjacent_intervals hi0h hiht]
  · exact hmp.quasiMeasurePreserving.ae (ae_restrict_of_ae_restrict_of_subset hsub hpde)

/-- Every bounded nonnegative weak stationary KPPH solution `p` defines a constant weak parabolic
KPPH solution `(fun _ ↦ p, fun _ ↦ 0)` on `[0, T]`. -/
theorem isWeakParabolicKPPH_const_of_stationary
    (hΩfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤) (hD : 0 < D) {Mμ nuMax ε M : ℝ}
    (hμm : AEStronglyMeasurable μ (volume.restrict ↑Ω)) (hμb : ∀ᵐ x ∂volume.restrict ↑Ω, |μ x| ≤ Mμ)
    (hνm : AEStronglyMeasurable ν (volume.restrict ↑Ω))
    (hνb : ∀ᵐ x ∂volume.restrict ↑Ω, |ν x| ≤ nuMax) (hρ : IsHarvestingFunc ε ρ) {p : W1p volume Ω 2}
    (hpBnd : ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ W1p.value p x ∧ W1p.value p x ≤ M)
    (hpSol : IsWeakStationaryKPPH Ω D μ ν δ ρ p) (T : ℝ) :
    IsWeakParabolicKPPH Ω D μ ν δ ρ T p (fun _ ↦ p) (fun _ ↦ 0) := by
  have := isFiniteMeasure_Ioo_local 0 T
  have hmem : MemLp (fun x ↦ D⁻¹ * (μ x * (W1p.value p : _ → ℝ) x -
        ν x * ((W1p.value p : _ → ℝ) x) ^ 2 - δ * ρ ((W1p.value p : _ → ℝ) x))) 2
      (volume.restrict ↑Ω) :=
    ((memLp_clampedReact hΩfin (α := 0) (M := max M 0) (δ := δ) (le_max_right _ _) hμm hμb hνm hνb
      hρ (W1p.value p)).const_mul D⁻¹).ae_eq <| hpBnd.mono fun _ hx ↦ by
      simp only [clampedReact_def, clamp0M_eq_self hx.1 (hx.2.trans (le_max_left _ _)),
        zero_mul, zero_add]
  refine isSemilinearNeumannParabolicSolution_iff.mpr
    ⟨continuousOn_const, rfl, MemLp.zero, fun _ _ ↦ by simp, Eventually.of_forall fun _ ↦
      ⟨hmem, fun v ↦ ?_⟩⟩
  rw [inner_zero_left, mul_zero, zero_add]
  have h1 := congrArg (D⁻¹ * ·) (hpSol v)
  rw [← mul_assoc, inv_mul_cancel₀ hD.ne', one_mul, ← integral_const_mul] at h1
  exact h1.trans (integral_congr_ae (Eventually.of_forall fun _ ↦ by ring))

/-- A global weak parabolic KPPH solution satisfies `y 0 = y₀`. -/
theorem IsGlobalWeakParabolicKPPH.eval_zero
    (hsol : IsGlobalWeakParabolicKPPH Ω D μ ν δ ρ y₀ y y') : y 0 = y₀ :=
  (isSemilinearNeumannParabolicSolution_iff.mp (hsol 1 one_pos)).2.1

/-- A global weak parabolic KPPH solution is continuous from `[0, ∞)` into `W^{1,2}(Ω)`. -/
theorem IsGlobalWeakParabolicKPPH.continuousOn_Ici
    (hsol : IsGlobalWeakParabolicKPPH Ω D μ ν δ ρ y₀ y y') : ContinuousOn y (Ici 0) := fun t ht ↦ by
  have hc :=
    (isSemilinearNeumannParabolicSolution_iff.mp (hsol (t + 1) (by linarith [mem_Ici.mp ht]))).1
  refine (hc t ⟨mem_Ici.mp ht, by linarith⟩).mono_of_mem_nhdsWithin (mem_nhdsWithin.mpr ?_)
  exact ⟨Iio (t + 1), isOpen_Iio, mem_Iio.mpr (lt_add_one t), fun _ ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩⟩

end WeakParabolic

/-! ### Parabolic comparison, uniqueness, global existence, and monotonicity from `p₀` -/

section ComparisonAndGlobalWellPosedness

variable {d : ℕ}

private lemma abs_clamp0M_sub_le_local (M s₁ s₂ : ℝ) :
    |clamp0M M s₁ - clamp0M M s₂| ≤ |s₁ - s₂| := by
  simp only [clamp0M_def]
  have h1 : |max (0 : ℝ) (min s₁ M) - max 0 (min s₂ M)| ≤ |min s₁ M - min s₂ M| := by
    rw [abs_le]
    rcases le_total 0 (min s₁ M) with a | a <;> rcases le_total 0 (min s₂ M) with b | b <;>
      simp only [max_eq_right, max_eq_left, a, b] <;> constructor <;>
      linarith [le_abs_self (min s₁ M - min s₂ M), neg_le_abs (min s₁ M - min s₂ M)]
  have h2 : |min s₁ M - min s₂ M| ≤ |s₁ - s₂| := by
    rw [abs_le]
    rcases le_total s₁ M with a | a <;> rcases le_total s₂ M with b | b <;>
      simp only [min_eq_left, min_eq_right, a, b] <;> constructor <;>
      linarith [le_abs_self (s₁ - s₂), neg_le_abs (s₁ - s₂)]
  exact h1.trans h2

private lemma kpph_react_sub_posPart_le {D Mμ nuMax δ₁ δ₂ M Lρ μx νx a b : ℝ} {ρ : ℝ → ℝ}
    (hD : 0 < D) (hμx : |μx| ≤ Mμ) (hνx : |νx| ≤ nuMax) (hδ : δ₂ ≤ δ₁)
    (hρnn : 0 ≤ ρ a) (hρlip : |ρ a - ρ b| ≤ Lρ * |a - b|) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    (D⁻¹ * (μx * a - νx * a ^ 2 - δ₁ * ρ a) - D⁻¹ * (μx * b - νx * b ^ 2 - δ₂ * ρ b)) *
      max (a - b) 0 ≤
      (D⁻¹ * (max Mμ 0 + 2 * max nuMax 0 * max M 0 + |δ₂| * Lρ)) * (max (a - b) 0) ^ 2 := by
  rcases le_or_gt a b with hle | hgt
  · rw [max_eq_right (sub_nonpos.mpr hle)]; simp
  · have hpos : 0 < a - b := sub_pos.mpr hgt
    rw [abs_of_pos hpos] at hρlip; rw [max_eq_left hpos.le]
    have hδle : -(δ₁ * ρ a) ≤ -(δ₂ * ρ a) := by linarith [mul_le_mul_of_nonneg_right hδ hρnn]
    have hsum : |a + b| ≤ 2 * max M 0 :=
      (abs_add_le a b).trans (by linarith [ha.trans (le_max_left M 0), hb.trans (le_max_left M 0)])
    have h1 : μx * (a - b) ≤ max Mμ 0 * (a - b) :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hμx.trans (le_max_left _ _))) hpos.le
    have h2 : -(νx * (a + b) * (a - b)) ≤ 2 * max nuMax 0 * max M 0 * (a - b) := by
      have hνab : -(νx * (a + b)) ≤ 2 * max nuMax 0 * max M 0 := (neg_le_abs _).trans <| by
        rw [abs_mul]; exact (mul_le_mul (hνx.trans (le_max_left _ _)) hsum (abs_nonneg _)
          (le_max_right _ _)).trans_eq (by ring)
      linarith [mul_le_mul_of_nonneg_right hνab hpos.le]
    have h3 : -(δ₂ * (ρ a - ρ b)) ≤ |δ₂| * Lρ * (a - b) := by
      have h := (neg_le_abs (δ₂ * (ρ a - ρ b))).trans (by rw [abs_mul])
      linarith [mul_le_mul_of_nonneg_left hρlip (abs_nonneg δ₂)]
    have hpt : D⁻¹ * (μx * a - νx * a ^ 2 - δ₁ * ρ a) -
        D⁻¹ * (μx * b - νx * b ^ 2 - δ₂ * ρ b) ≤
        D⁻¹ * (max Mμ 0 + 2 * max nuMax 0 * max M 0 + |δ₂| * Lρ) * (a - b) := by
      rw [← mul_sub, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hD).le
    calc _ ≤ (D⁻¹ * (max Mμ 0 + 2 * max nuMax 0 * max M 0 + |δ₂| * Lρ) * (a - b)) * (a - b) :=
          mul_le_mul_of_nonneg_right hpt hpos.le
      _ = _ := by ring

private lemma lipschitzWith_clampedReact_scaled {D Mμ nuMax δ M : ℝ} {Lρ : ℝ≥0} {ρ : ℝ → ℝ}
    {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hD : 0 < D) (hM0 : 0 ≤ M) (hδ : 0 ≤ δ) (hμx : |μ x| ≤ Mμ) (hνx : |ν x| ≤ nuMax)
    (hLρ : LipschitzWith Lρ ρ) :
    LipschitzWith (⟨D⁻¹ * (max Mμ 0 + 2 * max nuMax 0 * M + δ * (Lρ : ℝ)), by positivity⟩ : ℝ≥0)
      (fun s ↦ D⁻¹ * clampedReact 0 M μ ν δ ρ x s) := by
  refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  change |D⁻¹ * clampedReact 0 M μ ν δ ρ x s₁ - D⁻¹ * clampedReact 0 M μ ν δ ρ x s₂| ≤
    D⁻¹ * (max Mμ 0 + 2 * max nuMax 0 * M + δ * (Lρ : ℝ)) * |s₁ - s₂|
  set t₁ := clamp0M M s₁; set t₂ := clamp0M M s₂
  have ht₁ : 0 ≤ t₁ ∧ t₁ ≤ M := ⟨le_max_left _ _, max_le hM0 (min_le_right _ _)⟩
  have ht₂ : 0 ≤ t₂ ∧ t₂ ≤ M := ⟨le_max_left _ _, max_le hM0 (min_le_right _ _)⟩
  have hρl : |ρ t₁ - ρ t₂| ≤ (Lρ : ℝ) * |t₁ - t₂| := by
    simpa [Real.dist_eq] using hLρ.dist_le_mul t₁ t₂
  have hdiff : clampedReact 0 M μ ν δ ρ x s₁ - clampedReact 0 M μ ν δ ρ x s₂ =
      μ x * (t₁ - t₂) - ν x * (t₁ + t₂) * (t₁ - t₂) - δ * (ρ t₁ - ρ t₂) := by
    simp only [clampedReact_def, t₁, t₂]; ring
  have hsum : |t₁ + t₂| ≤ 2 * M := by rw [abs_of_nonneg (by linarith [ht₁.1, ht₂.1])]; linarith
  have hab : |clampedReact 0 M μ ν δ ρ x s₁ - clampedReact 0 M μ ν δ ρ x s₂| ≤
      (max Mμ 0 + 2 * max nuMax 0 * M + δ * (Lρ : ℝ)) * |t₁ - t₂| := by
    rw [hdiff]
    have hA := abs_sub (μ x * (t₁ - t₂) - ν x * (t₁ + t₂) * (t₁ - t₂)) (δ * (ρ t₁ - ρ t₂))
    have hB := abs_sub (μ x * (t₁ - t₂)) (ν x * (t₁ + t₂) * (t₁ - t₂))
    rw [abs_mul] at hA; rw [abs_mul, abs_mul, abs_mul] at hB
    have h1 := mul_le_mul_of_nonneg_right (hμx.trans (le_max_left Mμ 0)) (abs_nonneg (t₁ - t₂))
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul (hνx.trans (le_max_left nuMax 0)) hsum (abs_nonneg _) (le_max_right nuMax 0))
      (abs_nonneg (t₁ - t₂))
    have h3 : |δ| * |ρ t₁ - ρ t₂| ≤ δ * (Lρ : ℝ) * |t₁ - t₂| := by
      rw [abs_of_nonneg hδ]; linarith [mul_le_mul_of_nonneg_left hρl hδ]
    linarith
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hD), mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hab.trans (mul_le_mul_of_nonneg_left (abs_clamp0M_sub_le_local M s₁ s₂) (by positivity)))
    (inv_pos.mpr hD).le

private lemma linearNeumannParabolic_posPart_eq_zero {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    {D T C : ℝ} (hD : 0 < D) (hT : 0 ≤ T) (hC : 0 ≤ C)
    {w₀ : W1p volume Ω 2} {w : ℝ → W1p volume Ω 2}
    {hw w' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hw_sol : IsLinearNeumannParabolicSolution Ω T D⁻¹ w₀ hw w w')
    (hv0 : W1p.value (W1p.posPart (p := 2) ENNReal.ofNat_ne_top (w₀ - W1p.const 0)) = 0)
    (hinner : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      ⟪hw s, W1p.value (W1p.posPart (p := 2) ENNReal.ofNat_ne_top (w s - W1p.const 0))⟫_ℝ ≤
        C * ‖W1p.value (W1p.posPart (p := 2) ENNReal.ofNat_ne_top (w s - W1p.const 0))‖ ^ 2) :
    ∀ t ∈ Icc 0 T,
      W1p.value (W1p.posPart (p := 2) ENNReal.ofNat_ne_top (w t - W1p.const 0)) = 0 := by
  have := isFiniteMeasure_Ioo_local 0 T
  let hp2 : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  let v : ℝ → W1p volume Ω 2 := fun s ↦ W1p.posPart hp2 (w s - W1p.const 0)
  let z : ℝ → ℝ := fun s ↦ (D⁻¹ / 2) * ‖W1p.value (v s)‖ ^ 2
  rcases isLinearNeumannParabolicSolution_iff.mp hw_sol with ⟨hwC, hw0, hw'm, _, hwpde⟩
  have hv_cont : ContinuousOn v (Icc 0 T) :=
    (W1p.continuous_posPart hp2).comp_continuousOn
      (hwC.sub (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (W1p.const 0 : W1p volume Ω 2)) _))
  have hval_cont : ContinuousOn (fun s ↦ W1p.value (v s)) (Icc 0 T) :=
    ((W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous.comp_continuousOn hv_cont).congr
      fun s _ ↦ (W1p.valueL_apply (v s)).symm
  have hgrad_cont : ContinuousOn (fun s ↦ ‖W1p.gradient (v s)‖ ^ 2) (Icc 0 T) :=
    (((W1p.gradientL (mu := volume) (Omega := Ω) (p := 2)).continuous.comp_continuousOn
      hv_cont).congr fun s _ ↦ (W1p.gradientL_apply (v s)).symm).norm.pow 2
  have hz_cont : ContinuousOn z (Icc 0 T) := continuousOn_const.mul (hval_cont.norm.pow 2)
  have hval_mem : MemLp (fun s ↦ W1p.value (v s)) 2 (volume.restrict (Ioo 0 T)) :=
    hval_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioo
      Ioo_subset_Icc_self 2
  obtain ⟨Mz, hMz⟩ := isCompact_Icc.exists_bound_of_continuousOn hz_cont
  have hz0 : z 0 = 0 := by
    have h0v : W1p.value (v 0) = 0 := by simpa only [v, hw0] using hv0
    simp only [z, h0v, norm_zero, zero_pow two_ne_zero, mul_zero]
  have hgron := gronwall_integral_with_dissipation (y := z) (d := fun s ↦ ‖W1p.gradient (v s)‖ ^ 2)
    (a := fun _ ↦ 2 * D * C) (b := fun _ ↦ 0) (T := T) (M := Mz)
    (fun s hs ↦ (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hMz s hs))
    (fun _ _ ↦ sq_nonneg _) (fun _ _ ↦ by positivity) (fun _ _ ↦ le_rfl)
    (continuousOn_const.integrableOn_Icc (μ := volume))
    (continuousOn_const.integrableOn_Icc (μ := volume))
    ((hz_cont.const_mul (2 * D * C)).integrableOn_Icc (μ := volume)) (fun t ht ↦ by
      have hen := linearNeumannParabolic_posPart_sub_const_energy_identity hT 0 hw_sol ht
      rw [hv0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add] at hen
      have hint_lhs : IntegrableOn (fun s ↦ ⟪hw s, W1p.value (v s)⟫_ℝ) (Ioo 0 t) volume := by
        have hgrad_int :=
          ((hgrad_cont.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc (μ := volume)).mono_set
            Ioo_subset_Icc_self
        have hw'_int : IntegrableOn (fun s ↦ D⁻¹ * ⟪w' s, W1p.value (v s)⟫_ℝ) (Ioo 0 t) volume :=
          ((((hw'm.norm.integrable_mul hval_mem.norm).mono'
            (hw'm.aestronglyMeasurable.inner hval_mem.aestronglyMeasurable)
            (Eventually.of_forall fun _ ↦ norm_inner_le_norm _ _)).const_mul D⁻¹).mono_measure
            (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
        refine (hw'_int.add hgrad_int).congr ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hwpde]
          with s hs
        have hgs : ⟪W1p.gradient (w s), W1p.gradient (v s)⟫_ℝ = ‖W1p.gradient (v s)‖ ^ 2 := by
          have hgw : W1p.gradient (w s - W1p.const 0) = W1p.gradient (w s) := by
            rw [← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply,
              W1p.gradient_const, sub_zero]
          rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [W1p.gradient_posPart_ae hp2 (w s - W1p.const 0)] with x hx
          dsimp only [v]; rw [hx, hgw]
          by_cases hpos : x ∈ {y | 0 < W1p.value (w s - W1p.const 0) y}
          · rw [Set.indicator_of_mem hpos]
          · rw [Set.indicator_of_notMem hpos, inner_zero_right, inner_zero_left]
        simpa only [Pi.add_apply, hgs] using hs (v s)
      have hrhs_le : ∫ s in (0 : ℝ)..t, ⟪hw s, W1p.value (v s)⟫_ℝ ≤
          ∫ s in Ioo 0 t, 2 * D * C * z s := by
        rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]
        refine integral_mono_ae hint_lhs
          (((hz_cont.const_mul (2 * D * C)).integrableOn_Icc (μ := volume)).mono_set
            (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) hinner]
          with s hs
        rwa [show 2 * D * C * z s = C * ‖W1p.value (v s)‖ ^ 2 by
          dsimp only [z]; field_simp [hD.ne']]
      have h0int : ∫ _s in Ioo 0 t, (0 : ℝ) = 0 := integral_zero _ _
      rw [hz0, h0int, zero_add, zero_add]
      rw [show ∫ s in Ioo 0 t, ‖W1p.gradient (v s)‖ ^ 2 =
          ∫ s in (0 : ℝ)..t, ‖W1p.gradient (v s)‖ ^ 2 by
        rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]]
      exact hen.le.trans hrhs_le)
  intro t ht
  have hgt := hgron t ht
  have h0int : ∫ _s in Ioo 0 t, (0 : ℝ) = 0 := integral_zero _ _
  rw [hz0, h0int, add_zero, zero_mul] at hgt
  have hd_nn : 0 ≤ ∫ s in Ioo 0 t, ‖W1p.gradient (v s)‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
  exact norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    have hDinv : 0 < D⁻¹ / 2 := by positivity
    dsimp only [z] at hgt; nlinarith [sq_nonneg ‖W1p.value (v t)‖]

variable {Ω : Opens (EuclideanSpace ℝ (Fin d))} {D : ℝ}
  {μ ν : EuclideanSpace ℝ (Fin d) → ℝ} {ρ : ℝ → ℝ}

/-- **Parabolic comparison principle for bounded weak parabolic KPPH solutions.**
If `y₁` and `y₂` are bounded weak parabolic KPPH solutions on `[0, T]` (`D > 0`, `0 ≤ T`) with
`δ₂ ≤ δ₁` and `y₁₀ ≤ y₂₀` a.e. on `Ω`, then `y₁(t) ≤ y₂(t)` a.e. on `Ω` for every `t ∈ [0, T]`. -/
theorem parabolic_comparison_kpph
    (hΩfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤) {T Mμ nuMax δ₁ δ₂ ε M : ℝ}
    (hD : 0 < D) (hT : 0 ≤ T) (hμb : ∀ᵐ x ∂volume.restrict ↑Ω, |μ x| ≤ Mμ)
    (hνb : ∀ᵐ x ∂volume.restrict ↑Ω, |ν x| ≤ nuMax) (hρ : IsHarvestingFunc ε ρ) (hδ : δ₂ ≤ δ₁)
    {y₁₀ y₂₀ : W1p volume Ω 2} {y₁ y₂ : ℝ → W1p volume Ω 2}
    {y₁' y₂' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (h₁ : IsWeakParabolicKPPH Ω D μ ν δ₁ ρ T y₁₀ y₁ y₁')
    (h₂ : IsWeakParabolicKPPH Ω D μ ν δ₂ ρ T y₂₀ y₂ y₂')
    (hb₁ : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume.restrict ↑Ω, |W1p.value (y₁ t) x| ≤ M)
    (hb₂ : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume.restrict ↑Ω, |W1p.value (y₂ t) x| ≤ M)
    (hinit : ∀ᵐ x ∂volume.restrict ↑Ω, W1p.value y₁₀ x ≤ W1p.value y₂₀ x) :
    ∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume.restrict ↑Ω, W1p.value (y₁ t) x ≤ W1p.value (y₂ t) x := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr hΩfin
  have := isFiniteMeasure_Ioo_local 0 T
  obtain ⟨h1, hlin1, hh1⟩ := isWeakParabolicKPPH_iff_exists_linear.mp h₁
  obtain ⟨h2, hlin2, hh2⟩ := isWeakParabolicKPPH_iff_exists_linear.mp h₂
  rcases isLinearNeumannParabolicSolution_iff.mp hlin1 with ⟨hc1, h01, hm1, hftc1, hpde1⟩
  rcases isLinearNeumannParabolicSolution_iff.mp hlin2 with ⟨hc2, h02, hm2, hftc2, hpde2⟩
  let w : ℝ → W1p volume Ω 2 := fun t ↦ y₁ t - y₂ t
  let w' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun t ↦ y₁' t - y₂' t
  let hw : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun t ↦ h1 t - h2 t
  have hvsub : ∀ a b : W1p volume Ω 2, W1p.value (a - b) = W1p.value a - W1p.value b := fun a b ↦ by
    rw [← W1p.valueL_apply, map_sub, W1p.valueL_apply, W1p.valueL_apply]
  have hw_sol : IsLinearNeumannParabolicSolution Ω T D⁻¹ (y₁₀ - y₂₀) hw w w' := by
    refine isLinearNeumannParabolicSolution_iff.mpr
      ⟨hc1.sub hc2, by simp [w, h01, h02], hm1.sub hm2, fun t ht ↦ ?_, ?_⟩
    · have hi1 : IntervalIntegrable y₁' volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
          ((hm1.integrable one_le_two).mono_measure
            (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
      have hi2 : IntervalIntegrable y₂' volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1).mpr
          ((hm2.integrable one_le_two).mono_measure
            (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl))
      rw [hvsub, hvsub, hftc1 t ht, hftc2 t ht]
      have hab : ∀ a b c d : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
          (a + c) - (b + d) = (a - b) + (c - d) := fun _ _ _ _ ↦ by abel
      rw [hab, ← intervalIntegral.integral_sub hi1 hi2]
    · filter_upwards [hpde1, hpde2] with s hs1 hs2 v
      have hgsub : W1p.gradient (w s) = W1p.gradient (y₁ s) - W1p.gradient (y₂ s) := by
        rw [← W1p.gradientL_apply, map_sub, W1p.gradientL_apply, W1p.gradientL_apply]
      dsimp only [w', hw]
      rw [inner_sub_left, hgsub, inner_sub_left, inner_sub_left]; linarith [hs1 v, hs2 v]
  let v : ℝ → W1p volume Ω 2 :=
    fun s ↦ W1p.posPart (p := 2) ENNReal.ofNat_ne_top (w s - W1p.const 0)
  have h0ae : ((0 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : _ → ℝ) =ᵐ[
      volume.restrict ↑Ω] fun _ ↦ (0 : ℝ) :=
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
  have hzeroLp : Lp.const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) (0 : ℝ) = 0 :=
    Lp.ext <| by
      filter_upwards [Lp.coeFn_const 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
        (0 : ℝ), h0ae] with x h1 h2
      rw [h1, h2]; rfl
  have hv_ae : ∀ s, (W1p.value (v s) : _ → ℝ) =ᵐ[volume.restrict ↑Ω]
      fun x ↦ max (W1p.value (y₁ s) x - W1p.value (y₂ s) x) 0 := fun s ↦ by
    have hval : W1p.value (v s) = Lp.posPart (W1p.value (y₁ s) - W1p.value (y₂ s)) := by
      dsimp only [v, w]
      rw [W1p.value_posPart, hvsub, hvsub, W1p.value_const, hzeroLp, sub_zero]
    rw [hval]
    filter_upwards [Lp.coeFn_posPart (W1p.value (y₁ s) - W1p.value (y₂ s)),
      Lp.coeFn_sub (W1p.value (y₁ s)) (W1p.value (y₂ s))] with x hp hsub
    rw [hp, hsub, Pi.sub_apply]
  have hv0 :
      W1p.value (W1p.posPart (p := 2) ENNReal.ofNat_ne_top ((y₁₀ - y₂₀) - W1p.const 0)) = 0 := by
    rw [show y₁₀ - y₂₀ = w 0 by simp [w, h01, h02]]; apply Lp.ext
    filter_upwards [hv_ae 0, h0ae, hinit] with x hx hz hle
    rw [hx, hz, h01, h02]; exact max_eq_right (sub_nonpos.mpr hle)
  obtain ⟨Lρ, hLρ⟩ := hρ.exists_lipschitzWith hρ.eps_pos.le
  set C : ℝ := D⁻¹ * (max Mμ 0 + 2 * max nuMax 0 * max M 0 + |δ₂| * (Lρ : ℝ))
  have hv_zero := linearNeumannParabolic_posPart_eq_zero hD hT (by positivity : 0 ≤ C) hw_sol hv0
    (by
      filter_upwards [hh1, hh2, ae_restrict_mem measurableSet_Ioo] with s hs1 hs2 hsMem
      change ⟪hw s, W1p.value (v s)⟫_ℝ ≤ C * ‖W1p.value (v s)‖ ^ 2
      rw [L2.inner_def, ← W1p.integral_value_sq_eq_norm_value_sq (v s), ← integral_const_mul]
      refine integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) _ _)
        ((integrable_sq_of_lp (W1p.value (v s))).const_mul C) ?_
      filter_upwards [Lp.coeFn_sub (h1 s) (h2 s), hs1, hs2, hv_ae s, hμb, hνb,
        hb₁ s (Ioo_subset_Icc_self hsMem), hb₂ s (Ioo_subset_Icc_self hsMem)] with
        x hsub h1x h2x hvx hμx hνx hb1x hb2x
      simp only [RCLike.inner_apply, conj_trivial, hw, hsub, Pi.sub_apply, h1x, h2x, hvx]
      rw [mul_comm]
      exact kpph_react_sub_posPart_le hD hμx hνx hδ (hρ.mem_Icc_zero_one _).1
        (by simpa [Real.dist_eq] using hLρ.dist_le_mul (W1p.value (y₁ s) x) (W1p.value (y₂ s) x))
        hb1x hb2x)
  intro t ht
  filter_upwards [hv_ae t, h0ae] with x hx hz
  have hmax : max (W1p.value (y₁ t) x - W1p.value (y₂ t) x) 0 = 0 := by rw [← hx, hv_zero t ht, hz]
  linarith [le_max_left (W1p.value (y₁ t) x - W1p.value (y₂ t) x) 0]

/-- Uniqueness of bounded weak parabolic KPPH solutions on `[0, T]`. -/
theorem eqOn_and_ae_eq_of_isWeakParabolicKPPH
    (hΩfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤) {T Mμ nuMax δ ε M : ℝ}
    (hD : 0 < D) (hT : 0 ≤ T) (hμb : ∀ᵐ x ∂volume.restrict ↑Ω, |μ x| ≤ Mμ)
    (hνb : ∀ᵐ x ∂volume.restrict ↑Ω, |ν x| ≤ nuMax) (hρ : IsHarvestingFunc ε ρ)
    {y₀ : W1p volume Ω 2} {y₁ y₂ : ℝ → W1p volume Ω 2}
    {y₁' y₂' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (h₁ : IsWeakParabolicKPPH Ω D μ ν δ ρ T y₀ y₁ y₁')
    (h₂ : IsWeakParabolicKPPH Ω D μ ν δ ρ T y₀ y₂ y₂')
    (hb₁ : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume.restrict ↑Ω, |W1p.value (y₁ t) x| ≤ M)
    (hb₂ : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume.restrict ↑Ω, |W1p.value (y₂ t) x| ≤ M) :
    EqOn y₁ y₂ (Icc 0 T) ∧ y₁' =ᵐ[volume.restrict (Ioo 0 T)] y₂' := by
  have hle12 := parabolic_comparison_kpph hΩfin hD hT hμb hνb hρ le_rfl h₁ h₂ hb₁ hb₂
    (Eventually.of_forall fun _ ↦ le_rfl)
  have hle21 := parabolic_comparison_kpph hΩfin hD hT hμb hνb hρ le_rfl h₂ h₁ hb₂ hb₁
    (Eventually.of_forall fun _ ↦ le_rfl)
  have heq : EqOn y₁ y₂ (Icc 0 T) := fun t ht ↦ W1p.ext_value <| Lp.ext <| by
    filter_upwards [hle12 t ht, hle21 t ht] with x h1 h2; exact le_antisymm h1 h2
  refine ⟨heq, ?_⟩
  obtain ⟨h1, hlin1, hh1⟩ := isWeakParabolicKPPH_iff_exists_linear.mp h₁
  obtain ⟨h2, hlin2, hh2⟩ := isWeakParabolicKPPH_iff_exists_linear.mp h₂
  rcases isLinearNeumannParabolicSolution_iff.mp hlin2 with ⟨hc, h0, hm, hftc, hpde⟩
  have hlin2' : IsLinearNeumannParabolicSolution Ω T D⁻¹ y₀ h1 y₂ y₂' := by
    refine isLinearNeumannParabolicSolution_iff.mpr ⟨hc, h0, hm, hftc, ?_⟩
    filter_upwards [hpde, hh1, hh2, ae_restrict_mem measurableSet_Ioo] with t ht h1t h2t htMem v
    have h12 : h1 t = h2 t := Lp.ext <| h1t.trans <| by
      rw [heq (Ioo_subset_Icc_self htMem)]; exact h2t.symm
    rw [h12]; exact ht v
  exact (eqOn_and_ae_eq_of_isLinearNeumannParabolicSolution hT (inv_pos.mpr hD) hlin1 hlin2').2

/-- **Global existence and uniqueness of nonnegative bounded weak parabolic KPPH solutions.**
On any smooth bounded domain `Ω ⊂ ℝᵈ` (`1 ≤ d`), for `D > 0`, `δ ≥ 0`, `M ≥ max (M_μ / ν_min) 0`,
and `y₀ ∈ W^{1,2}(Ω)` with `0 ≤ y₀ ≤ M` a.e., there exists a global weak parabolic KPPH solution
`(y, y')` satisfying `0 ≤ y(t) ≤ M` a.e. for all `t ≥ 0`, unique among locally bounded global weak
parabolic KPPH solutions. -/
theorem existsUnique_global_weakParabolicKPPH (hd : 1 ≤ d)
    (hΩ : IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hD : 0 < D)
    {Mμ nuMin nuMax δ ε M : ℝ}
    (hμm : AEStronglyMeasurable μ (volume.restrict ↑Ω)) (hμb : ∀ᵐ x ∂volume.restrict ↑Ω, |μ x| ≤ Mμ)
    (hνm : AEStronglyMeasurable ν (volume.restrict ↑Ω))
    (hνlo : ∀ᵐ x ∂volume.restrict ↑Ω, nuMin ≤ ν x) (hνhi : ∀ᵐ x ∂volume.restrict ↑Ω, ν x ≤ nuMax)
    (hnuMin : 0 < nuMin) (hδ : 0 ≤ δ) (hρ : IsHarvestingFunc ε ρ) (hM : max (Mμ / nuMin) 0 ≤ M)
    {y₀ : W1p volume Ω 2}
    (hy₀ : ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ W1p.value y₀ x ∧ W1p.value y₀ x ≤ M) :
    ∃ (y : ℝ → W1p volume Ω 2)
      (y' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
      IsGlobalWeakParabolicKPPH Ω D μ ν δ ρ y₀ y y' ∧
      (∀ t ≥ 0, ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ W1p.value (y t) x ∧ W1p.value (y t) x ≤ M) ∧
      ∀ (z : ℝ → W1p volume Ω 2)
        (z' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
        IsGlobalWeakParabolicKPPH Ω D μ ν δ ρ y₀ z z' →
        (∀ T > 0, ∃ B, ∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume.restrict ↑Ω, |W1p.value (z t) x| ≤ B) →
        EqOn z y (Ici 0) ∧ ∀ T > 0, z' =ᵐ[volume.restrict (Ioo 0 T)] y' := by
  have hΩfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt hΩ.isCompact_closure.measure_lt_top).ne
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict_of_isBounded hΩ.isBounded
  have hM0 : 0 ≤ M := le_trans (le_max_right _ _) hM
  have hMμle : Mμ ≤ nuMin * M := by
    have h1 : Mμ / nuMin ≤ M := le_trans (le_max_left _ _) hM
    rwa [div_le_iff₀ hnuMin, mul_comm] at h1
  have hνb : ∀ᵐ x ∂volume.restrict ↑Ω, |ν x| ≤ nuMax := by
    filter_upwards [hνlo, hνhi] with x h1 h2; rw [abs_of_nonneg (hnuMin.le.trans h1)]; exact h2
  obtain ⟨Lρ, hLρ⟩ := hρ.exists_lipschitzWith hρ.eps_pos.le
  let L : ℝ≥0 := ⟨D⁻¹ * (max Mμ 0 + 2 * max nuMax 0 * M + δ * (Lρ : ℝ)), by positivity⟩
  let gM : EuclideanSpace ℝ (Fin d) × ℝ → ℝ → ℝ := fun z s ↦ D⁻¹ * clampedReact 0 M μ ν δ ρ z.1 s
  have hfst : ∀ T : ℝ, QuasiMeasurePreserving Prod.fst
      (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) T) (volume.restrict ↑Ω) :=
    fun T ↦ by
      have := isFiniteMeasure_Ioo_local 0 T
      rw [parabolicCylinderMeasure_def]; exact Measure.quasiMeasurePreserving_fst
  have hgM_meas : ∀ (T r : ℝ), AEStronglyMeasurable (fun z ↦ gM z r)
      (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) T) := fun T r ↦ by
    set c := clamp0M M r
    have hsp : AEStronglyMeasurable (fun x ↦ D⁻¹ * clampedReact 0 M μ ν δ ρ x r)
        (volume.restrict ↑Ω) :=
      ((((hμm.mul_const c).sub (hνm.mul_const (c ^ 2))).sub
        (aestronglyMeasurable_const (b := δ * ρ c))).const_mul D⁻¹).congr
        (Eventually.of_forall fun _ ↦ by
          simp only [clampedReact_def, c, Pi.sub_apply, zero_mul, zero_add])
    exact hsp.comp_quasiMeasurePreserving (hfst T)
  have hgM_0 : ∀ T : ℝ, MemLp (fun z ↦ gM z 0) 2
      (parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) T) := fun T ↦
    (MemLp.zero : MemLp (fun _ : EuclideanSpace ℝ (Fin d) × ℝ ↦ (0 : ℝ)) 2 _).ae_eq
      (Eventually.of_forall fun _ ↦ by
        simp [gM, clampedReact_def, clamp0M_eq_self le_rfl hM0, hρ.2.2.1 0 le_rfl])
  have hgM_lip : ∀ T : ℝ, ∀ᵐ z ∂parabolicCylinderMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) T,
      LipschitzWith L (gM z) := fun T ↦ (hfst T).ae <| by
    filter_upwards [hμb, hνb] with x hμx hνx
    exact lipschitzWith_clampedReact_scaled hD hM0 hδ hμx hνx hLρ
  have hex_nat : ∀ n : ℕ, ∃ (u : ℝ → W1p volume Ω 2)
      (u' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))),
      IsSemilinearNeumannParabolicSolution Ω ((n : ℝ) + 1) D⁻¹ y₀ gM u u' ∧
      ∀ v v', IsSemilinearNeumannParabolicSolution Ω ((n : ℝ) + 1) D⁻¹ y₀ gM v v' →
        EqOn v u (Icc 0 ((n : ℝ) + 1)) ∧ v' =ᵐ[volume.restrict (Ioo 0 ((n : ℝ) + 1))] u' :=
    fun n ↦ by
      obtain ⟨u, u', hsol, _, huniq⟩ := existsUnique_semilinearNeumannParabolic_H1H_C0V hd hΩ
        (by positivity : (0 : ℝ) < (n : ℝ) + 1) (inv_pos.mpr hD) y₀
        (hgM_meas ((n : ℝ) + 1)) (hgM_0 ((n : ℝ) + 1)) (hgM_lip ((n : ℝ) + 1))
      exact ⟨u, u', hsol, huniq⟩
  choose uN uN' huN_sol huN_uniq using hex_nat
  have hagree : ∀ m n : ℕ, m ≤ n → EqOn (uN n) (uN m) (Icc 0 ((m : ℝ) + 1)) ∧
      uN' n =ᵐ[volume.restrict (Ioo 0 ((m : ℝ) + 1))] uN' m := fun m n hmn ↦
    huN_uniq m (uN n) (uN' n)
      (semilinear_mono_horizon (by exact_mod_cast Nat.add_le_add_right hmn 1) (huN_sol n))
  let y : ℝ → W1p volume Ω 2 := fun t ↦ uN (Nat.floor (max t 0)) t
  let y' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun t ↦ uN' (Nat.floor (max t 0)) t
  have hy_eq : ∀ n : ℕ, EqOn y (uN n) (Icc 0 ((n : ℝ) + 1)) := fun n t ht ↦ by
    set k : ℕ := Nat.floor (max t 0)
    have hk : k = Nat.floor t := by simp [k, max_eq_left ht.1]
    rcases le_or_gt k n with hkn | hnk
    · exact ((hagree k n hkn).1 ⟨ht.1, (hk ▸ Nat.lt_floor_add_one t).le⟩).symm
    · exact (hagree n k hnk.le).1 ht
  have hy'_ae : ∀ n : ℕ, y' =ᵐ[volume.restrict (Ioo 0 ((n : ℝ) + 1))] uN' n := fun n ↦ by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    have hall : ∀ k ∈ Finset.range (n + 1),
        ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) ((k : ℝ) + 1) → uN' n t = uN' k t := fun k hk ↦ by
      have h := (hagree k n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).2
      rwa [EventuallyEq, ae_restrict_iff' measurableSet_Ioo] at h
    filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr hall] with t ht htMem
    set k : ℕ := Nat.floor (max t 0)
    have hk : k = Nat.floor t := by simp [k, max_eq_left htMem.1.le]
    have hkn : k < n + 1 := by
      rw [hk]; exact (Nat.floor_lt htMem.1.le).mpr (by push_cast; exact htMem.2)
    exact (ht k (Finset.mem_range.mpr hkn) ⟨htMem.1, by rw [hk]; exact Nat.lt_floor_add_one t⟩).symm
  have hy_clamped : ∀ T > 0, IsSemilinearNeumannParabolicSolution Ω T D⁻¹ y₀ gM y y' :=
    fun T _ ↦ by
      obtain ⟨n, hn⟩ := exists_nat_gt T
      refine semilinear_mono_horizon (by linarith : T ≤ (n : ℝ) + 1) ?_
      rcases isSemilinearNeumannParabolicSolution_iff.mp (huN_sol n) with ⟨hc, h0, hm, hftc, hpde⟩
      refine isSemilinearNeumannParabolicSolution_iff.mpr
        ⟨hc.congr fun t ht ↦ hy_eq n ht, (hy_eq n ⟨le_rfl, by positivity⟩).trans h0,
          hm.ae_eq (hy'_ae n).symm, fun t ht ↦ ?_, ?_⟩
      · rw [show y t = uN n t from hy_eq n ht, hftc t ht]; congr 1
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        exact integral_congr_ae
          (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right ht.2) (hy'_ae n).symm)
      · filter_upwards [hpde, hy'_ae n, ae_restrict_mem measurableSet_Ioo] with t ht hy't htMem
        rw [show y t = uN n t from hy_eq n (Ioo_subset_Icc_self htMem), hy't]; exact ht
  have hy_bnd : ∀ t ≥ 0, ∀ᵐ x ∂volume.restrict ↑Ω,
      0 ≤ W1p.value (y t) x ∧ W1p.value (y t) x ≤ M := fun t ht ↦ by
    set T : ℝ := t + 1; have hT : 0 < T := by linarith
    obtain ⟨h, _, hhae, hlin⟩ := exists_linear_of_isSemilinearNeumannParabolicSolution hd hΩ hT
      (hgM_meas T) (hgM_0 T) (hgM_lip T) (hy_clamped T hT)
    have hge0 := (ae_ge_const_of_isLinearNeumannParabolicSolution hT.le (inv_pos.mpr hD) 0 hlin
      (hy₀.mono fun _ hx ↦ hx.1) (by
        filter_upwards [hhae] with s hs; filter_upwards [hs] with x hxs hlt
        have hcl0 : clamp0M M (W1p.value (y s) x) = 0 := by
          rw [clamp0M_def, min_eq_left (hlt.le.trans hM0), max_eq_left hlt.le]
        rw [hxs]; simp [gM, clampedReact_def, hcl0, hρ.2.2.1 0 le_rfl]) ⟨ht, by linarith⟩).2
    have hleM := (ae_le_const_of_isLinearNeumannParabolicSolution hT.le (inv_pos.mpr hD) M hlin
      (hy₀.mono fun _ hx ↦ hx.2) (by
        filter_upwards [hhae] with s hs; filter_upwards [hs, hμb, hνlo] with x hxs hμx hνx hgt
        have hclM : clamp0M M (W1p.value (y s) x) = M := by
          rw [clamp0M_def, min_eq_right hgt.le, max_eq_right hM0]
        rw [hxs]; simp only [gM, clampedReact_def, hclM, zero_mul, zero_add]
        have hμle : μ x ≤ Mμ := (le_abs_self _).trans hμx
        exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hD).le
          (by nlinarith [mul_nonneg hδ (hρ.mem_Icc_zero_one M).1])) ⟨ht, by linarith⟩).2
    filter_upwards [hge0, hleM] with x h1 h2; exact ⟨h1, h2⟩
  have hy_glob : IsGlobalWeakParabolicKPPH Ω D μ ν δ ρ y₀ y y' := fun T hT ↦ by
    rcases isSemilinearNeumannParabolicSolution_iff.mp (hy_clamped T hT) with
      ⟨hc, h0, hm, hftc, hpde⟩
    refine isSemilinearNeumannParabolicSolution_iff.mpr ⟨hc, h0, hm, hftc, ?_⟩
    filter_upwards [hpde, ae_restrict_mem measurableSet_Ioo] with t ht htMem
    have heq_t : (fun x ↦ gM (x, t) (W1p.value (y t) x)) =ᵐ[volume.restrict ↑Ω]
        fun x ↦ D⁻¹ * (μ x * W1p.value (y t) x - ν x * W1p.value (y t) x ^ 2 -
          δ * ρ (W1p.value (y t) x)) :=
      (hy_bnd t htMem.1.le).mono fun _ hx ↦ by
        simp only [gM, clampedReact_def, clamp0M_eq_self hx.1 hx.2, zero_mul, zero_add]
    refine ⟨ht.1.ae_eq heq_t, fun v ↦ (ht.2 v).trans (integral_congr_ae (heq_t.mono fun x hx ↦ ?_))⟩
    dsimp only at hx ⊢; rw [hx]
  refine ⟨y, y', hy_glob, hy_bnd, fun z z' hz hzBnd ↦ ?_⟩
  have huniqT : ∀ T > 0, EqOn z y (Icc 0 T) ∧ z' =ᵐ[volume.restrict (Ioo 0 T)] y' := fun T hT ↦ by
    obtain ⟨B, hB⟩ := hzBnd T hT
    exact eqOn_and_ae_eq_of_isWeakParabolicKPPH hΩfin hD hT.le hμb hνb hρ (M := max B M)
      (hz T hT) (hy_glob T hT)
      (fun s hs ↦ (hB s hs).mono fun _ hx ↦ hx.trans (le_max_left _ _))
      (fun s hs ↦ (hy_bnd s hs.1).mono fun _ hx ↦ by
        rw [abs_of_nonneg hx.1]; exact hx.2.trans (le_max_right _ _))
  exact ⟨fun t ht ↦ (huniqT (t + 1) (by linarith [mem_Ici.mp ht])).1 ⟨mem_Ici.mp ht, by linarith⟩,
    fun T hT ↦ (huniqT T hT).2⟩

/-- **Time-monotonicity and sandwiching from the unharvested steady state `p₀`.**
If `p₀` solves `IsWeakStationaryKPPH` at `δ = 0` and `(y, y')` is a bounded nonnegative global weak
parabolic KPPH solution at `δ ≥ 0` with `y₀ = p₀`, then `y(t) ≤ p₀` a.e., `t ↦ y(t)` is a.e.
antitone on `[0, ∞)`, and every bounded nonnegative stationary solution `p_δ ≤ p₀` satisfies
`p_δ ≤ y(t) ≤ p₀` a.e. for all `t ≥ 0`. -/
theorem weakParabolicKPPH_antitone_from_p0
    (hΩfin : volume (Ω : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤) (hD : 0 < D) {Mμ nuMax δ ε M : ℝ}
    (hμm : AEStronglyMeasurable μ (volume.restrict ↑Ω)) (hμb : ∀ᵐ x ∂volume.restrict ↑Ω, |μ x| ≤ Mμ)
    (hνm : AEStronglyMeasurable ν (volume.restrict ↑Ω))
    (hνb : ∀ᵐ x ∂volume.restrict ↑Ω, |ν x| ≤ nuMax) (hδ : 0 ≤ δ) (hρ : IsHarvestingFunc ε ρ)
    {p₀ : W1p volume Ω 2} (hp₀Sol : IsWeakStationaryKPPH Ω D μ ν 0 ρ p₀) {y : ℝ → W1p volume Ω 2}
    {y' : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hySol : IsGlobalWeakParabolicKPPH Ω D μ ν δ ρ p₀ y y')
    (hyBnd : ∀ t ≥ 0, ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ W1p.value (y t) x ∧ W1p.value (y t) x ≤ M) :
    (∀ t ≥ 0, ∀ᵐ x ∂volume.restrict ↑Ω, W1p.value (y t) x ≤ W1p.value p₀ x) ∧
    (∀ s t, 0 ≤ s → s ≤ t → ∀ᵐ x ∂volume.restrict ↑Ω, W1p.value (y t) x ≤ W1p.value (y s) x) ∧
    (∀ pδ : W1p volume Ω 2, IsWeakStationaryKPPH Ω D μ ν δ ρ pδ →
      (∃ Mp, ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ W1p.value pδ x ∧ W1p.value pδ x ≤ Mp) →
      (∀ᵐ x ∂volume.restrict ↑Ω, W1p.value pδ x ≤ W1p.value p₀ x) →
      ∀ t ≥ 0, ∀ᵐ x ∂volume.restrict ↑Ω, W1p.value pδ x ≤ W1p.value (y t) x) := by
  have hp₀Bnd : ∀ᵐ x ∂volume.restrict ↑Ω, 0 ≤ W1p.value p₀ x ∧ W1p.value p₀ x ≤ M := by
    have h0 := hyBnd 0 le_rfl; rwa [hySol.eval_zero] at h0
  have hle_p₀ : ∀ t ≥ 0, ∀ᵐ x ∂volume.restrict ↑Ω, W1p.value (y t) x ≤ W1p.value p₀ x :=
    fun t ht ↦ parabolic_comparison_kpph hΩfin hD (by linarith) hμb hνb hρ hδ
      (hySol (t + 1) (by linarith))
      (isWeakParabolicKPPH_const_of_stationary hΩfin hD hμm hμb hνm hνb hρ hp₀Bnd hp₀Sol (t + 1))
      (fun s hs ↦ (hyBnd s hs.1).mono fun _ hx ↦ by rw [abs_of_nonneg hx.1]; exact hx.2)
      (fun _ _ ↦ hp₀Bnd.mono fun _ hx ↦ by rw [abs_of_nonneg hx.1]; exact hx.2)
      (Eventually.of_forall fun _ ↦ le_rfl) t ⟨ht, by linarith⟩
  refine ⟨hle_p₀, ?_, ?_⟩
  · intro s t hs hst; set h : ℝ := t - s
    have hcmp := parabolic_comparison_kpph hΩfin hD (by linarith : 0 ≤ s + 1) hμb hνb hρ le_rfl
      ((hySol (s + 1 + h) (by linarith)).shift (by linarith) (sub_nonneg.mpr hst))
      (hySol (s + 1) (by linarith))
      (fun r hr ↦ (hyBnd (r + h) (by linarith [hr.1])).mono fun _ hx ↦ by
        rw [abs_of_nonneg hx.1]; exact hx.2)
      (fun r hr ↦ (hyBnd r hr.1).mono fun _ hx ↦ by rw [abs_of_nonneg hx.1]; exact hx.2)
      (hle_p₀ h (sub_nonneg.mpr hst)) s ⟨hs, by linarith⟩
    simpa only [h, add_sub_cancel] using hcmp
  · intro pδ hpδSol ⟨Mp, hpδBnd⟩ hpδ_le t ht
    exact parabolic_comparison_kpph hΩfin hD (by linarith) hμb hνb hρ le_rfl (M := max Mp M)
      (isWeakParabolicKPPH_const_of_stationary hΩfin hD hμm hμb hνm hνb hρ hpδBnd hpδSol (t + 1))
      (hySol (t + 1) (by linarith))
      (fun _ _ ↦ hpδBnd.mono fun _ hx ↦ by
        rw [abs_of_nonneg hx.1]; exact hx.2.trans (le_max_left _ _))
      (fun s hs ↦ (hyBnd s hs.1).mono fun _ hx ↦ by
        rw [abs_of_nonneg hx.1]; exact hx.2.trans (le_max_right _ _))
      hpδ_le t ⟨ht, by linarith⟩

end ComparisonAndGlobalWellPosedness

end Papers.arxiv_2007_11785
