module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahya Aghaee, William W. Hager, "The Switch
   Point Algorithm", arXiv:2011.10022 (v1), https://arxiv.org/abs/2011.10022, DOI:
   https://doi.org/10.1137/21M1393315. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Papers.arxiv_2011_10022.MayerProblem

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Switched Nonlinear Initial Value Problems and Tube Stability

Switched nonlinear initial value problems on real Banach spaces, radial ball retraction, piecewise
Carathéodory splicing, and initial-condition tube stability (`arXiv:2011.10022v1`, Section 2)
proved under standard Lean axioms.

## Main declarations

* `IsSwitchedIVPSol`, `ballRetract`, `lipschitzWith_two_ballRetract`.
* `existsUnique_switchedCaratheodory_forward`.
* `exists_switchedIVPSol_of_tubeLipschitz_ordered`, `exists_switchedIVPSol_of_tubeLipschitz`,
  `exists_switchedIVPSol_and_norm_sub_le`, `exists_switchedIVPSol_of_tubeLipschitz_tail`.

## Source correspondence

* `paper.tex` (`arXiv:2011.10022v1`): Section 2 (`\label{IVP}`,
  `\label{IC}`, `\label{y-IVP}`, `\label{tube}`, `\label{errorw}`, `\label{normdot}`,
  lines 530–540, 612–673).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2011_10022

open Filter Function MeasureTheory Set
open scoped NNReal Topology

/-! ### Switched nonlinear IVPs, radial ball retraction, and tube stability -/

section SwitchedIVP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `x : ℝ → E` solves the switched initial value problem on schedule `s` with subinterval
vector fields `f` and initial state `x₀`. -/
def IsSwitchedIVPSol {k : ℕ} (s : Fin (k + 2) → ℝ) (f : Fin (k + 1) → E → ℝ → E)
    (x₀ : E) (x : ℝ → E) : Prop :=
  AbsolutelyContinuousOnInterval x (s 0) (s (Fin.last (k + 1))) ∧ x (s 0) = x₀ ∧
    ∀ j : Fin (k + 1), ∀ᵐ t ∂volume.restrict (Icc (s j.castSucc) (s j.succ)),
      HasDerivAt x (f j (x t) t) t

/-- Definitional unfolding of `IsSwitchedIVPSol`. -/
theorem isSwitchedIVPSol_def {k : ℕ} (s : Fin (k + 2) → ℝ) (f : Fin (k + 1) → E → ℝ → E)
    (x₀ : E) (x : ℝ → E) :
    IsSwitchedIVPSol s f x₀ x =
      (AbsolutelyContinuousOnInterval x (s 0) (s (Fin.last (k + 1))) ∧ x (s 0) = x₀ ∧
        ∀ j : Fin (k + 1), ∀ᵐ t ∂volume.restrict (Icc (s j.castSucc) (s j.succ)),
          HasDerivAt x (f j (x t) t) t) := by rfl

@[simp, grind =] theorem isSwitchedIVPSol_iff {k : ℕ} {s : Fin (k + 2) → ℝ}
    {f : Fin (k + 1) → E → ℝ → E} {x₀ : E} {x : ℝ → E} :
    IsSwitchedIVPSol s f x₀ x ↔
      AbsolutelyContinuousOnInterval x (s 0) (s (Fin.last (k + 1))) ∧ x (s 0) = x₀ ∧
        ∀ j : Fin (k + 1), ∀ᵐ t ∂volume.restrict (Icc (s j.castSucc) (s j.succ)),
          HasDerivAt x (f j (x t) t) t := Iff.rfl

section SwitchedIVPAccessors
variable {k : ℕ} {a b : ℝ} {s : Fin (k + 2) → ℝ} {f : Fin (k + 1) → E → ℝ → E} {x₀ : E} {x : ℝ → E}

theorem IsSwitchedIVPSol.absolutelyContinuousOnInterval (hx : IsSwitchedIVPSol s f x₀ x) :
    AbsolutelyContinuousOnInterval x (s 0) (s (Fin.last (k + 1))) := hx.1
theorem IsSwitchedIVPSol.initial_eq (hx : IsSwitchedIVPSol s f x₀ x) : x (s 0) = x₀ := hx.2.1
theorem IsSwitchedIVPSol.ae_hasDerivAt_subinterval (hx : IsSwitchedIVPSol s f x₀ x)
    (j : Fin (k + 1)) :
    ∀ᵐ t ∂volume.restrict (Icc (s j.castSucc) (s j.succ)), HasDerivAt x (f j (x t) t) t := hx.2.2 j
theorem IsSwitchedIVPSol.absolutelyContinuousOnInterval_of_partition
    (hx : IsSwitchedIVPSol s f x₀ x) (hs : IsOrderedPartition a b s) :
    AbsolutelyContinuousOnInterval x a b := by
  simpa only [hs.zero_eq, hs.last_eq] using hx.absolutelyContinuousOnInterval
theorem IsSwitchedIVPSol.continuousOn (hx : IsSwitchedIVPSol s f x₀ x)
    (hs : IsOrderedPartition a b s) : ContinuousOn x (Icc a b) := by
  simpa only [uIcc_of_le hs.le_horizon] using
    (hx.absolutelyContinuousOnInterval_of_partition hs).continuousOn
theorem IsSwitchedIVPSol.absolutelyContinuousOnInterval_subinterval
    (hx : IsSwitchedIVPSol s f x₀ x) (hs : IsOrderedPartition a b s) (j : Fin (k + 1)) :
    AbsolutelyContinuousOnInterval x (s j.castSucc) (s j.succ) :=
  (hx.absolutelyContinuousOnInterval_of_partition hs).mono (by
    rw [uIcc_of_le (hs.castSucc_le_succ j), uIcc_of_le hs.le_horizon]
    exact Icc_subset_Icc (hs.mem_Icc _).1 (hs.mem_Icc _).2)

/-- Subinterval integral equation in any Banach space when `t ↦ f j (x t) t` is integrable on
`[s j.castSucc, s j.succ]`. -/
theorem IsSwitchedIVPSol.sub_eq_intervalIntegral_of_integrableOn [CompleteSpace E]
    (hx : IsSwitchedIVPSol s f x₀ x) (hs : IsOrderedPartition a b s) {j : Fin (k + 1)}
    (hf_int : IntegrableOn (fun t ↦ f j (x t) t) (Icc (s j.castSucc) (s j.succ)))
    {c d : ℝ} (hc : c ∈ Icc (s j.castSucc) (s j.succ))
    (hd : d ∈ Icc (s j.castSucc) (s j.succ)) :
    x d - x c = ∫ t in c..d, f j (x t) t := by
  have hsol := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (hs.castSucc_le_succ j) hf_int).mp
    ⟨hx.absolutelyContinuousOnInterval_subinterval hs j, hx.ae_hasDerivAt_subinterval j⟩
  have hi_c : IntervalIntegrable (fun t ↦ f j (x t) t) volume (s j.castSucc) c :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hc.1).mpr
      (hf_int.mono_set (Icc_subset_Icc_right hc.2))
  have hi_d : IntervalIntegrable (fun t ↦ f j (x t) t) volume (s j.castSucc) d :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hd.1).mpr
      (hf_int.mono_set (Icc_subset_Icc_right hd.2))
  rw [hsol d hd, hsol c hc, add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left hi_d hi_c]

/-- Subinterval integral equation in finite dimension without auxiliary integrability hypotheses. -/
theorem IsSwitchedIVPSol.sub_eq_intervalIntegral_of_finiteDimensional [FiniteDimensional ℝ E]
    (hx : IsSwitchedIVPSol s f x₀ x) (hs : IsOrderedPartition a b s) (j : Fin (k + 1))
    {c d : ℝ} (hc : c ∈ Icc (s j.castSucc) (s j.succ))
    (hd : d ∈ Icc (s j.castSucc) (s j.succ)) :
    x d - x c = ∫ t in c..d, f j (x t) t := by
  have hsub : uIcc c d ⊆ Icc (s j.castSucc) (s j.succ) := uIcc_subset_Icc hc hd
  refine (((hx.absolutelyContinuousOnInterval_subinterval hs j).mono
    (by rwa [uIcc_of_le (hs.castSucc_le_succ j)])).integral_eq_sub_of_ae_hasDerivAt ?_).symm
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hx.ae_hasDerivAt_subinterval j)]
    with t ht hmem
  exact ht (hsub (uIoc_subset_uIcc hmem))

/-- Restricting a switched IVP solution to `[t₀, b]` via `clampSchedule t₀ s` preserves
`IsSwitchedIVPSol` with initial state `x t₀`. -/
theorem IsSwitchedIVPSol.clampSchedule (hx : IsSwitchedIVPSol s f x₀ x)
    (hs : IsOrderedPartition a b s) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) :
    IsSwitchedIVPSol (Papers.arxiv_2011_10022.clampSchedule t₀ s) f (x t₀) x := by
  have hs' := hs.clampSchedule ht₀
  refine ⟨?_, by rw [hs'.zero_eq], fun j ↦ ?_⟩
  · rw [hs'.zero_eq, hs'.last_eq]
    exact (hx.absolutelyContinuousOnInterval_of_partition hs).mono
      (by rw [uIcc_of_le ht₀.2, uIcc_of_le hs.le_horizon]; exact Icc_subset_Icc_left ht₀.1)
  · simp only [clampSchedule_apply]
    by_cases hdeg : s j.succ ≤ t₀
    · rw [max_eq_left ((hs.castSucc_le_succ j).trans hdeg), max_eq_left hdeg, Icc_self,
        Measure.restrict_eq_zero.mpr (measure_singleton t₀)]; simp
    · rw [max_eq_right (le_of_not_ge hdeg)]
      exact ae_restrict_of_ae_restrict_of_subset
        (Icc_subset_Icc_left (le_max_right t₀ _)) (hx.ae_hasDerivAt_subinterval j)

private lemma clampScheduleRight_sol (hx : IsSwitchedIVPSol s f x₀ x)
    (hs : IsOrderedPartition a b s) {t₁ : ℝ} (ht₁ : t₁ ∈ Icc a b) :
    IsOrderedPartition a t₁ (fun i ↦ min t₁ (s i)) ∧
      IsSwitchedIVPSol (fun i ↦ min t₁ (s i)) f x₀ x := by
  let s_r : Fin (k + 2) → ℝ := fun i ↦ min t₁ (s i)
  have hs' : IsOrderedPartition a t₁ s_r := isOrderedPartition_iff.mpr
    ⟨by simp [s_r, hs.zero_eq, min_eq_right ht₁.1], by simp [s_r, hs.last_eq, min_eq_left ht₁.2],
     fun _ _ hle ↦ min_le_min_left t₁ (hs.monotone hle)⟩
  refine ⟨hs', ?_⟩; change IsSwitchedIVPSol s_r f x₀ x
  refine ⟨?_, hs'.zero_eq ▸ hs.zero_eq ▸ hx.initial_eq, fun j ↦ ?_⟩
  · rw [hs'.zero_eq, hs'.last_eq]
    exact (hx.absolutelyContinuousOnInterval_of_partition hs).mono
      (by rw [uIcc_of_le ht₁.1, uIcc_of_le hs.le_horizon]; exact Icc_subset_Icc_right ht₁.2)
  · dsimp only [s_r]; by_cases hdeg : t₁ ≤ s j.castSucc
    · rw [min_eq_left hdeg, min_eq_left (hdeg.trans (hs.castSucc_le_succ j)), Icc_self,
        Measure.restrict_eq_zero.mpr (measure_singleton t₁)]; simp
    · rw [min_eq_right (le_of_not_ge hdeg)]
      exact ae_restrict_of_ae_restrict_of_subset
        (Icc_subset_Icc_right (min_le_right t₁ _)) (hx.ae_hasDerivAt_subinterval j)

end SwitchedIVPAccessors

/-- Radial retraction onto `Metric.closedBall c ρ` given by `c + (ρ / max ρ ‖z - c‖) • (z - c)`. -/
noncomputable def ballRetract (c : E) (ρ : ℝ) (z : E) : E := c + (ρ / max ρ ‖z - c‖) • (z - c)

/-- Definitional unfolding of `ballRetract`. -/
theorem ballRetract_def (c : E) (ρ : ℝ) (z : E) :
    ballRetract c ρ z = c + (ρ / max ρ ‖z - c‖) • (z - c) := by rfl

@[simp, grind =] theorem ballRetract_apply (c : E) (ρ : ℝ) (z : E) :
    ballRetract c ρ z = c + (ρ / max ρ ‖z - c‖) • (z - c) := by rfl

/-- If `0 < ρ`, `ballRetract c ρ z` belongs to `Metric.closedBall c ρ`. -/
theorem ballRetract_mem_closedBall (c : E) {ρ : ℝ} (hρ : 0 < ρ) (z : E) :
    ballRetract c ρ z ∈ Metric.closedBall c ρ := by
  rw [Metric.mem_closedBall, dist_eq_norm, ballRetract_apply, add_sub_cancel_left, norm_smul]
  have hM : 0 < max ρ ‖z - c‖ := hρ.trans_le (le_max_left _ _)
  rw [Real.norm_of_nonneg (div_nonneg hρ.le hM.le)]
  exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (div_nonneg hρ.le hM.le)).trans_eq
    (div_mul_cancel₀ ρ hM.ne')

/-- For `0 < ρ`, `ballRetract c ρ` fixes every point of `Metric.closedBall c ρ`. -/
theorem ballRetract_eq_self {c : E} {ρ : ℝ} (hρ : 0 < ρ) {z : E}
    (hz : z ∈ Metric.closedBall c ρ) : ballRetract c ρ z = z := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  rw [ballRetract_apply, max_eq_left hz, div_self hρ.ne', one_smul, add_sub_cancel]

/-- For `0 < ρ`, `ballRetract c ρ` does not increase distance to the center `c`. -/
theorem norm_ballRetract_sub_le (c : E) {ρ : ℝ} (hρ : 0 < ρ) (z : E) :
    ‖ballRetract c ρ z - c‖ ≤ ‖z - c‖ := by
  rw [ballRetract_apply, add_sub_cancel_left, norm_smul]
  have hM : 0 < max ρ ‖z - c‖ := hρ.trans_le (le_max_left _ _)
  rw [Real.norm_of_nonneg (div_nonneg hρ.le hM.le)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hM).mpr (le_max_left _ _))

/-- On any real normed space `E`, `ballRetract c ρ` (`0 < ρ`) is globally `2`-Lipschitz. -/
theorem lipschitzWith_two_ballRetract (c : E) {ρ : ℝ} (hρ : 0 < ρ) :
    LipschitzWith 2 (ballRetract c ρ) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
  let u := z₁ - c; let v := z₂ - c; let Mu := max ρ ‖u‖; let Mv := max ρ ‖v‖
  have hMu : 0 < Mu := hρ.trans_le (le_max_left _ _)
  have hMv : 0 < Mv := hρ.trans_le (le_max_left _ _)
  have hsub : ballRetract c ρ z₁ - ballRetract c ρ z₂ =
      (ρ / Mu) • (u - v) + (ρ / Mu - ρ / Mv) • v := by
    change (c + (ρ / Mu) • u) - (c + (ρ / Mv) • v) = (ρ / Mu) • (u - v) + (ρ / Mu - ρ / Mv) • v
    module
  have hmax_lip : |Mv - Mu| ≤ ‖u - v‖ := by
    have h1 : |Mv - Mu| ≤ |‖v‖ - ‖u‖| := by
      dsimp only [Mu, Mv]
      rcases le_total ρ ‖v‖ with hv | hv <;> rcases le_total ρ ‖u‖ with hu | hu
      · rw [max_eq_right hv, max_eq_right hu]
      · rw [max_eq_right hv, max_eq_left hu, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · rw [max_eq_left hv, max_eq_right hu, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
      · rw [max_eq_left hv, max_eq_left hu, sub_self, abs_zero]; exact abs_nonneg _
    exact h1.trans ((abs_norm_sub_norm_le v u).trans_eq (norm_sub_rev v u))
  have hterm1 : ‖(ρ / Mu) • (u - v)‖ ≤ ‖u - v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ.le hMu.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hMu).mpr (le_max_left _ _))
  have hterm2 : ‖(ρ / Mu - ρ / Mv) • v‖ ≤ ‖u - v‖ := by
    have hscal : ρ / Mu - ρ / Mv = (ρ / Mu) * ((Mv - Mu) / Mv) := by field_simp [hMu.ne', hMv.ne']
    rw [norm_smul, hscal, Real.norm_eq_abs, abs_mul, abs_div, abs_div,
      abs_of_pos hρ, abs_of_pos hMu, abs_of_pos hMv]
    calc (ρ / Mu) * (|Mv - Mu| / Mv) * ‖v‖
      _ = (ρ / Mu) * |Mv - Mu| * (‖v‖ / Mv) := by ring
      _ ≤ 1 * ‖u - v‖ * 1 :=
          mul_le_mul (mul_le_mul ((div_le_one hMu).mpr (le_max_left _ _)) hmax_lip
            (abs_nonneg _) zero_le_one) ((div_le_one hMv).mpr (le_max_right _ _))
            (div_nonneg (norm_nonneg _) hMv.le) (by positivity)
      _ = ‖u - v‖ := by ring
  have huv : u - v = z₁ - z₂ := by dsimp only [u, v]; abel
  exact (hsub ▸ norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by rw [huv]; ring))

private lemma continuous_ballRetract_uncurry {ρ : ℝ} (hρ : 0 < ρ) :
    Continuous (fun q : E × E ↦ ballRetract q.1 ρ q.2) :=
  continuous_fst.add ((continuous_const.div
    (continuous_const.max (continuous_snd.sub continuous_fst).norm)
    fun _ ↦ (hρ.trans_le (le_max_left _ _)).ne').smul (continuous_snd.sub continuous_fst))

/-! ### Piecewise Carathéodory splicing helpers -/

private noncomputable def spliceCurve {F : Type*} (c : ℝ) (y₁ y₂ : ℝ → F) (t : ℝ) : F :=
  if t ≤ c then y₁ t else y₂ t
private lemma spliceCurve_eqOn_left {F : Type*} {a c : ℝ} (y₁ y₂ : ℝ → F) :
    EqOn (spliceCurve c y₁ y₂) y₁ (Icc a c) := fun _ ht ↦ by simp [spliceCurve, ht.2]
private lemma spliceCurve_eqOn_right {F : Type*} {c b : ℝ} {y₁ y₂ : ℝ → F} (hmatch : y₁ c = y₂ c) :
    EqOn (spliceCurve c y₁ y₂) y₂ (Icc c b) := fun t ht ↦ by
  dsimp only [spliceCurve]; split_ifs with htc
  · rw [le_antisymm htc ht.1, hmatch]
  · rfl
private lemma spliceCurve_ac {F : Type*} [PseudoMetricSpace F] {a c b : ℝ} {y₁ y₂ : ℝ → F}
    (hac : a ≤ c) (hcb : c ≤ b) (hmatch : y₁ c = y₂ c)
    (h₁ : AbsolutelyContinuousOnInterval y₁ a c) (h₂ : AbsolutelyContinuousOnInterval y₂ c b) :
    AbsolutelyContinuousOnInterval (spliceCurve c y₁ y₂) a b :=
  (h₁.congr (uIcc_of_le hac ▸ (spliceCurve_eqOn_left y₁ y₂).symm)).trans
    (h₂.congr (uIcc_of_le hcb ▸ (spliceCurve_eqOn_right hmatch).symm))
private lemma spliceCurve_ae_hasDerivAt_left {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c d₁ d₂ : ℝ} {y₁ y₂ : ℝ → F} {g : F → ℝ → F} (hd₂ : d₂ ≤ c)
    (h₁ : ∀ᵐ t ∂volume.restrict (Icc d₁ d₂), HasDerivAt y₁ (g (y₁ t) t) t) :
    ∀ᵐ t ∂volume.restrict (Icc d₁ d₂),
      HasDerivAt (spliceCurve c y₁ y₂) (g (spliceCurve c y₁ y₂ t) t) t := by
  have hne₂ : ∀ᵐ t : ℝ, t ≠ d₂ := by simp [ae_iff, measure_singleton]
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp h₁, hne₂] with t ht ht₂ hmem
  have hlt : t < c := (hmem.2.lt_of_ne ht₂).trans_le hd₂
  have heq : spliceCurve c y₁ y₂ =ᶠ[𝓝 t] y₁ := by
    filter_upwards [Iio_mem_nhds hlt] with r (hr : r < c); simp [spliceCurve, hr.le]
  rw [show spliceCurve c y₁ y₂ t = y₁ t by simp [spliceCurve, hlt.le]]
  exact (ht hmem).congr_of_eventuallyEq heq
private lemma spliceCurve_ae_hasDerivAt_right {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c d₁ d₂ : ℝ} {y₁ y₂ : ℝ → F} {g : F → ℝ → F} (hd₁ : c ≤ d₁)
    (h₂ : ∀ᵐ t ∂volume.restrict (Icc d₁ d₂), HasDerivAt y₂ (g (y₂ t) t) t) :
    ∀ᵐ t ∂volume.restrict (Icc d₁ d₂),
      HasDerivAt (spliceCurve c y₁ y₂) (g (spliceCurve c y₁ y₂ t) t) t := by
  have hne₁ : ∀ᵐ t : ℝ, t ≠ d₁ := by simp [ae_iff, measure_singleton]
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp h₂, hne₁] with t ht ht₁ hmem
  have hgt : c < t := hd₁.trans_lt (hmem.1.lt_of_ne' ht₁)
  have heq : spliceCurve c y₁ y₂ =ᶠ[𝓝 t] y₂ := by
    filter_upwards [Ioi_mem_nhds hgt] with r (hr : c < r); simp [spliceCurve, not_le.mpr hr]
  rw [show spliceCurve c y₁ y₂ t = y₂ t by simp [spliceCurve, not_le.mpr hgt]]
  exact (ht hmem).congr_of_eventuallyEq heq

private lemma eqOn_forwardSol_cell {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {k : ℕ} {a b : ℝ} {s : Fin (k + 2) → ℝ}
    {f : Fin (k + 1) → F → ℝ → F} {k_lip : ℝ → ℝ} {j : Fin (k + 1)} {y₀ c₀ : F} {z : ℝ → F}
    (hs : IsOrderedPartition a b s)
    (hfj : ODE.IsCaratheodoryLipschitzOn (fun t z ↦ f j z t) (s j.castSucc) (s j.succ) k_lip)
    (hz : IsSwitchedIVPSol s f y₀ z) (hc₀ : z (s j.castSucc) = c₀) :
    EqOn z (hfj.forwardSol c₀) (Icc (s j.castSucc) (s j.succ)) := by
  have hz_cont : ContinuousOn z (Icc (s j.castSucc) (s j.succ)) :=
    (hz.continuousOn hs).mono (Icc_subset_Icc (hs.mem_Icc _).1 (hs.mem_Icc _).2)
  have hz_sol :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (hs.castSucc_le_succ j) (hfj.integrableOn_comp hz_cont)).mp
      ⟨hz.absolutelyContinuousOnInterval_subinterval hs j, hz.ae_hasDerivAt_subinterval j⟩
  exact hfj.eqOn_forwardSol_of_eq_add_intervalIntegral hz_cont fun t ht ↦ hc₀ ▸ hz_sol t ht

/-- Piecewise Carathéodory forward existence and uniqueness on an ordered partition. -/
theorem existsUnique_switchedCaratheodory_forward {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {k : ℕ} {a b : ℝ} {s : Fin (k + 2) → ℝ}
    {f : Fin (k + 1) → F → ℝ → F} {k_lip : Fin (k + 1) → ℝ → ℝ}
    (hs : IsOrderedPartition a b s)
    (hf : ∀ j : Fin (k + 1),
      ODE.IsCaratheodoryLipschitzOn (fun t z ↦ f j z t) (s j.castSucc) (s j.succ) (k_lip j))
    (y₀ : F) :
    ∃ y : ℝ → F, IsSwitchedIVPSol s f y₀ y ∧
      ∀ z : ℝ → F, IsSwitchedIVPSol s f y₀ z → EqOn z y (Icc a b) := by
  induction k generalizing b with
  | zero =>
    refine ⟨(hf 0).forwardSol y₀, ⟨?_, (hf 0).forwardSol_initial y₀, fun j ↦ ?_⟩, fun z hz ↦ ?_⟩
    · simpa only [Fin.castSucc_zero, show (0 : Fin 1).succ = Fin.last 1 from rfl] using
        (hf 0).absolutelyContinuousOnInterval_forwardSol y₀
    · rw [Fin.eq_zero j]; exact (hf 0).ae_hasDerivAt_forwardSol y₀
    · simpa only [Fin.castSucc_zero, show (0 : Fin 1).succ = Fin.last 1 from rfl,
        hs.zero_eq, hs.last_eq] using
        eqOn_forwardSol_cell (j := 0) hs (hf 0) hz
          (by simpa only [Fin.castSucc_zero] using hz.initial_eq)
  | succ k ih =>
    let j_last : Fin (k + 2) := Fin.last (k + 1); let c := s j_last.castSucc
    let s_init : Fin (k + 2) → ℝ := fun i ↦ s i.castSucc
    have hs_init : IsOrderedPartition a c s_init := isOrderedPartition_iff.mpr
      ⟨by simpa only [s_init, Fin.castSucc_zero] using hs.zero_eq, rfl,
        fun _ _ hle ↦ hs.monotone (Fin.castSucc_le_castSucc_iff.mpr hle)⟩
    obtain ⟨y₁, hy₁, hy₁_uniq⟩ := ih hs_init fun j ↦ by
      simpa only [s_init, Fin.castSucc_succ] using hf j.castSucc
    let y₂ : ℝ → F := (hf j_last).forwardSol (y₁ c)
    have hmatch : y₁ c = y₂ c := ((hf j_last).forwardSol_initial (y₁ c)).symm
    have hcb : c ≤ b := by
      simpa only [c, j_last, Fin.succ_last, hs.last_eq] using hs.castSucc_le_succ j_last
    refine ⟨spliceCurve c y₁ y₂, ⟨?_, ?_, fun j ↦ ?_⟩, fun z hz ↦ ?_⟩
    · rw [hs.zero_eq, hs.last_eq]
      exact spliceCurve_ac hs_init.le_horizon hcb hmatch
        (hy₁.absolutelyContinuousOnInterval_of_partition hs_init)
        (by simpa only [c, j_last, Fin.succ_last, hs.last_eq] using
          (hf j_last).absolutelyContinuousOnInterval_forwardSol (y₁ c))
    · have h0c : s 0 ≤ c := hs.zero_eq ▸ hs_init.le_horizon
      simp only [spliceCurve, h0c, ↓reduceIte]
      simpa only [s_init, Fin.castSucc_zero] using hy₁.initial_eq
    · refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
      · exact spliceCurve_ae_hasDerivAt_right le_rfl ((hf j_last).ae_hasDerivAt_forwardSol (y₁ c))
      · refine spliceCurve_ae_hasDerivAt_left
          (hs.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j₀.succ))) ?_
        simpa only [s_init, Fin.castSucc_succ] using hy₁.ae_hasDerivAt_subinterval j₀
    · have hz_init : IsSwitchedIVPSol s_init (fun j ↦ f j.castSucc) y₀ z :=
        ⟨by simpa only [hs_init.zero_eq, hs_init.last_eq] using
            (hz.absolutelyContinuousOnInterval_of_partition hs).mono
              (by rw [uIcc_of_le hs_init.le_horizon, uIcc_of_le hs.le_horizon]
                  exact Icc_subset_Icc_right hcb),
         by simpa only [s_init, Fin.castSucc_zero] using hz.initial_eq,
         fun j ↦ by simpa only [s_init, Fin.castSucc_succ] using hz.ae_hasDerivAt_subinterval _⟩
      have heq₁ : EqOn z y₁ (Icc a c) := hy₁_uniq z hz_init
      have heq₂ : EqOn z y₂ (Icc c b) := by
        simpa only [c, j_last, Fin.succ_last, hs.last_eq] using
          eqOn_forwardSol_cell hs (hf j_last) hz (heq₁ ⟨hs_init.le_horizon, le_rfl⟩)
      intro t ht; rcases le_total t c with htc | hct
      · rw [spliceCurve_eqOn_left y₁ y₂ ⟨ht.1, htc⟩]; exact heq₁ ⟨ht.1, htc⟩
      · rw [spliceCurve_eqOn_right hmatch ⟨hct, ht.2⟩]; exact heq₂ ⟨hct, ht.2⟩

private lemma norm_sub_le_of_switchedIVPSol_ae {k : ℕ} {a b L : ℝ} {s : Fin (k + 2) → ℝ}
    {f₁ f₂ : Fin (k + 1) → E → ℝ → E} {x₁₀ x₂₀ : E} {x₁ x₂ : ℝ → E}
    (hs : IsOrderedPartition a b s)
    (hx₁ : IsSwitchedIVPSol s f₁ x₁₀ x₁) (hx₂ : IsSwitchedIVPSol s f₂ x₂₀ x₂) (hL : 0 ≤ L)
    (hbound : ∀ j : Fin (k + 1), ∀ᵐ t ∂volume.restrict (Icc (s j.castSucc) (s j.succ)),
      ‖f₁ j (x₁ t) t - f₂ j (x₂ t) t‖ ≤ L * ‖x₁ t - x₂ t‖) :
    ∀ t ∈ Icc a b, ‖x₁ t - x₂ t‖ ≤ Real.exp (L * (t - a)) * ‖x₁₀ - x₂₀‖ := by
  let w : ℝ → ℝ := fun t ↦ ‖x₁ t - x₂ t‖
  have hw_ac : AbsolutelyContinuousOnInterval w a b :=
    lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval
      ((hx₁.absolutelyContinuousOnInterval_of_partition hs).sub
        (hx₂.absolutelyContinuousOnInterval_of_partition hs))
  have hderiv : ∀ᵐ t ∂volume.restrict (Icc a b), deriv w t ≤ L * w t + 0 := by
    rw [hs.ae_restrict_Icc_iff]; intro j; rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hw_ac.ae_differentiableAt,
      (ae_restrict_iff' measurableSet_Icc).mp (hx₁.ae_hasDerivAt_subinterval j),
      (ae_restrict_iff' measurableSet_Icc).mp (hx₂.ae_hasDerivAt_subinterval j),
      (ae_restrict_iff' measurableSet_Icc).mp (hbound j)] with t hwd hd₁ hd₂ hbnd ht
    have htab : t ∈ Icc a b := ⟨(hs.mem_Icc _).1.trans ht.1, ht.2.trans (hs.mem_Icc _).2⟩
    have hle₁ : deriv w t ≤ ‖f₁ j (x₁ t) t - f₂ j (x₂ t) t‖ :=
      (le_abs_self _).trans (abs_deriv_norm_le_of_hasDerivAt ((hd₁ ht).sub (hd₂ ht))
        (hwd (uIcc_of_le hs.le_horizon ▸ htab)).hasDerivAt)
    simpa only [add_zero] using hle₁.trans (hbnd ht)
  intro t ht
  have hres := le_exp_mul_add_of_ae_deriv_le_Icc hL le_rfl hw_ac hderiv t ht
  have hwa : w a = ‖x₁₀ - x₂₀‖ := by
    dsimp only [w]; rw [← hs.zero_eq, hx₁.initial_eq, hx₂.initial_eq]
  simpa only [hwa, zero_mul, add_zero] using hres

/-- **Switched nonlinear IVP existence, tube invariance, perturbation bound, and uniqueness on an
ordered partition.** -/
theorem exists_switchedIVPSol_of_tubeLipschitz_ordered [CompleteSpace E] {k : ℕ}
    {a b ρ L : ℝ} {s : Fin (k + 2) → ℝ} {f : Fin (k + 1) → E → ℝ → E} {x₀ y₀ : E} {x : ℝ → E}
    (hs : IsOrderedPartition a b s) (hx : IsSwitchedIVPSol s f x₀ x) (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hf_cont : ∀ j : Fin (k + 1), ContinuousOn (fun q : E × ℝ ↦ f j q.1 q.2)
      {q : E × ℝ | q.2 ∈ Icc (s j.castSucc) (s j.succ) ∧ q.1 ∈ Metric.closedBall (x q.2) ρ})
    (hf_lip : ∀ j : Fin (k + 1), ∀ t ∈ Icc (s j.castSucc) (s j.succ),
      LipschitzOnWith (Real.toNNReal L) (fun χ ↦ f j χ t) (Metric.closedBall (x t) ρ))
    (hy₀ : Real.exp (L * (b - a)) * ‖x₀ - y₀‖ ≤ ρ) :
    ∃ y : ℝ → E, IsSwitchedIVPSol s f y₀ y ∧
      (∀ t ∈ Icc a b, y t ∈ Metric.closedBall (x t) ρ) ∧
      (∀ z : ℝ → E, IsSwitchedIVPSol s f y₀ z →
        (∀ t ∈ Icc a b, z t ∈ Metric.closedBall (x t) ρ) →
        (∀ t ∈ Icc a b, ‖z t - x t‖ ≤ Real.exp (L * (t - a)) * ‖y₀ - x₀‖) ∧
          EqOn z y (Icc a b)) ∧
      (Real.exp (L * (b - a)) * ‖x₀ - y₀‖ < ρ →
        ∀ z : ℝ → E, IsSwitchedIVPSol s f y₀ z → EqOn z y (Icc a b)) := by
  let f_ret : Fin (k + 1) → E → ℝ → E := fun j z t ↦ f j (ballRetract (x t) ρ z) t
  have hf_cara : ∀ j : Fin (k + 1), ODE.IsCaratheodoryLipschitzOn
      (fun t z ↦ f_ret j z t) (s j.castSucc) (s j.succ) (fun _ ↦ 2 * L) := fun j ↦ by
    have hsub : Icc (s j.castSucc) (s j.succ) ⊆ Icc a b :=
      Icc_subset_Icc (hs.mem_Icc _).1 (hs.mem_Icc _).2
    have hcont_z (z : E) : ContinuousOn (fun t ↦ f_ret j z t) (Icc (s j.castSucc) (s j.succ)) :=
      (hf_cont j).comp (((continuous_ballRetract_uncurry hρ).comp_continuousOn
        (((hx.continuousOn hs).mono hsub).prodMk continuousOn_const)).prodMk continuousOn_id)
        fun t ht ↦ ⟨ht, ballRetract_mem_closedBall (x t) hρ z⟩
    refine ⟨hs.castSucc_le_succ j, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ by positivity,
      fun z ↦ (hcont_z z).aestronglyMeasurable measurableSet_Icc,
      (hcont_z 0).integrableOn_Icc, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht z₁ z₂
    have hlip_t := (hf_lip j t ht).dist_le_mul (ballRetract (x t) ρ z₁)
      (ballRetract_mem_closedBall (x t) hρ z₁) (ballRetract (x t) ρ z₂)
      (ballRetract_mem_closedBall (x t) hρ z₂)
    have hret_lip := (lipschitzWith_two_ballRetract (x t) hρ).dist_le_mul z₁ z₂
    rw [Real.coe_toNNReal L hL, dist_eq_norm, dist_eq_norm] at hlip_t
    rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm] at hret_lip
    exact (hlip_t.trans (mul_le_mul_of_nonneg_left hret_lip hL)).trans_eq (by ring)
  obtain ⟨y, hy_ret, hy_uniq_ret⟩ := existsUnique_switchedCaratheodory_forward hs hf_cara y₀
  have hy_dist : ∀ t ∈ Icc a b, ‖y t - x t‖ ≤ Real.exp (L * (t - a)) * ‖y₀ - x₀‖ := by
    refine norm_sub_le_of_switchedIVPSol_ae (f₁ := f_ret) (f₂ := f) hs hy_ret hx hL fun j ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hlip_t := (hf_lip j t ht).dist_le_mul (ballRetract (x t) ρ (y t))
      (ballRetract_mem_closedBall (x t) hρ (y t)) (x t) (Metric.mem_closedBall_self hρ.le)
    rw [Real.coe_toNNReal L hL, dist_eq_norm, dist_eq_norm] at hlip_t
    exact hlip_t.trans (mul_le_mul_of_nonneg_left (norm_ballRetract_sub_le (x t) hρ (y t)) hL)
  have hy_tube : ∀ t ∈ Icc a b, y t ∈ Metric.closedBall (x t) ρ := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hexp_le := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hL)
    exact (hy_dist t ht).trans ((mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)).trans
      (norm_sub_rev y₀ x₀ ▸ hy₀))
  have hy_sol : IsSwitchedIVPSol s f y₀ y := by
    refine ⟨hy_ret.absolutelyContinuousOnInterval, hy_ret.initial_eq, fun j ↦ ?_⟩
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hy_ret.ae_hasDerivAt_subinterval j)]
      with t ht hmem
    simpa only [f_ret, ballRetract_eq_self hρ
      (hy_tube t ⟨(hs.mem_Icc _).1.trans hmem.1, hmem.2.trans (hs.mem_Icc _).2⟩)] using ht hmem
  have htube_prop : ∀ z : ℝ → E, IsSwitchedIVPSol s f y₀ z →
      (∀ t ∈ Icc a b, z t ∈ Metric.closedBall (x t) ρ) →
      (∀ t ∈ Icc a b, ‖z t - x t‖ ≤ Real.exp (L * (t - a)) * ‖y₀ - x₀‖) ∧ EqOn z y (Icc a b) := by
    intro z hz hz_tube
    have hz_ret : IsSwitchedIVPSol s f_ret y₀ z := by
      refine ⟨hz.absolutelyContinuousOnInterval, hz.initial_eq, fun j ↦ ?_⟩
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hz.ae_hasDerivAt_subinterval j)]
        with t ht hmem
      simpa only [f_ret, ballRetract_eq_self hρ
        (hz_tube t ⟨(hs.mem_Icc _).1.trans hmem.1, hmem.2.trans (hs.mem_Icc _).2⟩)] using ht hmem
    have heq : EqOn z y (Icc a b) := hy_uniq_ret z hz_ret
    exact ⟨fun t ht ↦ heq ht ▸ hy_dist t ht, heq⟩
  refine ⟨y, hy_sol, hy_tube, htube_prop, fun hstrict z hz ↦ ?_⟩
  suffices hz_tube : ∀ t ∈ Icc a b, z t ∈ Metric.closedBall (x t) ρ from
    (htube_prop z hz hz_tube).2
  by_contra hnot_tube; push Not at hnot_tube; rcases hnot_tube with ⟨t₁, ht₁, ht₁_out⟩
  rw [Metric.mem_closedBall, dist_eq_norm, not_le] at ht₁_out
  let φ : ℝ → ℝ := fun t ↦ ‖z t - x t‖ - ρ
  have hφ_cont : ContinuousOn φ (Icc a t₁) :=
    (((hz.continuousOn hs).sub (hx.continuousOn hs)).norm.sub continuousOn_const).mono
      (Icc_subset_Icc_right ht₁.2)
  have hφ_a : φ a < 0 := by
    have hexp_ge := Real.one_le_exp (mul_nonneg hL (sub_nonneg.mpr hs.le_horizon))
    have hinit : ‖z a - x a‖ = ‖x₀ - y₀‖ := by
      rw [← hs.zero_eq, hz.initial_eq, hx.initial_eq, norm_sub_rev]
    have hlt := (by rw [hinit, one_mul] : ‖z a - x a‖ = 1 * ‖x₀ - y₀‖).trans_le
      (mul_le_mul_of_nonneg_right hexp_ge (norm_nonneg _)) |>.trans_lt hstrict
    dsimp only [φ]; linarith
  let S : Set ℝ := {t ∈ Icc a t₁ | 0 ≤ φ t}
  have hS_ne : S.Nonempty := ⟨t₁, ⟨ht₁.1, le_rfl⟩, by dsimp only [φ]; linarith⟩
  have hS_comp : IsCompact S := by
    change IsCompact (Icc a t₁ ∩ φ ⁻¹' Ici 0)
    exact isCompact_Icc.of_isClosed_subset
      (hφ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  let tstar := sInf S
  have htstar_mem : tstar ∈ S := hS_comp.sInf_mem hS_ne
  have hatstar : a < tstar := htstar_mem.1.1.lt_of_ne' fun h_eq ↦ by
    have h0 : 0 ≤ φ a := h_eq ▸ htstar_mem.2; linarith
  have hφ_tstar_le : φ tstar ≤ 0 := by
    by_contra hpos; push Not at hpos
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hφ_cont tstar htstar_mem.1).preimage_mem_nhdsWithin (Ioi_mem_nhds hpos))
    let t' := max a (tstar - δ / 2)
    have ht'_lt : t' < tstar := max_lt hatstar (by linarith)
    have ht'_mem_Icc : t' ∈ Icc a t₁ := ⟨le_max_left _ _, ht'_lt.le.trans htstar_mem.1.2⟩
    have ht'_ball : t' ∈ Metric.ball tstar δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr ht'_lt)]
      linarith [le_max_right a (tstar - δ / 2)]
    exact ht'_lt.not_ge
      (csInf_le hS_comp.bddBelow ⟨ht'_mem_Icc, (hball ⟨ht'_ball, ht'_mem_Icc⟩).le⟩)
  have htstar_ab : tstar ∈ Icc a b := ⟨htstar_mem.1.1, htstar_mem.1.2.trans ht₁.2⟩
  have hz_tube_star : ∀ t ∈ Icc a tstar, z t ∈ Metric.closedBall (x t) ρ := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]; rcases ht.2.eq_or_lt with rfl | hlt
    · dsimp only [φ] at hφ_tstar_le; linarith
    · by_contra hgt; push Not at hgt
      exact hlt.not_ge (csInf_le hS_comp.bddBelow
        ⟨⟨ht.1, hlt.le.trans htstar_mem.1.2⟩, by dsimp only [φ]; linarith⟩)
  obtain ⟨hs_r, hx_r⟩ := clampScheduleRight_sol hx hs htstar_ab
  obtain ⟨_, hz_r⟩ := clampScheduleRight_sol hz hs htstar_ab
  have hgr_star := norm_sub_le_of_switchedIVPSol_ae hs_r hz_r hx_r hL
    (fun j ↦ by
      by_cases hdeg : tstar ≤ s j.castSucc
      · rw [min_eq_left hdeg, min_eq_left (hdeg.trans (hs.castSucc_le_succ j)), Icc_self,
          Measure.restrict_eq_zero.mpr (measure_singleton tstar)]; simp
      · rw [min_eq_right (le_of_not_ge hdeg)]
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have hlip_t := (hf_lip j t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩).dist_le_mul
          (z t) (hz_tube_star t ⟨(hs.mem_Icc _).1.trans ht.1, ht.2.trans (min_le_left _ _)⟩)
          (x t) (Metric.mem_closedBall_self hρ.le)
        rwa [Real.coe_toNNReal L hL, dist_eq_norm, dist_eq_norm] at hlip_t)
    tstar ⟨htstar_mem.1.1, le_rfl⟩
  have hexp_le :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right htstar_ab.2 a) hL)
  have hlt_rho : ‖z tstar - x tstar‖ < ρ :=
    hgr_star.trans (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)) |>.trans_lt
      (norm_sub_rev y₀ x₀ ▸ hstrict)
  have hge_rho : 0 ≤ φ tstar := htstar_mem.2; dsimp only [φ] at hge_rho; linarith

/-- **Switched nonlinear IVP existence, tube invariance, and perturbation bound on `[0, T]`.** -/
theorem exists_switchedIVPSol_of_tubeLipschitz [CompleteSpace E] {k : ℕ}
    {T ρ L : ℝ} {s : Fin (k + 2) → ℝ} {f : Fin (k + 1) → E → ℝ → E} {x₀ y₀ : E} {x : ℝ → E}
    (hs : IsSwitchSchedule T s) (hx : IsSwitchedIVPSol s f x₀ x) (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hf_cont : ∀ j : Fin (k + 1), ContinuousOn (fun q : E × ℝ ↦ f j q.1 q.2)
      {q : E × ℝ | q.2 ∈ Icc (s j.castSucc) (s j.succ) ∧ q.1 ∈ Metric.closedBall (x q.2) ρ})
    (hf_lip : ∀ j : Fin (k + 1), ∀ t ∈ Icc (s j.castSucc) (s j.succ),
      LipschitzOnWith (Real.toNNReal L) (fun χ ↦ f j χ t) (Metric.closedBall (x t) ρ))
    (hy₀ : Real.exp (L * T) * ‖x₀ - y₀‖ ≤ ρ) :
    ∃ y : ℝ → E, IsSwitchedIVPSol s f y₀ y ∧
      (∀ t ∈ Icc 0 T, y t ∈ Metric.closedBall (x t) ρ) ∧
      (∀ z : ℝ → E, IsSwitchedIVPSol s f y₀ z →
        (∀ t ∈ Icc 0 T, z t ∈ Metric.closedBall (x t) ρ) →
        (∀ t ∈ Icc 0 T, ‖z t - x t‖ ≤ Real.exp (L * t) * ‖y₀ - x₀‖) ∧ EqOn z y (Icc 0 T)) ∧
      (Real.exp (L * T) * ‖x₀ - y₀‖ < ρ →
        ∀ z : ℝ → E, IsSwitchedIVPSol s f y₀ z → EqOn z y (Icc 0 T)) := by
  simpa only [sub_zero] using exists_switchedIVPSol_of_tubeLipschitz_ordered
    hs.isOrderedPartition hx hρ hL hf_cont hf_lip (by simpa only [sub_zero] using hy₀)

/-- **Tail-interval switched IVP existence and perturbation bound on `[t₀, b]`.** -/
theorem exists_switchedIVPSol_of_tubeLipschitz_tail [CompleteSpace E] {k : ℕ}
    {a b t₀ ρ L : ℝ} {s : Fin (k + 2) → ℝ} {f : Fin (k + 1) → E → ℝ → E} {x₀ y₀ : E} {x : ℝ → E}
    (hs : IsOrderedPartition a b s) (hx : IsSwitchedIVPSol s f x₀ x)
    (ht₀ : t₀ ∈ Icc a b) (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hf_cont : ∀ j : Fin (k + 1), ContinuousOn (fun q : E × ℝ ↦ f j q.1 q.2)
      {q : E × ℝ | q.2 ∈ Icc (s j.castSucc) (s j.succ) ∧ q.1 ∈ Metric.closedBall (x q.2) ρ})
    (hf_lip : ∀ j : Fin (k + 1), ∀ t ∈ Icc (s j.castSucc) (s j.succ),
      LipschitzOnWith (Real.toNNReal L) (fun χ ↦ f j χ t) (Metric.closedBall (x t) ρ))
    (hy₀ : Real.exp (L * (b - t₀)) * ‖x t₀ - y₀‖ ≤ ρ) :
    ∃ y : ℝ → E, IsSwitchedIVPSol (clampSchedule t₀ s) f y₀ y ∧
      (∀ t ∈ Icc t₀ b, y t ∈ Metric.closedBall (x t) ρ) ∧
      (∀ z : ℝ → E, IsSwitchedIVPSol (clampSchedule t₀ s) f y₀ z →
        (∀ t ∈ Icc t₀ b, z t ∈ Metric.closedBall (x t) ρ) →
        (∀ t ∈ Icc t₀ b, ‖z t - x t‖ ≤ Real.exp (L * (t - t₀)) * ‖y₀ - x t₀‖) ∧
          EqOn z y (Icc t₀ b)) ∧
      (Real.exp (L * (b - t₀)) * ‖x t₀ - y₀‖ < ρ →
        ∀ z : ℝ → E, IsSwitchedIVPSol (clampSchedule t₀ s) f y₀ z → EqOn z y (Icc t₀ b)) := by
  classical
  let s' := clampSchedule t₀ s; have hs' : IsOrderedPartition t₀ b s' := hs.clampSchedule ht₀
  let f' : Fin (k + 1) → E → ℝ → E := fun j χ t ↦ if s j.succ ≤ t₀ then 0 else f j χ t
  have h_equiv (w₀ : E) (w : ℝ → E) : IsSwitchedIVPSol s' f' w₀ w ↔ IsSwitchedIVPSol s' f w₀ w := by
    simp only [isSwitchedIVPSol_iff]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
    by_cases hdeg : s j.succ ≤ t₀
    · rw [show s' j.castSucc = t₀ from max_eq_left ((hs.castSucc_le_succ j).trans hdeg),
        show s' j.succ = t₀ from max_eq_left hdeg, Icc_self,
        Measure.restrict_eq_zero.mpr (measure_singleton t₀)]; simp
    · simp only [f', hdeg, ↓reduceIte]
  have hf'_cont : ∀ j : Fin (k + 1), ContinuousOn (fun q : E × ℝ ↦ f' j q.1 q.2)
      {q : E × ℝ | q.2 ∈ Icc (s' j.castSucc) (s' j.succ) ∧ q.1 ∈ Metric.closedBall (x q.2) ρ} :=
    fun j ↦ by
      by_cases hdeg : s j.succ ≤ t₀
      · simp only [f', hdeg, ↓reduceIte]; exact continuousOn_const
      · simp only [f', hdeg, ↓reduceIte]
        have h2 : s' j.succ = s j.succ := max_eq_right (le_of_not_ge hdeg)
        exact (hf_cont j).mono fun q hq ↦ ⟨⟨(le_max_right t₀ _).trans hq.1.1, h2 ▸ hq.1.2⟩, hq.2⟩
  have hf'_lip : ∀ j : Fin (k + 1), ∀ t ∈ Icc (s' j.castSucc) (s' j.succ),
      LipschitzOnWith (Real.toNNReal L) (fun χ ↦ f' j χ t) (Metric.closedBall (x t) ρ) :=
    fun j t ht ↦ by
      by_cases hdeg : s j.succ ≤ t₀
      · simp only [f', hdeg, ↓reduceIte]
        exact ((LipschitzWith.const 0).weaken (zero_le)).lipschitzOnWith
      · simp only [f', hdeg, ↓reduceIte]
        have h2 : s' j.succ = s j.succ := max_eq_right (le_of_not_ge hdeg)
        exact hf_lip j t ⟨(le_max_right t₀ _).trans ht.1, h2 ▸ ht.2⟩
  obtain ⟨y, hy, hy_tube, h_uniq, h_strict⟩ := exists_switchedIVPSol_of_tubeLipschitz_ordered hs'
    ((h_equiv (x t₀) x).mpr (hx.clampSchedule hs ht₀)) hρ hL hf'_cont hf'_lip hy₀
  exact ⟨y, (h_equiv y₀ y).mp hy, hy_tube,
    fun z hz hz_tube ↦ h_uniq z ((h_equiv y₀ z).mpr hz) hz_tube,
    fun hs_lt z hz ↦ h_strict hs_lt z ((h_equiv y₀ z).mpr hz)⟩
/-- Direct initial-condition tube existence and exponential stability bound on `[0, T]`. -/
theorem exists_switchedIVPSol_and_norm_sub_le [CompleteSpace E] {k : ℕ}
    {T ρ L : ℝ} {s : Fin (k + 2) → ℝ} {f : Fin (k + 1) → E → ℝ → E} {x₀ y₀ : E} {x : ℝ → E}
    (hs : IsSwitchSchedule T s) (hx : IsSwitchedIVPSol s f x₀ x) (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hf_cont : ∀ j : Fin (k + 1), ContinuousOn (fun q : E × ℝ ↦ f j q.1 q.2)
      {q : E × ℝ | q.2 ∈ Icc (s j.castSucc) (s j.succ) ∧ q.1 ∈ Metric.closedBall (x q.2) ρ})
    (hf_lip : ∀ j : Fin (k + 1), ∀ t ∈ Icc (s j.castSucc) (s j.succ),
      LipschitzOnWith (Real.toNNReal L) (fun χ ↦ f j χ t) (Metric.closedBall (x t) ρ))
    (hy₀ : Real.exp (L * T) * ‖x₀ - y₀‖ ≤ ρ) :
    ∃ y : ℝ → E, IsSwitchedIVPSol s f y₀ y ∧
      (∀ t ∈ Icc 0 T, y t ∈ Metric.closedBall (x t) ρ) ∧
      (∀ t ∈ Icc 0 T, ‖y t - x t‖ ≤ Real.exp (L * t) * ‖y₀ - x₀‖) := by
  obtain ⟨y, hy, hy_tube, h_uniq, _⟩ :=
    exists_switchedIVPSol_of_tubeLipschitz hs hx hρ hL hf_cont hf_lip hy₀
  exact ⟨y, hy, hy_tube, (h_uniq y hy hy_tube).1⟩

end SwitchedIVP

section Witnesses
/-- Positive witness for `IsSwitchedIVPSol` on `ℝ`. -/
theorem witness_isSwitchedIVPSol_id :
    IsSwitchedIVPSol (uniformSwitchSchedule 0 1) (fun _ _ _ ↦ (1 : ℝ)) (0 : ℝ) (fun t : ℝ ↦ t) :=
  ⟨LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval,
   by simp, fun _ ↦ Eventually.of_forall fun t ↦ hasDerivAt_id' t⟩
/-- Negative witness for `IsSwitchedIVPSol` on `ℝ`. -/
theorem witness_not_isSwitchedIVPSol_const_one :
    ¬ IsSwitchedIVPSol (uniformSwitchSchedule 0 1) (fun _ _ _ ↦ (1 : ℝ)) (0 : ℝ)
      (fun _ : ℝ ↦ (1 : ℝ)) := by
  intro h; have h0 := h.initial_eq; norm_num at h0
end Witnesses

end Papers.arxiv_2011_10022
