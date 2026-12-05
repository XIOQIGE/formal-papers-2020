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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2007_09491.GrauertFunctions
public import Papers.arxiv_2007_09491.Metrics
public import Papers.arxiv_2007_09491.PuncturedPlane
public import Papers.arxiv_2007_09491.Theorem2
public import TauCeti.Analysis.Complex.LeviForm

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2007_09491.Curvature
import Papers.arxiv_2007_09491.Theorem1

/-!
# Source Discrepancy Proofs and Counterexamples for arXiv:2007.09491v2

This module compiles machine-checked disproofs and discrepancy theorems on the paper's genuine
carriers justifying the localized statement repairs documented in
`Papers/arxiv_2007_09491/README.md` (`## Formalization Notes`):

1. **Divergent lower limit in `U(t)` (`main.tex:102`)**: already proved in
   `GrauertFunctions.not_integrableOn_grauertV_div_self`, showing `τ ↦ grauertV τ / τ` is not
   integrable on `(0, t]` for any `t > 0` (repaired via `grauertUInt t = ∫ τ in 1..t, v(τ) / τ`).
2. **Boundary leaf-curvature limit in Theorem 1.2 (`main.tex:177`)**: along the first-coordinate
   punctured slice `firstCoordSlice N n hn w ⊆ D_w \ A` (`2 ≤ n ≤ N`, `w ∈ A ∩ 𝔹^N`), the leaf of
   `ambientSaddleVectorField` is a flat 1D punctured disk of radius `r = √(1 - ‖w‖²)` on which
   `bergmanLeafCurvature N n hn α z → -4 / (N + 1)` as `‖z‖ → 1⁻`
   (`tendsto_bergmanLeafCurvature_firstCoordSlice`). Since `bergmanLeafCurvature N n hn α z`
   converges to `-6 / (N + 1)` along `orthogSlice N n hn α w` (`α < 0`), no single limit exists as
   `‖z‖ → 1⁻` over all of `D_w \ A` (`not_exists_tendsto_bergmanLeafCurvature_sliceDw`), and in
   particular `¬ Tendsto (bergmanLeafCurvature N n hn α) ... (𝓝 (-6 / (N + 1)))`
   (`not_tendsto_bergmanLeafCurvature_sliceDw`).
3. **Omitted `u(t)⁻²` factor in `∂∂̄ log u(|z|²)` (`main.tex:480`)**: for every `z ∈ ℂ*` with
   `‖z‖ ≠ 1`, `(TauCeti.leviForm (fun w ↦ log (grauertU (‖w‖²))) z 1 1).re` is strictly unequal to
   the unscaled formula `((t - 1)² - t (log t)²) / (t³ (log t)⁴)` (`t = ‖z‖²`) printed in
   `main.tex:480` (`re_leviForm_log_grauertU_ne_unscaled_formula`).

All results are proved under standard Lean axioms.
-/

open Filter Function Metric Set Topology

namespace Papers.arxiv_2007_09491

public section

/-! ### Discrepancy in `main.tex:480`: Omitted `u(t)⁻²` Factor in `∂∂̄ log u(|z|²)` -/

/-- Because `grauertU` is strictly decreasing on `(0, ∞)` with `grauertU 1 = 1`, `grauertU t ≠ 1`
for every `t > 0` with `t ≠ 1`. -/
theorem grauertU_ne_one_of_ne_one {t : ℝ} (ht : 0 < t) (h1 : t ≠ 1) :
    grauertU t ≠ 1 := by
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · have hcont : ContinuousOn grauertU (Icc t 1) :=
      continuousOn_grauertU.mono fun s hs ↦ lt_of_lt_of_le ht hs.1
    have hdiff : ∀ s ∈ Ioo t 1, HasDerivAt grauertU (deriv grauertU s) s := fun s hs ↦
      (hasDerivAt_grauertU_integral (lt_trans ht hs.1)).deriv ▸
        hasDerivAt_grauertU_integral (lt_trans ht hs.1)
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope grauertU (deriv grauertU) hlt hcont hdiff
    have hc_neg : deriv grauertU c < 0 := deriv_grauertU_neg (lt_trans ht hc.1)
    rw [hmv, grauertU_one, div_neg_iff] at hc_neg
    have h1t : 0 < 1 - t := sub_pos.mpr hlt
    rcases hc_neg with ⟨_, hbad⟩ | ⟨hnum, _⟩ <;> linarith
  · have hcont : ContinuousOn grauertU (Icc 1 t) :=
      continuousOn_grauertU.mono fun s hs ↦ lt_of_lt_of_le zero_lt_one hs.1
    have hdiff : ∀ s ∈ Ioo 1 t, HasDerivAt grauertU (deriv grauertU s) s := fun s hs ↦
      (hasDerivAt_grauertU_integral (lt_trans zero_lt_one hs.1)).deriv ▸
        hasDerivAt_grauertU_integral (lt_trans zero_lt_one hs.1)
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope grauertU (deriv grauertU) hgt hcont hdiff
    have hc_neg : deriv grauertU c < 0 := deriv_grauertU_neg (lt_trans zero_lt_one hc.1)
    rw [hmv, grauertU_one, div_neg_iff] at hc_neg
    have ht1 : 0 < t - 1 := sub_pos.mpr hgt
    rcases hc_neg with ⟨_, hbad⟩ | ⟨hnum, _⟩ <;> linarith

/-- Discrepancy theorem for `main.tex:480`: for every `z ∈ ℂ*` with `‖z‖ ≠ 1`, the real part of
`∂∂̄ log u(|z|²)` is strictly unequal to the unscaled rational expression
`((t - 1)² - t (log t)²) / (t³ (log t)⁴)` (`t = ‖z‖²`) printed in `main.tex:480`. -/
theorem re_leviForm_log_grauertU_ne_unscaled_formula {z : ℂ} (hz : z ≠ 0) (h1 : ‖z‖ ≠ 1) :
    (TauCeti.leviForm (fun w : ℂ ↦ Real.log (grauertU (‖w‖ ^ 2))) z 1 1).re ≠
      ((‖z‖ ^ 2 - 1) ^ 2 - ‖z‖ ^ 2 * (Real.log (‖z‖ ^ 2)) ^ 2) /
        ((‖z‖ ^ 2) ^ 3 * (Real.log (‖z‖ ^ 2)) ^ 4) := by
  let t : ℝ := ‖z‖ ^ 2
  have ht : 0 < t := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have ht1 : t ≠ 1 := fun h ↦ h1
    ((sq_eq_one_iff.mp h).resolve_right (by linarith [norm_nonneg z]))
  have hlog : Real.log t ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ht ht1
  have hsub : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
  have hM_pos : 0 < puncturedPlaneTildeM1 t := puncturedPlaneTildeM1_pos ht ht1
  rw [puncturedPlaneTildeM1_def] at hM_pos
  have hlev := re_leviForm_log_grauertU_of_norm_ne_one hz h1
  dsimp only at hlev
  rw [hlev]
  change ((t - 1) ^ 2 - t * (Real.log t) ^ 2) / (t * (Real.log t) ^ 2 * (t - 1) ^ 2) ≠
    ((t - 1) ^ 2 - t * (Real.log t) ^ 2) / (t ^ 3 * (Real.log t) ^ 4)
  intro heq
  have hden1 : t * (Real.log t) ^ 2 * (t - 1) ^ 2 ≠ 0 := by positivity
  have hden2 : t ^ 3 * (Real.log t) ^ 4 ≠ 0 := by positivity
  rw [div_eq_div_iff hden1 hden2] at heq
  have hden_eq : t ^ 3 * (Real.log t) ^ 4 = t * (Real.log t) ^ 2 * (t - 1) ^ 2 :=
    mul_left_cancel₀ hM_pos.ne' heq
  have hsq_eq : (t - 1) ^ 2 = (t * Real.log t) ^ 2 := by
    apply mul_left_cancel₀ (mul_ne_zero ht.ne' (pow_ne_zero 2 hlog))
    linarith
  have hu_sq : (grauertU t) ^ 2 = 1 := by
    rw [grauertU_of_ne_one ht1, div_pow, hsq_eq,
      div_self (pow_ne_zero 2 (mul_ne_zero ht.ne' hlog))]
  have hu_one : grauertU t = 1 :=
    (sq_eq_one_iff.mp hu_sq).resolve_right (by linarith [grauertU_pos ht])
  exact grauertU_ne_one_of_ne_one ht ht1 hu_one

/-! ### Discrepancy in Theorem 1.2 (`main.tex:177`): First-Coordinate Axis Leaf Curvature -/

/-- First-coordinate punctured slice
`{z ∈ D_w \ A | ∀ i : Fin n, 0 < i.val → z_i = 0}` inside `D_w \ A`. -/
def firstCoordSlice (N n : ℕ) (hn : n ≤ N) (w : EuclideanSpace ℂ (Fin N)) :
    Set (EuclideanSpace ℂ (Fin N)) :=
  {z ∈ sliceDw N n w \ subspaceA N n hn |
    ∀ i : Fin n, 0 < i.val → coordProj N n hn z i = 0}

/-- Definitional expansion of `firstCoordSlice`. -/
theorem firstCoordSlice_def (N n : ℕ) (hn : n ≤ N) (w : EuclideanSpace ℂ (Fin N)) :
    firstCoordSlice N n hn w =
      {z ∈ sliceDw N n w \ subspaceA N n hn |
        ∀ i : Fin n, 0 < i.val → coordProj N n hn z i = 0} := by
  rfl

/-- Inclusion `firstCoordSlice N n hn w ⊆ sliceDw N n w \ subspaceA N n hn`. -/
theorem firstCoordSlice_subset_sliceDw_diff (N n : ℕ) (hn : n ≤ N)
    (w : EuclideanSpace ℂ (Fin N)) :
    firstCoordSlice N n hn w ⊆ sliceDw N n w \ subspaceA N n hn :=
  fun _ hz ↦ hz.1

/-- For `1 ≤ n ≤ N` and `w ∈ A ∩ 𝔹^N`, the boundary approach filter along `firstCoordSlice` is
nontrivial (`NeBot`). -/
theorem comap_norm_firstCoordSlice_neBot {N n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ N)
    {w : EuclideanSpace ℂ (Fin N)} (hw : w ∈ subspaceA N n hn ∩ unitBall N) :
    (comap norm (𝓝[<] (1 : ℝ)) ⊓ 𝓟 (firstCoordSlice N n hn w)).NeBot := by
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
  let i₀ : Fin n := ⟨0, hn1⟩
  let ζ : EuclideanSpace ℂ (Fin n) :=
    WithLp.toLp 2 fun i : Fin n ↦ if i = i₀ then (ρ : ℂ) else 0
  have hζ_sq : ‖ζ‖ ^ 2 = t₀ := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_eq_add_sum_compl i₀]
    have hrest : ∑ i ∈ ({i₀}ᶜ : Finset (Fin n)), ‖ζ i‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : i ≠ i₀ := Finset.mem_compl.mp hi ∘ Finset.mem_singleton.mpr
      have h0 : ζ i = 0 := by simp [ζ, hne]
      simp [h0]
    have hi0 : ζ i₀ = (ρ : ℂ) := by simp [ζ]
    rw [hrest, add_zero, hi0, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
      Real.sq_sqrt ht₀_pos.le]
  have hζ_ne : ζ ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero] at hζ_sq
    linarith
  have hζ_lt_r : ‖ζ‖ ^ 2 < sliceRadiusSq w := by
    rwa [hζ_sq, ← Real.sq_sqrt hr2_pos.le]
  let z := sliceEmbed N n hn w ζ
  have hz_sl := sliceEmbed_mem_sliceDw_diff hw.1 hζ_ne hζ_lt_r
  have hz_first : z ∈ firstCoordSlice N n hn w := by
    refine ⟨hz_sl, fun i hi ↦ ?_⟩
    rw [coordProj_sliceEmbed]
    have hne : i ≠ i₀ := fun h ↦ by
      have hv := congrArg Fin.val h
      dsimp only [i₀] at hv
      omega
    simp [ζ, hne]
  have hz_norm_sq : ‖z‖ ^ 2 = t₀ + ‖w‖ ^ 2 := by
    rw [norm_sq_sliceEmbed hw.1 ζ, hζ_sq]
  have hz_lt1 : ‖z‖ < 1 := mem_unitBall.mp hz_sl.1.1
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
  exact ⟨z, hsub (haV ⟨hz_gt_a, hz_lt1⟩), hz_first⟩

/-- Conformal metric factor `H(t) = 1 + t u(t)² + (N + 1) r² / (r² - t)²` along the
first-coordinate punctured disk leaf in `D_w \ A`. -/
noncomputable def firstCoordFactor (N : ℕ) (r t : ℝ) : ℝ :=
  puncturedPlaneRadial t + ((N : ℝ) + 1) * r ^ 2 / (r ^ 2 - t) ^ 2

/-- Definitional expansion of `firstCoordFactor`. -/
theorem firstCoordFactor_def (N : ℕ) (r t : ℝ) :
    firstCoordFactor N r t =
      puncturedPlaneRadial t + ((N : ℝ) + 1) * r ^ 2 / (r ^ 2 - t) ^ 2 := by
  rfl

/-- Gaussian curvature profile `-2 (H(t) (H'(t) + t H''(t)) - t H'(t)²) / H(t)³` along
`firstCoordSlice`. -/
noncomputable def firstCoordCurvProfile (N : ℕ) (r t : ℝ) : ℝ :=
  -2 * (firstCoordFactor N r t *
      (deriv (firstCoordFactor N r) t + t * deriv (deriv (firstCoordFactor N r)) t) -
    t * (deriv (firstCoordFactor N r) t) ^ 2) / (firstCoordFactor N r t) ^ 3

/-- Definitional expansion of `firstCoordCurvProfile`. -/
theorem firstCoordCurvProfile_def (N : ℕ) (r t : ℝ) :
    firstCoordCurvProfile N r t =
      -2 * (firstCoordFactor N r t *
          (deriv (firstCoordFactor N r) t + t * deriv (deriv (firstCoordFactor N r)) t) -
        t * (deriv (firstCoordFactor N r) t) ^ 2) / (firstCoordFactor N r t) ^ 3 := by
  rfl

private lemma contDiffOn_firstCoordFactor (N : ℕ) (r : ℝ) :
    ContDiffOn ℝ ⊤ (firstCoordFactor N r) (Ioo 0 (r ^ 2)) := by
  have h1 : ContDiffOn ℝ ⊤ puncturedPlaneRadial (Ioo 0 (r ^ 2)) :=
    contDiffOn_puncturedPlaneRadial.mono Ioo_subset_Ioi_self
  have hsub : ContDiffOn ℝ ⊤ (fun s : ℝ ↦ (r ^ 2 - s) ^ 2) (Ioo 0 (r ^ 2)) :=
    (contDiffOn_const.sub contDiffOn_id).pow 2
  have h2 : ContDiffOn ℝ ⊤ (fun s : ℝ ↦ ((N : ℝ) + 1) * r ^ 2 / (r ^ 2 - s) ^ 2)
      (Ioo 0 (r ^ 2)) :=
    contDiffOn_const.div hsub fun s hs ↦ pow_ne_zero 2 (sub_pos.mpr hs.2).ne'
  exact h1.add h2

private lemma firstCoordFactor_derivs (N : ℕ) {r t : ℝ} (ht : t ∈ Ioo 0 (r ^ 2)) :
    let c : ℝ := ((N : ℝ) + 1) * r ^ 2
    0 < firstCoordFactor N r t ∧
      deriv (firstCoordFactor N r) t =
        deriv puncturedPlaneRadial t + 2 * c / (r ^ 2 - t) ^ 3 ∧
      deriv (deriv (firstCoordFactor N r)) t =
        deriv (deriv puncturedPlaneRadial) t + 6 * c / (r ^ 2 - t) ^ 4 := by
  intro c
  have hpos : 0 < firstCoordFactor N r t := by
    rw [firstCoordFactor_def]
    have hA : 0 < puncturedPlaneRadial t := puncturedPlaneRadial_pos ht.1
    have hsub : 0 < r ^ 2 - t := sub_pos.mpr ht.2
    have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    positivity
  have hu_d : ∀ s ∈ Ioo 0 (r ^ 2),
      HasDerivAt (fun y : ℝ ↦ (r ^ 2 - y)⁻¹) (((r ^ 2 - s)⁻¹) ^ 2) s := by
    intro s hs
    have hsub_ne : r ^ 2 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
    have h1 : HasDerivAt (fun y : ℝ ↦ r ^ 2 - y) (-1) s := by
      simpa using (hasDerivAt_const s (r ^ 2)).fun_sub (hasDerivAt_id s)
    refine (h1.inv hsub_ne).congr_deriv ?_
    field_simp [hsub_ne]
  have hd1_on : ∀ s ∈ Ioo 0 (r ^ 2),
      HasDerivAt (firstCoordFactor N r)
        (deriv puncturedPlaneRadial s + 2 * c / (r ^ 2 - s) ^ 3) s := by
    intro s hs
    have hA_d : HasDerivAt puncturedPlaneRadial (deriv puncturedPlaneRadial s) s :=
      ((contDiffOn_puncturedPlaneRadial.contDiffAt
        (isOpen_Ioi.mem_nhds hs.1)).differentiableAt (by norm_num)).hasDerivAt
    have hb2 := ((hu_d s hs).pow 2).const_mul c
    have hb2' : HasDerivAt (fun y : ℝ ↦ c / (r ^ 2 - y) ^ 2) (2 * c / (r ^ 2 - s) ^ 3) s := by
      refine (hb2.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
      · simp [div_eq_mul_inv, inv_pow]
      · have hne : r ^ 2 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
        norm_num
        simp only [inv_eq_one_div]
        field_simp [hne]
    exact hA_d.fun_add hb2'
  have hd1 : deriv (firstCoordFactor N r) t =
      deriv puncturedPlaneRadial t + 2 * c / (r ^ 2 - t) ^ 3 :=
    (hd1_on t ht).deriv
  have hd2 : deriv (deriv (firstCoordFactor N r)) t =
      deriv (deriv puncturedPlaneRadial) t + 6 * c / (r ^ 2 - t) ^ 4 := by
    have hev : deriv (firstCoordFactor N r) =ᶠ[𝓝 t]
        fun s : ℝ ↦ deriv puncturedPlaneRadial s + 2 * c / (r ^ 2 - s) ^ 3 :=
      eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ (hd1_on s hs).deriv
    have hA_c2 : ContDiffOn ℝ 2 (deriv puncturedPlaneRadial) (Ioi 0) :=
      contDiffOn_puncturedPlaneRadial.deriv_of_isOpen isOpen_Ioi (by norm_num)
    have hA2_d : HasDerivAt (deriv puncturedPlaneRadial)
        (deriv (deriv puncturedPlaneRadial) t) t :=
      ((hA_c2.contDiffAt (isOpen_Ioi.mem_nhds ht.1)).differentiableAt (by norm_num)).hasDerivAt
    have hb3 := ((hu_d t ht).pow 3).const_mul (2 * c)
    have hb3' : HasDerivAt (fun y : ℝ ↦ 2 * c / (r ^ 2 - y) ^ 3)
        (6 * c / (r ^ 2 - t) ^ 4) t := by
      refine (hb3.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
      · simp [div_eq_mul_inv, inv_pow]
      · have hne : r ^ 2 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
        norm_num
        simp only [inv_eq_one_div]
        field_simp [hne]
        ring
    rw [hev.deriv_eq, (hA2_d.fun_add hb3').deriv]
  exact ⟨hpos, hd1, hd2⟩

private lemma firstCoord_density_algebra {s r2 u v N1 : ℝ} (hs : s ≠ 0) (hsub : r2 - s ≠ 0) :
    (1 + v / s + N1 / (r2 - s)) * s + (u ^ 2 - v / s ^ 2 + N1 / (r2 - s) ^ 2) * s ^ 2 =
      s * ((1 + s * u ^ 2) + N1 * r2 / (r2 - s) ^ 2) := by
  field_simp [hs, hsub]
  ring

private lemma firstCoord_curv_algebra {t h dh ddh : ℝ} (ht : t ≠ 0) (hh : h ≠ 0) :
    -2 * (t * h * (t * h + 3 * t ^ 2 * dh + t ^ 3 * ddh) - (t * h + t ^ 2 * dh) ^ 2) /
        (t * h) ^ 3 =
      -2 * (h * (dh + t * ddh) - t * dh ^ 2) / h ^ 3 := by
  field_simp [ht, hh]
  ring

private lemma firstCoord_scaled_algebra {t r2 a da dda c : ℝ} (hsub : r2 - t ≠ 0)
    (hh : a + c / (r2 - t) ^ 2 ≠ 0) (hsc : (r2 - t) ^ 2 * a + c ≠ 0) :
    -2 * (((r2 - t) ^ 2 * a + c) *
          ((r2 - t) * ((r2 - t) ^ 3 * da + 2 * c) + t * ((r2 - t) ^ 4 * dda + 6 * c)) -
        t * ((r2 - t) ^ 3 * da + 2 * c) ^ 2) /
        ((r2 - t) ^ 2 * a + c) ^ 3 =
      -2 * ((a + c / (r2 - t) ^ 2) *
          ((da + 2 * c / (r2 - t) ^ 3) + t * (dda + 6 * c / (r2 - t) ^ 4)) -
        t * (da + 2 * c / (r2 - t) ^ 3) ^ 2) / (a + c / (r2 - t) ^ 2) ^ 3 := by
  rw [div_eq_div_iff (pow_ne_zero 3 hsc) (pow_ne_zero 3 hh)]
  field_simp [hsub]

/-- Along `firstCoordSlice N n hn w` (`2 ≤ n ≤ N`, `w ∈ A ∩ 𝔹^N`), the leaf Gaussian curvature
`bergmanLeafCurvature N n hn α z` equals `firstCoordCurvProfile N (√(1 - ‖w‖²)) (‖π(z)‖²)`. -/
theorem bergmanLeafCurvature_eq_firstCoordCurvProfile {N n : ℕ} (hn2 : 2 ≤ n) (hn : n ≤ N)
    (α : ℝ) {w z : EuclideanSpace ℂ (Fin N)}
    (hw : w ∈ subspaceA N n hn ∩ unitBall N) (hz : z ∈ firstCoordSlice N n hn w) :
    bergmanLeafCurvature N n hn α z =
      firstCoordCurvProfile N (Real.sqrt (sliceRadiusSq w)) (‖coordProj N n hn z‖ ^ 2) := by
  let z₀ := coordProj N n hn z
  let t₀ : ℝ := ‖z₀‖ ^ 2
  let r : ℝ := Real.sqrt (sliceRadiusSq w)
  have hr2_pos : 0 < sliceRadiusSq w := sliceRadiusSq_pos hw.2
  have hr_sq : r ^ 2 = sliceRadiusSq w := Real.sq_sqrt hr2_pos.le
  have ht₀_pos : 0 < t₀ := sq_pos_of_pos (norm_pos_iff.mpr hz.1.2)
  have ht₀_lt : t₀ < r ^ 2 := by
    rw [hr_sq]
    exact norm_sq_coordProj_lt_sliceRadiusSq hw.1 hz.1.1
  have ht₀_mem : t₀ ∈ Ioo 0 (r ^ 2) := ⟨ht₀_pos, ht₀_lt⟩
  let Zt := saddleFlow n α z₀
  have hZt_smul (T : ℂ) : Zt T = Complex.exp T • z₀ := by
    ext i
    change saddleFlow n α z₀ T i = Complex.exp T * z₀ i
    rw [saddleFlow_apply]
    by_cases hi0 : i.val = 0
    · have hlt : i.val + 1 < n := by omega
      simp [hlt]
    · have hpos : 0 < i.val := Nat.pos_of_ne_zero hi0
      have hz0i : z₀ i = 0 := hz.2 i hpos
      simp [hz0i]
  have hdZt_eq (T : ℂ) : deriv Zt T = Zt T := by
    rw [deriv_saddleFlow, show saddleFlow n α z₀ T = Zt T from rfl, hZt_smul T]
    ext i
    change saddleVectorField n α (Complex.exp T • z₀) i = Complex.exp T * z₀ i
    rw [saddleVectorField_apply]
    by_cases hi0 : i.val = 0
    · have hlt : i.val + 1 < n := by omega
      simp [hlt]
    · have hpos : 0 < i.val := Nat.pos_of_ne_zero hi0
      have hz0i : z₀ i = 0 := hz.2 i hpos
      simp [hz0i]
  have hnorm_Zt (T : ℂ) : ‖Zt T‖ ^ 2 = t₀ * Real.exp (2 * T.re) := by
    rw [hZt_smul, norm_smul, Complex.norm_exp, mul_pow]
    have hexp2 : (Real.exp T.re) ^ 2 = Real.exp (2 * T.re) := by
      rw [sq, ← Real.exp_add, two_mul]
    rw [hexp2, mul_comm]
  have hinner_Zt (T : ℂ) : ‖inner ℂ (Zt T) (deriv Zt T)‖ ^ 2 = (‖Zt T‖ ^ 2) ^ 2 := by
    rw [hdZt_eq, inner_self_eq_norm_sq_to_K]
    simp [Complex.norm_real]
  let H := firstCoordFactor N r
  let F : ℝ → ℝ := fun x ↦ (t₀ * Real.exp x) * H (t₀ * Real.exp x)
  have hev_raw := pullbackDensity_grauertBergmanMetric_eventuallyEq hn α hw.1 hz.1
  dsimp only at hev_raw
  rw [← hr_sq] at hev_raw
  have hU_open : IsOpen {T : ℂ | t₀ * Real.exp (2 * T.re) < r ^ 2} :=
    isOpen_lt (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul Complex.continuous_re))) continuous_const
  have h0U : (0 : ℂ) ∈ {T : ℂ | t₀ * Real.exp (2 * T.re) < r ^ 2} := by
    simpa using ht₀_lt
  have hev_F : pullbackDensity (grauertBergmanMetric N n hn) (ambientSaddleFlow N n hn α z)
      =ᶠ[𝓝 (0 : ℂ)] fun w : ℂ ↦ F (2 * w.re) := by
    filter_upwards [hev_raw, hU_open.mem_nhds h0U] with T hT hT_lt
    rw [hT]
    change (1 + grauertV (‖Zt T‖ ^ 2) / ‖Zt T‖ ^ 2 + ((N : ℝ) + 1) / (r ^ 2 - ‖Zt T‖ ^ 2)) *
          ‖deriv Zt T‖ ^ 2 +
        ((grauertU (‖Zt T‖ ^ 2)) ^ 2 - grauertV (‖Zt T‖ ^ 2) / (‖Zt T‖ ^ 2) ^ 2 +
          ((N : ℝ) + 1) / (r ^ 2 - ‖Zt T‖ ^ 2) ^ 2) *
          ‖inner ℂ (Zt T) (deriv Zt T)‖ ^ 2 = F (2 * T.re)
    rw [hinner_Zt T, hdZt_eq T, hnorm_Zt T]
    let s : ℝ := t₀ * Real.exp (2 * T.re)
    change (1 + grauertV s / s + ((N : ℝ) + 1) / (r ^ 2 - s)) * s +
        ((grauertU s) ^ 2 - grauertV s / s ^ 2 + ((N : ℝ) + 1) / (r ^ 2 - s) ^ 2) * s ^ 2 =
      s * H s
    have hs_pos : 0 < s := mul_pos ht₀_pos (Real.exp_pos _)
    have hsub_ne : r ^ 2 - s ≠ 0 := (sub_pos.mpr hT_lt).ne'
    dsimp only [H]
    rw [firstCoordFactor_def, puncturedPlaneRadial_def]
    exact firstCoord_density_algebra hs_pos.ne' hsub_ne
  let g : ℝ → ℝ := fun x ↦ t₀ * Real.exp x
  have hg_c2 : ContDiff ℝ ⊤ g := contDiff_const.mul Real.contDiff_exp
  have hg0 : g 0 = t₀ := by simp [g]
  have hH_c3 : ContDiffOn ℝ 3 H (Ioo 0 (r ^ 2)) :=
    (contDiffOn_firstCoordFactor N r).of_le le_top
  have hF_c2 : ContDiffAt ℝ 2 F 0 := by
    have hHg : ContDiffAt ℝ 2 (H ∘ g) 0 :=
      ((hH_c3.contDiffAt (isOpen_Ioo.mem_nhds (hg0 ▸ ht₀_mem))).of_le (by norm_num)).comp 0
        (hg_c2.contDiffAt.of_le le_top)
    exact (hg_c2.contDiffAt.of_le le_top).mul hHg
  have hg_d (x : ℝ) : HasDerivAt g (g x) x := by
    simpa [g, mul_comm, mul_left_comm] using (Real.hasDerivAt_exp x).const_mul t₀
  have hdF_on : ∀ x : ℝ, g x ∈ Ioo 0 (r ^ 2) →
      HasDerivAt F (g x * H (g x) + (g x) ^ 2 * deriv H (g x)) x := by
    intro x hx
    have hHd : HasDerivAt H (deriv H (g x)) (g x) :=
      ((hH_c3.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt (by norm_num)).hasDerivAt
    have hcomp : HasDerivAt (fun y : ℝ ↦ H (g y)) (deriv H (g x) * g x) x :=
      hHd.comp x (hg_d x)
    exact ((hg_d x).mul hcomp).congr_deriv (by ring)
  have hdF0 : deriv F 0 = t₀ * H t₀ + t₀ ^ 2 * deriv H t₀ := by
    simpa [hg0] using (hdF_on 0 (by simpa [hg0] using ht₀_mem)).deriv
  have hddF0 : deriv (deriv F) 0 =
      t₀ * H t₀ + 3 * t₀ ^ 2 * deriv H t₀ + t₀ ^ 3 * deriv (deriv H) t₀ := by
    have hpre_open : IsOpen (g ⁻¹' Ioo 0 (r ^ 2)) :=
      isOpen_Ioo.preimage hg_c2.continuous
    have h0_pre : (0 : ℝ) ∈ g ⁻¹' Ioo 0 (r ^ 2) := by simpa [hg0] using ht₀_mem
    have hev_dF : deriv F =ᶠ[𝓝 (0 : ℝ)]
        fun x : ℝ ↦ F x + (g x) ^ 2 * deriv H (g x) :=
      eventually_of_mem (hpre_open.mem_nhds h0_pre) fun x hx ↦ (hdF_on x hx).deriv
    have hdH_c2 : ContDiffOn ℝ 2 (deriv H) (Ioo 0 (r ^ 2)) :=
      hH_c3.deriv_of_isOpen isOpen_Ioo (by norm_num)
    have hdH_d0 : HasDerivAt (deriv H) (deriv (deriv H) (g 0)) (g 0) :=
      ((hdH_c2.contDiffAt (isOpen_Ioo.mem_nhds (hg0 ▸ ht₀_mem))).differentiableAt
        (by norm_num)).hasDerivAt
    have hcomp2 : HasDerivAt (fun x : ℝ ↦ deriv H (g x)) (deriv (deriv H) (g 0) * g 0) 0 :=
      hdH_d0.comp 0 (hg_d 0)
    have hg2_d0 : HasDerivAt (fun x : ℝ ↦ (g x) ^ 2) (2 * (g 0) ^ 2) 0 :=
      ((hg_d 0).pow 2).congr_deriv (by ring)
    have hprod_d0 : HasDerivAt (fun x : ℝ ↦ (g x) ^ 2 * deriv H (g x))
        (2 * (g 0) ^ 2 * deriv H (g 0) + (g 0) ^ 2 * (deriv (deriv H) (g 0) * g 0)) 0 :=
      hg2_d0.mul hcomp2
    have hF_d0 := hdF_on 0 h0_pre
    have hsum_d0 : HasDerivAt (fun x : ℝ ↦ F x + (g x) ^ 2 * deriv H (g x))
        ((g 0 * H (g 0) + (g 0) ^ 2 * deriv H (g 0)) +
          (2 * (g 0) ^ 2 * deriv H (g 0) + (g 0) ^ 2 * (deriv (deriv H) (g 0) * g 0))) 0 :=
      hF_d0.fun_add hprod_d0
    rw [hev_dF.deriv_eq, hsum_d0.deriv]
    simp only [hg0]
    ring
  obtain ⟨hH_pos, _, _⟩ := firstCoordFactor_derivs N ht₀_mem
  rw [bergmanLeafCurvature_def, conformalGaussianCurvature_congr_of_eventuallyEq hev_F,
    conformalGaussianCurvature_of_re_comp hF_c2, hdF0, hddF0, firstCoordCurvProfile_def]
  have hF0 : F 0 = t₀ * H t₀ := by simp [F]
  rw [hF0]
  dsimp only [H]
  exact firstCoord_curv_algebra ht₀_pos.ne' hH_pos.ne'

/-- As `t → (r²)⁻` (`r > 0`), `firstCoordCurvProfile N r t → -4 / (N + 1)`. -/
theorem tendsto_firstCoordCurvProfile_r_sq (N : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (firstCoordCurvProfile N r) (𝓝[<] (r ^ 2)) (𝓝 (-4 / ((N : ℝ) + 1))) := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  let c : ℝ := ((N : ℝ) + 1) * r ^ 2
  have hc_pos : 0 < c := by positivity
  let A := puncturedPlaneRadial
  have hA_cont : ContinuousAt A (r ^ 2) :=
    contDiffOn_puncturedPlaneRadial.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hr2)
  have hdA_c2 : ContDiffOn ℝ 2 (deriv A) (Ioi 0) :=
    contDiffOn_puncturedPlaneRadial.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hdA_cont : ContinuousAt (deriv A) (r ^ 2) :=
    hdA_c2.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hr2)
  have hddA_cont : ContinuousAt (deriv (deriv A)) (r ^ 2) :=
    (hdA_c2.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).continuousAt
      (isOpen_Ioi.mem_nhds hr2)
  have ht_lim : Tendsto (fun t : ℝ ↦ t) (𝓝[<] (r ^ 2)) (𝓝 (r ^ 2)) :=
    continuousWithinAt_id
  have hd_lim : Tendsto (fun t : ℝ ↦ r ^ 2 - t) (𝓝[<] (r ^ 2)) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := r ^ 2)).sub ht_lim
    rwa [sub_self] at h
  have hA_lim : Tendsto A (𝓝[<] (r ^ 2)) (𝓝 (A (r ^ 2))) :=
    hA_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hdA_lim : Tendsto (deriv A) (𝓝[<] (r ^ 2)) (𝓝 (deriv A (r ^ 2))) :=
    hdA_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hddA_lim : Tendsto (deriv (deriv A)) (𝓝[<] (r ^ 2)) (𝓝 (deriv (deriv A) (r ^ 2))) :=
    hddA_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hH_sc : Tendsto (fun t : ℝ ↦ (r ^ 2 - t) ^ 2 * A t + c) (𝓝[<] (r ^ 2)) (𝓝 c) := by
    have h := ((hd_lim.pow 2).mul hA_lim).add (tendsto_const_nhds (x := c))
    rwa [show (0 : ℝ) ^ 2 * A (r ^ 2) + c = c by ring] at h
  have hdH_sc : Tendsto (fun t : ℝ ↦ (r ^ 2 - t) ^ 3 * deriv A t + 2 * c)
      (𝓝[<] (r ^ 2)) (𝓝 (2 * c)) := by
    have h := ((hd_lim.pow 3).mul hdA_lim).add (tendsto_const_nhds (x := 2 * c))
    rwa [show (0 : ℝ) ^ 3 * deriv A (r ^ 2) + 2 * c = 2 * c by ring] at h
  have hddH_sc : Tendsto (fun t : ℝ ↦ (r ^ 2 - t) ^ 4 * deriv (deriv A) t + 6 * c)
      (𝓝[<] (r ^ 2)) (𝓝 (6 * c)) := by
    have h := ((hd_lim.pow 4).mul hddA_lim).add (tendsto_const_nhds (x := 6 * c))
    rwa [show (0 : ℝ) ^ 4 * deriv (deriv A) (r ^ 2) + 6 * c = 6 * c by ring] at h
  have hnum : Tendsto (fun t : ℝ ↦
      -2 * (((r ^ 2 - t) ^ 2 * A t + c) *
          ((r ^ 2 - t) * ((r ^ 2 - t) ^ 3 * deriv A t + 2 * c) +
            t * ((r ^ 2 - t) ^ 4 * deriv (deriv A) t + 6 * c)) -
        t * ((r ^ 2 - t) ^ 3 * deriv A t + 2 * c) ^ 2))
      (𝓝[<] (r ^ 2)) (𝓝 (-4 * r ^ 2 * c ^ 2)) := by
    have h := (tendsto_const_nhds (x := (-2 : ℝ))).mul
      ((hH_sc.mul ((hd_lim.mul hdH_sc).add (ht_lim.mul hddH_sc))).sub
        (ht_lim.mul (hdH_sc.pow 2)))
    rwa [show (-2 : ℝ) * (c * (0 * (2 * c) + r ^ 2 * (6 * c)) - r ^ 2 * (2 * c) ^ 2) =
      -4 * r ^ 2 * c ^ 2 by ring] at h
  have hden : Tendsto (fun t : ℝ ↦ ((r ^ 2 - t) ^ 2 * A t + c) ^ 3)
      (𝓝[<] (r ^ 2)) (𝓝 (c ^ 3)) := hH_sc.pow 3
  have hquot := hnum.div hden (pow_ne_zero 3 hc_pos.ne')
  have hval : -4 * r ^ 2 * c ^ 2 / c ^ 3 = -4 / ((N : ℝ) + 1) := by
    dsimp only [c]
    have hN : ((N : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hr2.ne', hN]
  rw [hval] at hquot
  refine hquot.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hr2] with t ht
  dsimp only [Pi.div_apply, A]
  obtain ⟨hH_pos, hd1, hd2⟩ := firstCoordFactor_derivs N ht
  have hsub_ne : r ^ 2 - t ≠ 0 := (sub_pos.mpr ht.2).ne'
  have hsc_ne : (r ^ 2 - t) ^ 2 * puncturedPlaneRadial t + c ≠ 0 := by
    have heq : (r ^ 2 - t) ^ 2 * puncturedPlaneRadial t + c =
        (r ^ 2 - t) ^ 2 * firstCoordFactor N r t := by
      rw [firstCoordFactor_def]
      dsimp only [c]
      field_simp [hsub_ne]
    rw [heq]
    exact mul_ne_zero (pow_ne_zero 2 hsub_ne) hH_pos.ne'
  rw [firstCoordCurvProfile_def, hd1, hd2, firstCoordFactor_def]
  rw [firstCoordFactor_def] at hH_pos
  exact firstCoord_scaled_algebra hsub_ne hH_pos.ne' hsc_ne

/-- Along `firstCoordSlice N n hn w` (`2 ≤ n ≤ N`, `w ∈ A ∩ 𝔹^N`), the leaf Gaussian curvature
`bergmanLeafCurvature N n hn α z` converges to `-4 / (N + 1)` as `‖z‖ → 1⁻`. -/
theorem tendsto_bergmanLeafCurvature_firstCoordSlice {N n : ℕ} (hn2 : 2 ≤ n) (hn : n ≤ N)
    (α : ℝ) {w : EuclideanSpace ℂ (Fin N)} (hw : w ∈ subspaceA N n hn ∩ unitBall N) :
    Tendsto (bergmanLeafCurvature N n hn α)
      (comap norm (𝓝[<] (1 : ℝ)) ⊓ 𝓟 (firstCoordSlice N n hn w))
      (𝓝 (-4 / ((N : ℝ) + 1))) := by
  let r := Real.sqrt (sliceRadiusSq w)
  have hr2_pos : 0 < sliceRadiusSq w := sliceRadiusSq_pos hw.2
  have hr : 0 < r := Real.sqrt_pos.mpr hr2_pos
  have hr_sq : r ^ 2 = sliceRadiusSq w := Real.sq_sqrt hr2_pos.le
  have hnorm_sq : Tendsto (fun z : EuclideanSpace ℂ (Fin N) ↦ ‖z‖ ^ 2)
      (comap norm (𝓝[<] (1 : ℝ)) ⊓ 𝓟 (firstCoordSlice N n hn w)) (𝓝 (1 : ℝ)) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 ((1 : ℝ) ^ 2)) :=
      ((continuous_pow 2).tendsto 1).mono_left nhdsWithin_le_nhds
    rw [one_pow] at h1
    exact (h1.comp tendsto_comap).mono_left inf_le_left
  have hproj_tend : Tendsto (fun z : EuclideanSpace ℂ (Fin N) ↦ ‖coordProj N n hn z‖ ^ 2)
      (comap norm (𝓝[<] (1 : ℝ)) ⊓ 𝓟 (firstCoordSlice N n hn w)) (𝓝[<] (r ^ 2)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hsub : Tendsto (fun z : EuclideanSpace ℂ (Fin N) ↦ ‖z‖ ^ 2 - ‖w‖ ^ 2)
          (comap norm (𝓝[<] (1 : ℝ)) ⊓ 𝓟 (firstCoordSlice N n hn w))
          (𝓝 (1 - ‖w‖ ^ 2)) := hnorm_sq.sub tendsto_const_nhds
      rw [← sliceRadiusSq_def, ← hr_sq] at hsub
      refine hsub.congr' ?_
      filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
      linarith [norm_sq_eq_coordProj_add_of_mem_sliceDw hw.1 hz.1.1]
    · filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
      rw [hr_sq]
      exact norm_sq_coordProj_lt_sliceRadiusSq hw.1 hz.1.1
  have hcomp := (tendsto_firstCoordCurvProfile_r_sq N hr).comp hproj_tend
  refine hcomp.congr' ?_
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with z hz
  exact (bergmanLeafCurvature_eq_firstCoordCurvProfile hn2 hn α hw hz).symm

/-- **Source Discrepancy 2 (`main.tex:177`)**: for `2 ≤ n ≤ N`, `α < 0`, and `w ∈ A ∩ 𝔹^N`, the
leaf Gaussian curvature `bergmanLeafCurvature N n hn α` has no limit as `‖z‖ → 1⁻` over the full
punctured slice `D_w \ A` (because it tends to `-6 / (N + 1)` along `orthogSlice` and to
`-4 / (N + 1)` along `firstCoordSlice`). -/
theorem not_exists_tendsto_bergmanLeafCurvature_sliceDw {N n : ℕ} (hn2 : 2 ≤ n) (hn : n ≤ N)
    {α : ℝ} (hα : α < 0) {w : EuclideanSpace ℂ (Fin N)}
    (hw : w ∈ subspaceA N n hn ∩ unitBall N) (L : ℝ) :
    ¬ Tendsto (bergmanLeafCurvature N n hn α)
        (comap norm (𝓝[<] (1 : ℝ)) ⊓ 𝓟 (sliceDw N n w \ subspaceA N n hn)) (𝓝 L) := by
  intro hfull
  have horth_sub : orthogSlice N n hn α w ⊆ sliceDw N n w \ subspaceA N n hn :=
    fun _ hz ↦ hz.1
  have hfirst_sub : firstCoordSlice N n hn w ⊆ sliceDw N n w \ subspaceA N n hn :=
    firstCoordSlice_subset_sliceDw_diff N n hn w
  have hL_orth : Tendsto (bergmanLeafCurvature N n hn α)
      (comap norm (𝓝[<] (1 : ℝ)) ⊓ 𝓟 (orthogSlice N n hn α w)) (𝓝 L) :=
    hfull.mono_left (inf_le_inf_left _ (principal_mono.mpr horth_sub))
  have hL_first : Tendsto (bergmanLeafCurvature N n hn α)
      (comap norm (𝓝[<] (1 : ℝ)) ⊓ 𝓟 (firstCoordSlice N n hn w)) (𝓝 L) :=
    hfull.mono_left (inf_le_inf_left _ (principal_mono.mpr hfirst_sub))
  have hne_orth : (comap norm (𝓝[<] (1 : ℝ)) ⊓ 𝓟 (orthogSlice N n hn α w)).NeBot :=
    comap_norm_orthogSlice_neBot hn2 hn hα hw
  have hne_first : (comap norm (𝓝[<] (1 : ℝ)) ⊓ 𝓟 (firstCoordSlice N n hn w)).NeBot :=
    comap_norm_firstCoordSlice_neBot (by omega) hn hw
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let m : ℝ := -5 / ((N : ℝ) + 1)
  have hm_gt : -6 / ((N : ℝ) + 1) < m := by
    dsimp only [m]
    rw [div_lt_div_iff_of_pos_right hN]
    norm_num
  have hm_lt : m < -4 / ((N : ℝ) + 1) := by
    dsimp only [m]
    rw [div_lt_div_iff_of_pos_right hN]
    norm_num
  rcases le_or_gt L m with hLm | hLm
  · let m' : ℝ := (m + -4 / ((N : ℝ) + 1)) / 2
    have hL_lt : L < m' := by dsimp only [m']; linarith
    have hm'_lt : m' < -4 / ((N : ℝ) + 1) := by dsimp only [m']; linarith
    have hmem1 := hL_first (Iio_mem_nhds hL_lt)
    have hmem2 := tendsto_bergmanLeafCurvature_firstCoordSlice hn2 hn α hw (Ioi_mem_nhds hm'_lt)
    obtain ⟨z, hz1, hz2⟩ := hne_first.nonempty_of_mem (inter_mem hmem1 hmem2)
    change bergmanLeafCurvature N n hn α z < m' at hz1
    change m' < bergmanLeafCurvature N n hn α z at hz2
    linarith
  · have hmem1 := hL_orth (Ioi_mem_nhds hLm)
    have hmem2 := tendsto_bergmanLeafCurvature_orthogSlice hn2 hn hα hw (Iio_mem_nhds hm_gt)
    obtain ⟨z, hz1, hz2⟩ := hne_orth.nonempty_of_mem (inter_mem hmem1 hmem2)
    change m < bergmanLeafCurvature N n hn α z at hz1
    change bergmanLeafCurvature N n hn α z < m at hz2
    linarith

/-- Disproof of the un-sliced boundary leaf-curvature statement in Theorem 1.2 (`main.tex:177`):
for `2 ≤ n ≤ N`, `α < 0`, and `w ∈ A ∩ 𝔹^N`, `bergmanLeafCurvature N n hn α` does not converge to
`-6 / (N + 1)` as `‖z‖ → 1⁻` over all of `D_w \ A`. -/
theorem not_tendsto_bergmanLeafCurvature_sliceDw {N n : ℕ} (hn2 : 2 ≤ n) (hn : n ≤ N)
    {α : ℝ} (hα : α < 0) {w : EuclideanSpace ℂ (Fin N)}
    (hw : w ∈ subspaceA N n hn ∩ unitBall N) :
    ¬ Tendsto (bergmanLeafCurvature N n hn α)
        (comap norm (𝓝[<] (1 : ℝ)) ⊓ 𝓟 (sliceDw N n w \ subspaceA N n hn))
        (𝓝 (-6 / ((N : ℝ) + 1))) :=
  not_exists_tendsto_bergmanLeafCurvature_sliceDw hn2 hn hα hw (-6 / ((N : ℝ) + 1))

end

end Papers.arxiv_2007_09491
