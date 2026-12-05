module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Bakharev, A. Enin, K. Kalinin, Yu.
   Petrova, N. Rastegaev, S. Tikhomirov, "Optimal polymer slugs injection profiles",
   arXiv:2012.03114, https://arxiv.org/abs/2012.03114, DOI:
   https://doi.org/10.1016/j.cam.2022.115042. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03114.Compactness

import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-!
# Transverse Flow Equilibrium (TFE) Optimal Polymer Injection Profiles

Formalization of the transverse flow equilibrium (TFE) mixing-zone model from Sections 2–4 of
F. Bakharev, A. Enin, K. Kalinin, Yu. Petrova, N. Rastegaev, and S. Tikhomirov, *Optimal polymer
slugs injection profiles* (`arXiv:2012.03114`).

## Main declarations

* `Papers.arxiv_2012_03114.meanMobility`, `Papers.arxiv_2012_03114.tfeFrontVel`,
`Papers.arxiv_2012_03114.tfeBackVel`:
  interval mean mobility $\widebar{m}(a, b) = \int_0^1 m((1 - s)a + sb)\,ds$ and pessimistic TFE
  leading/trailing edge velocities, with continuity, positivity, strict
  monotonicity, and convex-combination properties.
* `Papers.arxiv_2012_03114.tfe_equalityCumulTime_succ`,
`Papers.arxiv_2012_03114.tfe_admissible`: telescopic
  switching-time formula $T_j = 1 - m(c_{\max}) / \widebar{m}(c_j, c_{j+1})$ and
  admissibility on every strict concentration partition.
* `Papers.arxiv_2012_03114.tfeStepGain`, `Papers.arxiv_2012_03114.tfeStepGain_pos`,
  `Papers.arxiv_2012_03114.tfe_boundaryVolume_sub_insertPoint`,
  `Papers.arxiv_2012_03114.tfe_exists_isOptimalConfig`,
  `Papers.arxiv_2012_03114.tfe_exists_gain_succ`: exact
  refinement volume drop $\Delta_k$ via convexity of $x \mapsto x^{-1}$, existence of optimal
  $n$-configurations for all $n \ge 1$, and Lemma `\ref{lm2}` with modulus
  `gapMinGain c_min c_max (tfeStepGain m c_max)`.
* `Papers.arxiv_2012_03114.tfe_partitionMesh_tendsto_zero`,
`Papers.arxiv_2012_03114.tfe_tendsto_limitingProfile`,
  `Papers.arxiv_2012_03114.tfe_tendsto_limitingProfile_of_viscosity`,
  `Papers.arxiv_2012_03114.tfe_tendsto_polymerVolume`,
  `Papers.arxiv_2012_03114.tfe_tendsto_polymerGain`: mesh
  decay, pointwise convergence to $\mathcal{T}^\infty(c) = 1 - m(c_{\max}) / m(c)
  = 1 - \mu(c) / \mu(c_{\max})$, and convergence of optimal polymer
  volumes and relative polymer gains.

## Source correspondence

* `02-ProblemStatement.tex`, Section 2 (`lines 83–92, 120–126`):
  - `lines 83–92`, `\label{03-Otto}`: `meanMobility`, `meanMobility_eq_intervalIntegral`,
    `tfeFrontVel`, `tfeBackVel`.
  - `lines 120–126`, `\label{02-main_theorem}`: `tfe_tendsto_limitingProfile`,
    `tfe_tendsto_limitingProfile_of_viscosity`.
* `06-New-proof.tex`, Section 3 (`lines 24–79, 157–210`):
  - `lines 49–55`, `\label{Tj-TFE}`: `tfe_equalityCumulTime_succ`, `tfe_admissible`.
  - `lines 24–79`, `\label{lm-varphi}`: `tfeStepGain`, `tfeStepGain_pos`,
    `tfe_boundaryVolume_sub_insertPoint`, `tfe_exists_isOptimalConfig`, `tfe_exists_gain_succ`.
  - `lines 157–210`, `\label{lm3}`: `tfe_partitionMesh_tendsto_zero`,
    `tfe_tendsto_limitingProfile`.
* `05-NumericalSolution.tex`, Section 4 (`lines 8–16`):
  `tfe_tendsto_polymerVolume`, `tfe_tendsto_polymerGain`.

## Formalization Notes

None. Note that `02-ProblemStatement.tex` (`line 90`) writes $\widebar{m}(a, b) =
\frac{1}{b - a} \int_a^b m(c)\,dc$ for $a \ne b$; defining `meanMobility` via the affine
$[0, 1]$-parameterization $\int_0^1 m((1 - s)a + sb)\,ds$ removes the removable singularity on the
diagonal $a = b$ while agreeing with $(b - a)^{-1} \int_a^b m(c)\,dc$ whenever $a \ne b$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2012_03114

/-! ### 1. Mean mobility and TFE velocities -/

/-- Mean mobility $\widebar{m}(a, b) = \int_0^1 m((1 - s)a + sb)\,ds$ on the segment between `a`
and `b`, extending $(b - a)^{-1} \int_a^b m(c)\,dc$ continuously to the diagonal $a = b$
(`02-ProblemStatement.tex`, line 90). -/
noncomputable def meanMobility (m : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, m ((1 - s) * a + s * b)

/-- Definitional unfolding of `meanMobility`. -/
theorem meanMobility_def (m : ℝ → ℝ) (a b : ℝ) :
    meanMobility m a b = ∫ s in (0 : ℝ)..1, m ((1 - s) * a + s * b) := rfl

@[simp, grind =]
theorem meanMobility_self (m : ℝ → ℝ) (x : ℝ) : meanMobility m x x = m x := by
  have heq : (fun s : ℝ ↦ m ((1 - s) * x + s * x)) = fun _ ↦ m x := by
    ext s
    congr 1
    ring
  rw [meanMobility_def, heq, intervalIntegral.integral_const, sub_zero, one_smul]

/-- Symmetry of `meanMobility` in its endpoints. -/
theorem meanMobility_comm (m : ℝ → ℝ) (a b : ℝ) :
    meanMobility m a b = meanMobility m b a := by
  rw [meanMobility_def, meanMobility_def]
  have h : (fun s : ℝ ↦ m ((1 - s) * a + s * b)) =
      fun s ↦ m ((1 - (1 - s)) * b + (1 - s) * a) := by
    ext s
    congr 1
    ring
  rw [h, intervalIntegral.integral_comp_sub_left (fun t ↦ m ((1 - t) * b + t * a)) 1]
  norm_num

/-- Integral-average formula for `meanMobility` when `a ≠ b` (`02-ProblemStatement.tex`,
line 90). -/
theorem meanMobility_eq_intervalIntegral (m : ℝ → ℝ) {a b : ℝ} (hab : a ≠ b) :
    meanMobility m a b = (b - a)⁻¹ * ∫ c in a..b, m c := by
  rw [meanMobility_def]
  have heq : (fun s : ℝ ↦ m ((1 - s) * a + s * b)) = fun s ↦ m (a + (b - a) * s) := by
    ext s
    congr 1
    ring
  rw [heq, intervalIntegral.integral_comp_add_mul m (sub_ne_zero.mpr hab.symm) a]
  simp [smul_eq_mul]

/-- Symmetric integral-average formula `(a - b)⁻¹ * ∫ c in b..a, m c` when `a ≠ b`. -/
theorem meanMobility_eq_intervalIntegral_symm (m : ℝ → ℝ) {a b : ℝ} (hab : a ≠ b) :
    meanMobility m a b = (a - b)⁻¹ * ∫ c in b..a, m c := by
  rw [meanMobility_comm, meanMobility_eq_intervalIntegral m hab.symm]

private lemma sub_mul_meanMobility (m : ℝ → ℝ) (a b : ℝ) :
    (a - b) * meanMobility m a b = ∫ c in b..a, m c := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  · rw [meanMobility_eq_intervalIntegral_symm m hab, ← mul_assoc,
      mul_inv_cancel₀ (sub_ne_zero.mpr hab), one_mul]

private lemma affine_comb_mem_Icc {c_min c_max a b s : ℝ}
    (ha : a ∈ Set.Icc c_min c_max) (hb : b ∈ Set.Icc c_min c_max)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (1 - s) * a + s * b ∈ Set.Icc c_min c_max :=
  ⟨by nlinarith [ha.1, hb.1, hs.1, hs.2], by nlinarith [ha.2, hb.2, hs.1, hs.2]⟩

private lemma continuousOn_affine_comb (m : ℝ → ℝ) {c_min c_max a b : ℝ}
    (hm_cont : ContinuousOn m (Set.Icc c_min c_max))
    (ha : a ∈ Set.Icc c_min c_max) (hb : b ∈ Set.Icc c_min c_max) :
    ContinuousOn (fun s : ℝ ↦ m ((1 - s) * a + s * b)) (Set.Icc 0 1) := by
  have hmap : Continuous (fun s : ℝ ↦ (1 - s) * a + s * b) :=
    ((continuous_const.sub continuous_id').mul continuous_const).add
      (continuous_id'.mul continuous_const)
  exact hm_cont.comp hmap.continuousOn fun s hs ↦ affine_comb_mem_Icc ha hb hs

/-- Continuity of `meanMobility` on `orderedPairSet c_min c_max` when `m` is continuous on
`[c_min, c_max]`. -/
theorem continuousOn_meanMobility {m : ℝ → ℝ} {c_min c_max : ℝ}
    (hm_cont : ContinuousOn m (Set.Icc c_min c_max)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ meanMobility m p.1 p.2) (orderedPairSet c_min c_max) := by
  have hm_uc : UniformContinuousOn m (Set.Icc c_min c_max) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hm_cont
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hm_uc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun q hq hdist ↦ ?_⟩
  have hmem : ∀ ⦃r : ℝ × ℝ⦄, r ∈ orderedPairSet c_min c_max → ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (1 - s) * r.1 + s * r.2 ∈ Set.Icc c_min c_max := fun r hr s hs ↦ by
    rw [mem_orderedPairSet_iff] at hr
    exact affine_comb_mem_Icc ⟨hr.1.trans hr.2.1, hr.2.2⟩ ⟨hr.1, hr.2.1.trans hr.2.2⟩ hs
  have hint : ∀ ⦃r : ℝ × ℝ⦄, r ∈ orderedPairSet c_min c_max →
      IntervalIntegrable (fun s : ℝ ↦ m ((1 - s) * r.1 + s * r.2)) volume 0 1 := fun r hr ↦ by
    rw [mem_orderedPairSet_iff] at hr
    exact (continuousOn_affine_comb m hm_cont
      ⟨hr.1.trans hr.2.1, hr.2.2⟩ ⟨hr.1, hr.2.1.trans hr.2.2⟩).intervalIntegrable_of_Icc
      zero_le_one
  have hsub : meanMobility m q.1 q.2 - meanMobility m p.1 p.2 =
      ∫ s in (0 : ℝ)..1, (m ((1 - s) * q.1 + s * q.2) - m ((1 - s) * p.1 + s * p.2)) := by
    rw [meanMobility_def, meanMobility_def, ← intervalIntegral.integral_sub (hint hq) (hint hp)]
  rw [Real.dist_eq, hsub, ← Real.norm_eq_abs]
  have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
      ‖m ((1 - s) * q.1 + s * q.2) - m ((1 - s) * p.1 + s * p.2)‖ ≤ ε / 2 := by
    intro s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hs_icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    have hdist1 : |q.1 - p.1| ≤ dist q p := by simp [Real.dist_eq, Prod.dist_eq]
    have hdist2 : |q.2 - p.2| ≤ dist q p := by simp [Real.dist_eq, Prod.dist_eq]
    have hdist_s : dist ((1 - s) * q.1 + s * q.2) ((1 - s) * p.1 + s * p.2) < δ := by
      rw [Real.dist_eq, show (1 - s) * q.1 + s * q.2 - ((1 - s) * p.1 + s * p.2) =
          (1 - s) * (q.1 - p.1) + s * (q.2 - p.2) by ring]
      calc |(1 - s) * (q.1 - p.1) + s * (q.2 - p.2)|
          ≤ |(1 - s) * (q.1 - p.1)| + |s * (q.2 - p.2)| := abs_add_le _ _
        _ = (1 - s) * |q.1 - p.1| + s * |q.2 - p.2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs_icc.2), abs_of_nonneg hs_icc.1]
        _ ≤ (1 - s) * dist q p + s * dist q p :=
            add_le_add (mul_le_mul_of_nonneg_left hdist1 (sub_nonneg.mpr hs_icc.2))
              (mul_le_mul_of_nonneg_left hdist2 hs_icc.1)
        _ = dist q p := by ring
        _ < δ := hdist
    exact (hδ _ (hmem hq s hs_icc) _ (hmem hp s hs_icc) hdist_s).le
  calc ‖∫ s in (0 : ℝ)..1, (m ((1 - s) * q.1 + s * q.2) - m ((1 - s) * p.1 + s * p.2))‖
      ≤ (ε / 2) * |1 - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    _ = ε / 2 := by norm_num
    _ < ε := half_lt_self hε

/-- Strict positivity of `meanMobility m a b` when `m` is continuous and positive on
`[c_min, c_max]` and `(a, b) ∈ orderedPairSet c_min c_max`. -/
theorem meanMobility_pos {m : ℝ → ℝ} {c_min c_max : ℝ}
    (hm_cont : ContinuousOn m (Set.Icc c_min c_max))
    (hm_pos : ∀ c ∈ Set.Icc c_min c_max, 0 < m c)
    {a b : ℝ} (hab : (a, b) ∈ orderedPairSet c_min c_max) :
    0 < meanMobility m a b := by
  rw [mem_orderedPairSet_iff] at hab
  have ha : a ∈ Set.Icc c_min c_max := ⟨hab.1.trans hab.2.1, hab.2.2⟩
  have hb : b ∈ Set.Icc c_min c_max := ⟨hab.1, hab.2.1.trans hab.2.2⟩
  rw [meanMobility_def]
  exact intervalIntegral.integral_pos zero_lt_one (continuousOn_affine_comb m hm_cont ha hb)
    (fun s hs ↦ (hm_pos _ (affine_comb_mem_Icc ha hb ⟨hs.1.le, hs.2⟩)).le)
    ⟨0, left_mem_Icc.mpr zero_le_one, by simpa using hm_pos a ha⟩

/-- Strict lower bound `m a < meanMobility m a b` for `c_min ≤ b < a ≤ c_max` when `m` is
continuous and strictly decreasing on `[c_min, c_max]`. -/
theorem meanMobility_gt_left {m : ℝ → ℝ} {c_min c_max : ℝ}
    (hm_cont : ContinuousOn m (Set.Icc c_min c_max))
    (hm_anti : StrictAntiOn m (Set.Icc c_min c_max))
    {a b : ℝ} (hb : c_min ≤ b) (hba : b < a) (ha : a ≤ c_max) :
    m a < meanMobility m a b := by
  have ha_mem : a ∈ Set.Icc c_min c_max := ⟨hb.trans hba.le, ha⟩
  have hb_mem : b ∈ Set.Icc c_min c_max := ⟨hb, hba.le.trans ha⟩
  rw [meanMobility_def]
  refine (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (continuousOn_const (c := m a)) (continuousOn_affine_comb m hm_cont ha_mem hb_mem)
    ?_ ?_).trans_eq' (by simp)
  · intro s hs
    have hs_icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    exact hm_anti.antitoneOn (affine_comb_mem_Icc ha_mem hb_mem hs_icc) ha_mem
      (by nlinarith [hba, hs_icc.1, hs_icc.2])
  · exact ⟨1, right_mem_Icc.mpr zero_le_one, by simpa using hm_anti hb_mem ha_mem hba⟩

/-- Strict upper bound `meanMobility m a b < m b` for `c_min ≤ b < a ≤ c_max` when `m` is
continuous and strictly decreasing on `[c_min, c_max]`. -/
theorem meanMobility_lt_right {m : ℝ → ℝ} {c_min c_max : ℝ}
    (hm_cont : ContinuousOn m (Set.Icc c_min c_max))
    (hm_anti : StrictAntiOn m (Set.Icc c_min c_max))
    {a b : ℝ} (hb : c_min ≤ b) (hba : b < a) (ha : a ≤ c_max) :
    meanMobility m a b < m b := by
  have ha_mem : a ∈ Set.Icc c_min c_max := ⟨hb.trans hba.le, ha⟩
  have hb_mem : b ∈ Set.Icc c_min c_max := ⟨hb, hba.le.trans ha⟩
  rw [meanMobility_def]
  refine (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (continuousOn_affine_comb m hm_cont ha_mem hb_mem) (continuousOn_const (c := m b))
    ?_ ?_).trans_eq (by simp)
  · intro s hs
    have hs_icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    exact hm_anti.antitoneOn hb_mem (affine_comb_mem_Icc ha_mem hb_mem hs_icc)
      (by nlinarith [hba, hs_icc.1, hs_icc.2])
  · exact ⟨0, left_mem_Icc.mpr zero_le_one, by simpa using hm_anti hb_mem ha_mem hba⟩

/-- Strict monotonicity of `meanMobility` under shifting `(a₂, b₂) ≤ (<) (a₁, b₁)`: if
`a₂ ≤ a₁` and `b₂ < b₁`, then `meanMobility m a₁ b₁ < meanMobility m a₂ b₂`. -/
theorem meanMobility_lt_of_le_lt {m : ℝ → ℝ} {c_min c_max : ℝ}
    (hm_cont : ContinuousOn m (Set.Icc c_min c_max))
    (hm_anti : StrictAntiOn m (Set.Icc c_min c_max))
    {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : a₁ ∈ Set.Icc c_min c_max) (hb₁ : b₁ ∈ Set.Icc c_min c_max)
    (ha₂ : a₂ ∈ Set.Icc c_min c_max) (hb₂ : b₂ ∈ Set.Icc c_min c_max)
    (ha : a₂ ≤ a₁) (hb : b₂ < b₁) :
    meanMobility m a₁ b₁ < meanMobility m a₂ b₂ := by
  rw [meanMobility_def, meanMobility_def]
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (continuousOn_affine_comb m hm_cont ha₁ hb₁)
    (continuousOn_affine_comb m hm_cont ha₂ hb₂) ?_ ?_
  · intro s hs
    have hs_icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    exact hm_anti.antitoneOn (affine_comb_mem_Icc ha₂ hb₂ hs_icc)
      (affine_comb_mem_Icc ha₁ hb₁ hs_icc) (by nlinarith [ha, hb, hs_icc.1, hs_icc.2])
  · exact ⟨1, right_mem_Icc.mpr zero_le_one, by simpa using hm_anti hb₂ hb₁ hb⟩

/-- Strict monotonicity of `meanMobility` under shifting `(a₂, b₂) < (≤) (a₁, b₁)`: if
`a₂ < a₁` and `b₂ ≤ b₁`, then `meanMobility m a₁ b₁ < meanMobility m a₂ b₂`. -/
theorem meanMobility_lt_of_lt_le {m : ℝ → ℝ} {c_min c_max : ℝ}
    (hm_cont : ContinuousOn m (Set.Icc c_min c_max))
    (hm_anti : StrictAntiOn m (Set.Icc c_min c_max))
    {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : a₁ ∈ Set.Icc c_min c_max) (hb₁ : b₁ ∈ Set.Icc c_min c_max)
    (ha₂ : a₂ ∈ Set.Icc c_min c_max) (hb₂ : b₂ ∈ Set.Icc c_min c_max)
    (ha : a₂ < a₁) (hb : b₂ ≤ b₁) :
    meanMobility m a₁ b₁ < meanMobility m a₂ b₂ := by
  rw [meanMobility_comm m a₁ b₁, meanMobility_comm m a₂ b₂]
  exact meanMobility_lt_of_le_lt hm_cont hm_anti hb₁ ha₁ hb₂ ha₂ hb ha

/-- Interval additivity of `meanMobility`:
`(a - b) * meanMobility m a b = (a - c_tilde) * meanMobility m a c_tilde +
(c_tilde - b) * meanMobility m c_tilde b`. -/
theorem meanMobility_sub_mul_add {m : ℝ → ℝ} {a c_tilde b : ℝ}
    (hm_cont : ContinuousOn m (Set.Icc b a)) (hbc : b ≤ c_tilde) (hca : c_tilde ≤ a) :
    (a - b) * meanMobility m a b =
      (a - c_tilde) * meanMobility m a c_tilde + (c_tilde - b) * meanMobility m c_tilde b := by
  rw [sub_mul_meanMobility, sub_mul_meanMobility, sub_mul_meanMobility]
  have hi1 : IntervalIntegrable m volume b c_tilde :=
    (hm_cont.mono (Set.Icc_subset_Icc_right hca)).intervalIntegrable_of_Icc hbc
  have hi2 : IntervalIntegrable m volume c_tilde a :=
    (hm_cont.mono (Set.Icc_subset_Icc_left hbc)).intervalIntegrable_of_Icc hca
  rw [add_comm, intervalIntegral.integral_add_adjacent_intervals hi1 hi2]

/-- Convex-combination identity for `meanMobility` with `λ = (a - c_tilde) / (a - b)`. -/
theorem meanMobility_convex_comb {m : ℝ → ℝ} {a c_tilde b : ℝ}
    (hm_cont : ContinuousOn m (Set.Icc b a)) (hbc : b ≤ c_tilde) (hca : c_tilde ≤ a)
    (hba : b < a) :
    let lam : ℝ := (a - c_tilde) / (a - b)
    meanMobility m a b =
      lam * meanMobility m a c_tilde + (1 - lam) * meanMobility m c_tilde b := by
  intro lam
  have hne : a - b ≠ 0 := (sub_pos.mpr hba).ne'
  have h1 : 1 - lam = (c_tilde - b) / (a - b) := by
    dsimp only [lam]
    field_simp
    ring
  rw [h1]
  have hmul := meanMobility_sub_mul_add hm_cont hbc hca
  apply mul_left_cancel₀ hne
  calc (a - b) * meanMobility m a b
      = (a - c_tilde) * meanMobility m a c_tilde + (c_tilde - b) * meanMobility m c_tilde b :=
        hmul
    _ = (a - b) * (lam * meanMobility m a c_tilde +
          (c_tilde - b) / (a - b) * meanMobility m c_tilde b) := by
        dsimp only [lam]
        field_simp

/-- TFE leading-edge velocity $v^f(a, b) = \widebar{m}(a, b) / m(a)$. -/
noncomputable def tfeFrontVel (m : ℝ → ℝ) (a b : ℝ) : ℝ :=
  meanMobility m a b / m a

/-- Definitional unfolding of `tfeFrontVel`. -/
theorem tfeFrontVel_def (m : ℝ → ℝ) (a b : ℝ) :
    tfeFrontVel m a b = meanMobility m a b / m a := rfl

@[simp, grind =]
theorem tfeFrontVel_self {m : ℝ → ℝ} {x : ℝ} (hx : m x ≠ 0) : tfeFrontVel m x x = 1 := by
  rw [tfeFrontVel_def, meanMobility_self, div_self hx]

/-- TFE trailing-edge velocity $v^b(a, b) = \widebar{m}(a, b) / m(b)$. -/
noncomputable def tfeBackVel (m : ℝ → ℝ) (a b : ℝ) : ℝ :=
  meanMobility m a b / m b

/-- Definitional unfolding of `tfeBackVel`. -/
theorem tfeBackVel_def (m : ℝ → ℝ) (a b : ℝ) :
    tfeBackVel m a b = meanMobility m a b / m b := rfl

@[simp, grind =]
theorem tfeBackVel_self {m : ℝ → ℝ} {x : ℝ} (hx : m x ≠ 0) : tfeBackVel m x x = 1 := by
  rw [tfeBackVel_def, meanMobility_self, div_self hx]

/-- Strict positivity of `tfeFrontVel` on `orderedPairSet c_min c_max`. -/
theorem tfeFrontVel_pos {m : ℝ → ℝ} {c_min c_max : ℝ}
    (hm_cont : ContinuousOn m (Set.Icc c_min c_max))
    (hm_pos : ∀ c ∈ Set.Icc c_min c_max, 0 < m c) :
    ∀ p ∈ orderedPairSet c_min c_max, 0 < tfeFrontVel m p.1 p.2 := fun p hp ↦ by
  have hp' := (mem_orderedPairSet_iff).mp hp
  rw [tfeFrontVel_def]
  exact div_pos (meanMobility_pos hm_cont hm_pos hp) (hm_pos p.1 ⟨hp'.1.trans hp'.2.1, hp'.2.2⟩)

/-- Strict positivity of `tfeBackVel` on `orderedPairSet c_min c_max`. -/
theorem tfeBackVel_pos {m : ℝ → ℝ} {c_min c_max : ℝ}
    (hm_cont : ContinuousOn m (Set.Icc c_min c_max))
    (hm_pos : ∀ c ∈ Set.Icc c_min c_max, 0 < m c) :
    ∀ p ∈ orderedPairSet c_min c_max, 0 < tfeBackVel m p.1 p.2 := fun p hp ↦ by
  have hp' := (mem_orderedPairSet_iff).mp hp
  rw [tfeBackVel_def]
  exact div_pos (meanMobility_pos hm_cont hm_pos hp) (hm_pos p.2 ⟨hp'.1, hp'.2.1.trans hp'.2.2⟩)

/-- Continuity of `tfeFrontVel` on `orderedPairSet c_min c_max`. -/
theorem continuousOn_tfeFrontVel {m : ℝ → ℝ} {c_min c_max : ℝ}
    (hm_cont : ContinuousOn m (Set.Icc c_min c_max))
    (hm_ne : ∀ c ∈ Set.Icc c_min c_max, m c ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ ↦ tfeFrontVel m p.1 p.2) (orderedPairSet c_min c_max) := by
  simp_rw [tfeFrontVel_def]
  refine (continuousOn_meanMobility hm_cont).div
    (hm_cont.comp continuous_fst.continuousOn fun p hp ↦ by
      rw [mem_orderedPairSet_iff] at hp; exact ⟨hp.1.trans hp.2.1, hp.2.2⟩) fun p hp ↦ by
    rw [mem_orderedPairSet_iff] at hp; exact hm_ne p.1 ⟨hp.1.trans hp.2.1, hp.2.2⟩

/-- Continuity of `tfeBackVel` on `orderedPairSet c_min c_max`. -/
theorem continuousOn_tfeBackVel {m : ℝ → ℝ} {c_min c_max : ℝ}
    (hm_cont : ContinuousOn m (Set.Icc c_min c_max))
    (hm_ne : ∀ c ∈ Set.Icc c_min c_max, m c ≠ 0) :
    ContinuousOn (fun p : ℝ × ℝ ↦ tfeBackVel m p.1 p.2) (orderedPairSet c_min c_max) := by
  simp_rw [tfeBackVel_def]
  refine (continuousOn_meanMobility hm_cont).div
    (hm_cont.comp continuous_snd.continuousOn fun p hp ↦ by
      rw [mem_orderedPairSet_iff] at hp; exact ⟨hp.1, hp.2.1.trans hp.2.2⟩) fun p hp ↦ by
    rw [mem_orderedPairSet_iff] at hp; exact hm_ne p.2 ⟨hp.1, hp.2.1.trans hp.2.2⟩

/-! ### 2. Telescopic time formula `\eqref{Tj-TFE}` and admissibility -/

private lemma tfe_one_sub_equalityCumulTime {m : ℝ → ℝ} {c_min c_max : ℝ} {n : ℕ}
    (p : SlugPartition c_min c_max n)
    (hm_ne : ∀ c ∈ Set.Icc c_min c_max, m c ≠ 0)
    (hm_mean : ∀ j : Fin n, meanMobility m (p.c j.castSucc) (p.c j.succ) ≠ 0) :
    ∀ (k : ℕ) (hk : k < n),
      1 - equalityCumulTime (tfeFrontVel m) (tfeBackVel m) p (k + 1) =
        m c_max / meanMobility m (p.c (⟨k, hk⟩ : Fin n).castSucc)
          (p.c (⟨k, hk⟩ : Fin n).succ) := by
  intro k
  induction k with
  | zero =>
    intro hk
    let j0 : Fin n := ⟨0, hk⟩
    rw [equalityCumulTime_succ (tfeFrontVel m) (tfeBackVel m) p j0,
      equalityCumulTime_zero, sub_zero, mul_one, prevBackVel_zero (tfeBackVel m) p hk,
      tfeFrontVel_def]
    have hc0 : p.c j0.castSucc = c_max := p.c_zero
    have hm0 : m c_max ≠ 0 := by
      have h := hm_ne (p.c j0.castSucc) (p.c_mem_Icc j0.castSucc)
      rwa [hc0] at h
    have hmean0 : meanMobility m c_max (p.c j0.succ) ≠ 0 := by
      have h := hm_mean j0
      rwa [hc0] at h
    have h_eq2 : p.c (⟨0, hk⟩ : Fin n).succ = p.c j0.succ := rfl
    rw [hc0, h_eq2]
    field_simp
  | succ k ih =>
    intro hk1
    have hk : k < n := Nat.lt_trans (Nat.lt_succ_self k) hk1
    let j : Fin n := ⟨k, hk⟩
    let j1 : Fin n := ⟨k + 1, hk1⟩
    rw [equalityCumulTime_succ (tfeFrontVel m) (tfeBackVel m) p j1, ih hk,
      prevBackVel_succ (tfeBackVel m) p k hk1, tfeBackVel_def, tfeFrontVel_def]
    have hj_succ : j.succ = j1.castSucc := Fin.ext rfl
    have hj_cs : j.castSucc = ⟨k, Nat.lt_succ_of_lt hk⟩ := Fin.ext rfl
    have hj1_cs : j1.castSucc = ⟨k + 1, Nat.lt_succ_of_lt hk1⟩ := Fin.ext rfl
    have hj_def : (⟨k, hk⟩ : Fin n) = j := rfl
    have hj1_def : (⟨k + 1, hk1⟩ : Fin n) = j1 := rfl
    rw [hj_def, hj1_def, ← hj_cs, ← hj1_cs, ← hj_succ]
    have hm_mid : m (p.c j.succ) ≠ 0 := hm_ne _ (p.c_mem_Icc j.succ)
    have hm_j : meanMobility m (p.c j.castSucc) (p.c j.succ) ≠ 0 := hm_mean j
    have hm_j1 : meanMobility m (p.c j.succ) (p.c j1.succ) ≠ 0 := by
      simpa only [hj_succ] using hm_mean j1
    field_simp

/-- Telescopic TFE equality switching time formula:
$T_{j+1} = 1 - m(c_{\max}) / \widebar{m}(c_j, c_{j+1})$. -/
theorem tfe_equalityCumulTime_succ {m : ℝ → ℝ} {c_min c_max : ℝ} {n : ℕ}
    (p : SlugPartition c_min c_max n) (j : Fin n)
    (hm_ne : ∀ c ∈ Set.Icc c_min c_max, m c ≠ 0)
    (hm_mean : ∀ i : Fin n, meanMobility m (p.c i.castSucc) (p.c i.succ) ≠ 0) :
    equalityCumulTime (tfeFrontVel m) (tfeBackVel m) p (j.val + 1) =
      1 - m c_max / meanMobility m (p.c j.castSucc) (p.c j.succ) := by
  have h := tfe_one_sub_equalityCumulTime p hm_ne hm_mean j.val j.isLt
  have hj_eq : (⟨j.val, j.isLt⟩ : Fin n) = j := Fin.ext rfl
  rw [hj_eq] at h
  linarith

private lemma tfe_partition_mean_pos {m : ℝ → ℝ} {c_min c_max : ℝ} {n : ℕ}
    (hm_cont : ContinuousOn m (Set.Icc c_min c_max))
    (hm_pos : ∀ c ∈ Set.Icc c_min c_max, 0 < m c)
    (p : SlugPartition c_min c_max n) (j : Fin n) :
    0 < meanMobility m (p.c j.castSucc) (p.c j.succ) :=
  meanMobility_pos hm_cont hm_pos
    (antitonePartitionSet_pair_mem p.c_mem_antitonePartitionSet (Fin.castSucc_le_succ j))

/-- Admissibility of TFE equality switching times on every strict partition `p` of rank `n ≥ 1`. -/
theorem tfe_admissible {m : ℝ → ℝ} {c_min c_max : ℝ}
    (hm_cont : ContinuousOn m (Set.Icc c_min c_max))
    (hm_pos : ∀ c ∈ Set.Icc c_min c_max, 0 < m c)
    (hm_anti : StrictAntiOn m (Set.Icc c_min c_max)) :
    ∀ (n : ℕ), 1 ≤ n → ∀ p : SlugPartition c_min c_max n,
      0 < equalityCumulTime (tfeFrontVel m) (tfeBackVel m) p 1 ∧
        (∀ j : Fin n,
          equalityCumulTime (tfeFrontVel m) (tfeBackVel m) p j.val ≤
            equalityCumulTime (tfeFrontVel m) (tfeBackVel m) p (j.val + 1)) ∧
        equalityCumulTime (tfeFrontVel m) (tfeBackVel m) p n ≤ 1 := by
  intro n hn p
  have hm_ne : ∀ c ∈ Set.Icc c_min c_max, m c ≠ 0 := fun c hc ↦ (hm_pos c hc).ne'
  have hm_mean_pos : ∀ i : Fin n, 0 < meanMobility m (p.c i.castSucc) (p.c i.succ) :=
    tfe_partition_mean_pos hm_cont hm_pos p
  have hm_mean_ne : ∀ i : Fin n, meanMobility m (p.c i.castSucc) (p.c i.succ) ≠ 0 :=
    fun i ↦ (hm_mean_pos i).ne'
  have hc_max_mem : c_max ∈ Set.Icc c_min c_max := by
    have h := p.c_mem_Icc 0
    rwa [p.c_zero] at h
  have hc_max_pos : 0 < m c_max := hm_pos c_max hc_max_mem
  have hpos1 : 0 < equalityCumulTime (tfeFrontVel m) (tfeBackVel m) p 1 := by
    let j0 : Fin n := ⟨0, hn⟩
    have hj0_eq := tfe_equalityCumulTime_succ p j0 hm_ne hm_mean_ne
    have hgt : m c_max < meanMobility m (p.c j0.castSucc) (p.c j0.succ) := by
      have hc0 : p.c j0.castSucc = c_max := p.c_zero
      conv_lhs => rw [← hc0]
      exact meanMobility_gt_left hm_cont hm_anti (p.c_mem_Icc j0.succ).1
        (p.strictAnti_c j0.castSucc_lt_succ) (p.c_mem_Icc j0.castSucc).2
    have hdiv : m c_max / meanMobility m (p.c j0.castSucc) (p.c j0.succ) < 1 :=
      (div_lt_one (hm_mean_pos j0)).mpr hgt
    change 0 < equalityCumulTime (tfeFrontVel m) (tfeBackVel m) p (j0.val + 1)
    rw [hj0_eq]
    linarith
  refine ⟨hpos1, ?_, ?_⟩
  · intro j
    rcases Nat.eq_zero_or_pos j.val with hj0 | hj_pos
    · rw [hj0, equalityCumulTime_zero]
      exact hpos1.le
    · let jp : Fin n := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
      have hjp_succ : jp.val + 1 = j.val := Nat.sub_add_cancel hj_pos
      have h1 := tfe_equalityCumulTime_succ p jp hm_ne hm_mean_ne
      have h2 := tfe_equalityCumulTime_succ p j hm_ne hm_mean_ne
      rw [hjp_succ] at h1
      rw [h1, h2]
      have hlt : meanMobility m (p.c jp.castSucc) (p.c jp.succ) <
          meanMobility m (p.c j.castSucc) (p.c j.succ) := by
        refine meanMobility_lt_of_le_lt hm_cont hm_anti
          (p.c_mem_Icc jp.castSucc) (p.c_mem_Icc jp.succ)
          (p.c_mem_Icc j.castSucc) (p.c_mem_Icc j.succ) ?_ ?_
        · exact p.strictAnti_c.antitone (Fin.mk_le_mk.mpr (Nat.sub_le _ _))
        · exact p.strictAnti_c (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right
            (Nat.sub_lt hj_pos Nat.one_pos) 1))
      have hdiv : m c_max / meanMobility m (p.c j.castSucc) (p.c j.succ) ≤
          m c_max / meanMobility m (p.c jp.castSucc) (p.c jp.succ) :=
        div_le_div_of_nonneg_left hc_max_pos.le (hm_mean_pos jp) hlt.le
      linarith
  · let jlast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    have hjlast_eq : jlast.val + 1 = n := Nat.sub_add_cancel hn
    have hlast := tfe_equalityCumulTime_succ p jlast hm_ne hm_mean_ne
    rw [hjlast_eq] at hlast
    rw [hlast]
    have hdiv_nonneg : 0 ≤ m c_max / meanMobility m (p.c jlast.castSucc) (p.c jlast.succ) :=
      div_nonneg hc_max_pos.le (hm_mean_pos jlast).le
    linarith

/-! ### 3. TFE step gain, existence of optima, and Lemma `\ref{lm2}` -/

/-- Exact TFE one-step polymer volume reduction $\Delta_k(a, \tilde{c}, b)$ upon inserting an
intermediate concentration $\tilde{c}$ between $b$ and $a$ (`06-New-proof.tex`, lines 44, 58–68). -/
noncomputable def tfeStepGain (m : ℝ → ℝ) (c_max a c_tilde b : ℝ) : ℝ :=
  m c_max *
    ((a - c_tilde) / meanMobility m a c_tilde + (c_tilde - b) / meanMobility m c_tilde b -
      (a - b) / meanMobility m a b)

/-- Definitional unfolding of `tfeStepGain`. -/
theorem tfeStepGain_def (m : ℝ → ℝ) (c_max a c_tilde b : ℝ) :
    tfeStepGain m c_max a c_tilde b =
      m c_max *
        ((a - c_tilde) / meanMobility m a c_tilde + (c_tilde - b) / meanMobility m c_tilde b -
          (a - b) / meanMobility m a b) := rfl

@[simp, grind =]
theorem tfeStepGain_left (m : ℝ → ℝ) (c_max a b : ℝ) :
    tfeStepGain m c_max a b b = 0 := by
  simp [tfeStepGain_def]

@[simp, grind =]
theorem tfeStepGain_right (m : ℝ → ℝ) (c_max a b : ℝ) :
    tfeStepGain m c_max a a b = 0 := by
  simp [tfeStepGain_def]

/-- Continuity of `tfeStepGain` on `orderedTripleSet c_min c_max`. -/
theorem continuousOn_tfeStepGain {m : ℝ → ℝ} {c_min c_max : ℝ}
    (hm_cont : ContinuousOn m (Set.Icc c_min c_max))
    (hm_pos : ∀ c ∈ Set.Icc c_min c_max, 0 < m c) :
    ContinuousOn (fun t : ℝ × ℝ × ℝ ↦ tfeStepGain m c_max t.1 t.2.1 t.2.2)
      (orderedTripleSet c_min c_max) := by
  have hm_mean_cont := continuousOn_meanMobility hm_cont
  have hmem1 : ∀ t ∈ orderedTripleSet c_min c_max,
      (t.1, t.2.1) ∈ orderedPairSet c_min c_max := fun _ ht ↦
    (mem_orderedPairSet_iff).mpr ⟨ht.1.trans ht.2.1, ht.2.2.1, ht.2.2.2⟩
  have hmem2 : ∀ t ∈ orderedTripleSet c_min c_max,
      (t.2.1, t.2.2) ∈ orderedPairSet c_min c_max := fun _ ht ↦
    (mem_orderedPairSet_iff).mpr ⟨ht.1, ht.2.1, ht.2.2.1.trans ht.2.2.2⟩
  have hmem3 : ∀ t ∈ orderedTripleSet c_min c_max,
      (t.1, t.2.2) ∈ orderedPairSet c_min c_max := fun _ ht ↦
    (mem_orderedPairSet_iff).mpr ⟨ht.1, ht.2.1.trans ht.2.2.1, ht.2.2.2⟩
  have h1 : ContinuousOn (fun t : ℝ × ℝ × ℝ ↦ meanMobility m t.1 t.2.1)
      (orderedTripleSet c_min c_max) :=
    hm_mean_cont.comp (continuous_fst.prodMk continuous_snd.fst).continuousOn hmem1
  have h2 : ContinuousOn (fun t : ℝ × ℝ × ℝ ↦ meanMobility m t.2.1 t.2.2)
      (orderedTripleSet c_min c_max) :=
    hm_mean_cont.comp (continuous_snd.fst.prodMk continuous_snd.snd).continuousOn hmem2
  have h3 : ContinuousOn (fun t : ℝ × ℝ × ℝ ↦ meanMobility m t.1 t.2.2)
      (orderedTripleSet c_min c_max) :=
    hm_mean_cont.comp (continuous_fst.prodMk continuous_snd.snd).continuousOn hmem3
  simp_rw [tfeStepGain_def]
  refine continuousOn_const.mul
    (((ContinuousOn.div (continuous_fst.sub continuous_snd.fst).continuousOn h1
        fun t ht ↦ (meanMobility_pos hm_cont hm_pos (hmem1 t ht)).ne').add
      (ContinuousOn.div (continuous_snd.fst.sub continuous_snd.snd).continuousOn h2
        fun t ht ↦ (meanMobility_pos hm_cont hm_pos (hmem2 t ht)).ne')).sub
      (ContinuousOn.div (continuous_fst.sub continuous_snd.snd).continuousOn h3
        fun t ht ↦ (meanMobility_pos hm_cont hm_pos (hmem3 t ht)).ne'))

/-- Strict positivity of `tfeStepGain` on interior points `c_min ≤ b < c_tilde < a ≤ c_max`,
proved via strict convexity of $x \mapsto x^{-1}$ on $(0, \infty)$
(`06-New-proof.tex`, lines 60–68). -/
theorem tfeStepGain_pos {m : ℝ → ℝ} {c_min c_max : ℝ}
    (hm_cont : ContinuousOn m (Set.Icc c_min c_max))
    (hm_pos : ∀ c ∈ Set.Icc c_min c_max, 0 < m c)
    (hm_anti : StrictAntiOn m (Set.Icc c_min c_max))
    {a c_tilde b : ℝ} (hb : c_min ≤ b) (hbc : b < c_tilde) (hca : c_tilde < a)
    (ha : a ≤ c_max) :
    0 < tfeStepGain m c_max a c_tilde b := by
  have hc_max_pos : 0 < m c_max := hm_pos c_max ⟨by linarith, le_rfl⟩
  have hba : b < a := hbc.trans hca
  have hA_pos : 0 < meanMobility m a c_tilde :=
    meanMobility_pos hm_cont hm_pos ⟨hb.trans hbc.le, hca.le, ha⟩
  have hB_pos : 0 < meanMobility m c_tilde b :=
    meanMobility_pos hm_cont hm_pos ⟨hb, hbc.le, hca.le.trans ha⟩
  have hAB : meanMobility m a c_tilde < meanMobility m c_tilde b :=
    meanMobility_lt_of_le_lt hm_cont hm_anti ⟨hb.trans hba.le, ha⟩
      ⟨hb.trans hbc.le, hca.le.trans ha⟩ ⟨hb.trans hbc.le, hca.le.trans ha⟩
      ⟨hb, hba.le.trans ha⟩ hca.le hbc
  let lam : ℝ := (a - c_tilde) / (a - b)
  have hlam0 : 0 < lam := div_pos (sub_pos.mpr hca) (sub_pos.mpr hba)
  have h1lam : 1 - lam = (c_tilde - b) / (a - b) := by
    dsimp only [lam]
    field_simp
    ring
  have hlam1 : 0 < 1 - lam := by
    rw [h1lam]
    exact div_pos (sub_pos.mpr hbc) (sub_pos.mpr hba)
  have hcomb : meanMobility m a b =
      lam * meanMobility m a c_tilde + (1 - lam) * meanMobility m c_tilde b :=
    meanMobility_convex_comb (hm_cont.mono (Set.Icc_subset_Icc hb ha)) hbc.le hca.le hba
  have hconv : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) fun x : ℝ ↦ x ^ (-1 : ℤ) :=
    strictConvexOn_zpow (m := (-1 : ℤ)) (by decide) (by decide)
  have hjensen := hconv.2 hA_pos hB_pos hAB.ne hlam0 hlam1 (by ring)
  simp only [smul_eq_mul, zpow_neg_one] at hjensen
  rw [← hcomb] at hjensen
  have hgap : 0 < lam / meanMobility m a c_tilde + (1 - lam) / meanMobility m c_tilde b -
      1 / meanMobility m a b := by
    simpa [div_eq_mul_inv] using sub_pos.mpr hjensen
  have heq : tfeStepGain m c_max a c_tilde b =
      m c_max * ((a - b) * (lam / meanMobility m a c_tilde +
        (1 - lam) / meanMobility m c_tilde b - 1 / meanMobility m a b)) := by
    rw [tfeStepGain_def, h1lam]
    have hne : a - b ≠ 0 := (sub_pos.mpr hba).ne'
    dsimp only [lam]
    field_simp
  rw [heq]
  exact mul_pos hc_max_pos (mul_pos (sub_pos.mpr hba) hgap)

/-- Exact boundary-volume reduction upon inserting `c_tilde` into the `k`-th interval of a
partition `p`. -/
theorem tfe_boundaryVolume_sub_insertPoint {m : ℝ → ℝ} {c_min c_max : ℝ} {n : ℕ}
    (p : SlugPartition c_min c_max n) (k : Fin n) (c_tilde : ℝ)
    (h_lo : p.c k.succ < c_tilde) (h_hi : c_tilde < p.c k.castSucc)
    (hm_ne : ∀ c ∈ Set.Icc c_min c_max, m c ≠ 0)
    (hm_p : ∀ j : Fin n, meanMobility m (p.c j.castSucc) (p.c j.succ) ≠ 0)
    (hm_hi : meanMobility m (p.c k.castSucc) c_tilde ≠ 0)
    (hm_lo : meanMobility m c_tilde (p.c k.succ) ≠ 0) :
    boundaryVolume (tfeFrontVel m) (tfeBackVel m) p -
        boundaryVolume (tfeFrontVel m) (tfeBackVel m) (p.insertPoint k c_tilde h_lo h_hi) =
      tfeStepGain m c_max (p.c k.castSucc) c_tilde (p.c k.succ) := by
  let p' := p.insertPoint k c_tilde h_lo h_hi
  have hp'_c_lt : ∀ {i : Fin (n + 1)} (hi : i.val < k.val),
      p'.c i.castSucc = p.c ⟨i.val, Nat.lt_trans hi k.isLt |> fun h ↦ Nat.lt_trans h
        (Nat.lt_succ_self n)⟩ ∧
        p'.c i.succ = p.c ⟨i.val + 1, Nat.succ_lt_succ (Nat.lt_trans hi k.isLt)⟩ := by
    intro i hi
    refine ⟨p.insertPoint_c_lt k c_tilde h_lo h_hi (by simp; omega),
      p.insertPoint_c_lt k c_tilde h_lo h_hi (by simp; omega)⟩
  have hp'_c_eq1 : p'.c k.castSucc.castSucc = p.c k.castSucc ∧
      p'.c k.castSucc.succ = c_tilde :=
    ⟨p.insertPoint_c_lt k c_tilde h_lo h_hi (by simp),
      p.insertPoint_c_eq k c_tilde h_lo h_hi (by simp)⟩
  have hp'_c_eq2 : p'.c k.succ.castSucc = c_tilde ∧ p'.c k.succ.succ = p.c k.succ :=
    ⟨p.insertPoint_c_eq k c_tilde h_lo h_hi (by simp),
      p.insertPoint_c_gt k c_tilde h_lo h_hi (by simp)⟩
  have hp'_c_gt : ∀ {i : Fin (n + 1)}, k.val + 1 < i.val →
      p'.c i.castSucc = p.c ⟨i.val - 1, by omega⟩ ∧ p'.c i.succ = p.c ⟨i.val, by omega⟩ := by
    intro i hi
    refine ⟨p.insertPoint_c_gt k c_tilde h_lo h_hi (by simp; omega),
      p.insertPoint_c_gt k c_tilde h_lo h_hi (by simp; omega)⟩
  have hm_p' : ∀ i : Fin (n + 1), meanMobility m (p'.c i.castSucc) (p'.c i.succ) ≠ 0 := by
    intro i
    rcases lt_trichotomy i.val k.val with hi | hi | hi
    · obtain ⟨h1, h2⟩ := hp'_c_lt hi
      rw [h1, h2]
      exact hm_p ⟨i.val, by omega⟩
    · have hi_eq : i = k.castSucc := Fin.ext hi
      rw [hi_eq, hp'_c_eq1.1, hp'_c_eq1.2]
      exact hm_hi
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi) with hi1 | hi1
      · have hi_eq : i = k.succ := Fin.ext hi1.symm
        rw [hi_eq, hp'_c_eq2.1, hp'_c_eq2.2]
        exact hm_lo
      · obtain ⟨h1, h2⟩ := hp'_c_gt hi1
        have ha : (⟨i.val - 1, by omega⟩ : Fin n).castSucc = ⟨i.val - 1, by omega⟩ := Fin.ext rfl
        have hb : (⟨i.val - 1, by omega⟩ : Fin n).succ = ⟨i.val, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [h1, h2, ← ha, ← hb]
        exact hm_p ⟨i.val - 1, by omega⟩
  let term : Fin n → ℝ := fun j ↦
    (p.c j.castSucc - p.c j.succ) * equalityCumulTime (tfeFrontVel m) (tfeBackVel m) p (j.val + 1)
  let term' : Fin (n + 1) → ℝ := fun i ↦
    (p'.c i.castSucc - p'.c i.succ) *
      equalityCumulTime (tfeFrontVel m) (tfeBackVel m) p' (i.val + 1)
  have hmatch : ∀ j : Fin n, j ≠ k → term' (k.castSucc.succAbove j) = term j := by
    intro j hne
    have hval_ne : j.val ≠ k.val := fun h ↦ hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have h_above : k.castSucc.succAbove j = j.castSucc :=
        Fin.succAbove_of_castSucc_lt k.castSucc j hlt
      obtain ⟨h1, h2⟩ := hp'_c_lt (i := j.castSucc) hlt
      dsimp only [term', term]
      rw [h_above, tfe_equalityCumulTime_succ p' j.castSucc hm_ne hm_p',
        tfe_equalityCumulTime_succ p j hm_ne hm_p, h1, h2]
      rfl
    · have h_above : k.castSucc.succAbove j = j.succ :=
        Fin.succAbove_of_le_castSucc k.castSucc j (by simpa using hgt.le)
      obtain ⟨h1, h2⟩ := hp'_c_gt (i := j.succ) (by simp [hgt])
      dsimp only [term', term]
      rw [h_above, tfe_equalityCumulTime_succ p' j.succ hm_ne hm_p',
        tfe_equalityCumulTime_succ p j hm_ne hm_p, h1, h2]
      rfl
  have hsum_p : ∑ j : Fin n, term j = term k + ∑ j ∈ Finset.univ.erase k, term j := by
    rw [← Finset.add_sum_erase Finset.univ term (Finset.mem_univ k)]
  have hsum_p' : ∑ i : Fin (n + 1), term' i =
      term' k.castSucc + term' k.succ + ∑ j ∈ Finset.univ.erase k, term j := by
    rw [Fin.sum_univ_succAbove term' k.castSucc,
      ← Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ term' (k.castSucc.succAbove j))
        (Finset.mem_univ k)]
    have hk_above : k.castSucc.succAbove k = k.succ :=
      Fin.succAbove_of_le_castSucc k.castSucc k le_rfl
    have hcongr : ∑ j ∈ Finset.univ.erase k, term' (k.castSucc.succAbove j) =
        ∑ j ∈ Finset.univ.erase k, term j :=
      Finset.sum_congr rfl fun j hj ↦ hmatch j (Finset.mem_erase.mp hj).1
    rw [hk_above, hcongr]
    ring
  rw [boundaryVolume_def, boundaryVolume_def]
  change (∑ j : Fin n, term j) + c_min - ((∑ i : Fin (n + 1), term' i) + c_min) = _
  rw [hsum_p, hsum_p']
  have hdiff : (term k + ∑ j ∈ Finset.univ.erase k, term j) + c_min -
      ((term' k.castSucc + term' k.succ + ∑ j ∈ Finset.univ.erase k, term j) + c_min) =
      term k - (term' k.castSucc + term' k.succ) := by ring
  rw [hdiff]
  dsimp only [term, term']
  rw [tfe_equalityCumulTime_succ p k hm_ne hm_p,
    tfe_equalityCumulTime_succ p' k.castSucc hm_ne hm_p',
    tfe_equalityCumulTime_succ p' k.succ hm_ne hm_p',
    hp'_c_eq1.1, hp'_c_eq1.2, hp'_c_eq2.1, hp'_c_eq2.2, tfeStepGain_def]
  ring

/-- Existence of an optimal `n`-configuration for the TFE model for every `n ≥ 1`. -/
theorem tfe_exists_isOptimalConfig {m : ℝ → ℝ} {c_min c_max : ℝ} (hc : c_min < c_max)
    {n : ℕ} (hn : 1 ≤ n)
    (hm_cont : ContinuousOn m (Set.Icc c_min c_max))
    (hm_pos : ∀ c ∈ Set.Icc c_min c_max, 0 < m c)
    (hm_anti : StrictAntiOn m (Set.Icc c_min c_max)) :
    ∃ cfg : SlugConfig c_min c_max n, IsOptimalConfig (tfeFrontVel m) (tfeBackVel m) cfg := by
  have hm_ne : ∀ c ∈ Set.Icc c_min c_max, m c ≠ 0 := fun c hc' ↦ (hm_pos c hc').ne'
  refine exists_isOptimalConfig_of_step_gain hc hn (continuousOn_tfeFrontVel hm_cont hm_ne)
    (continuousOn_tfeBackVel hm_cont hm_ne) (tfeFrontVel_pos hm_cont hm_pos)
    (tfeBackVel_pos hm_cont hm_pos) (fun x hx ↦ tfeFrontVel_self (hm_ne x hx))
    (fun x hx ↦ tfeBackVel_self (hm_ne x hx)) (tfe_admissible hm_cont hm_pos hm_anti) ?_
  intro k hk p
  let i0 : Fin k := ⟨0, hk⟩
  let c_tilde : ℝ := (p.c i0.castSucc + p.c i0.succ) / 2
  have hlt := p.strictAnti_c i0.castSucc_lt_succ
  have h_lo : p.c i0.succ < c_tilde := by dsimp [c_tilde]; linarith
  have h_hi : c_tilde < p.c i0.castSucc := by dsimp [c_tilde]; linarith
  refine ⟨p.insertPoint i0 c_tilde h_lo h_hi, ?_⟩
  have hsub := tfe_boundaryVolume_sub_insertPoint p i0 c_tilde h_lo h_hi hm_ne
    (fun j ↦ (tfe_partition_mean_pos hm_cont hm_pos p j).ne')
    (meanMobility_pos hm_cont hm_pos
      ⟨(p.c_mem_Icc i0.succ).1.trans h_lo.le, h_hi.le, (p.c_mem_Icc i0.castSucc).2⟩).ne'
    (meanMobility_pos hm_cont hm_pos
      ⟨(p.c_mem_Icc i0.succ).1, h_lo.le, h_hi.le.trans (p.c_mem_Icc i0.castSucc).2⟩).ne'
  have hpos := tfeStepGain_pos hm_cont hm_pos hm_anti
    (p.c_mem_Icc i0.succ).1 h_lo h_hi (p.c_mem_Icc i0.castSucc).2
  linarith

private lemma tfe_isBoundaryEquality {m : ℝ → ℝ} {c_min c_max : ℝ} {n : ℕ}
    (hm_cont : ContinuousOn m (Set.Icc c_min c_max))
    (hm_pos : ∀ c ∈ Set.Icc c_min c_max, 0 < m c)
    (hm_anti : StrictAntiOn m (Set.Icc c_min c_max))
    (hn : 1 ≤ n) (cfg : SlugConfig c_min c_max n)
    (hopt : IsOptimalConfig (tfeFrontVel m) (tfeBackVel m) cfg) :
    (∀ j : Fin n,
      cfg.cumulTime (j.val + 1) =
        equalityCumulTime (tfeFrontVel m) (tfeBackVel m) cfg.partition (j.val + 1)) ∧
      cfg.polymerVolume = boundaryVolume (tfeFrontVel m) (tfeBackVel m) cfg.partition := by
  obtain ⟨hpos1, hmono, hle_n⟩ := tfe_admissible hm_cont hm_pos hm_anti n hn cfg.partition
  exact isBoundaryEquality_of_isOptimalConfig cfg hn hopt
    (fun j ↦ tfeFrontVel_pos hm_cont hm_pos _
      (antitonePartitionSet_pair_mem cfg.partition.c_mem_antitonePartitionSet
        (Fin.castSucc_le_succ j)))
    (fun j ↦ tfeBackVel_pos hm_cont hm_pos _
      (antitonePartitionSet_pair_mem cfg.partition.c_mem_antitonePartitionSet
        (Fin.castSucc_le_succ j)))
    hpos1 hmono hle_n

/-- Quantitative one-step gain for the TFE model: from any optimal `n`-configuration `cfg`,
inserting an optimal midpoint into a maximal-gap interval yields an `(n + 1)`-configuration
satisfying `NoBreakthrough` with polymer volume strictly below
`cfg.polymerVolume - gapMinGain c_min c_max (tfeStepGain m c_max) cfg.partition.partitionMesh`. -/
theorem tfe_exists_gain_succ {m : ℝ → ℝ} {c_min c_max : ℝ}
    (hm_cont : ContinuousOn m (Set.Icc c_min c_max))
    (hm_pos : ∀ c ∈ Set.Icc c_min c_max, 0 < m c)
    (hm_anti : StrictAntiOn m (Set.Icc c_min c_max))
    {n : ℕ} (hn : 1 ≤ n) (cfg : SlugConfig c_min c_max n)
    (hopt : IsOptimalConfig (tfeFrontVel m) (tfeBackVel m) cfg) :
    ∃ cfg'' : SlugConfig c_min c_max (n + 1),
      NoBreakthrough (tfeFrontVel m) (tfeBackVel m) cfg'' ∧
        cfg''.polymerVolume <
          cfg.polymerVolume -
            gapMinGain c_min c_max (tfeStepGain m c_max) cfg.partition.partitionMesh := by
  have hm_ne : ∀ c ∈ Set.Icc c_min c_max, m c ≠ 0 := fun c hc' ↦ (hm_pos c hc').ne'
  obtain ⟨k, hk⟩ := cfg.partition.exists_eq_partitionMesh hn
  let a : ℝ := cfg.partition.c k.castSucc
  let b : ℝ := cfg.partition.c k.succ
  have hb_mem : c_min ≤ b := (cfg.partition.c_mem_Icc k.succ).1
  have ha_mem : a ≤ c_max := (cfg.partition.c_mem_Icc k.castSucc).2
  have hba : b < a := cfg.partition.strictAnti_c k.castSucc_lt_succ
  have hΔ_cont := continuousOn_tfeStepGain hm_cont hm_pos
  have hΔ_pos : ∀ a' b' : ℝ, c_min ≤ b' → b' < a' → a' ≤ c_max →
      ∃ c_tilde ∈ Set.Ioo b' a', 0 < tfeStepGain m c_max a' c_tilde b' := by
    intro a' b' hb' hba' ha'
    refine ⟨(a' + b') / 2, ⟨by linarith, by linarith⟩, ?_⟩
    exact tfeStepGain_pos hm_cont hm_pos hm_anti hb' (by linarith) (by linarith) ha'
  obtain ⟨c_tilde, hc_tilde, hgain⟩ := exists_midpoint_ge_two_mul_gapMinGain hΔ_cont hΔ_pos
    (fun a' b' _ _ _ ↦ tfeStepGain_left m c_max a' b')
    (fun a' b' _ _ _ ↦ tfeStepGain_right m c_max a' b') hb_mem hba ha_mem
  let p' := cfg.partition.insertPoint k c_tilde hc_tilde.1 hc_tilde.2
  obtain ⟨hpos1', hmono', hle_n'⟩ :=
    tfe_admissible hm_cont hm_pos hm_anti (n + 1) (Nat.le_add_left 1 n) p'
  let cfg'' := mkEqualityConfig (tfeFrontVel m) (tfeBackVel m) p' (Nat.le_add_left 1 n)
    hpos1' hmono' hle_n'
  have hnb'' : NoBreakthrough (tfeFrontVel m) (tfeBackVel m) cfg'' := by
    refine mkEqualityConfig_noBreakthrough (tfeFrontVel m) (tfeBackVel m) p'
      (Nat.le_add_left 1 n) hpos1' hmono' hle_n' fun j ↦ ?_
    exact (tfeFrontVel_pos hm_cont hm_pos _
      (antitonePartitionSet_pair_mem p'.c_mem_antitonePartitionSet (Fin.castSucc_le_succ j))).ne'
  have hvol_cfg : cfg.polymerVolume = boundaryVolume (tfeFrontVel m) (tfeBackVel m) cfg.partition :=
    (tfe_isBoundaryEquality hm_cont hm_pos hm_anti hn cfg hopt).2
  have hvol_cfg'' : cfg''.polymerVolume = boundaryVolume (tfeFrontVel m) (tfeBackVel m) p' :=
    mkEqualityConfig_polymerVolume (tfeFrontVel m) (tfeBackVel m) p'
      (Nat.le_add_left 1 n) hpos1' hmono' hle_n'
  have hsub := tfe_boundaryVolume_sub_insertPoint cfg.partition k c_tilde hc_tilde.1 hc_tilde.2
    hm_ne (fun j ↦ (tfe_partition_mean_pos hm_cont hm_pos cfg.partition j).ne')
    (meanMobility_pos hm_cont hm_pos ⟨hb_mem.trans hc_tilde.1.le, hc_tilde.2.le, ha_mem⟩).ne'
    (meanMobility_pos hm_cont hm_pos ⟨hb_mem, hc_tilde.1.le, hc_tilde.2.le.trans ha_mem⟩).ne'
  have hmesh_mem : cfg.partition.partitionMesh ∈ Set.Ioc 0 (c_max - c_min) :=
    ⟨cfg.partition.partitionMesh_pos hn, cfg.partition.partitionMesh_le hn⟩
  have hphi_pos : 0 < gapMinGain c_min c_max (tfeStepGain m c_max) cfg.partition.partitionMesh :=
    gapMinGain_pos hΔ_cont hΔ_pos cfg.partition.partitionMesh hmesh_mem
  rw [← hk] at hphi_pos ⊢
  refine ⟨cfg'', hnb'', ?_⟩
  change cfg''.polymerVolume <
    cfg.polymerVolume - gapMinGain c_min c_max (tfeStepGain m c_max) (a - b)
  linarith

/-! ### 4. Limiting profile theorem for the TFE model -/

/-- Partition mesh decay $\delta(\mathbf{c}^n) \to 0$ along any sequence of optimal TFE
configurations. -/
theorem tfe_partitionMesh_tendsto_zero {m : ℝ → ℝ} {c_min c_max : ℝ} (hc : c_min < c_max)
    (hm_cont : ContinuousOn m (Set.Icc c_min c_max))
    (hm_pos : ∀ c ∈ Set.Icc c_min c_max, 0 < m c)
    (hm_anti : StrictAntiOn m (Set.Icc c_min c_max))
    (cfg : ∀ n : ℕ, 1 ≤ n → SlugConfig c_min c_max n)
    (hopt : ∀ n (hn : 1 ≤ n), IsOptimalConfig (tfeFrontVel m) (tfeBackVel m) (cfg n hn)) :
    Tendsto (fun n : ℕ ↦ (cfg (n + 1) (Nat.succ_pos n)).partition.partitionMesh) atTop (𝓝 0) := by
  have hΔ_cont := continuousOn_tfeStepGain hm_cont hm_pos
  have hΔ_pos : ∀ a b : ℝ, c_min ≤ b → b < a → a ≤ c_max →
      ∃ c_tilde ∈ Set.Ioo b a, 0 < tfeStepGain m c_max a c_tilde b := by
    intro a b hb hba ha
    refine ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    exact tfeStepGain_pos hm_cont hm_pos hm_anti hb (by linarith) (by linarith) ha
  refine partitionMesh_tendsto_zero_of_gain hc cfg hopt
    (gapMinGain_pos hΔ_cont hΔ_pos)
    ((monotoneOn_gapMinGain hΔ_cont).mono Set.Ioc_subset_Icc_self) ?_
  intro n hn cfg' hopt'
  exact tfe_exists_gain_succ hm_cont hm_pos hm_anti hn cfg' hopt'

private lemma tendsto_of_abs_sub_le {u δ : ℕ → ℝ} {c : ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (hle : ∀ n : ℕ, |u n - c| ≤ δ n) :
    Tendsto u atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop] at hδ ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hδ ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero] at h1
  rw [Real.dist_eq]
  exact (hle n).trans_lt (lt_of_le_of_lt (le_abs_self _) h1)

private lemma tendsto_one_sub_div_of_tendsto {m : ℝ → ℝ} {c_min c_max c : ℝ}
    (hm_cont : ContinuousOn m (Set.Icc c_min c_max)) (hc_mem : c ∈ Set.Icc c_min c_max)
    (hm_c_ne : m c ≠ 0) {u : ℕ → ℝ} (hu_mem : ∀ n : ℕ, u n ∈ Set.Icc c_min c_max)
    (hu_lim : Tendsto u atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ 1 - m c_max / m (u n)) atTop (𝓝 (1 - m c_max / m c)) :=
  tendsto_const_nhds.sub (tendsto_const_nhds.div ((hm_cont c hc_mem).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
      (Eventually.of_forall hu_mem))) hm_c_ne)

/-- Main convergence theorem for the TFE model: for every sequence of optimal $n$-configurations
and every $c \in [c_{\min}, c_{\max}]$,
$\mathcal{T}^n(c) \to \mathcal{T}^\infty(c) = 1 - m(c_{\max}) / m(c)$. -/
theorem tfe_tendsto_limitingProfile {m : ℝ → ℝ} {c_min c_max : ℝ} (hc : c_min < c_max)
    (hm_cont : ContinuousOn m (Set.Icc c_min c_max))
    (hm_pos : ∀ c ∈ Set.Icc c_min c_max, 0 < m c)
    (hm_anti : StrictAntiOn m (Set.Icc c_min c_max))
    (cfg : ∀ n : ℕ, 1 ≤ n → SlugConfig c_min c_max n)
    (hopt : ∀ n (hn : 1 ≤ n), IsOptimalConfig (tfeFrontVel m) (tfeBackVel m) (cfg n hn)) :
    ∀ c ∈ Set.Icc c_min c_max,
      Tendsto (fun n : ℕ ↦ (cfg (n + 1) (Nat.succ_pos n)).injectionProfile c) atTop
        (𝓝 (limitingProfile m c_max 1 c)) := by
  let C := fun n : ℕ ↦ cfg (n + 1) (Nat.succ_pos n)
  let P := fun n : ℕ ↦ (C n).partition
  have hm_ne : ∀ x ∈ Set.Icc c_min c_max, m x ≠ 0 := fun x hx ↦ (hm_pos x hx).ne'
  have hc_max_mem : c_max ∈ Set.Icc c_min c_max := ⟨hc.le, le_rfl⟩
  have hm_max_pos : 0 < m c_max := hm_pos c_max hc_max_mem
  have hmesh : Tendsto (fun n : ℕ ↦ (P n).partitionMesh) atTop (𝓝 0) :=
    tfe_partitionMesh_tendsto_zero hc hm_cont hm_pos hm_anti cfg hopt
  intro c hc_mem
  have hm_c_ne : m c ≠ 0 := hm_ne c hc_mem
  rw [show limitingProfile m c_max 1 c = 1 - m c_max / m c by
    rw [limitingProfile_def, Real.rpow_one]]
  rcases lt_or_eq_of_le hc_mem.2 with hc_lt | hc_eq
  · let idx : ∀ n : ℕ, Fin (n + 1) := fun n ↦
      ((P n).existsUnique_mem_Ico hc_mem.1 hc_lt).choose
    have hidx : ∀ n : ℕ, (P n).c (idx n).succ ≤ c ∧ c < (P n).c (idx n).castSucc := fun n ↦
      ((P n).existsUnique_mem_Ico hc_mem.1 hc_lt).choose_spec.1
    let a : ℕ → ℝ := fun n ↦ (P n).c (idx n).castSucc
    let b : ℕ → ℝ := fun n ↦ (P n).c (idx n).succ
    have ha_mem : ∀ n : ℕ, a n ∈ Set.Icc c_min c_max := fun n ↦ (P n).c_mem_Icc (idx n).castSucc
    have hb_mem : ∀ n : ℕ, b n ∈ Set.Icc c_min c_max := fun n ↦ (P n).c_mem_Icc (idx n).succ
    have ha_lim : Tendsto a atTop (𝓝 c) := tendsto_of_abs_sub_le hmesh fun n ↦ by
      have hle : a n - b n ≤ (P n).partitionMesh := (P n).sub_le_partitionMesh (idx n)
      have h1 : b n ≤ c := (hidx n).1
      have h2 : c < a n := (hidx n).2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hb_lim : Tendsto b atTop (𝓝 c) := tendsto_of_abs_sub_le hmesh fun n ↦ by
      have hle : a n - b n ≤ (P n).partitionMesh := (P n).sub_le_partitionMesh (idx n)
      have h1 : b n ≤ c := (hidx n).1
      have h2 : c < a n := (hidx n).2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hma_lim := tendsto_one_sub_div_of_tendsto hm_cont hc_mem hm_c_ne ha_mem ha_lim
    have hmb_lim := tendsto_one_sub_div_of_tendsto hm_cont hc_mem hm_c_ne hb_mem hb_lim
    have hcfg_eq : ∀ n : ℕ, (C n).injectionProfile c = 1 - m c_max / meanMobility m (a n) (b n) :=
      fun n ↦ by
        rw [(C n).injectionProfile_eq_of_mem_Ico (hidx n).1 (hidx n).2,
          (tfe_isBoundaryEquality hm_cont hm_pos hm_anti (Nat.succ_pos n) (C n)
            (hopt (n + 1) (Nat.succ_pos n))).1 (idx n),
          tfe_equalityCumulTime_succ _ (idx n) hm_ne
            (fun i ↦ (tfe_partition_mean_pos hm_cont hm_pos _ i).ne')]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hma_lim hmb_lim ?_ ?_
    · intro n
      dsimp only
      rw [hcfg_eq n]
      have hlt_left := meanMobility_gt_left hm_cont hm_anti (hb_mem n).1
        ((P n).strictAnti_c (idx n).castSucc_lt_succ) (ha_mem n).2
      have hdiv := div_le_div_of_nonneg_left hm_max_pos.le (hm_pos (a n) (ha_mem n)) hlt_left.le
      linarith
    · intro n
      dsimp only
      rw [hcfg_eq n]
      have hmean_pos := tfe_partition_mean_pos hm_cont hm_pos (P n) (idx n)
      have hlt_right := meanMobility_lt_right hm_cont hm_anti (hb_mem n).1
        ((P n).strictAnti_c (idx n).castSucc_lt_succ) (ha_mem n).2
      have hdiv := div_le_div_of_nonneg_left hm_max_pos.le hmean_pos hlt_right.le
      linarith
  · rw [hc_eq]
    have hlim_zero : 1 - m c_max / m c_max = 0 := by rw [div_self hm_max_pos.ne', sub_self]
    rw [hlim_zero]
    let j0 : ∀ n : ℕ, Fin (n + 1) := fun n ↦ ⟨0, Nat.succ_pos n⟩
    let b : ℕ → ℝ := fun n ↦ (P n).c (j0 n).succ
    have hb_mem : ∀ n : ℕ, b n ∈ Set.Icc c_min c_max := fun n ↦ (P n).c_mem_Icc (j0 n).succ
    have hc0 : ∀ n : ℕ, (P n).c (j0 n).castSucc = c_max := fun n ↦ (P n).c_zero
    have hb_lt : ∀ n : ℕ, b n < c_max := fun n ↦ by
      have hlt := (P n).strictAnti_c (j0 n).castSucc_lt_succ
      rwa [hc0 n] at hlt
    have hb_lim : Tendsto b atTop (𝓝 c_max) := tendsto_of_abs_sub_le hmesh fun n ↦ by
      have hle : c_max - b n ≤ (P n).partitionMesh := by
        simpa [b, hc0 n] using (P n).sub_le_partitionMesh (j0 n)
      have hlt := hb_lt n
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hmb_lim : Tendsto (fun n ↦ 1 - m c_max / m (b n)) atTop (𝓝 0) := by
      simpa [hlim_zero] using
        tendsto_one_sub_div_of_tendsto hm_cont hc_max_mem hm_max_pos.ne' hb_mem hb_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmb_lim ?_ ?_
    · intro n
      exact (C n).injectionProfile_nonneg c_max
    · intro n
      dsimp only
      have hcfg_eq : (C n).injectionProfile c_max = 1 - m c_max / meanMobility m c_max (b n) := by
        rw [(C n).injectionProfile_c_max (Nat.succ_pos n)]
        have hbnd := (tfe_isBoundaryEquality hm_cont hm_pos hm_anti (Nat.succ_pos n) (C n)
          (hopt (n + 1) (Nat.succ_pos n))).1 (j0 n)
        have h0 : (j0 n).val + 1 = 1 := rfl
        rw [h0] at hbnd
        rw [hbnd, ← h0, tfe_equalityCumulTime_succ _ (j0 n) hm_ne
          (fun i ↦ (tfe_partition_mean_pos hm_cont hm_pos _ i).ne'), hc0 n]
      rw [hcfg_eq]
      have hmean_pos : 0 < meanMobility m c_max (b n) :=
        meanMobility_pos hm_cont hm_pos ⟨(hb_mem n).1, (hb_lt n).le, le_rfl⟩
      have hlt_right := meanMobility_lt_right hm_cont hm_anti (hb_mem n).1 (hb_lt n) le_rfl
      have hdiv := div_le_div_of_nonneg_left hm_max_pos.le hmean_pos hlt_right.le
      linarith

/-- Viscosity-form convergence theorem for the TFE model: when $m = k / \mu$ with $k > 0$ and
continuous, positive, strictly increasing $\mu$, $\mathcal{T}^n(c) \to 1 - \mu(c) / \mu(c_{\max})$
for every $c \in [c_{\min}, c_{\max}]$. -/
theorem tfe_tendsto_limitingProfile_of_viscosity {k : ℝ} {μ : ℝ → ℝ} {c_min c_max : ℝ}
    (hc : c_min < c_max) (hk : 0 < k)
    (hmu_cont : ContinuousOn μ (Set.Icc c_min c_max))
    (hmu_pos : ∀ c ∈ Set.Icc c_min c_max, 0 < μ c)
    (hmu_mono : StrictMonoOn μ (Set.Icc c_min c_max))
    (cfg : ∀ n : ℕ, 1 ≤ n → SlugConfig c_min c_max n)
    (hopt : ∀ n (hn : 1 ≤ n),
      IsOptimalConfig (tfeFrontVel (mobility k μ)) (tfeBackVel (mobility k μ)) (cfg n hn)) :
    ∀ c ∈ Set.Icc c_min c_max,
      Tendsto (fun n : ℕ ↦ (cfg (n + 1) (Nat.succ_pos n)).injectionProfile c) atTop
        (𝓝 (1 - μ c / μ c_max)) := by
  have hm_cont : ContinuousOn (mobility k μ) (Set.Icc c_min c_max) := by
    have hm_eq : mobility k μ = fun c ↦ k / μ c := funext (mobility_def k μ)
    rw [hm_eq]
    exact continuousOn_const.div hmu_cont fun c hc' ↦ (hmu_pos c hc').ne'
  have hm_pos := mobility_pos hk hmu_pos
  have hm_anti := mobility_strictAntiOn hk hmu_pos hmu_mono
  intro c hc_mem
  have hlim := tfe_tendsto_limitingProfile hc hm_cont hm_pos hm_anti cfg hopt c hc_mem
  have heq : limitingProfile (mobility k μ) c_max 1 c = 1 - μ c / μ c_max := by
    rw [limitingProfile_eq_viscosity hk.ne' (hmu_pos c hc_mem).ne'
      (hmu_pos c_max ⟨hc.le, le_rfl⟩).ne', Real.rpow_one]
  rwa [heq] at hlim

/-- Convergence of optimal TFE polymer volumes to `limitingPolymerVolume m c_min c_max 1`
(`05-NumericalSolution.tex`, lines 14–16). -/
theorem tfe_tendsto_polymerVolume {m : ℝ → ℝ} {c_min c_max : ℝ} (hc : c_min < c_max)
    (hm_cont : ContinuousOn m (Set.Icc c_min c_max))
    (hm_pos : ∀ c ∈ Set.Icc c_min c_max, 0 < m c)
    (hm_anti : StrictAntiOn m (Set.Icc c_min c_max))
    (cfg : ∀ n : ℕ, 1 ≤ n → SlugConfig c_min c_max n)
    (hopt : ∀ n (hn : 1 ≤ n), IsOptimalConfig (tfeFrontVel m) (tfeBackVel m) (cfg n hn)) :
    Tendsto (fun n : ℕ ↦ (cfg (n + 1) (Nat.succ_pos n)).polymerVolume) atTop
      (𝓝 (limitingPolymerVolume m c_min c_max 1)) := by
  rw [limitingPolymerVolume_def]
  exact tendsto_polymerVolume_of_tendsto hc (fun n ↦ Nat.succ_pos n)
    (fun n ↦ cfg (n + 1) (Nat.succ_pos n))
    (tfe_tendsto_limitingProfile hc hm_cont hm_pos hm_anti cfg hopt)

/-- Convergence of relative TFE polymer mass gains $\eta_n = (V_1 - V_n) / V_1$ to
`limitingPolymerGain m c_min c_max 1 V₁` (`05-NumericalSolution.tex`, lines 8–16). -/
theorem tfe_tendsto_polymerGain {m : ℝ → ℝ} {c_min c_max V₁ : ℝ} (hc : c_min < c_max)
    (hm_cont : ContinuousOn m (Set.Icc c_min c_max))
    (hm_pos : ∀ c ∈ Set.Icc c_min c_max, 0 < m c)
    (hm_anti : StrictAntiOn m (Set.Icc c_min c_max))
    (cfg : ∀ n : ℕ, 1 ≤ n → SlugConfig c_min c_max n)
    (hopt : ∀ n (hn : 1 ≤ n), IsOptimalConfig (tfeFrontVel m) (tfeBackVel m) (cfg n hn)) :
    Tendsto (fun n : ℕ ↦ polymerGain V₁ (cfg (n + 1) (Nat.succ_pos n)).polymerVolume) atTop
      (𝓝 (limitingPolymerGain m c_min c_max 1 V₁)) := by
  rw [limitingPolymerGain_def, limitingPolymerVolume_def]
  exact tendsto_polymerGain_of_tendsto hc (fun n ↦ Nat.succ_pos n)
    (fun n ↦ cfg (n + 1) (Nat.succ_pos n))
    (tfe_tendsto_limitingProfile hc hm_cont hm_pos hm_anti cfg hopt)

end Papers.arxiv_2012_03114
