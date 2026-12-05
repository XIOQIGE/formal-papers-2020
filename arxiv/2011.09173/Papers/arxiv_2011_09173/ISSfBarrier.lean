module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziliang Lyu, Xiangru Xu, Yiguang Hong,
   "Small-Gain Theorem for Safety Verification of Interconnected Systems", arXiv:2011.09173
   (v1), https://arxiv.org/abs/2011.09173v1, DOI:
   https://doi.org/10.1016/j.automatica.2022.110178. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_09173.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# ISSf-Barrier Functions, Dissipation Equivalence, and Safety/ISS Theorems

Formalization of Section III of *Small-Gain Theorem for Safety Verification of Interconnected
Systems* (`arXiv:2011.09173v1`):

1. **Definition 4 (`IsISSfBarrier`)**: barrier characterization
   $h(x) \le -\gamma(\|u\|) \implies \nabla h(x) f(x, u) \ge -\alpha(h(x))$ with
   `ODE.IsClassK γ` and `IsExtendedClassK α`.
2. **Proposition 1 (Dissipation equivalence, repaired forward direction & counterexample)**:
   - `isISSfBarrier_of_dissipation`: unconditional sufficiency of the dissipation form
     $\nabla h(x) f(x, u) \ge -\chi(h(x)) - \phi(\|u\|)$.
   - `dissipation_of_isISSfBarrier_of_compactSlabs`: repaired necessity on proper input spaces
     assuming compact level slabs `{x | a ≤ h x ∧ h x ≤ b}`.
   - `prop1_counterexample_noncompact`: planar counterexample without compact level slabs.
3. **Theorem 1 (Forward robust invariance & Set ISS, repaired hypotheses & counterexamples)**:
   - `safetySet_invariant_on_Ico`, `isForwardRobustInvariant_safetySet_of_isGlobal`,
     `isISSfUnderAllInputs_of_isISSfBarrier`, and `thm1_part_i_blowup_counterexample`.
   - `isSetISS_zero_safetySet_of_distance_bounds`, `isSetISS_safetySet_of_distance_bounds`, and
     `thm1_part_ii_counterexample`.

## Source correspondence (`arXiv:2011.09173v1`,
`main-source-arxiv.tex`)

- Definition 4 (`eq:ISSf-BF-def`): `IsISSfBarrier`.
- Proposition 1 (`eq:ISSf-BF-def-dissipation`): `isISSfBarrier_of_dissipation`,
  `dissipation_of_isISSfBarrier_of_compactSlabs`, `prop1_counterexample_noncompact`.
- Theorem 1: `safetySet_invariant_on_Ico`,
  `isForwardRobustInvariant_safetySet_of_isGlobal`, `isSetISS_zero_safetySet_of_distance_bounds`,
  `isSetISS_safetySet_of_distance_bounds`, `thm1_part_i_blowup_counterexample`,
  `thm1_part_ii_counterexample`.

## Formalization notes

See `Papers/arxiv_2011_09173/README.md#formalization-notes` for Proposition 1 (unbounded level
slabs), Theorem 1(i) (missing global forward completeness and $\mathcal{K}$ vs
$\mathcal{K}_\infty$ mismatch with Definition 2), and Theorem 1(ii) (discontinuous piecewise
$V$ on $\partial \mathcal{S}$ and missing distance-sandwich / coercivity hypotheses).
-/

public section

open Filter intervalIntegral MeasureTheory Metric Set Topology

namespace Papers.arxiv_2011_09173

/-! ## 1. Definition 4: ISSf-Barrier Functions -/

section Def4

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U]

/-- **Definition 4 (ISSf-Barrier Function)**: `h : E → ℝ` is an ISSf-barrier function for system
$\dot{x} = f(x, u)$ with ISSf gain `γ` (`ODE.IsClassK γ`) and comparison rate `α`
(`IsExtendedClassK α`) if `h` is $C^1$ and `h x ≤ -γ ‖u‖ → -α (h x) ≤ fderiv ℝ h x (f x u)`
for all `x : E` and `u : U`. -/
@[expose] def IsISSfBarrier (f : E → U → E) (h : E → ℝ) (γ α : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 h ∧ ODE.IsClassK γ ∧ IsExtendedClassK α ∧
    ∀ x : E, ∀ u : U, h x ≤ -γ ‖u‖ → -α (h x) ≤ fderiv ℝ h x (f x u)

/-- Definitional equality for `IsISSfBarrier`. -/
theorem isISSfBarrier_def (f : E → U → E) (h : E → ℝ) (γ α : ℝ → ℝ) :
    IsISSfBarrier f h γ α =
      (ContDiff ℝ 1 h ∧ ODE.IsClassK γ ∧ IsExtendedClassK α ∧
        ∀ x : E, ∀ u : U, h x ≤ -γ ‖u‖ → -α (h x) ≤ fderiv ℝ h x (f x u)) := rfl

/-- Unfolding equivalence for `IsISSfBarrier`. -/
@[simp, grind =]
theorem isISSfBarrier_iff {f : E → U → E} {h : E → ℝ} {γ α : ℝ → ℝ} :
    IsISSfBarrier f h γ α ↔
      ContDiff ℝ 1 h ∧ ODE.IsClassK γ ∧ IsExtendedClassK α ∧
        ∀ x : E, ∀ u : U, h x ≤ -γ ‖u‖ → -α (h x) ≤ fderiv ℝ h x (f x u) := Iff.rfl

theorem IsISSfBarrier.contDiff {f : E → U → E} {h : E → ℝ} {γ α : ℝ → ℝ}
    (hb : IsISSfBarrier f h γ α) : ContDiff ℝ 1 h := hb.1

theorem IsISSfBarrier.isClassK {f : E → U → E} {h : E → ℝ} {γ α : ℝ → ℝ}
    (hb : IsISSfBarrier f h γ α) : ODE.IsClassK γ := hb.2.1

theorem IsISSfBarrier.isExtendedClassK {f : E → U → E} {h : E → ℝ} {γ α : ℝ → ℝ}
    (hb : IsISSfBarrier f h γ α) : IsExtendedClassK α := hb.2.2.1

theorem IsISSfBarrier.deriv_ge {f : E → U → E} {h : E → ℝ} {γ α : ℝ → ℝ}
    (hb : IsISSfBarrier f h γ α) {x : E} {u : U} (hxu : h x ≤ -γ ‖u‖) :
    -α (h x) ≤ fderiv ℝ h x (f x u) := hb.2.2.2 x u hxu

end Def4

/-! ## 2. Proposition 1: Equivalence with Dissipation ISSf-Barrier -/

section Prop1

private theorem isISSfBarrier_of_dissipation_aux
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U]
    {f : E → U → E} {h : E → ℝ} {χ ϕ : ℝ → ℝ} {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) (hh : ContDiff ℝ 1 h)
    (hχ : IsExtendedClassKInf χ) (hϕ : ODE.IsClassKInf ϕ)
    (hdiss : ∀ x : E, ∀ u : U, -χ (h x) - ϕ ‖u‖ ≤ fderiv ℝ h x (f x u)) :
    ∃ γ α : ℝ → ℝ, ODE.IsClassKInf γ ∧ IsExtendedClassKInf α ∧
      IsISSfBarrier f h γ α := by
  let χInv : ℝ → ℝ := hχ.orderIso.symm
  let γ : ℝ → ℝ := fun r ↦ -χInv (-ϕ r / c)
  let α : ℝ → ℝ := fun s ↦ (1 - c) * χ s
  have hχInv : IsExtendedClassKInf χInv := hχ.symm_isExtendedClassKInf
  have hγ_cont : ContinuousOn γ (Ici 0) :=
    ((hχInv.isExtendedClassK.continuous.comp_continuousOn
      ((hϕ.isClassK.continuousOn.neg).div_const c)).neg)
  have hγ_zero : γ 0 = 0 := by simp [γ, χInv, hϕ.isClassK.map_zero, hχ.symm_zero]
  have hγ_mono : StrictMonoOn γ (Ici 0) := fun a ha b hb hab ↦ by
    dsimp [γ]
    refine neg_lt_neg (hχInv.isExtendedClassK.strictMono ?_)
    exact div_lt_div_of_pos_right (neg_lt_neg (hϕ.isClassK.strictMonoOn ha hb hab)) hc.1
  have hγ_top : Tendsto γ atTop atTop := by
    have hdiv : Tendsto (fun r ↦ -ϕ r / c) atTop atBot := by
      simpa only [neg_div] using
        (tendsto_neg_atBot_iff.mpr hϕ.tendsto_atTop).atBot_div_const hc.1
    exact tendsto_neg_atTop_iff.mpr (hχInv.tendsto_atBot.comp hdiv)
  have hγ : ODE.IsClassKInf γ := ⟨⟨hγ_cont, hγ_zero, hγ_mono⟩, hγ_top⟩
  have hα : IsExtendedClassKInf α := hχ.const_mul (sub_pos.mpr hc.2)
  refine ⟨γ, α, hγ, hα, hh, hγ.isClassK, hα.isExtendedClassK, fun x u hxu ↦ ?_⟩
  have hle_inv : h x ≤ χInv (-ϕ ‖u‖ / c) := by simpa [γ] using hxu
  have hχ_le : χ (h x) ≤ -ϕ ‖u‖ / c := by
    simpa only [χInv, hχ.coe_apply_symm_apply] using hχ.isExtendedClassK.monotone hle_inv
  have hmul : c * χ (h x) ≤ -ϕ ‖u‖ := (le_div_iff₀' hc.1).mp hχ_le
  have hbound : -α (h x) ≤ -χ (h x) - ϕ ‖u‖ := by dsimp [α]; linarith
  exact hbound.trans (hdiss x u)

/-- **Proposition 1 (Backward Direction, Unconditional)**: any dissipation inequality
`fderiv ℝ h x (f x u) ≥ -χ (h x) - ϕ ‖u‖` with `χ` of extended class $\mathcal{K}_\infty$ and
`ϕ` of class $\mathcal{K}_\infty$ implies `IsISSfBarrier f h γ α` (with `γ ∈ \mathcal{K}_\infty`
and `α ∈ \mathcal{K}_{\infty,\mathrm{ext}}`). -/
theorem isISSfBarrier_of_dissipation
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U]
    {f : E → U → E} {h : E → ℝ} {χ ϕ : ℝ → ℝ}
    (hh : ContDiff ℝ 1 h) (hχ : IsExtendedClassKInf χ) (hϕ : ODE.IsClassKInf ϕ)
    (hdiss : ∀ x : E, ∀ u : U, -χ (h x) - ϕ ‖u‖ ≤ fderiv ℝ h x (f x u)) :
    ∃ γ α : ℝ → ℝ, ODE.IsClassKInf γ ∧ IsExtendedClassKInf α ∧
      IsISSfBarrier f h γ α :=
  isISSfBarrier_of_dissipation_aux (c := 1 / 2) ⟨by norm_num, by norm_num⟩ hh hχ hϕ hdiss

private lemma exists_classKInf_ge_of_monotoneOn {F : ℝ → ℝ}
    (hF_zero : F 0 = 0) (hF_mono : MonotoneOn F (Ici 0))
    (hF_lim : Tendsto F (𝓝[>] 0) (𝓝 0)) :
    ∃ ψ : ℝ → ℝ, ODE.IsClassKInf ψ ∧ ∀ t, 0 ≤ t → F t ≤ ψ t := by
  let ψ : ℝ → ℝ := fun t ↦ t + ∫ u in (1 : ℝ)..2, F (t * u)
  have hint : ∀ t, 0 ≤ t → IntervalIntegrable (fun u ↦ F (t * u)) volume 1 2 := fun t ht ↦ by
    refine MonotoneOn.intervalIntegrable fun u₁ hu₁ u₂ hu₂ hu₁₂ ↦ ?_
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hu₁ hu₂
    exact hF_mono (mul_nonneg ht (by linarith [hu₁.1]))
      (mul_nonneg ht (by linarith [hu₂.1])) (mul_le_mul_of_nonneg_left hu₁₂ ht)
  have hnonneg : ∀ t, 0 ≤ t → 0 ≤ F t := fun t ht ↦ hF_zero ▸ hF_mono le_rfl ht ht
  have hψ_ge : ∀ t, 0 ≤ t → F t ≤ ψ t := fun t ht ↦ by
    have hmono_u : ∀ u ∈ Icc (1 : ℝ) 2, F t ≤ F (t * u) := fun u hu ↦
      hF_mono ht (mul_nonneg ht (by linarith [hu.1])) (le_mul_of_one_le_right ht hu.1)
    have hi : F t ≤ ∫ u in (1 : ℝ)..2, F (t * u) := by
      have hmono := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 2)
        intervalIntegrable_const (hint t ht) hmono_u
      simpa only [intervalIntegral.integral_const, sub_add_cancel, smul_eq_mul] using
        (by linarith [hmono] : F t ≤ (2 - 1) * F t) |>.trans (by simpa using hmono)
    dsimp [ψ]; linarith
  have hψ_zero : ψ 0 = 0 := by simp [ψ, hF_zero]
  have hψ_strictMono : StrictMonoOn ψ (Ici 0) := fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦ by
    have hi : ∫ u in (1 : ℝ)..2, F (t₁ * u) ≤ ∫ u in (1 : ℝ)..2, F (t₂ * u) :=
      intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 2) (hint t₁ ht₁) (hint t₂ ht₂)
        fun u hu ↦ hF_mono (mul_nonneg ht₁ (by linarith [hu.1]))
          (mul_nonneg ht₂ (by linarith [hu.1]))
          (mul_le_mul_of_nonneg_right ht₁₂.le (by linarith [hu.1]))
    dsimp [ψ]; linarith
  have hψ_top : Tendsto ψ atTop atTop := by
    refine tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_)
      tendsto_id
    have hi : (0 : ℝ) ≤ ∫ u in (1 : ℝ)..2, F (t * u) :=
      intervalIntegral.integral_nonneg (by norm_num : (1 : ℝ) ≤ 2) fun u hu ↦
        hnonneg (t * u) (mul_nonneg ht (by linarith [hu.1]))
    dsimp [ψ]; linarith
  have hψ_cont : ContinuousOn ψ (Ici 0) := fun t ht ↦ by
    rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | ht_pos
    · rw [ContinuousWithinAt, hψ_zero, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ₁, hδ₁, hFδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hF_lim (ε / 2) (half_pos hε)
      refine ⟨min (ε / 2) (δ₁ / 2), lt_min (half_pos hε) (half_pos hδ₁), fun s hs hs_dist ↦ ?_⟩
      have hs0 : 0 ≤ s := mem_Ici.mp hs
      have hs_lt : s < min (ε / 2) (δ₁ / 2) := by
        simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hs0] using hs_dist
      rcases eq_or_lt_of_le hs0 with rfl | hs_pos
      · simpa only [hψ_zero, dist_self] using hε
      · have hi_le : ∫ u in (1 : ℝ)..2, F (s * u) ≤ F (2 * s) := by
          have h := intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 2) (hint s hs0)
            intervalIntegrable_const (f := fun u ↦ F (s * u)) (g := fun _ ↦ F (2 * s))
            fun u hu ↦ by
              exact hF_mono (mul_nonneg hs0 (by linarith [hu.1])) (mem_Ici.mpr (by positivity))
                (by nlinarith [hu.2, hs0])
          calc ∫ u in (1 : ℝ)..2, F (s * u) ≤ ∫ _ in (1 : ℝ)..2, F (2 * s) := h
            _ = F (2 * s) := by norm_num
        have hi_nn : (0 : ℝ) ≤ ∫ u in (1 : ℝ)..2, F (s * u) :=
          intervalIntegral.integral_nonneg (by norm_num : (1 : ℝ) ≤ 2) fun u hu ↦
            hnonneg (s * u) (mul_nonneg hs0 (by linarith [hu.1]))
        have h2s_lt : F (2 * s) < ε / 2 := by
          have hmem : (2 * s) ∈ Ioi (0 : ℝ) := show (0 : ℝ) < 2 * s by positivity
          have hdist : dist (2 * s) 0 < δ₁ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
            linarith [hs_lt.trans_le (min_le_right _ _)]
          have h1 := hFδ₁ hmem hdist
          rwa [Real.dist_eq, sub_zero,
            abs_of_nonneg (hnonneg (2 * s) (by positivity))] at h1
        have hψ_nn : 0 ≤ ψ s := by dsimp [ψ]; linarith
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hψ_nn]
        dsimp [ψ]; linarith [hs_lt.trans_le (min_le_left _ _)]
    · have hint_F : ∀ a b : ℝ, a ∈ Icc 0 (4 * t) → b ∈ Icc 0 (4 * t) →
          IntervalIntegrable F volume a b := fun a b ha hb ↦
        MonotoneOn.intervalIntegrable fun x hx y hy hxy ↦
          hF_mono ((uIcc_subset_Icc ha hb hx).1) ((uIcc_subset_Icc ha hb hy).1) hxy
      let M : ℝ := F (4 * t)
      let G : ℝ → ℝ := fun s ↦ ∫ v in s..(2 * s), F v
      have hG_cont : ContinuousAt G t := by
        rw [Metric.continuousAt_iff]
        intro ε hε
        let δ : ℝ := min (t / 2) (ε / (3 * M + 1))
        have hδ_pos : 0 < δ :=
          lt_min (half_pos ht_pos) (div_pos hε (by linarith [hnonneg (4 * t) (by positivity)]))
        refine ⟨δ, hδ_pos, fun s hs_dist ↦ ?_⟩
        have hs_bd : |s - t| < t / 2 := by
          rw [Real.dist_eq] at hs_dist; exact hs_dist.trans_le (min_le_left _ _)
        have hs_lo : t / 2 < s := by linarith [(abs_lt.mp hs_bd).1]
        have hs_hi : s < 2 * t := by linarith [(abs_lt.mp hs_bd).2]
        have hs_mem : s ∈ Icc 0 (4 * t) := ⟨by linarith, by linarith⟩
        have h2s_mem : 2 * s ∈ Icc 0 (4 * t) := ⟨by linarith, by linarith⟩
        have ht_mem : t ∈ Icc 0 (4 * t) := ⟨ht_pos.le, by linarith⟩
        have h2t_mem : 2 * t ∈ Icc 0 (4 * t) := ⟨by linarith, by linarith⟩
        have hadj1 := intervalIntegral.integral_add_adjacent_intervals
          (hint_F t s ht_mem hs_mem) (hint_F s (2 * s) hs_mem h2s_mem)
        have hadj2 := intervalIntegral.integral_add_adjacent_intervals
          (hint_F t (2 * t) ht_mem h2t_mem) (hint_F (2 * t) (2 * s) h2t_mem h2s_mem)
        have hdiff : G s - G t = (∫ v in (2 * t)..(2 * s), F v) - ∫ v in t..s, F v := by
          dsimp [G]; linarith
        have hnorm1 : ‖∫ v in (2 * t)..(2 * s), F v‖ ≤ M * |(2 * s) - (2 * t)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun v hv ↦ by
            have hv_mem : v ∈ Icc (0 : ℝ) (4 * t) :=
              (uIoc_subset_uIcc.trans (uIcc_subset_Icc h2t_mem h2s_mem)) hv
            rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg v hv_mem.1)]
            exact hF_mono hv_mem.1 (mem_Ici.mpr (by positivity)) hv_mem.2
        have hnorm2 : ‖∫ v in t..s, F v‖ ≤ M * |s - t| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun v hv ↦ by
            have hv_mem : v ∈ Icc (0 : ℝ) (4 * t) :=
              (uIoc_subset_uIcc.trans (uIcc_subset_Icc ht_mem hs_mem)) hv
            rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg v hv_mem.1)]
            exact hF_mono hv_mem.1 (mem_Ici.mpr (by positivity)) hv_mem.2
        rw [Real.dist_eq]
        have htri : |G s - G t| ≤ |∫ v in (2 * t)..(2 * s), F v| + |∫ v in t..s, F v| := by
          rw [hdiff]; exact abs_sub _ _
        rw [Real.norm_eq_abs] at hnorm1 hnorm2
        have hst_lt : |s - t| < ε / (3 * M + 1) :=
          (Real.dist_eq s t ▸ hs_dist).trans_le (min_le_right _ _)
        have hM_nn : 0 ≤ M := hnonneg (4 * t) (by positivity)
        have h2abs : |(2 * s) - (2 * t)| = 2 * |s - t| := by
          rw [show (2 * s) - (2 * t) = 2 * (s - t) by ring, abs_mul, abs_of_pos two_pos]
        rw [h2abs] at hnorm1
        have hlt_eps : (3 * M) * |s - t| < ε := by
          have h1 : (3 * M + 1) * |s - t| < ε := (lt_div_iff₀' (by linarith)).mp hst_lt
          nlinarith [abs_nonneg (s - t)]
        linarith
      have hev : ψ =ᶠ[𝓝 t] fun s ↦ s + s⁻¹ * G s := by
        filter_upwards [Ioi_mem_nhds ht_pos] with s (hs : 0 < s)
        have hsub := intervalIntegral.integral_comp_mul_left (f := F) (a := (1 : ℝ)) (b := 2)
          hs.ne'
        rw [mul_one, mul_comm s 2, smul_eq_mul] at hsub
        exact congrArg (s + ·) hsub
      exact ((continuousAt_id.add ((continuousAt_inv₀ ht_pos.ne').mul hG_cont)).congr
        hev.symm).continuousWithinAt
  exact ⟨ψ, ⟨⟨hψ_cont, hψ_zero, hψ_strictMono⟩, hψ_top⟩, hψ_ge⟩

/-- **Proposition 1 (Repaired Forward Direction under Compact Level Slabs)**: if `f` is continuous
on `E × U`, `U` is proper (`[ProperSpace U]`), all level slabs `{x : E | a ≤ h x ∧ h x ≤ b}` are
compact, and `IsISSfBarrier f h γ α` holds with `IsExtendedClassKInf α`, then there exist
`χ` (extended class $\mathcal{K}_\infty$) and `ϕ` (class $\mathcal{K}_\infty$) satisfying the
dissipation inequality `-χ (h x) - ϕ ‖u‖ ≤ fderiv ℝ h x (f x u)` everywhere. -/
theorem dissipation_of_isISSfBarrier_of_compactSlabs
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [ProperSpace U]
    {f : E → U → E} {h : E → ℝ} {γ α : ℝ → ℝ}
    (hf : Continuous (fun p : E × U ↦ f p.1 p.2))
    (h_compact : ∀ a b : ℝ, IsCompact {x : E | a ≤ h x ∧ h x ≤ b})
    (hbarr : IsISSfBarrier f h γ α) (hα_inf : IsExtendedClassKInf α) :
    ∃ χ ϕ : ℝ → ℝ, IsExtendedClassKInf χ ∧ ODE.IsClassKInf ϕ ∧
      ∀ x : E, ∀ u : U, -χ (h x) - ϕ ‖u‖ ≤ fderiv ℝ h x (f x u) := by
  let D : E → U → ℝ := fun x u ↦ -(fderiv ℝ h x (f x u))
  have hD_cont : Continuous (fun p : E × U ↦ D p.1 p.2) :=
    ((hbarr.contDiff.continuous_fderiv one_ne_zero).comp continuous_fst |>.clm_apply hf).neg
  have hh_cont : Continuous h := hbarr.contDiff.continuous
  let S_neg : ℝ → Set (E × U) := fun r ↦ {x : E | -γ r ≤ h x ∧ h x ≤ 0} ×ˢ closedBall (0 : U) r
  let S_pos : ℝ → Set (E × U) := fun t ↦ {x : E | 0 ≤ h x ∧ h x ≤ t} ×ˢ closedBall (0 : U) t
  have hS_neg_comp : ∀ r, IsCompact (S_neg r) :=
    fun r ↦ (h_compact (-γ r) 0).prod (isCompact_closedBall 0 r)
  have hS_pos_comp : ∀ t, IsCompact (S_pos t) :=
    fun t ↦ (h_compact 0 t).prod (isCompact_closedBall 0 t)
  let g_neg : E × U → ℝ := fun p ↦ D p.1 p.2 - α (h p.1)
  have hg_neg_cont : Continuous g_neg :=
    hD_cont.sub (hα_inf.isExtendedClassK.continuous.comp (hh_cont.comp continuous_fst))
  let G_neg : ℝ → ℝ := fun r ↦ if r ≤ 0 then 0 else sSup (insert 0 (g_neg '' S_neg r))
  let M : ℝ → ℝ := fun t ↦
    if t ≤ 0 then 0 else sSup (insert 0 ((fun p : E × U ↦ D p.1 p.2) '' S_pos t))
  have hG_bdd : ∀ r, BddAbove (insert 0 (g_neg '' S_neg r)) := fun r ↦
    BddAbove.insert 0 ((hS_neg_comp r).image hg_neg_cont).bddAbove
  have hM_bdd : ∀ t, BddAbove (insert 0 ((fun p : E × U ↦ D p.1 p.2) '' S_pos t)) := fun t ↦
    BddAbove.insert 0 ((hS_pos_comp t).image hD_cont).bddAbove
  have hG_zero : G_neg 0 = 0 := by simp [G_neg]
  have hM_zero : M 0 = 0 := by simp [M]
  have hG_nn : ∀ r, 0 ≤ G_neg r := fun r ↦ by
    dsimp [G_neg]; split_ifs with h
    · exact le_rfl
    · exact le_csSup (hG_bdd r) (mem_insert 0 _)
  have hM_nn : ∀ t, 0 ≤ M t := fun t ↦ by
    dsimp [M]; split_ifs with h
    · exact le_rfl
    · exact le_csSup (hM_bdd t) (mem_insert 0 _)
  have hG_mono : MonotoneOn G_neg (Ici 0) := fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦ by
    rcases eq_or_lt_of_le (mem_Ici.mp hr₁) with rfl | hr₁_pos
    · rw [hG_zero]; exact hG_nn r₂
    · have hr₂_pos : 0 < r₂ := hr₁_pos.trans_le hr₁₂
      dsimp [G_neg]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd hr₁_pos h.not_gt),
        ite_eq_right_iff.mpr (fun h ↦ absurd hr₂_pos h.not_gt)]
      refine csSup_le_csSup (hG_bdd r₂) (insert_nonempty _ _) (insert_subset_insert ?_)
      refine image_mono (Set.prod_mono (fun x hx ↦ ⟨?_, hx.2⟩) (closedBall_subset_closedBall hr₁₂))
      exact (neg_le_neg (hbarr.isClassK.monotoneOn hr₁ hr₂ hr₁₂)).trans hx.1
  have hM_mono : MonotoneOn M (Ici 0) := fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦ by
    rcases eq_or_lt_of_le (mem_Ici.mp ht₁) with rfl | ht₁_pos
    · rw [hM_zero]; exact hM_nn t₂
    · have ht₂_pos : 0 < t₂ := ht₁_pos.trans_le ht₁₂
      dsimp [M]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd ht₁_pos h.not_gt),
        ite_eq_right_iff.mpr (fun h ↦ absurd ht₂_pos h.not_gt)]
      refine csSup_le_csSup (hM_bdd t₂) (insert_nonempty _ _) (insert_subset_insert ?_)
      exact image_mono (Set.prod_mono (fun x hx ↦ ⟨hx.1, hx.2.trans ht₁₂⟩)
        (closedBall_subset_closedBall ht₁₂))
  have hG_lim : Tendsto G_neg (𝓝[>] 0) (𝓝 0) := by
    by_contra hnot
    rw [Metric.tendsto_nhdsWithin_nhds] at hnot
    push Not at hnot
    obtain ⟨ε, hε, h_exists⟩ := hnot
    have h_seq : ∀ n : ℕ, ∃ r ∈ Ioo (0 : ℝ) (min 1 (1 / ((n : ℝ) + 1))), ε ≤ G_neg r := fun n ↦ by
      obtain ⟨r, hr_pos, hr_dist, hr_ge⟩ :=
        h_exists (min 1 (1 / ((n : ℝ) + 1))) (lt_min zero_lt_one (by positivity))
      rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos] at hr_dist
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hG_nn r)] at hr_ge
      exact ⟨r, ⟨hr_pos, hr_dist⟩, hr_ge⟩
    choose r hr_mem hr_ge using h_seq
    have h_pt : ∀ n : ℕ, ∃ p ∈ S_neg (r n), ε / 2 ≤ g_neg p := fun n ↦ by
      by_contra h_all; push Not at h_all
      have hsup : G_neg (r n) ≤ ε / 2 := by
        dsimp [G_neg]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd (hr_mem n).1 h.not_gt)]
        refine csSup_le (insert_nonempty _ _) ?_
        rintro y (rfl | ⟨p, hp, rfl⟩)
        · exact (half_pos hε).le
        · exact (h_all p hp).le
      linarith [hr_ge n]
    choose p hp_mem hp_ge using h_pt
    have hp_S1 : ∀ n : ℕ, p n ∈ S_neg 1 := fun n ↦
      ⟨⟨((neg_le_neg (hbarr.isClassK.monotoneOn (hr_mem n).1.le zero_le_one
          ((hr_mem n).2.le.trans (min_le_left _ _)))).trans (hp_mem n).1.1), (hp_mem n).1.2⟩,
        closedBall_subset_closedBall ((hr_mem n).2.le.trans (min_le_left _ _)) (hp_mem n).2⟩
    obtain ⟨pStar, _, φ, hφ_mono, hφ_lim⟩ := (hS_neg_comp 1).tendsto_subseq hp_S1
    have hr_zero : Tendsto (fun n ↦ r (φ n)) atTop (𝓝[Ici 0] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (squeeze_zero (fun n ↦ (hr_mem (φ n)).1.le)
          (fun n ↦ ((hr_mem (φ n)).2.trans_le (min_le_right _ _)).le)
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop))
        (Eventually.of_forall fun n ↦ (hr_mem (φ n)).1.le)
    have hγr_zero : Tendsto (fun n ↦ -γ (r (φ n))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ -γ (r (φ n))) atTop (𝓝 (-γ 0)) :=
        ((hbarr.isClassK.continuousOn 0 le_rfl).tendsto.comp hr_zero).neg
      simpa only [hbarr.isClassK.map_zero, neg_zero] using h1
    have hp_h_zero : h pStar.1 = 0 := le_antisymm
      (le_of_tendsto ((hh_cont.comp continuous_fst).continuousAt.tendsto.comp hφ_lim)
        (Eventually.of_forall fun n ↦ (hp_mem (φ n)).1.2))
      (le_of_tendsto_of_tendsto hγr_zero
        ((hh_cont.comp continuous_fst).continuousAt.tendsto.comp hφ_lim)
        (Eventually.of_forall fun n ↦ (hp_mem (φ n)).1.1))
    have hp_u_zero : pStar.2 = 0 := dist_eq_zero.mp <| tendsto_nhds_unique
      ((continuous_snd.continuousAt.tendsto.comp hφ_lim).dist tendsto_const_nhds)
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hp_mem (φ n)).2)
        (squeeze_zero (fun n ↦ (hr_mem (φ n)).1.le)
          (fun n ↦ ((hr_mem (φ n)).2.trans_le (min_le_right _ _)).le)
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)))
    have hg_le0 : g_neg pStar ≤ 0 := by
      have hxu : h pStar.1 ≤ -γ ‖pStar.2‖ := by
        simp [hp_h_zero, hp_u_zero, hbarr.isClassK.map_zero]
      have hder := hbarr.deriv_ge hxu
      dsimp [g_neg, D]; linarith
    have hg_ge : ε / 2 ≤ g_neg pStar :=
      ge_of_tendsto (hg_neg_cont.continuousAt.tendsto.comp hφ_lim)
        (Eventually.of_forall fun n ↦ hp_ge (φ n))
    linarith
  have hM_lim : Tendsto M (𝓝[>] 0) (𝓝 0) := by
    by_contra hnot
    rw [Metric.tendsto_nhdsWithin_nhds] at hnot
    push Not at hnot
    obtain ⟨ε, hε, h_exists⟩ := hnot
    have h_seq : ∀ n : ℕ, ∃ t ∈ Ioo (0 : ℝ) (min 1 (1 / ((n : ℝ) + 1))), ε ≤ M t := fun n ↦ by
      obtain ⟨t, ht_pos, ht_dist, ht_ge⟩ :=
        h_exists (min 1 (1 / ((n : ℝ) + 1))) (lt_min zero_lt_one (by positivity))
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at ht_dist
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hM_nn t)] at ht_ge
      exact ⟨t, ⟨ht_pos, ht_dist⟩, ht_ge⟩
    choose t ht_mem ht_ge using h_seq
    have h_pt : ∀ n : ℕ, ∃ p ∈ S_pos (t n), ε / 2 ≤ D p.1 p.2 := fun n ↦ by
      by_contra h_all; push Not at h_all
      have hsup : M (t n) ≤ ε / 2 := by
        dsimp [M]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd (ht_mem n).1 h.not_gt)]
        refine csSup_le (insert_nonempty _ _) ?_
        rintro y (rfl | ⟨p, hp, rfl⟩)
        · exact (half_pos hε).le
        · exact (h_all p hp).le
      linarith [ht_ge n]
    choose p hp_mem hp_ge using h_pt
    have hp_S1 : ∀ n : ℕ, p n ∈ S_pos 1 := fun n ↦
      ⟨⟨(hp_mem n).1.1, (hp_mem n).1.2.trans ((ht_mem n).2.le.trans (min_le_left _ _))⟩,
        closedBall_subset_closedBall ((ht_mem n).2.le.trans (min_le_left _ _)) (hp_mem n).2⟩
    obtain ⟨pStar, _, φ, hφ_mono, hφ_lim⟩ := (hS_pos_comp 1).tendsto_subseq hp_S1
    have ht_zero : Tendsto (fun n ↦ t (φ n)) atTop (𝓝 0) :=
      squeeze_zero (fun n ↦ (ht_mem (φ n)).1.le)
        (fun n ↦ ((ht_mem (φ n)).2.trans_le (min_le_right _ _)).le)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
    have hp_h_zero : h pStar.1 = 0 := le_antisymm
      (le_of_tendsto_of_tendsto ((hh_cont.comp continuous_fst).continuousAt.tendsto.comp hφ_lim)
        ht_zero (Eventually.of_forall fun n ↦ (hp_mem (φ n)).1.2))
      (ge_of_tendsto ((hh_cont.comp continuous_fst).continuousAt.tendsto.comp hφ_lim)
        (Eventually.of_forall fun n ↦ (hp_mem (φ n)).1.1))
    have hp_u_zero : pStar.2 = 0 := dist_eq_zero.mp <| tendsto_nhds_unique
      ((continuous_snd.continuousAt.tendsto.comp hφ_lim).dist tendsto_const_nhds)
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hp_mem (φ n)).2) ht_zero)
    have hD_le0 : D pStar.1 pStar.2 ≤ 0 := by
      have hxu : h pStar.1 ≤ -γ ‖pStar.2‖ := by
        simp [hp_h_zero, hp_u_zero, hbarr.isClassK.map_zero]
      have hder := hbarr.deriv_ge hxu
      rw [hp_h_zero, hα_inf.isExtendedClassK.map_zero, neg_zero] at hder
      dsimp [D]; linarith
    have hD_ge : ε / 2 ≤ D pStar.1 pStar.2 :=
      ge_of_tendsto (hD_cont.continuousAt.tendsto.comp hφ_lim)
        (Eventually.of_forall fun n ↦ hp_ge (φ n))
    linarith
  obtain ⟨χ_pos, hχ_pos, hχ_pos_ge⟩ := exists_classKInf_ge_of_monotoneOn hM_zero hM_mono hM_lim
  obtain ⟨ϕ, hϕ, hϕ_ge⟩ := exists_classKInf_ge_of_monotoneOn
    (by simp [hG_zero, hM_zero]) (hG_mono.add hM_mono) (by simpa using hG_lim.add hM_lim)
  let χ : ℝ → ℝ := fun s ↦ if 0 ≤ s then χ_pos s else α s
  have hχ_nonneg : ∀ s, 0 ≤ s → χ s = χ_pos s := fun s hs ↦
    by dsimp [χ]; exact ite_eq_left_iff.mpr fun h ↦ absurd hs h
  have hχ_neg : ∀ s < 0, χ s = α s := fun s hs ↦
    by dsimp [χ]; exact ite_eq_right_iff.mpr fun h ↦ absurd hs h.not_gt
  have hχ_zero : χ 0 = 0 := by rw [hχ_nonneg 0 le_rfl, hχ_pos.isClassK.map_zero]
  have hχ_cont : Continuous χ := by
    have h1 : ContinuousOn χ (Ici 0) :=
      hχ_pos.isClassK.continuousOn.congr fun s hs ↦ hχ_nonneg s hs
    have h2 : ContinuousOn χ (Iic 0) :=
      hα_inf.isExtendedClassK.continuous.continuousOn.congr fun s hs ↦ by
        rcases eq_or_lt_of_le (mem_Iic.mp hs) with rfl | hlt
        · simp [hχ_zero, hα_inf.isExtendedClassK.map_zero]
        · exact hχ_neg s hlt
    rw [← continuousOn_univ, ← Ici_union_Iic]
    exact h1.union_of_isClosed h2 isClosed_Ici isClosed_Iic
  have hχ_mono : StrictMono χ := fun a b hab ↦ by
    rcases le_or_gt 0 a with ha | ha <;> rcases le_or_gt 0 b with hb | hb
    · rw [hχ_nonneg a ha, hχ_nonneg b hb]; exact hχ_pos.isClassK.strictMonoOn ha hb hab
    · linarith
    · rw [hχ_neg a ha, hχ_nonneg b hb]
      exact (hα_inf.isExtendedClassK.neg_of_neg ha).trans_le (hχ_pos.isClassK.nonneg hb)
    · rw [hχ_neg a ha, hχ_neg b hb]; exact hα_inf.isExtendedClassK.strictMono hab
  have hχ_top : Tendsto χ atTop atTop := hχ_pos.tendsto_atTop.congr' <|
    eventually_ge_atTop (0 : ℝ) |>.mono fun s hs ↦ (hχ_nonneg s hs).symm
  have hχ_bot : Tendsto χ atBot atBot := hα_inf.tendsto_atBot.congr' <|
    eventually_lt_atBot (0 : ℝ) |>.mono fun s hs ↦ (hχ_neg s hs).symm
  refine ⟨χ, ϕ, ⟨⟨hχ_cont, hχ_zero, hχ_mono⟩, hχ_top, hχ_bot⟩, hϕ, fun x u ↦ ?_⟩
  rcases le_or_gt (h x) (-γ ‖u‖) with h1 | h2
  · have hx_nonpos : h x ≤ 0 := h1.trans (neg_nonpos.mpr (hbarr.isClassK.nonneg (norm_nonneg u)))
    have hχ_eq : χ (h x) = α (h x) := by
      rcases eq_or_lt_of_le hx_nonpos with h0 | hlt
      · simp [h0, hχ_zero, hα_inf.isExtendedClassK.map_zero]
      · exact hχ_neg (h x) hlt
    have hϕ_nn : 0 ≤ ϕ ‖u‖ := hϕ.isClassK.nonneg (norm_nonneg u)
    rw [hχ_eq]; linarith [hbarr.deriv_ge h1]
  · rcases le_or_gt (h x) 0 with hx_nonpos | hx_pos
    · have hu_pos : 0 < ‖u‖ := by
        by_contra hnot; push Not at hnot
        have hu0 : ‖u‖ = 0 := le_antisymm hnot (norm_nonneg u)
        rw [hu0, hbarr.isClassK.map_zero, neg_zero] at h2
        linarith
      have hx_mem : (x, u) ∈ S_neg ‖u‖ :=
        ⟨⟨h2.le, hx_nonpos⟩, mem_closedBall_zero_iff.mpr le_rfl⟩
      have hg_le : g_neg (x, u) ≤ G_neg ‖u‖ := by
        dsimp [G_neg]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd hu_pos h.not_gt)]
        exact le_csSup (hG_bdd ‖u‖) (mem_insert_of_mem _ (mem_image_of_mem g_neg hx_mem))
      have hχ_eq : χ (h x) = α (h x) := by
        rcases eq_or_lt_of_le hx_nonpos with h0 | hlt
        · simp [h0, hχ_zero, hα_inf.isExtendedClassK.map_zero]
        · exact hχ_neg (h x) hlt
      have hD_le : D x u ≤ α (h x) + G_neg ‖u‖ := by dsimp [g_neg] at hg_le; linarith
      have hG_le_ϕ : G_neg ‖u‖ ≤ ϕ ‖u‖ :=
        le_trans (le_add_of_nonneg_right (hM_nn ‖u‖)) (hϕ_ge ‖u‖ (norm_nonneg u))
      dsimp [D] at hD_le; rw [hχ_eq]; linarith
    · let t : ℝ := max (h x) ‖u‖
      have ht_pos : 0 < t := lt_of_lt_of_le hx_pos (le_max_left _ _)
      have hx_mem : (x, u) ∈ S_pos t :=
        ⟨⟨hx_pos.le, le_max_left _ _⟩, mem_closedBall_zero_iff.mpr (le_max_right _ _)⟩
      have hD_le_M : D x u ≤ M t := by
        dsimp [M]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd ht_pos h.not_gt)]
        exact le_csSup (hM_bdd t) (mem_insert_of_mem _ (mem_image_of_mem _ hx_mem))
      have hM_split : M t ≤ M (h x) + M ‖u‖ := by
        rcases le_total (h x) ‖u‖ with hle | hle
        · have ht_eq : t = ‖u‖ := max_eq_right hle
          rw [ht_eq]; exact le_add_of_nonneg_left (hM_nn (h x))
        · have ht_eq : t = h x := max_eq_left hle
          rw [ht_eq]; exact le_add_of_nonneg_right (hM_nn ‖u‖)
      have hM1 : M (h x) ≤ χ (h x) := by
        rw [hχ_nonneg (h x) hx_pos.le]; exact hχ_pos_ge (h x) hx_pos.le
      have hM2 : M ‖u‖ ≤ ϕ ‖u‖ :=
        (le_add_of_nonneg_left (hG_nn ‖u‖)).trans (hϕ_ge ‖u‖ (norm_nonneg u))
      dsimp [D] at hD_le_M; linarith

private noncomputable def e2Proj (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private noncomputable def e2Vec (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

private lemma e2Vec_apply0 (a b : ℝ) : (e2Vec a b).ofLp 0 = a := by simp [e2Vec]
private lemma e2Vec_apply1 (a b : ℝ) : (e2Vec a b).ofLp 1 = b := by simp [e2Vec]

@[simp] private lemma e2Proj0_e2Vec (a b : ℝ) : e2Proj 0 (e2Vec a b) = a := by
  simp [e2Proj, e2Vec]

@[simp] private lemma e2Proj1_e2Vec (a b : ℝ) : e2Proj 1 (e2Vec a b) = b := by
  simp [e2Proj, e2Vec]

/-- **Proposition 1 Counterexample (Noncompact Level Slabs)**: on `EuclideanSpace ℝ (Fin 2)` with
`U = ℝ`, `h(x₁, x₂) = x₁`, and `f((x₁, x₂), u) = (-x₁ - max(x₁ + u²/(1+u²), 0) x₂², 0)`, `f` is
locally Lipschitz with `f(0, 0) = 0`, `IsISSfBarrier f h id id` holds (`γ = α = id`), yet no
`χ` (`χ 0 = 0`) and `ϕ` can satisfy the dissipation inequality everywhere because level sets of `h`
are unbounded in `x₂`. -/
theorem prop1_counterexample_noncompact :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
      (h : EuclideanSpace ℝ (Fin 2) → ℝ),
      f 0 0 = 0 ∧ LocallyLipschitz (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ f p.1 p.2) ∧
      IsExtendedClassKInf id ∧ IsISSfBarrier f h id id ∧
      ¬ ∃ χ ϕ : ℝ → ℝ, χ 0 = 0 ∧
        ∀ x : EuclideanSpace ℝ (Fin 2), ∀ u : ℝ, -χ (h x) - ϕ ‖u‖ ≤ fderiv ℝ h x (f x u) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let h : E2 → ℝ := fun x ↦ e2Proj 0 x
  let f : E2 → ℝ → E2 := fun x u ↦
    e2Vec (-x.ofLp 0 - max (x.ofLp 0 + u ^ 2 / (1 + u ^ 2)) 0 * (x.ofLp 1) ^ 2) 0
  have hf0 : f 0 0 = 0 := by simp [f, e2Vec]
  have hf_lip : LocallyLipschitz (fun p : E2 × ℝ ↦ f p.1 p.2) := by
    have h0_lip : LocallyLipschitz (fun p : E2 × ℝ ↦ e2Proj 0 p.1) :=
      ((e2Proj 0).contDiff.comp contDiff_fst).locallyLipschitz
    have hu_cd : ContDiff ℝ 1 (fun p : E2 × ℝ ↦ p.2 ^ 2 / (1 + p.2 ^ 2)) :=
      (contDiff_snd.pow 2).div (contDiff_const.add (contDiff_snd.pow 2))
        fun p ↦ by positivity
    have hmax_lip : LocallyLipschitz (fun p : E2 × ℝ ↦
        max (e2Proj 0 p.1 + p.2 ^ 2 / (1 + p.2 ^ 2)) 0) :=
      (LipschitzWith.id.max_const (0 : ℝ)).locallyLipschitz.comp
        (h0_lip.add hu_cd.locallyLipschitz)
    have h1sq_lip : LocallyLipschitz (fun p : E2 × ℝ ↦ (e2Proj 1 p.1) ^ 2) :=
      (((e2Proj 1).contDiff.comp contDiff_fst).pow 2).locallyLipschitz
    have hsc_lip : LocallyLipschitz (fun p : E2 × ℝ ↦
        -e2Proj 0 p.1 - max (e2Proj 0 p.1 + p.2 ^ 2 / (1 + p.2 ^ 2)) 0 * (e2Proj 1 p.1) ^ 2) :=
      h0_lip.neg.sub
        ((((contDiff_fst (𝕜 := ℝ) (n := 1)).mul
          (contDiff_snd (𝕜 := ℝ) (n := 1))).locallyLipschitz).comp (hmax_lip.prodMk h1sq_lip))
    exact ((ContinuousLinearMap.toSpanSingleton ℝ
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).lipschitzWith.locallyLipschitz.comp
      hsc_lip).add (LocallyLipschitz.const ((0 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  have hh_cd : ContDiff ℝ 1 h := (e2Proj 0).contDiff
  have h_deriv : ∀ x u, fderiv ℝ h x (f x u) =
      -x.ofLp 0 - max (x.ofLp 0 + u ^ 2 / (1 + u ^ 2)) 0 * (x.ofLp 1) ^ 2 := fun x u ↦ by
    have hfder : fderiv ℝ h x = e2Proj 0 := (e2Proj 0).hasFDerivAt.fderiv
    rw [hfder]; dsimp [f]; rw [e2Proj0_e2Vec]
  have hbarr : IsISSfBarrier f h id id := by
    refine ⟨hh_cd, ODE.isClassK_id, isExtendedClassK_id, fun x u hxu ↦ ?_⟩
    rw [h_deriv x u]
    have hu_le : u ^ 2 / (1 + u ^ 2) ≤ |u| := by
      have hpos : 0 < 1 + u ^ 2 := by positivity
      rw [div_le_iff₀ hpos]
      rcases le_total |u| 1 with h1 | h1
      · have hsq : u ^ 2 = |u| * |u| := by rw [← sq_abs, sq]
        nlinarith [sq_nonneg u, abs_nonneg u]
      · nlinarith [sq_nonneg u, sq_abs u]
    have hle0 : x.ofLp 0 + u ^ 2 / (1 + u ^ 2) ≤ 0 := by
      have hx1 : x.ofLp 0 ≤ -|u| := by simpa [h, e2Proj] using hxu
      linarith
    rw [max_eq_right hle0, zero_mul, sub_zero]
    simp [h, e2Proj]
  refine ⟨f, h, hf0, hf_lip, isExtendedClassKInf_id, hbarr, ?_⟩
  rintro ⟨χ, ϕ, hχ0, hdiss⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 * ϕ 1) 0)
  let x : E2 := e2Vec 0 N
  have hspec := hdiss x (1 : ℝ)
  have hx0 : h x = 0 := by simp [h, x]
  rw [hx0, hχ0, neg_zero, zero_sub, norm_one, h_deriv x 1,
    e2Vec_apply0, e2Vec_apply1, neg_zero, zero_add, zero_sub] at hspec
  have hmax_pos : max ((1 : ℝ) ^ 2 / (1 + (1 : ℝ) ^ 2)) 0 = 1 / 2 := by norm_num
  rw [hmax_pos] at hspec
  have h1 : (N : ℝ) ^ 2 ≤ 2 * ϕ 1 := by linarith
  have hN_pos : 0 < N := by
    exact_mod_cast (le_max_right (2 * ϕ 1) 0).trans_lt hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN_pos
  have hN_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  linarith [hN.trans_le' (le_max_left _ _)]

/-- **Proposition 1 Joint Non-Vacuity Witness (Compact Level Slabs)**: on
`EuclideanSpace ℝ (Fin 2)` with `f(x, u) = -2 * x + u` and `h(x₁, x₂) = 1 - (x₁² + x₂²)`, all
closed level slabs `{x | a ≤ h x ∧ h x ≤ b}` are compact,
`IsISSfBarrier f h (fun r ↦ 2 * r ^ 2) id` holds, and `dissipation_of_isISSfBarrier_of_compactSlabs`
produces global dissipation functions `χ ∈ \mathcal{K}_{\infty,\mathrm{ext}}` and
`ϕ ∈ \mathcal{K}_\infty`. -/
theorem prop1_compactSlab_witness :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let f : E2 → E2 → E2 := fun x u ↦ (-2 : ℝ) • x + u
    let h : E2 → ℝ := fun x ↦ 1 - ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2)
    let γ : ℝ → ℝ := fun r ↦ 2 * r ^ 2
    IsISSfBarrier f h γ id ∧
    (∀ a b : ℝ, IsCompact {x : E2 | a ≤ h x ∧ h x ≤ b}) ∧
    ∃ χ ϕ : ℝ → ℝ, IsExtendedClassKInf χ ∧ ODE.IsClassKInf ϕ ∧
      ∀ x : E2, ∀ u : E2, -χ (h x) - ϕ ‖u‖ ≤ fderiv ℝ h x (f x u) := by
  intro E2 f h γ
  have hh_cd : ContDiff ℝ 1 h :=
    contDiff_const.sub (((e2Proj 0).contDiff.pow 2).add ((e2Proj 1).contDiff.pow 2))
  have hγ_k : ODE.IsClassK γ := by
    refine ⟨(continuous_const.mul (continuous_id.pow 2)).continuousOn, by simp [γ], ?_⟩
    intro a ha b _ hab
    dsimp [γ]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hab (mem_Ici.mp ha) (by norm_num)) zero_lt_two
  have h_deriv : ∀ x u : E2, fderiv ℝ h x (f x u) =
      4 * ((e2Proj 0 x) ^ 2 + (e2Proj 1 x) ^ 2) -
        2 * (e2Proj 0 x * e2Proj 0 u + e2Proj 1 x * e2Proj 1 u) := fun x u ↦ by
    let g : E2 → ℝ := fun z ↦ 1 - ((e2Proj 0 z) ^ 2 + (e2Proj 1 z) ^ 2)
    have hdh : HasFDerivAt g
        (-((2 • (e2Proj 0 x) ^ (2 - 1)) • e2Proj 0 +
           (2 • (e2Proj 1 x) ^ (2 - 1)) • e2Proj 1)) x :=
      (((e2Proj 0).hasFDerivAt (x := x)).pow 2 |>.add
        (((e2Proj 1).hasFDerivAt (x := x)).pow 2)).const_sub 1
    have hhg : h = g := rfl
    rw [hhg, hdh.fderiv]
    simp only [neg_apply, add_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one]
    dsimp [f]
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  have hbarr : IsISSfBarrier f h γ id := by
    refine ⟨hh_cd, hγ_k, isExtendedClassK_id, fun x u hxu ↦ ?_⟩
    rw [h_deriv x u]
    have hu0 : (e2Proj 0 u) ^ 2 ≤ ‖u‖ ^ 2 := by
      have hle : |e2Proj 0 u| ≤ ‖u‖ := PiLp.norm_apply_le u (0 : Fin 2)
      nlinarith [abs_nonneg (e2Proj 0 u), sq_abs (e2Proj 0 u)]
    have hu1 : (e2Proj 1 u) ^ 2 ≤ ‖u‖ ^ 2 := by
      have hle : |e2Proj 1 u| ≤ ‖u‖ := PiLp.norm_apply_le u (1 : Fin 2)
      nlinarith [abs_nonneg (e2Proj 1 u), sq_abs (e2Proj 1 u)]
    have hcs0 : 2 * (e2Proj 0 x * e2Proj 0 u) ≤ (e2Proj 0 x) ^ 2 + (e2Proj 0 u) ^ 2 := by
      nlinarith [sq_nonneg (e2Proj 0 x - e2Proj 0 u)]
    have hcs1 : 2 * (e2Proj 1 x * e2Proj 1 u) ≤ (e2Proj 1 x) ^ 2 + (e2Proj 1 u) ^ 2 := by
      nlinarith [sq_nonneg (e2Proj 1 x - e2Proj 1 u)]
    have hnorm_nn : 0 ≤ ‖u‖ ^ 2 := sq_nonneg ‖u‖
    dsimp [h, γ, id, e2Proj] at *
    linarith
  have hslab : ∀ a b : ℝ, IsCompact {x : E2 | a ≤ h x ∧ h x ≤ b} := fun a b ↦ by
    have hcl : IsClosed {x : E2 | a ≤ h x ∧ h x ≤ b} :=
      isClosed_Icc.preimage hh_cd.continuous
    have hbdd : Bornology.IsBounded {x : E2 | a ≤ h x ∧ h x ≤ b} := by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨2 * (max (1 - a) 0 + 1), fun x hx ↦ ?_⟩
      have hsq : (e2Proj 0 x) ^ 2 + (e2Proj 1 x) ^ 2 ≤ max (1 - a) 0 := by
        dsimp [h, e2Proj] at hx ⊢
        exact le_trans (by linarith [hx.1]) (le_max_left (1 - a) 0)
      have h0 : |e2Proj 0 x| ≤ max (1 - a) 0 + 1 := by
        nlinarith [sq_nonneg (|e2Proj 0 x| - 1), sq_abs (e2Proj 0 x), sq_nonneg (e2Proj 1 x)]
      have h1 : |e2Proj 1 x| ≤ max (1 - a) 0 + 1 := by
        nlinarith [sq_nonneg (|e2Proj 1 x| - 1), sq_abs (e2Proj 1 x), sq_nonneg (e2Proj 0 x)]
      have hdecomp : x = e2Proj 0 x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          e2Proj 1 x • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        ext i; fin_cases i <;> simp [e2Proj]
      calc ‖x‖ = ‖e2Proj 0 x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
              e2Proj 1 x • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ := by nth_rw 1 [hdecomp]
        _ ≤ ‖e2Proj 0 x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ +
              ‖e2Proj 1 x • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ := norm_add_le _ _
        _ = |e2Proj 0 x| * 1 + |e2Proj 1 x| * 1 := by
              simp [norm_smul, Real.norm_eq_abs, PiLp.norm_single]
        _ ≤ 2 * (max (1 - a) 0 + 1) := by linarith
    exact Metric.isCompact_of_isClosed_isBounded hcl hbdd
  have hf_cont : Continuous (fun p : E2 × E2 ↦ f p.1 p.2) :=
    ((continuous_const (y := (-2 : ℝ))).smul continuous_fst).add continuous_snd
  obtain ⟨χ, ϕ, hχ, hϕ, hdiss⟩ :=
    dissipation_of_isISSfBarrier_of_compactSlabs hf_cont hslab hbarr isExtendedClassKInf_id
  exact ⟨hbarr, hslab, χ, ϕ, hχ, hϕ, hdiss⟩

end Prop1

/-! ## 3. Theorem 1: Forward Robust Invariance and Set ISS -/

section Thm1

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U]

/-- **Theorem 1(i), Interval Invariance Form (Unconditional)**: along any controlled ODE solution
`x` on `[t₀, T)` under an input `u` bounded pointwise by `M ≥ 0` on `[t₀, T)`, if
`IsISSfBarrier f h γ α` holds and `x₀ ∈ safetySet h (γ M)`, then `x t ∈ safetySet h (γ M)` for
all `t ∈ Ico t₀ T`. -/
theorem safetySet_invariant_on_Ico_of_norm_le {f : E → U → E} {h : E → ℝ} {γ α : ℝ → ℝ}
    (hbarr : IsISSfBarrier f h γ α) {u : ℝ → U} {t₀ T M : ℝ} {x₀ : E} {x : ℝ → E}
    (hM_nn : 0 ≤ M) (hu : ∀ t ∈ Ico t₀ T, ‖u t‖ ≤ M)
    (hx : IsControlledODESolOn f u t₀ (Ico t₀ T) x₀ x)
    (hx₀ : x₀ ∈ safetySet h (γ M)) :
    ∀ t ∈ Ico t₀ T, x t ∈ safetySet h (γ M) := by
  intro t ht
  by_contra hnot
  rw [mem_safetySet_iff, not_le] at hnot
  let A : Set ℝ := {s ∈ Icc t₀ t | h (x s) + γ M ≤ (h (x t) + γ M) / 2}
  have hIcc_sub : Icc t₀ t ⊆ Ico t₀ T := Icc_subset_Ico_right ht.2
  have hcomp_cont : ContinuousOn (fun s ↦ h (x s) + γ M) (Icc t₀ t) :=
    (hbarr.contDiff.continuous.comp_continuousOn (hx.1.mono hIcc_sub)).add continuousOn_const
  have hA_closed : IsClosed A := hcomp_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hA_ne : A.Nonempty := ⟨t, right_mem_Icc.mpr ht.1, by linarith⟩
  have hA_bdd : BddBelow A := ⟨t₀, fun _ hs ↦ hs.1.1⟩
  let τ : ℝ := sInf A
  have hτ_mem : τ ∈ A := hA_closed.csInf_mem hA_ne hA_bdd
  have hτ_lt_gt : t₀ < τ := lt_of_le_of_ne hτ_mem.1.1 fun heq ↦ by
    have h0 := hτ_mem.2
    rw [← heq, hx.2.1] at h0
    have hx0_ge : 0 ≤ h x₀ + γ M := mem_safetySet_iff.mp hx₀
    linarith
  have hτ_Ico : τ ∈ Ico t₀ T := hIcc_sub hτ_mem.1
  have hτ_neg : h (x τ) ≤ -γ M + (h (x t) + γ M) / 2 := by linarith [hτ_mem.2]
  have hτ_le_u : h (x τ) ≤ -γ ‖u τ‖ := by
    have huτ : ‖u τ‖ ≤ M := hu τ hτ_Ico
    have hγ_le : γ ‖u τ‖ ≤ γ M := hbarr.isClassK.monotoneOn (norm_nonneg (u τ)) hM_nn huτ
    linarith
  have hτ_neg_strict : h (x τ) < 0 := by
    have hγM_nn : 0 ≤ γ M := hbarr.isClassK.nonneg hM_nn
    linarith
  have hderiv_pos : 0 < fderiv ℝ h (x τ) (f (x τ) (u τ)) :=
    lt_of_lt_of_le (neg_pos.mpr (hbarr.isExtendedClassK.neg_of_neg hτ_neg_strict))
      (hbarr.deriv_ge hτ_le_u)
  have hx_deriv : HasDerivWithinAt (h ∘ x) (fderiv ℝ h (x τ) (f (x τ) (u τ))) (Ico t₀ T) τ :=
    (hbarr.contDiff.differentiable one_ne_zero (x τ)).hasFDerivAt.comp_hasDerivWithinAt τ
      (hx.2.2 τ hτ_Ico)
  have h_slope : Tendsto (fun s ↦ slope (h ∘ x) τ s) (𝓝[Ioo t₀ τ] τ)
      (𝓝 (fderiv ℝ h (x τ) (f (x τ) (u τ)))) := by
    have hmono : HasDerivWithinAt (h ∘ x) (fderiv ℝ h (x τ) (f (x τ) (u τ))) (Ioo t₀ τ) τ :=
      hx_deriv.mono fun _ hs ↦ ⟨hs.1.le, hs.2.le.trans_lt hτ_Ico.2⟩
    rw [hasDerivWithinAt_iff_tendsto_slope] at hmono
    exact hmono.mono_left (nhdsWithin_mono τ fun _ hs ↦ ⟨hs, ne_of_lt hs.2⟩)
  have hIoo_ne : (𝓝[Ioo t₀ τ] τ).NeBot := by
    rw [nhdsWithin_Ioo_eq_nhdsLT hτ_lt_gt]; infer_instance
  obtain ⟨s, hs_slope, hs_mem⟩ :=
    ((h_slope.eventually (Ioi_mem_nhds hderiv_pos)).and self_mem_nhdsWithin).exists
  have hs_lt : h (x s) < h (x τ) := by
    rw [slope_def_field, lt_div_iff_of_neg (sub_neg.mpr hs_mem.2), zero_mul] at hs_slope
    dsimp only [Function.comp_def] at hs_slope
    linarith
  have hs_in_A : s ∈ A :=
    ⟨⟨hs_mem.1.le, hs_mem.2.le.trans hτ_mem.1.2⟩, by linarith [hτ_mem.2]⟩
  exact not_lt_of_ge (csInf_le hA_bdd hs_in_A) hs_mem.2

/-- **Theorem 1(i), Interval Supremum-Norm Form**: specialization of
`safetySet_invariant_on_Ico_of_norm_le` to `M = supNormOn (Ico t₀ T) u` for bounded inputs on
`[t₀, T)`. -/
theorem safetySet_invariant_on_Ico {f : E → U → E} {h : E → ℝ} {γ α : ℝ → ℝ}
    (hbarr : IsISSfBarrier f h γ α) {u : ℝ → U} {t₀ T : ℝ} {x₀ : E} {x : ℝ → E}
    (hu : IsBoundedInputOn (Ico t₀ T) u)
    (hx : IsControlledODESolOn f u t₀ (Ico t₀ T) x₀ x)
    (hx₀ : x₀ ∈ safetySet h (γ (supNormOn (Ico t₀ T) u))) :
    ∀ t ∈ Ico t₀ T, x t ∈ safetySet h (γ (supNormOn (Ico t₀ T) u)) := by
  intro t ht
  exact safetySet_invariant_on_Ico_of_norm_le hbarr
    (supNormOn_nonneg (I := Ico t₀ T) ⟨t₀, ⟨le_rfl, ht.1.trans_lt ht.2⟩⟩ u)
    (fun s hs ↦ norm_le_supNormOn hu hs) hx hx₀ t ht

/-- **Theorem 1(i), Universal-Input Global Invariance Form**: for every bounded input `u` on
`[t₀, ∞)`, `IsInvariantUnderInputOn f u t₀ (Ici t₀) (safetySet h (γ (supNorm t₀ u)))`. -/
theorem isInvariantUnderInputOn_safetySet_of_isISSfBarrier {f : E → U → E} {h : E → ℝ}
    {γ α : ℝ → ℝ} (hbarr : IsISSfBarrier f h γ α) {u : ℝ → U} {t₀ : ℝ}
    (hu : IsBoundedInputOn (Ici t₀) u) :
    IsInvariantUnderInputOn f u t₀ (Ici t₀) (safetySet h (γ (supNorm t₀ u))) := by
  intro x₀ hx₀ x hx t ht
  let T : ℝ := t + 1
  have htT : t ∈ Ico t₀ T := ⟨ht, lt_add_one t⟩
  exact safetySet_invariant_on_Ico_of_norm_le hbarr (supNorm_nonneg t₀ u)
    (fun s hs ↦ norm_le_supNorm hu hs.1) (hx.mono Ico_subset_Ici_self) hx₀ t htT

/-- **Theorem 1(i), Repaired Global Form (All-Inputs ISSf)**: every `IsISSfBarrier` system
satisfies `IsISSfUnderAllInputs f h γ t₀` for every initial time `t₀`. -/
theorem isISSfUnderAllInputs_of_isISSfBarrier {f : E → U → E} {h : E → ℝ} {γ α : ℝ → ℝ}
    (hbarr : IsISSfBarrier f h γ α) (t₀ : ℝ) : IsISSfUnderAllInputs f h γ t₀ :=
  ⟨hbarr.isClassK, hbarr.contDiff, fun _ hu ↦
    isInvariantUnderInputOn_safetySet_of_isISSfBarrier hbarr hu⟩

/-- **Theorem 1(i), Repaired Global Forward Robust Invariance**: assuming global forward
completeness under a bounded input `u`, `safetySet h (γ (supNorm t₀ u))` is forward robustly
invariant from `t₀`. -/
theorem isForwardRobustInvariant_safetySet_of_isGlobal {f : E → U → E} {h : E → ℝ}
    {γ α : ℝ → ℝ} (hbarr : IsISSfBarrier f h γ α) {t₀ : ℝ} {u : ℝ → U}
    (hu : IsBoundedInputOn (Ici t₀) u)
    (hglobal : ∀ x₀ ∈ safetySet h (γ (supNorm t₀ u)),
      ∃ x : ℝ → E, IsControlledODESolOn f u t₀ (Ici t₀) x₀ x) :
    ForwardRobustInvariant f t₀ (safetySet h (γ (supNorm t₀ u))) := by
  intro x₀ hx₀
  obtain ⟨x, hx⟩ := hglobal x₀ hx₀
  exact ⟨u, x, hx, fun t ht ↦
    isInvariantUnderInputOn_safetySet_of_isISSfBarrier hbarr hu x₀ hx₀ x hx t ht⟩

/-- **Theorem 1(i), Repaired `InputToStateSafe` under Zero-Input Forward Completeness and
`IsClassKInf γ`**: when `γ` is additionally of class $\mathcal{K}_\infty$ and zero-input
solutions exist globally on `[t₀, ∞)`, `InputToStateSafe f h γ t₀` holds (since `u' ≡ 0` witnesses
`ForwardRobustInvariant` on `safetySet h (γ (supNorm t₀ u))`). -/
theorem inputToStateSafe_of_isISSfBarrier_of_isGlobal {f : E → U → E} {h : E → ℝ}
    {γ α : ℝ → ℝ} (hbarr : IsISSfBarrier f h γ α) (hγ_inf : ODE.IsClassKInf γ) {t₀ : ℝ}
    (hglobal : ∀ x₀ : E, ∃ x : ℝ → E, IsControlledODESolOn f (fun _ ↦ 0) t₀ (Ici t₀) x₀ x) :
    InputToStateSafe f h γ t₀ := by
  refine ⟨hγ_inf, hbarr.contDiff, fun u _ x₀ hx₀ ↦ ?_⟩
  obtain ⟨x, hx⟩ := hglobal x₀
  have hM : 0 ≤ supNorm t₀ u := supNorm_nonneg t₀ u
  refine ⟨fun _ ↦ 0, x, hx, fun t ht ↦ ?_⟩
  exact safetySet_invariant_on_Ico_of_norm_le hbarr hM
    (fun _ _ ↦ by simpa only [norm_zero] using hM)
    (hx.mono Ico_subset_Ici_self) hx₀ t ⟨ht, lt_add_one t⟩

/-- **Theorem 1(i) Counterexample (Finite-Time Blow-Up without Global Completeness)**:
for `E = U = ℝ`, `f(x, u) = x ^ 2 - x`, and `h(x) = x`, `f` is smooth with `f(0, 0) = 0`,
`IsISSfBarrier f h id id` holds, yet `safetySet h 0 = [0, ∞)` is not forward robustly invariant on
`[0, ∞)` because every trajectory starting at `x₀ = 2 ∈ safetySet h 0` blows up before `t = log 2`.
-/
theorem thm1_part_i_blowup_counterexample :
    ∃ (f : ℝ → ℝ → ℝ) (h : ℝ → ℝ),
      f 0 0 = 0 ∧ LocallyLipschitz (fun p : ℝ × ℝ ↦ f p.1 p.2) ∧
      IsISSfBarrier f h id id ∧
      ¬ ForwardRobustInvariant f 0 (safetySet h (id (supNorm 0 (fun _ : ℝ ↦ (0 : ℝ))))) := by
  let f : ℝ → ℝ → ℝ := fun x _ ↦ x ^ 2 - x
  let h : ℝ → ℝ := id
  have hf0 : f 0 0 = 0 := by simp [f]
  have hf_lip : LocallyLipschitz (fun p : ℝ × ℝ ↦ f p.1 p.2) :=
    (((contDiff_fst (𝕜 := ℝ) (n := 1)).pow 2).sub
      (contDiff_fst (𝕜 := ℝ) (n := 1))).locallyLipschitz
  have hh_cd : ContDiff ℝ 1 h := contDiff_id
  have hbarr : IsISSfBarrier f h id id := by
    refine ⟨hh_cd, ODE.isClassK_id, isExtendedClassK_id, fun x u hxu ↦ ?_⟩
    have hfder : fderiv ℝ h x = ContinuousLinearMap.id ℝ ℝ := (hasFDerivAt_id x).fderiv
    rw [hfder, ContinuousLinearMap.id_apply]
    have hsq : 0 ≤ x ^ 2 := sq_nonneg x
    dsimp [f, h] at *
    linarith
  refine ⟨f, h, hf0, hf_lip, hbarr, fun hinv ↦ ?_⟩
  have h2_mem : (2 : ℝ) ∈ safetySet h (id (supNorm 0 (fun _ : ℝ ↦ (0 : ℝ)))) := by
    simp [h]
  obtain ⟨u, x, hx, _⟩ := hinv 2 h2_mem
  have hexp_pos : ∀ t, 0 ≤ t → 0 < x t := by
    let g : ℝ → ℝ := fun t ↦ Real.exp t * x t
    have hg_cont : ContinuousOn g (Ici 0) :=
      Real.continuous_exp.continuousOn.mul hx.1
    have hg_deriv : ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt g (Real.exp t * (x t) ^ 2) (Ici 0) t := fun t ht ↦ by
      have hd1 : HasDerivWithinAt Real.exp (Real.exp t) (Ici 0) t :=
        (Real.hasDerivAt_exp t).hasDerivWithinAt
      have hd2 := hx.2.2 t ht
      have hprod := hd1.mul hd2
      refine hprod.congr_deriv ?_
      dsimp [f]; ring
    have hg_mono : MonotoneOn g (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hg_cont
        (fun t ht ↦ (hg_deriv t (interior_subset ht)).mono interior_subset)
        (fun t ht ↦ mul_nonneg (Real.exp_pos t).le (sq_nonneg (x t)))
    intro t ht
    have hle := hg_mono (mem_Ici.mpr le_rfl) ht ht
    have hg0 : g 0 = 2 := by simp [g, hx.2.1]
    rw [hg0] at hle
    exact (mul_pos_iff_of_pos_left (Real.exp_pos t)).mp (lt_of_lt_of_le (by norm_num) hle)
  let k : ℝ → ℝ := fun t ↦ Real.exp (-t) / x t - Real.exp (-t)
  have hk_cont : ContinuousOn k (Ici 0) :=
    ((Real.continuous_exp.comp continuous_neg).continuousOn.div hx.1
      fun t ht ↦ (hexp_pos t ht).ne').sub
      (Real.continuous_exp.comp continuous_neg).continuousOn
  have hk_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt k 0 t := fun t ht ↦ by
    have hx_mem : t ∈ Ici (0 : ℝ) := ht.le
    have hnhds : Ici (0 : ℝ) ∈ 𝓝 t := Ici_mem_nhds ht
    have hx_at : HasDerivAt x ((x t) ^ 2 - x t) t := (hx.2.2 t hx_mem).hasDerivAt hnhds
    have he_at : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have hdiv := he_at.div hx_at (hexp_pos t hx_mem).ne'
    have hsub := hdiv.sub he_at
    refine hsub.congr_deriv ?_
    have hne : x t ≠ 0 := (hexp_pos t hx_mem).ne'
    field_simp [hne]; ring
  have hk_mono : MonotoneOn k (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hk_cont
      (fun s hs ↦ (hk_deriv s (by simpa [interior_Ici] using hs)).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl)
  have hk_anti : AntitoneOn k (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hk_cont
      (fun s hs ↦ (hk_deriv s (by simpa [interior_Ici] using hs)).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl)
  have hk_const : ∀ t ∈ Ici (0 : ℝ), k t = k 0 := fun t ht ↦
    le_antisymm (hk_anti (mem_Ici.mpr le_rfl) ht ht) (hk_mono (mem_Ici.mpr le_rfl) ht ht)
  have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have hspec := hk_const (Real.log 2) hlog2_nn
  have hk0 : k 0 = -1 / 2 := by simp [k, hx.2.1]; norm_num
  have hel : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  rw [hk0] at hspec
  dsimp [k] at hspec
  rw [hel] at hspec
  have hpos_div : 0 < (1 / 2 : ℝ) / x (Real.log 2) :=
    div_pos (by norm_num) (hexp_pos (Real.log 2) hlog2_nn)
  linarith

private lemma setISS_decay_aux {f : E → U → E} {h : E → ℝ} {γ α : ℝ → ℝ}
    (hbarr : IsISSfBarrier f h γ α) {β : ℝ → ℝ → ℝ}
    (hβ_dec : ∀ {t₀ T : ℝ} {V : ℝ → ℝ} {c : ℝ}, t₀ ≤ T → 0 ≤ c → ContinuousOn V (Ico t₀ T) →
      (∀ t ∈ Ico t₀ T, 0 ≤ V t) →
      (∀ t ∈ Ico t₀ T, c < V t →
        ∃ d : ℝ, HasDerivWithinAt V d (Ico t₀ T) t ∧ d ≤ α (-V t)) →
      ∀ t ∈ Ico t₀ T, V t ≤ max (β (V t₀) (t - t₀)) c)
    {u : ℝ → U} {t₀ T M k c_thr : ℝ} {x₀ : E} {x : ℝ → E}
    (ht₀T : t₀ ≤ T) (hM_nn : 0 ≤ M) (hk_nn : 0 ≤ k) (hc_nn : 0 ≤ c_thr)
    (hck : c_thr + k = γ M) (hu : ∀ t ∈ Ico t₀ T, ‖u t‖ ≤ M)
    (hx : IsControlledODESolOn f u t₀ (Ico t₀ T) x₀ x) :
    ∀ t ∈ Ico t₀ T, max (-h (x t) - k) 0 ≤ max (β (max (-h x₀ - k) 0) (t - t₀)) c_thr := by
  let V : ℝ → ℝ := fun t ↦ max (-h (x t) - k) 0
  have hV_cont : ContinuousOn V (Ico t₀ T) :=
    continuous_max.comp_continuousOn
      (((hbarr.contDiff.continuous.comp_continuousOn hx.1).neg.sub
        continuousOn_const).prodMk continuousOn_const)
  have hV_nn : ∀ t ∈ Ico t₀ T, 0 ≤ V t := fun _ _ ↦ le_max_right _ _
  have hV_dec : ∀ t ∈ Ico t₀ T, c_thr < V t →
      ∃ d : ℝ, HasDerivWithinAt V d (Ico t₀ T) t ∧ d ≤ α (-V t) := fun t ht hct ↦ by
    have hgt0 : 0 < -h (x t) - k := lt_of_not_ge fun hle ↦ by
      have hV0 : V t = 0 := by dsimp [V]; exact max_eq_right hle
      linarith
    have hV_eq : V t = -h (x t) - k := by dsimp [V]; exact max_eq_left hgt0.le
    let g : ℝ → ℝ := fun s ↦ -h (x s) - k
    have hg_cont : ContinuousWithinAt g (Ico t₀ T) t :=
      ((hbarr.contDiff.continuous.continuousAt.comp_continuousWithinAt (hx.1 t ht)).neg.sub
        continuousWithinAt_const)
    have hev : V =ᶠ[𝓝[Ico t₀ T] t] g := by
      filter_upwards [hg_cont.eventually (Ioi_mem_nhds hgt0)] with s (hs : 0 < g s)
      exact max_eq_left hs.le
    have hg_deriv : HasDerivWithinAt g (-fderiv ℝ h (x t) (f (x t) (u t))) (Ico t₀ T) t :=
      ((hbarr.contDiff.differentiable one_ne_zero (x t)).hasFDerivAt.comp_hasDerivWithinAt t
        (hx.2.2 t ht)).neg.sub_const k
    refine ⟨-fderiv ℝ h (x t) (f (x t) (u t)), hg_deriv.congr_of_eventuallyEq hev hV_eq, ?_⟩
    have hle_γM : h (x t) ≤ -γ M := by linarith
    have hu_le : γ ‖u t‖ ≤ γ M := hbarr.isClassK.monotoneOn (norm_nonneg (u t)) hM_nn (hu t ht)
    have hder := hbarr.deriv_ge (hle_γM.trans (neg_le_neg hu_le))
    have hα_mono : α (h (x t)) ≤ α (-V t) := hbarr.isExtendedClassK.monotone (by linarith)
    linarith
  intro t ht
  simpa only [V, hx.2.1] using hβ_dec ht₀T hc_nn hV_cont hV_nn hV_dec t ht

/-- **Theorem 1(ii), Repaired Set ISS of `safetySet h 0`**: if `IsISSfBarrier f h γ α` holds and
there exist `ψ₁` (class $\mathcal{K}_\infty$) and `ψ₂` (class $\mathcal{K}$) sandwiching the
violation `max (-h x) 0` by `infDist x (safetySet h 0)`, then there exist `β ∈ \mathcal{KL}` and
`σ ∈ \mathcal{K}` such that every controlled trajectory on `[t₀, T)` under an input bounded by `M`
satisfies `infDist (x t) (safetySet h 0) ≤ β (infDist x₀ (safetySet h 0)) (t - t₀) + σ M`. -/
theorem isSetISS_zero_safetySet_of_distance_bounds
    {f : E → U → E} {h : E → ℝ} {γ α ψ₁ ψ₂ : ℝ → ℝ}
    (hbarr : IsISSfBarrier f h γ α) (hψ₁ : ODE.IsClassKInf ψ₁) (hψ₂ : ODE.IsClassK ψ₂)
    (h_lb : ∀ x : E, ψ₁ (Metric.infDist x (safetySet h 0)) ≤ max (-h x) 0)
    (h_ub : ∀ x : E, max (-h x) 0 ≤ ψ₂ (Metric.infDist x (safetySet h 0))) :
    ∃ (β : ℝ → ℝ → ℝ) (σ : ℝ → ℝ), ODE.IsClassKL β ∧ ODE.IsClassK σ ∧
      ∀ {u : ℝ → U} {t₀ T M : ℝ} {x₀ : E} {x : ℝ → E},
        t₀ ≤ T → 0 ≤ M → (∀ t ∈ Ico t₀ T, ‖u t‖ ≤ M) →
        IsControlledODESolOn f u t₀ (Ico t₀ T) x₀ x →
        ∀ t ∈ Ico t₀ T,
          Metric.infDist (x t) (safetySet h 0) ≤
            β (Metric.infDist x₀ (safetySet h 0)) (t - t₀) + σ M := by
  obtain ⟨β₀, hβ₀_kl, hβ₀_dec⟩ := exists_classKL_of_barrier_decay hbarr.isExtendedClassK
  let ψ₁Inv : ℝ → ℝ := (isExtendedClassKInf_oddExtension hψ₁).orderIso.symm
  have hψ₁Inv_k : ODE.IsClassK ψ₁Inv :=
    (isExtendedClassKInf_oddExtension hψ₁).symm_isExtendedClassKInf.isExtendedClassK.isClassK
  let β : ℝ → ℝ → ℝ := fun r t ↦ ψ₁Inv (β₀ (ψ₂ r) t)
  let σ : ℝ → ℝ := fun r ↦ ψ₁Inv (γ r)
  have hβ_kl : ODE.IsClassKL β := (hβ₀_kl.comp_left hψ₂).comp_outer hψ₁Inv_k
  have hσ_k : ODE.IsClassK σ := hψ₁Inv_k.comp hbarr.isClassK
  refine ⟨β, σ, hβ_kl, hσ_k, fun {u t₀ T M x₀ x} ht₀T hM_nn hu hx t ht ↦ ?_⟩
  have hdec := setISS_decay_aux hbarr hβ₀_dec ht₀T hM_nn le_rfl (hbarr.isClassK.nonneg hM_nn)
    (add_zero _) hu hx t ht
  simp only [sub_zero] at hdec
  have hV_le :
      max (-h (x t)) 0 ≤ max (β₀ (ψ₂ (Metric.infDist x₀ (safetySet h 0))) (t - t₀)) (γ M) := by
    refine hdec.trans (max_le_max_right _ ?_)
    exact (hβ₀_kl.isClassK_left (sub_nonneg.mpr ht.1)).monotoneOn (le_max_right _ _)
      (hψ₂.nonneg Metric.infDist_nonneg) (h_ub x₀)
  have hψ₁_apply : ∀ r, 0 ≤ r → ψ₁Inv (ψ₁ r) = r := fun r hr ↦ by
    have heq : ψ₁ r = oddExtension ψ₁ r := (oddExtension_of_nonneg hr).symm
    rw [heq]; exact (isExtendedClassKInf_oddExtension hψ₁).symm_apply_apply r
  have h_dist_le : Metric.infDist (x t) (safetySet h 0) ≤
      ψ₁Inv (max (β₀ (ψ₂ (Metric.infDist x₀ (safetySet h 0))) (t - t₀)) (γ M)) := by
    rw [← hψ₁_apply (Metric.infDist (x t) (safetySet h 0)) Metric.infDist_nonneg]
    exact hψ₁Inv_k.monotoneOn (hψ₁.isClassK.nonneg Metric.infDist_nonneg)
      (le_trans (hψ₁.isClassK.nonneg Metric.infDist_nonneg) ((h_lb (x t)).trans hV_le))
      ((h_lb (x t)).trans hV_le)
  have h_max_inv : ψ₁Inv (max (β₀ (ψ₂ (Metric.infDist x₀ (safetySet h 0))) (t - t₀)) (γ M)) =
      max (β (Metric.infDist x₀ (safetySet h 0)) (t - t₀)) (σ M) :=
    (isExtendedClassKInf_oddExtension hψ₁).orderIso.symm.monotone.map_max
  rw [h_max_inv] at h_dist_le
  exact h_dist_le.trans (max_le (le_add_of_nonneg_right (hσ_k.nonneg hM_nn))
    (le_add_of_nonneg_left (hβ_kl.nonneg Metric.infDist_nonneg (sub_nonneg.mpr ht.1))))

/-- **Theorem 1(ii), Repaired Set ISS of `safetySet h (γ M)`**: under distance-sandwich bounds
relating `max (-h x - c) 0` and `infDist x (safetySet h c)` (`c = γ M`), there exists
`β ∈ \mathcal{KL}` such that
`infDist (x t) (safetySet h (γ M)) ≤ β (infDist x₀ (safetySet h (γ M))) (t - t₀)` for all
`t ∈ [t₀, T)`. -/
theorem isSetISS_safetySet_of_distance_bounds
    {f : E → U → E} {h : E → ℝ} {γ α ψ₁ ψ₂ : ℝ → ℝ}
    (hbarr : IsISSfBarrier f h γ α) (hψ₁ : ODE.IsClassKInf ψ₁) (hψ₂ : ODE.IsClassK ψ₂) :
    ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
      ∀ {u : ℝ → U} {t₀ T M : ℝ} {x₀ : E} {x : ℝ → E},
        t₀ ≤ T → 0 ≤ M → (∀ t ∈ Ico t₀ T, ‖u t‖ ≤ M) →
        (∀ z : E, ψ₁ (Metric.infDist z (safetySet h (γ M))) ≤ max (-h z - γ M) 0) →
        (∀ z : E, max (-h z - γ M) 0 ≤ ψ₂ (Metric.infDist z (safetySet h (γ M)))) →
        IsControlledODESolOn f u t₀ (Ico t₀ T) x₀ x →
        ∀ t ∈ Ico t₀ T,
          Metric.infDist (x t) (safetySet h (γ M)) ≤
            β (Metric.infDist x₀ (safetySet h (γ M))) (t - t₀) := by
  obtain ⟨β₀, hβ₀_kl, hβ₀_dec⟩ := exists_classKL_of_barrier_decay hbarr.isExtendedClassK
  let ψ₁Inv : ℝ → ℝ := (isExtendedClassKInf_oddExtension hψ₁).orderIso.symm
  have hψ₁Inv_k : ODE.IsClassK ψ₁Inv :=
    (isExtendedClassKInf_oddExtension hψ₁).symm_isExtendedClassKInf.isExtendedClassK.isClassK
  let β : ℝ → ℝ → ℝ := fun r t ↦ ψ₁Inv (β₀ (ψ₂ r) t)
  have hβ_kl : ODE.IsClassKL β := (hβ₀_kl.comp_left hψ₂).comp_outer hψ₁Inv_k
  refine ⟨β, hβ_kl, fun {u t₀ T M x₀ x} ht₀T hM_nn hu h_lb h_ub hx t ht ↦ ?_⟩
  have hdec := setISS_decay_aux hbarr hβ₀_dec ht₀T hM_nn (hbarr.isClassK.nonneg hM_nn) le_rfl
    (zero_add _) hu hx t ht
  have hmax0 : max (β₀ (max (-h x₀ - γ M) 0) (t - t₀)) 0 = β₀ (max (-h x₀ - γ M) 0) (t - t₀) :=
    max_eq_left (hβ₀_kl.nonneg (le_max_right _ _) (sub_nonneg.mpr ht.1))
  rw [hmax0] at hdec
  have hV_le :
      max (-h (x t) - γ M) 0 ≤ β₀ (ψ₂ (Metric.infDist x₀ (safetySet h (γ M)))) (t - t₀) :=
    hdec.trans ((hβ₀_kl.isClassK_left (sub_nonneg.mpr ht.1)).monotoneOn (le_max_right _ _)
      (hψ₂.nonneg Metric.infDist_nonneg) (h_ub x₀))
  have hψ₁_apply : ∀ r, 0 ≤ r → ψ₁Inv (ψ₁ r) = r := fun r hr ↦ by
    have heq : ψ₁ r = oddExtension ψ₁ r := (oddExtension_of_nonneg hr).symm
    rw [heq]; exact (isExtendedClassKInf_oddExtension hψ₁).symm_apply_apply r
  rw [← hψ₁_apply (Metric.infDist (x t) (safetySet h (γ M))) Metric.infDist_nonneg]
  exact hψ₁Inv_k.monotoneOn (hψ₁.isClassK.nonneg Metric.infDist_nonneg)
    (hβ₀_kl.nonneg (hψ₂.nonneg Metric.infDist_nonneg) (sub_nonneg.mpr ht.1))
    ((h_lb (x t)).trans hV_le)

/-- **Theorem 1(ii) Counterexample (Unbounded Exponential Divergence of `infDist`)**:
on `EuclideanSpace ℝ (Fin 2)` with `h(x₁, x₂) = x₁ exp(-x₂)` and polynomial vector field
`f((x₁, x₂), u) = ((x₂ - 1) x₁, x₂)`, `f` is locally Lipschitz with `f(0, 0) = 0`, every initial
state admits a global solution for every input, `IsISSfBarrier f h id id` holds everywhere (with
$\nabla h \cdot f = -h$), yet trajectories initialized at `(-1, 2)` satisfy
`infDist (x t) (safetySet h 0) ≥ exp t → +∞` under zero input `u = 0`, refuting any set-ISS
$\mathcal{KL}$ bound without coercivity / distance-sandwich assumptions. -/
theorem thm1_part_ii_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
      (h : EuclideanSpace ℝ (Fin 2) → ℝ),
      f 0 0 = 0 ∧ LocallyLipschitz (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ f p.1 p.2) ∧
      IsISSfBarrier f h id id ∧
      (∀ (x₀ : EuclideanSpace ℝ (Fin 2)) (u : ℝ → ℝ),
        ∃ x : ℝ → EuclideanSpace ℝ (Fin 2), IsControlledODESolOn f u 0 (Ici 0) x₀ x) ∧
      ¬ ∃ (β : ℝ → ℝ → ℝ) (σ : ℝ → ℝ), ODE.IsClassKL β ∧
        ∀ (u : ℝ → ℝ), IsBoundedInputOn (Ici 0) u →
          ∀ x₀ : EuclideanSpace ℝ (Fin 2), ∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
            IsControlledODESolOn f u 0 (Ici 0) x₀ x → ∀ t ≥ (0 : ℝ),
              Metric.infDist (x t) (safetySet h (id (supNorm 0 u))) ≤
                β (Metric.infDist x₀ (safetySet h (id (supNorm 0 u)))) t + σ (supNorm 0 u) := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let h : E2 → ℝ := fun x ↦ e2Proj 0 x * Real.exp (-(e2Proj 1 x))
  let f : E2 → ℝ → E2 := fun x _ ↦ e2Vec ((e2Proj 1 x - 1) * e2Proj 0 x) (e2Proj 1 x)
  have hf0 : f 0 0 = 0 := by simp [f, e2Vec, e2Proj]
  have hf_lip : LocallyLipschitz (fun p : E2 × ℝ ↦ f p.1 p.2) := by
    have h0 : ContDiff ℝ 1 (fun p : E2 × ℝ ↦ (e2Proj 1 p.1 - 1) * e2Proj 0 p.1) :=
      (((e2Proj 1).contDiff.comp contDiff_fst).sub contDiff_const).mul
        ((e2Proj 0).contDiff.comp contDiff_fst)
    have h1 : ContDiff ℝ 1 (fun p : E2 × ℝ ↦ e2Proj 1 p.1) :=
      (e2Proj 1).contDiff.comp contDiff_fst
    exact ((h0.smul contDiff_const).add (h1.smul contDiff_const)).locallyLipschitz
  have hh_cd : ContDiff ℝ 1 h :=
    (e2Proj 0).contDiff.mul ((e2Proj 1).contDiff.neg.exp)
  have hbarr : IsISSfBarrier f h id id := by
    refine ⟨hh_cd, ODE.isClassK_id, isExtendedClassK_id, fun x u _ ↦ ?_⟩
    have hf1 := (e2Proj 0).hasFDerivAt (x := x)
    have hf2 := (Real.hasDerivAt_exp (-(e2Proj 1 x))).comp_hasFDerivAt x (e2Proj 1).hasFDerivAt.neg
    have hprod := hf1.mul hf2
    rw [show fderiv ℝ h x = _ from hprod.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, neg_apply]
    dsimp [f]
    rw [e2Proj0_e2Vec, e2Proj1_e2Vec]
    dsimp [h, e2Proj] at *; linarith
  let sol : E2 → ℝ → E2 := fun x₀ t ↦
    e2Vec (e2Proj 0 x₀ * Real.exp (e2Proj 1 x₀ * (Real.exp t - 1) - t))
      (e2Proj 1 x₀ * Real.exp t)
  have hsol : ∀ x₀ (u : ℝ → ℝ), IsControlledODESolOn f u 0 (Ici 0) x₀ (sol x₀) := fun x₀ _ ↦ by
    have hderiv : ∀ t : ℝ, HasDerivAt (sol x₀) (f (sol x₀ t) 0) t := fun t ↦ by
      have ha : HasDerivAt (fun s : ℝ ↦ e2Proj 1 x₀ * (Real.exp s - 1) - s)
          (e2Proj 1 x₀ * Real.exp t - 1) t :=
        ((Real.hasDerivAt_exp t).sub_const 1 |>.const_mul (e2Proj 1 x₀)).fun_sub
          (hasDerivAt_id t)
      have hcomp0 : HasDerivAt
          (fun s : ℝ ↦ e2Proj 0 x₀ * Real.exp (e2Proj 1 x₀ * (Real.exp s - 1) - s))
          ((e2Proj 1 x₀ * Real.exp t - 1) *
            (e2Proj 0 x₀ * Real.exp (e2Proj 1 x₀ * (Real.exp t - 1) - t))) t :=
        (ha.exp.const_mul (e2Proj 0 x₀)).congr_deriv (by ring)
      have hcomp1 : HasDerivAt (fun s : ℝ ↦ e2Proj 1 x₀ * Real.exp s)
          (e2Proj 1 x₀ * Real.exp t) t := (Real.hasDerivAt_exp t).const_mul (e2Proj 1 x₀)
      have hsum := (hcomp0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).fun_add
        (hcomp1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
      refine hsum.congr_deriv ?_
      simp [f, sol, e2Vec, e2Proj]
    have h0 : sol x₀ 0 = x₀ := by
      ext i; fin_cases i <;> simp [sol, e2Vec, e2Proj]
    exact ⟨(continuous_iff_continuousAt.mpr fun t ↦ (hderiv t).continuousAt).continuousOn,
      h0, fun t _ ↦ (hderiv t).hasDerivWithinAt⟩
  refine ⟨f, h, hf0, hf_lip, hbarr, fun x₀ u ↦ ⟨sol x₀, hsol x₀ u⟩, ?_⟩
  rintro ⟨β, σ, hβ_kl, hbound⟩
  let u₀ : ℝ → ℝ := fun _ ↦ 0
  let x₀ : E2 := e2Vec (-1) 2
  have hsafe0_ne : (safetySet h 0).Nonempty := ⟨0, by simp [h]⟩
  have hdist_lb : ∀ z : E2, -(z.ofLp 0) ≤ Metric.infDist z (safetySet h 0) := fun z ↦
    (Metric.le_infDist hsafe0_ne).mpr fun y hy ↦ by
      have hy_ge : 0 ≤ y.ofLp 0 := by
        have h1 : 0 ≤ e2Proj 0 y * Real.exp (-(e2Proj 1 y)) := by
          simpa [h] using mem_safetySet_iff.mp hy
        exact nonneg_of_mul_nonneg_left h1 (Real.exp_pos _)
      have hle_norm : |z.ofLp 0 - y.ofLp 0| ≤ ‖z - y‖ := PiLp.norm_apply_le (z - y) (0 : Fin 2)
      rw [dist_eq_norm]
      linarith [(abs_le.mp hle_norm).1]
  have hsup0 : supNorm 0 u₀ = 0 := supNorm_zero 0
  have h_all : ∀ t ≥ (0 : ℝ),
      Real.exp t ≤ β (Metric.infDist x₀ (safetySet h 0)) t + σ 0 := fun t ht ↦ by
    have h1 := hbound u₀ (isBoundedInputOn_const (Ici 0) 0) x₀ (sol x₀) (hsol x₀ u₀) t ht
    have hsafe_eq : safetySet h (id (supNorm 0 u₀)) = safetySet h 0 := by rw [hsup0, id_eq]
    rw [hsafe_eq, hsup0] at h1
    have h2 := hdist_lb (sol x₀ t)
    have h_coord : -((sol x₀ t).ofLp 0) = Real.exp (2 * (Real.exp t - 1) - t) := by
      simp [sol, x₀, e2Vec_apply0]
    have hexp_ge : t ≤ 2 * (Real.exp t - 1) - t := by
      have := Real.add_one_le_exp t; linarith
    have hexp_mono : Real.exp t ≤ Real.exp (2 * (Real.exp t - 1) - t) :=
      Real.exp_le_exp.mpr hexp_ge
    linarith
  have hlim_zero : Tendsto (fun t ↦ β (Metric.infDist x₀ (safetySet h 0)) t + σ 0) atTop
      (𝓝 (0 + σ 0)) :=
    (hβ_kl.tendsto_right Metric.infDist_nonneg).add tendsto_const_nhds
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (hlim_zero.eventually (Iio_mem_nhds
    (lt_add_one (0 + σ 0))))
  obtain ⟨T', hT'⟩ := Filter.eventually_atTop.mp (Real.tendsto_exp_atTop.eventually_ge_atTop
    (σ 0 + 2))
  let tStar : ℝ := max 0 (max T T')
  have h_le := h_all tStar (le_max_left _ _)
  have h_lt := hT tStar ((le_max_left T T').trans (le_max_right 0 _))
  have h_ge := hT' tStar ((le_max_right T T').trans (le_max_right 0 _))
  linarith

/-- **Theorem 1(ii) Joint Non-Vacuity Witness**: on `E = ℝ, U = ℝ` with `f(x, u) = -2 * x + u` and
`h(x) = x`, `IsISSfBarrier f h id id` holds and `Metric.infDist x (safetySet id 0) = max (-x) 0`,
so `isSetISS_zero_safetySet_of_distance_bounds` produces `β ∈ \mathcal{K}\mathcal{L}` and
`σ ∈ \mathcal{K}` establishing global set-ISS of `[0, ∞)` along every controlled trajectory. -/
theorem thm1_part_ii_distance_witness :
    let f : ℝ → ℝ → ℝ := fun x u ↦ -2 * x + u
    IsISSfBarrier f id id id ∧
    ∃ (β : ℝ → ℝ → ℝ) (σ : ℝ → ℝ), ODE.IsClassKL β ∧ ODE.IsClassK σ ∧
      ∀ {u : ℝ → ℝ} {t₀ : ℝ} {x₀ : ℝ} {x : ℝ → ℝ},
        IsBoundedInputOn (Ici t₀) u →
        IsControlledODESolOn f u t₀ (Ici t₀) x₀ x →
        ∀ t ≥ t₀,
          Metric.infDist (x t) (safetySet id 0) ≤
            β (Metric.infDist x₀ (safetySet id 0)) (t - t₀) + σ (supNorm t₀ u) := by
  intro f
  have hbarr : IsISSfBarrier f id id id := by
    refine ⟨contDiff_id, ODE.isClassK_id, isExtendedClassK_id, fun x u hxu ↦ ?_⟩
    rw [(hasFDerivAt_id x).fderiv, ContinuousLinearMap.id_apply]
    dsimp [f, id] at hxu ⊢
    have hu : -|u| ≤ u := neg_abs_le u
    linarith
  have hdist : ∀ x : ℝ, Metric.infDist x (safetySet id 0) = max (-x) 0 := fun x ↦ by
    rcases le_or_gt 0 x with hx | hx
    · have hmem : x ∈ safetySet id 0 := by rw [mem_safetySet_iff]; dsimp [id]; linarith
      rw [Metric.infDist_zero_of_mem hmem, max_eq_right (neg_nonpos.mpr hx)]
    · rw [max_eq_left (neg_pos.mpr hx).le]
      have h0 : (0 : ℝ) ∈ safetySet id 0 := by rw [mem_safetySet_iff]; dsimp [id]; norm_num
      refine le_antisymm ?_ ?_
      · calc Metric.infDist x (safetySet id 0) ≤ dist x 0 := Metric.infDist_le_dist_of_mem h0
          _ = -x := by rw [Real.dist_eq, sub_zero, abs_of_neg hx]
      · refine (Metric.le_infDist ⟨0, h0⟩).mpr fun y hy ↦ ?_
        have hy0 : 0 ≤ y := by
          have hmem := mem_safetySet_iff.mp hy
          dsimp [id] at hmem
          linarith
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        linarith
  obtain ⟨β, σ, hβ, hσ, h_ico⟩ := isSetISS_zero_safetySet_of_distance_bounds hbarr
    ODE.isClassKInf_id ODE.isClassK_id
    (fun x ↦ by dsimp [id]; exact (hdist x).le)
    (fun x ↦ by dsimp [id]; exact (hdist x).ge)
  refine ⟨hbarr, β, σ, hβ, hσ, fun {u t₀ x₀ x} hu hx t ht ↦ ?_⟩
  exact h_ico (le_trans ht (by linarith)) (supNorm_nonneg t₀ u)
    (fun s hs ↦ norm_le_supNorm hu hs.1) (hx.mono Ico_subset_Ici_self) t ⟨ht, lt_add_one t⟩

end Thm1

end Papers.arxiv_2011_09173

