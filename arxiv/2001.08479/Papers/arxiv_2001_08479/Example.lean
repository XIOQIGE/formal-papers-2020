module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwini D. Mali, Kishor D. Kucche,
   "Nonlocal Boundary Value Problem for Generalized Hilfer Implicit Fractional Differential
   Equations", arXiv:2001.08479 (v1, arXiv:2001.08479v1), https://arxiv.org/abs/2001.08479, DOI:
   https://doi.org/10.1002/mma.6521. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_08479.Defs

import PaperLib.Analysis.SpecialFunctions.HilferFractional.PsiHilferComposition
import PaperLib.Analysis.SpecialFunctions.HilferFractional.PsiHilferInversion
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_2001_08479.BVPUlamStability
import Papers.arxiv_2001_08479.ClassicalStability
import Papers.arxiv_2001_08479.Existence
import Papers.arxiv_2001_08479.ImplicitRegularity
import Papers.arxiv_2001_08479.IntegralEquivalence
import Papers.arxiv_2001_08479.UlamStability

/-!
# Section 6 Example, Unconditional Caputo Specialization, and Erratum 4 Counterexamples

Formalizes Section 6 (`main.tex:838–952`) of `arXiv:2001.08479v1` (Mali and Kucche, 2020) under
standard Lean axioms:

- Verification of $(H1)$ (`mapsWeightedSpace_exampleRhs`, `isImplicitLipschitzOn_exampleRhs`,
  `contDiffOn_exampleRhs`) for the general-$\varphi$ implicit BVP `\eqref{eq11}`–`\eqref{eq13}`
  with $f(t, u, v) = \frac{\cos t}{10 e^{t+1}} (\sin u + v)$ on $(0, 1]$.
- General-$\varphi$ classical and integral existence/uniqueness, Ulam–Hyers, Ulam–Hyers–Rassias
  (with repaired $K^* = 9$ for $\chi(t) = E_\mu(\frac{1}{9}(\varphi(t) - \varphi(0))^\mu)$),
  matched-boundary BVP stability, and full $\nu = 0$ classical specialization.
- Unconditional Caputo specialization ($\mu = 3/2$, $\nu = 1$, $\varphi = \mathrm{id}$): rigorous
  lower bound $\Gamma(s) \ge 1/2$ on $[1, 2]$, $\Lambda > 2/5 > 0$, $\sigma < 1$, unique
  classical and integral solution, and unconditional classical and integral Ulam / BVP stability.
- **Erratum 4**: disproof of $K^* = 1/9$ at $\mu = 3/2, \varphi = \mathrm{id}$ ($\Gamma(5/2) < 3/2$
  forces $\mathcal{I}_{0+}^{3/2}\chi(1) > \frac{1}{9}\chi(1)$), counterexample to unconstrained BVP
  Ulam stability, and joint non-vacuity witness for nonzero forcing.
-/

public section

namespace Papers.arxiv_2001_08479

open Filter Function MeasureTheory PsiHilfer Set
open scoped Topology Interval

/-! ### 1. Section 6 Parameters, Forcing Function, and Hypothesis `(H1)` -/

/-- Nonlocal boundary weights $\lambda = (10/7, 13/6)$ (`main.tex:870`). -/
noncomputable def exampleLam : Fin 2 → ℝ := ![10 / 7, 13 / 6]

theorem exampleLam_def : exampleLam = ![10 / 7, 13 / 6] := by rfl

theorem exampleLam_nonneg : ∀ i : Fin 2, 0 ≤ exampleLam i := fun i ↦ by
  fin_cases i <;> simp [exampleLam_def] <;> norm_num

/-- Nonlocal fractional integral orders $\delta = (4/5, 8/3)$ (`main.tex:870`). -/
noncomputable def exampleDelta : Fin 2 → ℝ := ![4 / 5, 8 / 3]

theorem exampleDelta_def : exampleDelta = ![4 / 5, 8 / 3] := by rfl

theorem exampleDelta_pos : ∀ i : Fin 2, 0 < exampleDelta i := fun i ↦ by
  fin_cases i <;> simp [exampleDelta_def]

/-- Nonlocal evaluation points $\tau = (1/3, 1/2)$ (`main.tex:870`). -/
noncomputable def exampleTau : Fin 2 → ℝ := ![1 / 3, 1 / 2]

theorem exampleTau_def : exampleTau = ![1 / 3, 1 / 2] := by rfl

theorem exampleTau_mem : ∀ i : Fin 2, exampleTau i ∈ Icc (0 : ℝ) 1 := fun i ↦ by
  fin_cases i <;> simp [exampleTau_def] <;> norm_num

/-- Right-hand-side forcing $f(t, u, v) = \frac{\cos t}{10 e^{t+1}}(\sin u + v)$
(`\eqref{eq11}`). -/
noncomputable def exampleRhs (t u v : ℝ) : ℝ :=
  (Real.cos t / (10 * Real.exp (t + 1))) * (Real.sin u + v)

@[simp] theorem exampleRhs_apply (t u v : ℝ) :
    exampleRhs t u v = (Real.cos t / (10 * Real.exp (t + 1))) * (Real.sin u + v) := by rfl

/-- Exact Lipschitz constant $K = L = (10 e)^{-1}$ (`main.tex:867–869`). -/
noncomputable def exampleLipConst : ℝ := (10 * Real.exp 1)⁻¹

theorem exampleLipConst_def : exampleLipConst = (10 * Real.exp 1)⁻¹ := by rfl

theorem exampleLipConst_pos : 0 < exampleLipConst := by
  rw [exampleLipConst_def]; positivity

theorem exampleLipConst_lt_approx : exampleLipConst < 368 / 10000 := by
  rw [exampleLipConst_def, inv_lt_iff_one_lt_mul₀ (by positivity)]
  linarith [Real.exp_one_gt_d9]

theorem exampleLipConst_lt_one : exampleLipConst < 1 :=
  exampleLipConst_lt_approx.trans (by norm_num)

/-- Comparison function $\chi(t) = E_\mu(\frac{1}{9}(\varphi(t) - \varphi(0))^\mu)$
(`\eqref{43}`). -/
noncomputable def exampleChi (μ : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.mittagLefflerOne μ ((1 / 9 : ℝ) * (φ t - φ 0) ^ μ)

@[simp] theorem exampleChi_apply (μ : ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    exampleChi μ φ t = Real.mittagLefflerOne μ ((1 / 9 : ℝ) * (φ t - φ 0) ^ μ) := by rfl

private lemma mapsWeightedSpace_sin_add_forcing {γ : ℝ} {φ c F : ℝ → ℝ}
    (hγ₀ : 0 ≤ γ) (hφ : IsPsiScaleOn 0 1 φ) (hc : Continuous c) (hF : Continuous F)
    (hF_bdd : ∃ B : ℝ, ∀ u : ℝ, |F u| ≤ B) :
    MapsWeightedSpace γ 0 1 φ (fun t u v ↦ c t * (F u + v)) := by
  obtain ⟨B, hB⟩ := hF_bdd
  rw [mapsWeightedSpace_def]
  intro y g hy hg
  have hy_sub : MemPsiWeightedContinuousOn γ 0 1 φ (fun t ↦ c t * F (y t)) := by
    rcases hγ₀.eq_or_lt with rfl | hγ_pos
    · obtain ⟨Y, hYc, hYy⟩ := (memPsiWeightedContinuousOn_iff).mp hy
      refine (memPsiWeightedContinuousOn_iff).mpr
        ⟨fun t ↦ c t * F (Y t), hc.continuousOn.mul (hF.comp_continuousOn hYc), fun t ht ↦ ?_⟩
      dsimp only
      rw [Real.rpow_zero, one_smul, show Y t = y t by simpa using hYy t ht]
    · have hKc_bdd : ContinuousOn (fun t ↦ |c t|) (Icc 0 1) :=
        (continuous_abs.comp hc).continuousOn
      obtain ⟨M_c, hMc⟩ := isCompact_Icc.exists_bound_of_continuousOn hKc_bdd
      have hMc_le : ∀ t ∈ Icc (0 : ℝ) 1, |c t| ≤ M_c := fun t ht ↦ by
        simpa [Real.norm_eq_abs, abs_abs] using hMc t ht
      let G : ℝ → ℝ := fun t ↦ if t = 0 then 0 else (φ t - φ 0) ^ γ * (c t * F (y t))
      have hG_Ioc : ∀ t ∈ Ioc (0 : ℝ) 1, G t = (φ t - φ 0) ^ γ • (c t * F (y t)) := fun t ht ↦ by
        dsimp only [G]; simp only [ht.1.ne', ↓reduceIte, smul_eq_mul]
      have hy_cont : ContinuousOn y (Ioc 0 1) := hy.continuousOn_Ioc hφ
      have hG_cont : ContinuousOn G (Icc 0 1) := by
        intro t ht
        rcases ht.1.eq_or_lt with rfl | ht_pos
        · have hφ₀ : Tendsto (fun s ↦ (φ s - φ 0) ^ γ) (𝓝[Icc 0 1] 0) (𝓝 0) := by
            have hc0 := ((hφ.continuousOn.sub (continuousOn_const (c := φ 0))).rpow_const
              fun _ _ ↦ Or.inr hγ_pos.le).continuousWithinAt ⟨le_rfl, zero_le_one⟩
            simpa [ContinuousWithinAt, Real.zero_rpow hγ_pos.ne'] using hc0
          have hbd : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] 0, ‖G s‖ ≤ (φ s - φ 0) ^ γ * (M_c * B) := by
            filter_upwards [self_mem_nhdsWithin] with s hs
            by_cases hs0 : s = 0
            · subst hs0
              have hMc_nn : 0 ≤ M_c := (abs_nonneg (c 0)).trans (hMc_le 0 ⟨le_rfl, zero_le_one⟩)
              have hB_nn : 0 ≤ B := (abs_nonneg (F (y 0))).trans (hB _)
              simp only [G, ↓reduceIte, norm_zero, sub_self]
              exact mul_nonneg (Real.rpow_nonneg le_rfl γ) (mul_nonneg hMc_nn hB_nn)
            · have hs_oc : s ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), hs.2⟩
              dsimp only [G]
              simp only [hs0, ↓reduceIte, Real.norm_eq_abs, abs_mul,
                abs_of_pos (Real.rpow_pos_of_pos (hφ.sub_pos hs_oc) γ)]
              exact mul_le_mul_of_nonneg_left (mul_le_mul (hMc_le s hs) (hB _) (abs_nonneg _)
                ((abs_nonneg _).trans (hMc_le s hs))) (Real.rpow_pos_of_pos (hφ.sub_pos hs_oc) _).le
          have h0_lim : Tendsto (fun s ↦ (φ s - φ 0) ^ γ * (M_c * B)) (𝓝[Icc 0 1] 0) (𝓝 0) := by
            simpa using hφ₀.mul_const (M_c * B)
          have h_norm : Tendsto (fun s ↦ ‖G s‖) (𝓝[Icc (0 : ℝ) 1] 0) (𝓝 0) :=
            squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbd h0_lim
          have h_lim := tendsto_zero_iff_norm_tendsto_zero.mpr h_norm
          simpa [ContinuousWithinAt, (show G 0 = 0 by simp [G])] using h_lim
        · have hIoc_mem : Ioc (0 : ℝ) 1 ∈ 𝓝[Icc (0 : ℝ) 1] t :=
            mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, ht_pos, fun _ hx ↦ ⟨hx.1, hx.2.2⟩⟩
          have hc_ioc : ContinuousOn (fun s ↦ (φ s - φ 0) ^ γ * (c s * F (y s))) (Ioc 0 1) :=
            (((hφ.continuousOn.mono Ioc_subset_Icc_self).sub continuousOn_const).rpow_const
              fun _ _ ↦ Or.inr hγ_pos.le).mul (hc.continuousOn.mul (hF.comp_continuousOn hy_cont))
          have hwithin : ContinuousWithinAt
              (fun s ↦ (φ s - φ 0) ^ γ * (c s * F (y s))) (Icc 0 1) t :=
            (hc_ioc.continuousWithinAt ⟨ht_pos, ht.2⟩).mono_left
              (nhdsWithin_le_iff.mpr hIoc_mem)
          refine hwithin.congr_of_eventuallyEq ?_ (by simp [G, ht_pos.ne'])
          filter_upwards [hIoc_mem] with s hs
          simp [G, hs.1.ne']
      exact (memPsiWeightedContinuousOn_iff).mpr ⟨G, hG_cont, hG_Ioc⟩
  obtain ⟨G, hGc, hGg⟩ := (memPsiWeightedContinuousOn_iff).mp hg
  have hg_sub : MemPsiWeightedContinuousOn γ 0 1 φ (fun t ↦ c t * g t) :=
    (memPsiWeightedContinuousOn_iff).mpr ⟨fun t ↦ c t * G t, hc.continuousOn.mul hGc,
      fun t ht ↦ by dsimp only; rw [hGg t ht, smul_eq_mul, smul_eq_mul]; ring⟩
  refine (hy_sub.add hg_sub).congr fun t _ ↦ by dsimp only; ring

private lemma isImplicitLipschitzOn_cos_exp_forcing {F : ℝ → ℝ}
    (hF_lip : ∀ u₁ u₂ : ℝ, |F u₁ - F u₂| ≤ |u₁ - u₂|) :
    IsImplicitLipschitzOn 0 1 exampleLipConst exampleLipConst
      (fun t u v ↦ (Real.cos t / (10 * Real.exp (t + 1))) * (F u + v)) := by
  rw [isImplicitLipschitzOn_def]
  intro t ht u₁ u₂ v₁ v₂
  have hc_bd : |Real.cos t / (10 * Real.exp (t + 1))| ≤ exampleLipConst := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 10 * Real.exp (t + 1)), exampleLipConst_def,
      ← one_div]
    refine div_le_div₀ zero_le_one (Real.abs_cos_le_one t) (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht.1])) (by norm_num)
  calc |(Real.cos t / (10 * Real.exp (t + 1))) * (F u₁ + v₁) -
          (Real.cos t / (10 * Real.exp (t + 1))) * (F u₂ + v₂)|
      = |Real.cos t / (10 * Real.exp (t + 1))| * |(F u₁ - F u₂) + (v₁ - v₂)| := by
          rw [← mul_sub, abs_mul]; congr 2; ring
    _ ≤ exampleLipConst * (|u₁ - u₂| + |v₁ - v₂|) :=
          mul_le_mul hc_bd ((abs_add_le _ _).trans (add_le_add (hF_lip u₁ u₂) le_rfl))
            (abs_nonneg _) exampleLipConst_pos.le
    _ = exampleLipConst * |u₁ - u₂| + exampleLipConst * |v₁ - v₂| := by ring

private lemma continuous_cos_div_exp :
    Continuous (fun t : ℝ ↦ Real.cos t / (10 * Real.exp (t + 1))) :=
  Real.continuous_cos.div
    (continuous_const.mul (Real.continuous_exp.comp (continuous_id.add continuous_const)))
    fun t ↦ (by positivity : 0 < 10 * Real.exp (t + 1)).ne'

/-- Hypothesis $(H1)$ superposition closure for `\eqref{eq11}` in
$C_{2 - \xi; \varphi}([0, 1]; \mathbb{R})$ (`main.tex:849–869`). -/
theorem mapsWeightedSpace_exampleRhs {μ ν : ℝ} {φ : ℝ → ℝ} (hφ : IsPsiScaleOn 0 1 φ)
    (hμ_hi : μ ≤ 2) (hν₁ : ν ≤ 1) :
    MapsWeightedSpace (2 - hilferXi μ ν) 0 1 φ exampleRhs :=
  mapsWeightedSpace_sin_add_forcing (two_sub_hilferXi_nonneg hμ_hi hν₁) hφ continuous_cos_div_exp
    Real.continuous_sin ⟨1, Real.abs_sin_le_one⟩

/-- Exact implicit Lipschitz condition in $(H1)$ for `exampleRhs` with $K = L = (10 e)^{-1}$
(`main.tex:851–869`). -/
theorem isImplicitLipschitzOn_exampleRhs :
    IsImplicitLipschitzOn 0 1 exampleLipConst exampleLipConst exampleRhs :=
  isImplicitLipschitzOn_cos_exp_forcing Real.abs_sin_sub_sin_le

/-- Approximate implicit Lipschitz condition in $(H1)$ for `exampleRhs` with the paper's rounded
constant $K = L = 0.0368$ (`main.tex:869`). -/
theorem isImplicitLipschitzOn_exampleRhs_approx :
    IsImplicitLipschitzOn 0 1 (368 / 10000) (368 / 10000) exampleRhs := by
  rw [isImplicitLipschitzOn_def]
  intro t ht u₁ u₂ v₁ v₂
  have hle := (isImplicitLipschitzOn_def 0 1 exampleLipConst exampleLipConst exampleRhs).mp
    isImplicitLipschitzOn_exampleRhs t ht u₁ u₂ v₁ v₂
  have hbd : exampleLipConst ≤ 368 / 10000 := exampleLipConst_lt_approx.le
  exact hle.trans (add_le_add (mul_le_mul_of_nonneg_right hbd (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hbd (abs_nonneg _)))

/-- Continuous differentiability of `exampleRhs` on $[0, 1] \times \mathbb{R}^2$. -/
theorem contDiffOn_exampleRhs :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ exampleRhs p.1 p.2.1 p.2.2) (Icc 0 1 ×ˢ univ) :=
  ((Real.contDiff_cos.comp contDiff_fst).div
    (contDiff_const.mul (contDiff_fst.add contDiff_const).exp)
    (fun p ↦ (by positivity : 0 < 10 * Real.exp (p.1 + 1)).ne')).mul
    ((Real.contDiff_sin.comp (contDiff_fst.comp contDiff_snd)).add
      (contDiff_snd.comp contDiff_snd)) |>.contDiffOn

/-! ### 2. Mittag–Leffler Comparison Function `\eqref{43}` and Repaired $K^* = 9$ -/

private lemma mittagLefflerOne_mono_nonneg_ex {μ x y : ℝ} (hμ : 0 < μ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.mittagLefflerOne μ x ≤ Real.mittagLefflerOne μ y := by
  rw [Real.mittagLefflerOne_def, Real.mittagLefflerOne_def,
    ← (Real.hasSum_mittagLeffler hμ 1 x).tsum_eq, ← (Real.hasSum_mittagLeffler hμ 1 y).tsum_eq]
  exact Summable.tsum_le_tsum (fun n ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀ hx hxy n)
    (Real.Gamma_pos_of_pos (by positivity)).le)
    (Real.hasSum_mittagLeffler hμ 1 x).summable (Real.hasSum_mittagLeffler hμ 1 y).summable

theorem continuousOn_exampleChi {μ : ℝ} {φ : ℝ → ℝ} (hμ : 0 < μ) (hφ : IsPsiScaleOn 0 1 φ) :
    ContinuousOn (exampleChi μ φ) (Icc 0 1) :=
  (Real.contDiff_mittagLefflerOne hμ).continuous.comp_continuousOn
    (continuousOn_const.mul ((hφ.continuousOn.sub continuousOn_const).rpow_const
      fun _ _ ↦ Or.inr hμ.le))

theorem exampleChi_nonneg {μ : ℝ} {φ : ℝ → ℝ} (hμ : 0 < μ) (hφ : IsPsiScaleOn 0 1 φ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ exampleChi μ φ t := by
  rw [exampleChi_apply]
  have hφ_nn := sub_nonneg.mpr ((hφ.strictMonoOn zero_le_one).monotoneOn
    ⟨le_rfl, zero_le_one⟩ ht ht.1)
  exact (Real.mittagLefflerOne_pos hμ (mul_nonneg (by norm_num) (Real.rpow_nonneg hφ_nn μ))).le

theorem exampleChi_at_zero {μ : ℝ} (hμ : 0 < μ) (φ : ℝ → ℝ) : exampleChi μ φ 0 = 1 := by
  rw [exampleChi_apply, sub_self, Real.zero_rpow hμ.ne', mul_zero, Real.mittagLefflerOne_zero]

theorem exampleChi_mono {μ : ℝ} {φ : ℝ → ℝ} (hμ : 0 < μ) (hφ : IsPsiScaleOn 0 1 φ) :
    MonotoneOn (exampleChi μ φ) (Icc 0 1) := by
  intro s hs t ht hst
  rw [exampleChi_apply, exampleChi_apply]
  have hmono := (hφ.strictMonoOn zero_le_one).monotoneOn
  have hs_nn : 0 ≤ φ s - φ 0 := sub_nonneg.mpr (hmono ⟨le_rfl, zero_le_one⟩ hs hs.1)
  refine mittagLefflerOne_mono_nonneg_ex hμ (mul_nonneg (by norm_num) (Real.rpow_nonneg hs_nn μ)) ?_
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs_nn (sub_le_sub_right (hmono hs ht hst) _)
    hμ.le) (by norm_num)

/-- **Repaired integral inequality for `\eqref{43}` (`Erratum 4`)**:
$\mathcal{I}_{0^+}^{\mu;\varphi}\chi(t) = 9(\chi(t) - 1) \le 9\chi(t)$ for all $t \in [0, 1]$,
repairing the paper's inverted constant $K^* = 1/9$ to $K^* = 9$. -/
theorem exampleChi_integral_eq {μ : ℝ} {φ : ℝ → ℝ} (hμ : 0 < μ) (hφ : IsPsiScaleOn 0 1 φ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    psiRiemannLiouvilleIntegral μ 0 φ (exampleChi μ φ) t = 9 * (exampleChi μ φ t - 1) ∧
      psiRiemannLiouvilleIntegral μ 0 φ (exampleChi μ φ) t ≤ 9 * exampleChi μ φ t := by
  have hml := psiRiemannLiouvilleIntegral_mittagLefflerOne_of_ne_zero hμ
    (by norm_num : (1 / 9 : ℝ) ≠ 0) zero_lt_one hφ ht
  have hfun : (fun s ↦ Real.mittagLefflerOne μ ((1 / 9 : ℝ) * (φ s - φ 0) ^ μ)) =
      exampleChi μ φ := funext fun _ ↦ rfl
  rw [hfun] at hml
  have heq : psiRiemannLiouvilleIntegral μ 0 φ (exampleChi μ φ) t =
      9 * (exampleChi μ φ t - 1) := by
    rw [exampleChi_apply]
    simpa [show (1 / 9 : ℝ)⁻¹ = 9 by norm_num] using hml
  exact ⟨heq, heq.le.trans (by linarith)⟩

/-! ### 3. General-$\varphi$ Existence, Uniqueness, and Stability (`\eqref{eq11}`–`\eqref{eq13}`)
-/

/-- **General-$\varphi$ existence and uniqueness (`main.tex:870–883`)** for
`\eqref{eq11}`–`\eqref{eq13}` whenever $\Lambda > 0$ and $\sigma < 1$ with $K = L = (10 e)^{-1}$. -/
theorem example_general_existsUnique_integralBVP {μ ν : ℝ} {φ : ℝ → ℝ}
    (hφ : IsPsiScaleOn 0 1 φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hΛ : 0 < nonlocalLambda μ ν 0 1 φ exampleLam exampleDelta exampleTau)
    (hσ : contractionSigma μ ν 0 1 exampleLipConst exampleLipConst φ
      exampleLam exampleDelta exampleTau < 1) :
    ∃ y : ℝ → ℝ,
      IsImplicitIntegralBVPSolution μ ν 0 1 φ exampleLam exampleDelta exampleTau exampleRhs y ∧
        ∀ z : ℝ → ℝ,
          IsImplicitIntegralBVPSolution μ ν 0 1 φ exampleLam exampleDelta exampleTau exampleRhs z →
            EqOn z y (Icc 0 1) := by
  rw [← contractionSigmaAbs_eq_contractionSigma_of_pos μ ν 0 1 _ _ φ hΛ exampleLam_nonneg] at hσ
  exact existsUnique_isImplicitIntegralBVPSolution_on_Icc zero_lt_one hφ hμ_lo hμ_hi hν₀
    exampleDelta_pos exampleTau_mem hΛ.ne' exampleLipConst_pos.le exampleLipConst_pos.le
    exampleLipConst_lt_one (mapsWeightedSpace_exampleRhs hφ hμ_hi.le hν₁)
    isImplicitLipschitzOn_exampleRhs hσ

/-- **General-$\varphi$ existence and uniqueness** under the paper's rounded Lipschitz constant
$K = L = 0.0368$ (`main.tex:869, 873`). -/
theorem example_general_existsUnique_integralBVP_approx {μ ν : ℝ} {φ : ℝ → ℝ}
    (hφ : IsPsiScaleOn 0 1 φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hΛ : 0 < nonlocalLambda μ ν 0 1 φ exampleLam exampleDelta exampleTau)
    (hσ : contractionSigma μ ν 0 1 (368 / 10000) (368 / 10000) φ
      exampleLam exampleDelta exampleTau < 1) :
    ∃ y : ℝ → ℝ,
      IsImplicitIntegralBVPSolution μ ν 0 1 φ exampleLam exampleDelta exampleTau exampleRhs y ∧
        ∀ z : ℝ → ℝ,
          IsImplicitIntegralBVPSolution μ ν 0 1 φ exampleLam exampleDelta exampleTau exampleRhs z →
            EqOn z y (Icc 0 1) := by
  rw [← contractionSigmaAbs_eq_contractionSigma_of_pos μ ν 0 1 _ _ φ hΛ exampleLam_nonneg] at hσ
  exact existsUnique_isImplicitIntegralBVPSolution_on_Icc zero_lt_one hφ hμ_lo hμ_hi hν₀
    exampleDelta_pos exampleTau_mem hΛ.ne' (by norm_num) (by norm_num) (by norm_num)
    (mapsWeightedSpace_exampleRhs hφ hμ_hi.le hν₁) isImplicitLipschitzOn_exampleRhs_approx hσ

private lemma zero_isImplicitNonlocalBVPSolution_exampleRhs {μ ν : ℝ} {φ : ℝ → ℝ}
    (hφ : IsPsiScaleOn 0 1 φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    IsImplicitNonlocalBVPSolution μ ν 0 1 φ exampleLam exampleDelta exampleTau exampleRhs 0 := by
  have hdom : MemHilferDomain μ ν 0 1 φ 0 :=
    (memHilferDomain_initialModeProfile zero_lt_one hφ hμ_lo hμ_hi hν₀ hν₁ 0 0).1.congr_Ioc
      zero_lt_one fun _ _ ↦ by simp [initialModeProfile_apply]
  refine (isImplicitNonlocalBVPSolution_def _ _ _ _ _ _ _ _ _ 0).mpr
    ⟨(isImplicitFDESolution_def _ _ _ _ _ _ 0).mpr ⟨hdom, fun t _ ↦ ?_⟩,
      tendsto_const_nhds, rfl, ?_⟩
  · rw [psiHilferDerivOrder_zero, Pi.zero_apply, exampleRhs_apply, Real.sin_zero, zero_add,
      mul_zero]
  · simp [nonlocalBoundaryFunctional_def, psiRiemannLiouvilleIntegral_zero]

/-- **General-$\varphi$ classical existence and uniqueness (`main.tex:870–883`)** for
`\eqref{eq11}`–`\eqref{eq13}` for all $1 < \mu < 2$ and $0 \le \nu \le 1$ whenever $\Lambda > 0$
and $\sigma < 1$ with $K = L = (10 e)^{-1}$. -/
theorem example_general_existsUnique_classicalBVP {μ ν : ℝ} {φ : ℝ → ℝ}
    (hφ : IsPsiScaleOn 0 1 φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hΛ : 0 < nonlocalLambda μ ν 0 1 φ exampleLam exampleDelta exampleTau)
    (hσ : contractionSigma μ ν 0 1 exampleLipConst exampleLipConst φ
      exampleLam exampleDelta exampleTau < 1) :
    ∃ y : ℝ → ℝ,
      IsImplicitNonlocalBVPSolution μ ν 0 1 φ exampleLam exampleDelta exampleTau exampleRhs y ∧
        ∀ z : ℝ → ℝ,
          IsImplicitNonlocalBVPSolution μ ν 0 1 φ exampleLam exampleDelta exampleTau exampleRhs z →
            EqOn z y (Icc 0 1) := by
  obtain ⟨y, _, hy_uniq⟩ :=
    example_general_existsUnique_integralBVP hφ hμ_lo hμ_hi hν₀ hν₁ hΛ hσ
  have h0_cl := zero_isImplicitNonlocalBVPSolution_exampleRhs hφ hμ_lo hμ_hi hν₀ hν₁
  have h0_int := isImplicitIntegralBVPSolution_of_isImplicitNonlocalBVPSolution zero_lt_one hφ
    hμ_lo hμ_hi hν₀ hν₁ exampleDelta_pos exampleTau_mem hΛ.ne'
    (mapsWeightedSpace_exampleRhs hφ hμ_hi.le hν₁) exampleLipConst_pos.le
    exampleLipConst_lt_one isImplicitLipschitzOn_exampleRhs h0_cl
  refine ⟨0, h0_cl, fun z hz ↦ ?_⟩
  have hz_int := isImplicitIntegralBVPSolution_of_isImplicitNonlocalBVPSolution zero_lt_one hφ
    hμ_lo hμ_hi hν₀ hν₁ exampleDelta_pos exampleTau_mem hΛ.ne'
    (mapsWeightedSpace_exampleRhs hφ hμ_hi.le hν₁) exampleLipConst_pos.le
    exampleLipConst_lt_one isImplicitLipschitzOn_exampleRhs hz
  exact fun t ht ↦ (hy_uniq z hz_int ht).trans (hy_uniq 0 h0_int ht).symm

/-- **General-$\varphi$ classical existence and uniqueness** under the paper's rounded Lipschitz
constant $K = L = 0.0368$ (`main.tex:869, 873`). -/
theorem example_general_existsUnique_classicalBVP_approx {μ ν : ℝ} {φ : ℝ → ℝ}
    (hφ : IsPsiScaleOn 0 1 φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hΛ : 0 < nonlocalLambda μ ν 0 1 φ exampleLam exampleDelta exampleTau)
    (hσ : contractionSigma μ ν 0 1 (368 / 10000) (368 / 10000) φ
      exampleLam exampleDelta exampleTau < 1) :
    ∃ y : ℝ → ℝ,
      IsImplicitNonlocalBVPSolution μ ν 0 1 φ exampleLam exampleDelta exampleTau exampleRhs y ∧
        ∀ z : ℝ → ℝ,
          IsImplicitNonlocalBVPSolution μ ν 0 1 φ exampleLam exampleDelta exampleTau exampleRhs z →
            EqOn z y (Icc 0 1) := by
  obtain ⟨y, _, hy_uniq⟩ :=
    example_general_existsUnique_integralBVP_approx hφ hμ_lo hμ_hi hν₀ hν₁ hΛ hσ
  have h0_cl := zero_isImplicitNonlocalBVPSolution_exampleRhs hφ hμ_lo hμ_hi hν₀ hν₁
  have h0_int := isImplicitIntegralBVPSolution_of_isImplicitNonlocalBVPSolution zero_lt_one hφ
    hμ_lo hμ_hi hν₀ hν₁ exampleDelta_pos exampleTau_mem hΛ.ne'
    (mapsWeightedSpace_exampleRhs hφ hμ_hi.le hν₁) (by norm_num) (by norm_num)
    isImplicitLipschitzOn_exampleRhs_approx h0_cl
  refine ⟨0, h0_cl, fun z hz ↦ ?_⟩
  have hz_int := isImplicitIntegralBVPSolution_of_isImplicitNonlocalBVPSolution zero_lt_one hφ
    hμ_lo hμ_hi hν₀ hν₁ exampleDelta_pos exampleTau_mem hΛ.ne'
    (mapsWeightedSpace_exampleRhs hφ hμ_hi.le hν₁) (by norm_num) (by norm_num)
    isImplicitLipschitzOn_exampleRhs_approx hz
  exact fun t ht ↦ (hy_uniq z hz_int ht).trans (hy_uniq 0 h0_int ht).symm

/-- Unconditional Ulam–Hyers and generalized Ulam–Hyers stability of `\eqref{eq11}`. -/
theorem example_general_ulamHyers {μ ν : ℝ} {φ : ℝ → ℝ} (hφ : IsPsiScaleOn 0 1 φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    IsUlamHyersStable μ ν 0 1 φ exampleRhs ∧
      IsGeneralizedUlamHyersStable μ ν 0 1 φ exampleRhs := by
  have h := isUlamHyersStable_of_lipschitz zero_lt_one hφ hμ_lo hμ_hi hν₀ hν₁
    exampleLipConst_pos.le exampleLipConst_pos.le exampleLipConst_lt_one
    (mapsWeightedSpace_exampleRhs hφ hμ_hi.le hν₁) isImplicitLipschitzOn_exampleRhs
  exact ⟨h, h.isGeneralizedUlamHyersStable⟩

/-- Matched-boundary nonlocal BVP Ulam–Hyers stability of `\eqref{eq11}`–`\eqref{eq13}` under
$\Lambda > 0$ and $\sigma < 1$. -/
theorem example_general_bvpUlamHyers {μ ν : ℝ} {φ : ℝ → ℝ} (hφ : IsPsiScaleOn 0 1 φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hΛ : 0 < nonlocalLambda μ ν 0 1 φ exampleLam exampleDelta exampleTau)
    (hσ : contractionSigma μ ν 0 1 exampleLipConst exampleLipConst φ
      exampleLam exampleDelta exampleTau < 1) :
    IsBVPUlamHyersStable μ ν 0 1 φ exampleLam exampleDelta exampleTau exampleRhs :=
  isBVPUlamHyersStable_of_contractionSigma_pos zero_lt_one hφ hμ_lo hμ_hi hν₀ hν₁
    exampleDelta_pos exampleTau_mem hΛ exampleLam_nonneg exampleLipConst_pos.le
    exampleLipConst_pos.le exampleLipConst_lt_one (mapsWeightedSpace_exampleRhs hφ hμ_hi.le hν₁)
    isImplicitLipschitzOn_exampleRhs hσ

/-- Unconditional Ulam–Hyers–Rassias and generalized Ulam–Hyers–Rassias stability of `\eqref{eq11}`
with respect to `\eqref{43}` using the repaired constant $K^* = 9$. -/
theorem example_general_ulamHyersRassias {μ ν : ℝ} {φ : ℝ → ℝ} (hφ : IsPsiScaleOn 0 1 φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    IsUlamHyersRassiasStable μ ν 0 1 φ exampleRhs (exampleChi μ φ) ∧
      IsGeneralizedUlamHyersRassiasStable μ ν 0 1 φ exampleRhs (exampleChi μ φ) := by
  have hμ := zero_lt_one.trans hμ_lo
  have h := isUlamHyersRassiasStable_of_lipschitz (K_star := 9) zero_lt_one hφ hμ_lo hμ_hi hν₀ hν₁
    exampleLipConst_pos.le exampleLipConst_pos.le exampleLipConst_lt_one
    (mapsWeightedSpace_exampleRhs hφ hμ_hi.le hν₁) isImplicitLipschitzOn_exampleRhs
    (continuousOn_exampleChi hμ hφ) (fun _ ht ↦ exampleChi_nonneg hμ hφ ht)
    (exampleChi_mono hμ hφ) (by norm_num) (fun _ ht ↦ (exampleChi_integral_eq hμ hφ ht).2)
  exact ⟨h, h.isGeneralizedUlamHyersRassiasStable⟩

/-- Matched-boundary nonlocal BVP Ulam–Hyers–Rassias stability of `\eqref{eq11}`–`\eqref{eq13}`
with respect to `\eqref{43}` under $\Lambda > 0$ and $\sigma < 1$. -/
theorem example_general_bvpUlamHyersRassias {μ ν : ℝ} {φ : ℝ → ℝ} (hφ : IsPsiScaleOn 0 1 φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hΛ : 0 < nonlocalLambda μ ν 0 1 φ exampleLam exampleDelta exampleTau)
    (hσ : contractionSigma μ ν 0 1 exampleLipConst exampleLipConst φ
      exampleLam exampleDelta exampleTau < 1) :
    IsBVPUlamHyersRassiasStable μ ν 0 1 φ exampleLam exampleDelta exampleTau exampleRhs
      (exampleChi μ φ) := by
  have hμ := zero_lt_one.trans hμ_lo
  exact isBVPUlamHyersRassiasStable_of_contractionSigma_pos zero_lt_one hφ hμ_lo hμ_hi hν₀ hν₁
    exampleDelta_pos exampleTau_mem hΛ exampleLam_nonneg exampleLipConst_pos.le
    exampleLipConst_pos.le exampleLipConst_lt_one (mapsWeightedSpace_exampleRhs hφ hμ_hi.le hν₁)
    isImplicitLipschitzOn_exampleRhs hσ (exampleChi_mono hμ hφ)
    (by rw [exampleChi_at_zero hμ]; exact zero_lt_one)

/-- Classical $\nu = 0$ Riemann–Liouville specialization for `\eqref{eq11}`–`\eqref{eq13}` under
$\Lambda > 0$ and $\sigma < 1$, including classical generalized UH/UHR and classical
matched-boundary BVP stability. -/
theorem example_general_zero_type_classical {μ : ℝ} {φ : ℝ → ℝ} (hφ : IsPsiScaleOn 0 1 φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2)
    (hΛ : 0 < nonlocalLambda μ 0 0 1 φ exampleLam exampleDelta exampleTau)
    (hσ : contractionSigma μ 0 0 1 exampleLipConst exampleLipConst φ
      exampleLam exampleDelta exampleTau < 1) :
    (∃ y : ℝ → ℝ,
        IsImplicitNonlocalBVPSolution μ 0 0 1 φ exampleLam exampleDelta exampleTau exampleRhs y ∧
          ∀ z : ℝ → ℝ,
            IsImplicitNonlocalBVPSolution μ 0 0 1 φ exampleLam exampleDelta exampleTau
              exampleRhs z → EqOn z y (Icc 0 1)) ∧
      IsUlamHyersStableClassical μ 0 0 1 φ exampleRhs ∧
      IsGeneralizedUlamHyersStableClassical μ 0 0 1 φ exampleRhs ∧
      IsBVPUlamHyersStableClassical μ 0 0 1 φ exampleLam exampleDelta exampleTau exampleRhs ∧
      IsUlamHyersRassiasStableClassical μ 0 0 1 φ exampleRhs (exampleChi μ φ) ∧
      IsGeneralizedUlamHyersRassiasStableClassical μ 0 0 1 φ exampleRhs (exampleChi μ φ) ∧
      IsBVPUlamHyersRassiasStableClassical μ 0 0 1 φ exampleLam exampleDelta exampleTau
        exampleRhs (exampleChi μ φ) := by
  have hμ := zero_lt_one.trans hμ_lo
  have hMap := mapsWeightedSpace_exampleRhs (μ := μ) (ν := 0) hφ hμ_hi.le zero_le_one
  have huh := isUlamHyersStableClassical_zero_type_of_lipschitz zero_lt_one hφ hμ_lo hμ_hi
    exampleLipConst_pos.le exampleLipConst_pos.le exampleLipConst_lt_one hMap
    isImplicitLipschitzOn_exampleRhs
  have huhr := isUlamHyersRassiasStableClassical_zero_type_of_lipschitz (K_star := 9) zero_lt_one
    hφ hμ_lo hμ_hi exampleLipConst_pos.le exampleLipConst_pos.le exampleLipConst_lt_one hMap
    isImplicitLipschitzOn_exampleRhs (continuousOn_exampleChi hμ hφ)
    (fun _ ht ↦ exampleChi_nonneg hμ hφ ht) (exampleChi_mono hμ hφ) (by norm_num)
    (fun _ ht ↦ (exampleChi_integral_eq hμ hφ ht).2)
  exact ⟨example_general_existsUnique_classicalBVP hφ hμ_lo hμ_hi le_rfl zero_le_one hΛ hσ, huh,
    huh.isGeneralizedUlamHyersStableClassical,
    isBVPUlamHyersStableClassical_zero_type_of_contractionSigma_pos zero_lt_one hφ hμ_lo hμ_hi
      exampleDelta_pos exampleTau_mem hΛ exampleLam_nonneg exampleLipConst_pos.le
      exampleLipConst_pos.le exampleLipConst_lt_one hMap isImplicitLipschitzOn_exampleRhs hσ,
    huhr, huhr.isGeneralizedUlamHyersRassiasStableClassical,
    isBVPUlamHyersRassiasStableClassical_zero_type_of_contractionSigma_pos zero_lt_one hφ hμ_lo
      hμ_hi exampleDelta_pos exampleTau_mem hΛ exampleLam_nonneg exampleLipConst_pos.le
      exampleLipConst_pos.le exampleLipConst_lt_one hMap isImplicitLipschitzOn_exampleRhs hσ
      (exampleChi_mono hμ hφ) (by rw [exampleChi_at_zero hμ]; exact zero_lt_one)⟩

/-! ### 4. Unconditional Caputo Specialization ($\mu = 3/2, \nu = 1, \varphi = \mathrm{id}$) -/

/-- Rigorous uniform lower bound $\Gamma(s) \ge 1/2$ on $s \in [1, 2]$. -/
theorem half_le_Gamma_of_mem_Icc_one_two {s : ℝ} (hs : s ∈ Icc (1 : ℝ) 2) :
    (1 / 2 : ℝ) ≤ Real.Gamma s := by
  have hs_pos : 0 < s := by linarith [hs.1]
  let f : ℝ → ℝ := fun x ↦ Real.exp (-x) * x ^ (s - 1)
  have hf_int : IntegrableOn f (Ioi 0) volume := Real.GammaIntegral_convergent hs_pos
  have hf1 : IntegrableOn f (Ioo 0 1) volume := hf_int.mono_set fun _ hx ↦ hx.1
  have hf2 : IntegrableOn f (Ioo 1 4) volume := hf_int.mono_set fun _ hx ↦ zero_lt_one.trans hx.1
  have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ioo 1 4) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ (h1.2.trans h2.1).false
  have hsub1 : ∫ x in Ioo (0 : ℝ) 1, Real.exp (-x) * x ≤ ∫ x in Ioo 0 1, f x := by
    refine setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (((Real.continuous_exp.comp continuous_neg).mul continuous_id).intervalIntegrable 0 1))
      hf1 measurableSet_Ioo fun x hx ↦ ?_
    have hrpow : x ≤ x ^ (s - 1) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by linarith [hs.2] : s - 1 ≤ 1)
    exact mul_le_mul_of_nonneg_left hrpow (Real.exp_pos _).le
  have hsub2 : ∫ x in Ioo (1 : ℝ) 4, Real.exp (-x) ≤ ∫ x in Ioo 1 4, f x := by
    refine setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (1 : ℝ) ≤ 4)).mp
        ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 1 4))
      hf2 measurableSet_Ioo fun x hx ↦ ?_
    exact (mul_le_mul_of_nonneg_left (Real.one_le_rpow hx.1.le (by linarith [hs.1]))
      (Real.exp_pos _).le).trans_eq' (mul_one _)
  have hint1 : ∫ x in Ioo (0 : ℝ) 1, Real.exp (-x) * x = 1 - 2 * Real.exp (-1) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hderiv : ∀ x : ℝ, HasDerivAt (fun t ↦ -Real.exp (-t) * (t + 1)) (Real.exp (-x) * x) x :=
      fun x ↦ by
        refine (((hasDerivAt_id x).neg.exp.neg).mul ((hasDerivAt_id x).add_const 1)).congr_deriv ?_
        simp; ring
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      (((Real.continuous_exp.comp continuous_neg).mul continuous_id).intervalIntegrable 0 1)
    rw [h]; simp [Real.exp_zero]; ring
  have hint2 : ∫ x in Ioo (1 : ℝ) 4, Real.exp (-x) = Real.exp (-1) - Real.exp (-4) := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 4)]
    have hderiv : ∀ x : ℝ,
        HasDerivAt (fun t ↦ (-1 : ℝ) * Real.exp (-t)) (Real.exp (-x)) x := fun x ↦ by
      simpa using ((hasDerivAt_id x).neg.exp.const_mul (-1 : ℝ)).congr_deriv (by simp)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 1 4)).trans (by ring)
  have hunion : (∫ x in Ioo 0 1, f x) + (∫ x in Ioo 1 4, f x) ≤ Real.Gamma s := by
    rw [← setIntegral_union hdisj measurableSet_Ioo hf1 hf2, Real.Gamma_eq_integral hs_pos]
    exact setIntegral_mono_set hf_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
        mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.le _))
      (Eventually.of_forall fun _ hx ↦ hx.elim (fun h ↦ h.1) (fun h ↦ zero_lt_one.trans h.1))
  have hexp1 : Real.exp (-1) < 10 / 27 := by
    rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]
    linarith [Real.exp_one_gt_d9]
  have hexp4 : Real.exp (-4) < (10 / 27 : ℝ) ^ 4 := by
    rw [show (-4 : ℝ) = (4 : ℕ) * (-1) by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ hexp1 (Real.exp_pos _).le (by norm_num)
  linarith

/-- Strict positivity $\Lambda > 2/5 > 0$ in the particular Caputo case
($\mu = 3/2, \nu = 1, \varphi = \mathrm{id}$). -/
theorem two_fifths_lt_exampleCaputo_nonlocalLambda :
    (2 / 5 : ℝ) < nonlocalLambda (3 / 2) 1 0 1 id exampleLam exampleDelta exampleTau := by
  have hG2 : Real.Gamma 2 = 1 := by simp
  have hG145 : (9 / 10 : ℝ) ≤ Real.Gamma (14 / 5) := by
    have h95 : (1 / 2 : ℝ) ≤ Real.Gamma (9 / 5) :=
      half_le_Gamma_of_mem_Icc_one_two ⟨by norm_num, by norm_num⟩
    rw [show (14 / 5 : ℝ) = 9 / 5 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    linarith
  have hG143 : (220 / 27 : ℝ) ≤ Real.Gamma (14 / 3) := by
    have h53 : (1 / 2 : ℝ) ≤ Real.Gamma (5 / 3) :=
      half_le_Gamma_of_mem_Icc_one_two ⟨by norm_num, by norm_num⟩
    rw [show (14 / 3 : ℝ) = 11 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (11 / 3 : ℝ) = 8 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (8 / 3 : ℝ) = 5 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    linarith
  have hp1 : (1 / 3 : ℝ) ^ (9 / 5 : ℝ) ≤ 1 / 3 :=
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num : (1 : ℝ) ≤ 9 / 5)
      ).trans_eq (Real.rpow_one _)
  have hp2 : (1 / 2 : ℝ) ^ (11 / 3 : ℝ) ≤ 1 / 8 :=
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num : (3 : ℝ) ≤ 11 / 3)
      ).trans_eq (by norm_num)
  have ht1 : (10 / 7 : ℝ) / Real.Gamma (14 / 5) * (1 / 3 : ℝ) ^ (9 / 5 : ℝ) ≤ 100 / 189 := by
    calc (10 / 7 : ℝ) / Real.Gamma (14 / 5) * (1 / 3 : ℝ) ^ (9 / 5 : ℝ)
        ≤ (10 / 7 : ℝ) / (9 / 10 : ℝ) * (1 / 3 : ℝ) := by gcongr
      _ = 100 / 189 := by norm_num
  have ht2 : (13 / 6 : ℝ) / Real.Gamma (14 / 3) * (1 / 2 : ℝ) ^ (11 / 3 : ℝ) ≤ 351 / 10560 := by
    calc (13 / 6 : ℝ) / Real.Gamma (14 / 3) * (1 / 2 : ℝ) ^ (11 / 3 : ℝ)
        ≤ (13 / 6 : ℝ) / (220 / 27 : ℝ) * (1 / 8 : ℝ) := by gcongr
      _ = 351 / 10560 := by norm_num
  rw [nonlocalLambda_def, hilferXi_one_right, Fin.sum_univ_two]
  simp only [id_eq, sub_zero, Real.one_rpow, hG2, div_one, exampleLam_def, exampleDelta_def,
    exampleTau_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num at ht1 ht2 ⊢
  linarith

/-- Unconditional contraction inequality $\sigma < 1$ under the paper's rounded $0.0368$ bound for
the particular Caputo problem (`\eqref{eq111}`–`\eqref{eq113}`, `main.tex:923–926`). -/
theorem exampleCaputo_contractionSigma_approx_lt_one :
    contractionSigma (3 / 2) 1 0 1 (368 / 10000) (368 / 10000) id
      exampleLam exampleDelta exampleTau < 1 := by
  have hΛ := two_fifths_lt_exampleCaputo_nonlocalLambda
  have hG2 : Real.Gamma 2 = 1 := by simp
  have hG52 : (3 / 4 : ℝ) ≤ Real.Gamma (5 / 2) := by
    have h32 := half_le_Gamma_of_mem_Icc_one_two (s := 3 / 2) ⟨by norm_num, by norm_num⟩
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]; linarith
  have hG33 : (1 : ℝ) ≤ Real.Gamma (33 / 10) := by
    have h13 := half_le_Gamma_of_mem_Icc_one_two (s := 13 / 10) ⟨by norm_num, by norm_num⟩
    rw [show (33 / 10 : ℝ) = 23 / 10 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (23 / 10 : ℝ) = 13 / 10 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    linarith
  have hG31 : (1 : ℝ) ≤ Real.Gamma (31 / 6) := by
    have h76 := half_le_Gamma_of_mem_Icc_one_two (s := 7 / 6) ⟨by norm_num, by norm_num⟩
    rw [show (31 / 6 : ℝ) = 25 / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (25 / 6 : ℝ) = 19 / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (19 / 6 : ℝ) = 13 / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      show (13 / 6 : ℝ) = 7 / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    linarith
  have hΩ_le : boundaryOmega (3 / 2) 1 0 1 id exampleLam exampleDelta ≤ 207 / 42 := by
    rw [boundaryOmega_def, hilferXi_one_right, Fin.sum_univ_two]
    simp only [id_eq, sub_zero, Real.one_rpow, mul_one, exampleLam_def, exampleDelta_def,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : (10 / 7 : ℝ) / Real.Gamma (2 + 3 / 2 + 4 / 5 - 1) ≤ 10 / 7 := by
      rw [show (2 : ℝ) + 3 / 2 + 4 / 5 - 1 = 33 / 10 by norm_num]
      exact div_le_self (by norm_num) hG33
    have h2 : (13 / 6 : ℝ) / Real.Gamma (2 + 3 / 2 + 8 / 3 - 1) ≤ 13 / 6 := by
      rw [show (2 : ℝ) + 3 / 2 + 8 / 3 - 1 = 31 / 6 by norm_num]
      exact div_le_self (by norm_num) hG31
    have h3 : (Real.Gamma (2 + 3 / 2 - 1 : ℝ))⁻¹ ≤ 4 / 3 := by
      rw [show (2 : ℝ) + 3 / 2 - 1 = 5 / 2 by norm_num, ← one_div]
      exact (div_le_div₀ zero_le_one le_rfl (by norm_num) hG52).trans_eq (by norm_num)
    linarith
  have hΩ_nn : 0 ≤ boundaryOmega (3 / 2) 1 0 1 id exampleLam exampleDelta := by
    rw [← boundaryOmegaAbs_eq_boundaryOmega_of_nonneg _ _ _ _ _ exampleDelta exampleLam_nonneg,
      boundaryOmegaAbs_def, hilferXi_one_right]
    refine add_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (inv_nonneg.mpr (by positivity))
    have := exampleDelta_pos i
    exact div_nonneg (mul_nonneg (abs_nonneg _) (by simp))
      (Real.Gamma_pos_of_pos (by linarith)).le
  have hΛ_inv : (nonlocalLambda (3 / 2) 1 0 1 id exampleLam exampleDelta exampleTau)⁻¹ ≤ 5 / 2 := by
    rw [← one_div]
    exact (div_le_div₀ zero_le_one le_rfl (by norm_num) hΛ.le).trans_eq (by norm_num)
  rw [contractionSigma_def, hilferXi_one_right]
  simp only [id_eq, sub_zero, Real.one_rpow, show (2 : ℝ) - 1 = 1 by norm_num, Real.Gamma_one,
    hG2, one_mul, mul_one, one_div]
  have hinv_gam : (Real.Gamma (2 + 3 / 2 - 1 : ℝ))⁻¹ ≤ 4 / 3 := by
    rw [show (2 : ℝ) + 3 / 2 - 1 = 5 / 2 by norm_num, ← one_div]
    exact (div_le_div₀ zero_le_one le_rfl (by norm_num) hG52).trans_eq (by norm_num)
  have hbr : (nonlocalLambda (3 / 2) 1 0 1 id exampleLam exampleDelta exampleTau)⁻¹ *
      boundaryOmega (3 / 2) 1 0 1 id exampleLam exampleDelta +
      (Real.Gamma (2 + 3 / 2 - 1 : ℝ))⁻¹ ≤ (5 / 2) * (207 / 42) + 4 / 3 :=
    add_le_add (mul_le_mul hΛ_inv hΩ_le hΩ_nn (by norm_num)) hinv_gam
  nlinarith

/-- Unconditional contraction inequality $\sigma < 1$ with exact $K = L = (10 e)^{-1}$ for
`\eqref{eq111}`–`\eqref{eq113}`. -/
theorem exampleCaputo_contractionSigma_lt_one :
    contractionSigma (3 / 2) 1 0 1 exampleLipConst exampleLipConst id
      exampleLam exampleDelta exampleTau < 1 := by
  have hΛ : 0 < nonlocalLambda (3 / 2) 1 0 1 id exampleLam exampleDelta exampleTau :=
    (by norm_num : (0 : ℝ) < 2 / 5).trans two_fifths_lt_exampleCaputo_nonlocalLambda
  have hΩ_nn : 0 ≤ boundaryOmega (3 / 2) 1 0 1 id exampleLam exampleDelta := by
    rw [← boundaryOmegaAbs_eq_boundaryOmega_of_nonneg _ _ _ _ _ exampleDelta exampleLam_nonneg,
      boundaryOmegaAbs_def, hilferXi_one_right]
    refine add_nonneg (Finset.sum_nonneg fun i _ ↦ ?_) (inv_nonneg.mpr (by positivity))
    have := exampleDelta_pos i
    exact div_nonneg (mul_nonneg (abs_nonneg _) (by simp))
      (Real.Gamma_pos_of_pos (by linarith)).le
  have hfactor : exampleLipConst / (1 - exampleLipConst) ≤ (368 / 10000) / (1 - 368 / 10000) :=
    div_le_div₀ (by norm_num) exampleLipConst_lt_approx.le (by norm_num)
      (sub_le_sub_left exampleLipConst_lt_approx.le 1)
  have hbr_nn : 0 ≤ (1 : ℝ) / (1 * nonlocalLambda (3 / 2) 1 0 1 id exampleLam exampleDelta
      exampleTau) * boundaryOmega (3 / 2) 1 0 1 id exampleLam exampleDelta +
      (Real.Gamma (2 + 3 / 2 - 1 : ℝ))⁻¹ := by
    have := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 2 + 3 / 2 - 1)
    positivity
  have hle : contractionSigma (3 / 2) 1 0 1 exampleLipConst exampleLipConst id
      exampleLam exampleDelta exampleTau ≤
      contractionSigma (3 / 2) 1 0 1 (368 / 10000) (368 / 10000) id
        exampleLam exampleDelta exampleTau := by
    have hG2 : Real.Gamma 2 = 1 := by simp
    rw [contractionSigma_def, contractionSigma_def, hilferXi_one_right]
    simp only [id_eq, sub_zero, Real.one_rpow, show (2 : ℝ) - 1 = 1 by norm_num, Real.Gamma_one,
      hG2, mul_one]
    exact mul_le_mul_of_nonneg_right hfactor hbr_nn
  exact hle.trans_lt exampleCaputo_contractionSigma_approx_lt_one

private lemma classical_uplift_exampleCaputo {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {y : ℝ → ℝ}
    (hy : IsImplicitIntegralBVPSolution (3 / 2) 1 0 1 id exampleLam exampleDelta exampleTau
      (fun t u v ↦ (Real.cos t / (10 * Real.exp (t + 1))) * (F u + v)) y) :
    IsImplicitNonlocalBVPSolution (3 / 2) 1 0 1 id exampleLam exampleDelta exampleTau
      (fun t u v ↦ (Real.cos t / (10 * Real.exp (t + 1))) * (F u + v)) y := by
  have hΛ : nonlocalLambda (3 / 2) 1 0 1 id exampleLam exampleDelta exampleTau ≠ 0 :=
    ((by norm_num : (0 : ℝ) < 2 / 5).trans two_fifths_lt_exampleCaputo_nonlocalLambda).ne'
  have hsc := isPsiScaleOn_id zero_lt_one
  have h2ξ : 2 - hilferXi (3 / 2) 1 = 0 := by rw [hilferXi_one_right, sub_self]
  obtain ⟨g, hg_mem, hg_fp, hy_eq⟩ :=
    (isImplicitIntegralBVPSolution_def _ _ _ _ _ _ _ _ _ y).mp hy
  obtain ⟨g₀, hg₀_cont, hg₀_eq⟩ := (memPsiWeightedContinuousOn_iff).mp (h2ξ ▸ hg_mem)
  have hg₀_eq' : ∀ s ∈ Ioc (0 : ℝ) 1, g₀ s = g s := fun s hs ↦ by
    simpa [Real.rpow_zero, one_smul] using hg₀_eq s hs
  have hg₀_mem : MemPsiWeightedContinuousOn 0 0 1 id g₀ :=
    MemPsiWeightedContinuousOn.of_continuousOn le_rfl hsc hg₀_cont
  let H₀ := psiRiemannLiouvilleIntegral (1 / 2) 0 id g₀
  have hH₀_cont : ContinuousOn H₀ (Icc 0 1) :=
    continuousOn_Icc_psiRiemannLiouvilleIntegral_of_lt (by norm_num) zero_lt_one (by norm_num)
      zero_lt_one hsc hg₀_mem
  let H_ext : ℝ → ℝ := fun t ↦ H₀ (Set.projIcc (0 : ℝ) 1 zero_le_one t)
  have hH_ext_cont : Continuous H_ext :=
    hH₀_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun t ↦
      Subtype.coe_prop (Set.projIcc (0 : ℝ) 1 zero_le_one t)
  let A := boundaryCoeff (3 / 2) 1 0 1 id exampleLam exampleDelta exampleTau g
  let y_ext : ℝ → ℝ := fun t ↦ A * t + ∫ s in (0 : ℝ)..t, H_ext s
  have hy_ext_cd : ContDiff ℝ 1 y_ext := by
    rw [contDiff_one_iff_deriv]
    have hd : ∀ t : ℝ, HasDerivAt y_ext (A + H_ext t) t := fun t ↦
      (((hasDerivAt_id t).const_mul A).add (intervalIntegral.integral_hasDerivAt_right
        (hH_ext_cont.intervalIntegrable 0 t)
        hH_ext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
        hH_ext_cont.continuousAt)).congr_deriv (by ring)
    refine ⟨fun t ↦ (hd t).differentiableAt, ?_⟩
    rw [show deriv y_ext = fun t ↦ A + H_ext t from funext fun t ↦ (hd t).deriv]
    exact continuous_const.add hH_ext_cont
  have hy_ext_eq : ∀ t ∈ Icc (0 : ℝ) 1,
      y_ext t = linearIntegralSolution (3 / 2) 1 0 1 id exampleLam exampleDelta exampleTau g t := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · rw [linearIntegralSolution_at_left 0 1 id exampleLam exampleDelta exampleTau g (by norm_num)
        (by norm_num) zero_le_one]
      simp [y_ext]
    · have hint_eq : psiRiemannLiouvilleIntegral (3 / 2) 0 id g t =
          ∫ s in (0 : ℝ)..t, H_ext s := by
        rw [psiRiemannLiouvilleIntegral_congr
            (fun s hs ↦ (hg₀_eq' s ⟨hs.1, hs.2.le.trans ht.2⟩).symm),
          show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          ← psiRiemannLiouvilleIntegral_comp_of_continuousOn one_pos (by norm_num) zero_lt_one hsc
            hg₀_cont ht,
          psiRiemannLiouvilleIntegral_id, riemannLiouvilleIntegral_one,
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht.1] at hs
        have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
        dsimp only [H_ext, H₀]
        rw [Set.projIcc_of_mem zero_le_one hs1]
      rw [linearIntegralSolution_apply, hilferXi_one_right]
      simp only [id_eq, sub_zero, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, y_ext, A,
        hint_eq, mul_comm t A]
  let c : ℝ → ℝ := fun t ↦ Real.cos t / (10 * Real.exp (t + 1))
  have hc_cd : ContDiff ℝ 1 c :=
    Real.contDiff_cos.div (contDiff_const.mul ((contDiff_id.add contDiff_const).exp))
      fun t ↦ (by positivity : 0 < 10 * Real.exp (t + 1)).ne'
  have h1c_ne : ∀ t ∈ Icc (0 : ℝ) 1, 1 - c t ≠ 0 := fun t ht ↦ by
    have hct : |c t| ≤ exampleLipConst := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 10 * Real.exp (t + 1)), exampleLipConst_def,
        ← one_div]
      refine div_le_div₀ zero_le_one (Real.abs_cos_le_one t) (by positivity) ?_
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht.1])) (by norm_num)
    linarith [(abs_le.mp hct).2, exampleLipConst_lt_one]
  let g_s : ℝ → ℝ := fun t ↦ (c t / (1 - c t)) * F (y_ext t)
  have hg_s_cd : ContDiffOn ℝ 1 g_s (Icc 0 1) :=
    (hc_cd.contDiffOn.div (contDiffOn_const.sub hc_cd.contDiffOn) h1c_ne).mul
      (hF.comp hy_ext_cd).contDiffOn
  have hg_s_eq : EqOn g_s g (Ioc 0 1) := fun t ht ↦ by
    have ht_cc := Ioc_subset_Icc_self ht
    have hfp := hg_fp t ht
    rw [← hy_ext_eq t ht_cc] at hfp
    have hc_eq : (1 - c t) * g t = c t * F (y_ext t) := by dsimp only [c] at hfp ⊢; linarith
    dsimp only [g_s]; rw [div_mul_eq_mul_div, div_eq_iff (h1c_ne t ht_cc)]; linarith
  have hI_eq : ∀ (p : ℝ) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
      psiRiemannLiouvilleIntegral p 0 id g_s t = psiRiemannLiouvilleIntegral p 0 id g t :=
    fun p t ht ↦ ht.1.eq_or_lt.elim
      (fun h ↦ by rw [← h, psiRiemannLiouvilleIntegral_same, psiRiemannLiouvilleIntegral_same])
      fun htp ↦ psiRiemannLiouvilleIntegral_congr fun s hs ↦ hg_s_eq ⟨hs.1, hs.2.le.trans ht.2⟩
  have hL_eq : EqOn (linearIntegralSolution (3 / 2) 1 0 1 id exampleLam exampleDelta exampleTau g_s)
      (linearIntegralSolution (3 / 2) 1 0 1 id exampleLam exampleDelta exampleTau g) (Icc 0 1) :=
    fun t ht ↦ by
      rw [linearIntegralSolution_apply, linearIntegralSolution_apply, boundaryCoeff_def,
        boundaryCoeff_def, hI_eq (3 / 2) ht, hI_eq (3 / 2) ⟨zero_le_one, le_rfl⟩]
      congr 2; congr 2; congr 1
      exact funext fun i ↦ congrArg (exampleLam i * ·)
        (hI_eq (3 / 2 + exampleDelta i) (exampleTau_mem i))
  exact isImplicitNonlocalBVPSolution_of_integral_witness zero_lt_one hsc (by norm_num)
    (by norm_num) zero_le_one le_rfl exampleDelta_pos exampleTau_mem hΛ
    (MemPsiWeightedContinuousOn.of_continuousOn (by rw [h2ξ]) hsc hg_s_cd.continuousOn)
    (isHilferRhsRegular_of_contDiffOn_one (by norm_num) (by norm_num) zero_le_one le_rfl zero_lt_one
      hsc hg_s_cd)
    (fun t ht ↦ by
      rw [hL_eq (Ioc_subset_Icc_self ht), hg_s_eq ht]; exact hg_fp t ht)
    (fun t ht ↦ (hy_eq ht).trans (hL_eq ht).symm)

/-- **Unconditional integral existence and uniqueness** for the particular Caputo nonlocal implicit
BVP `\eqref{eq111}`–`\eqref{eq113}` (`main.tex:915–927`). -/
theorem exampleCaputo_existsUnique_integralBVP :
    ∃ y : ℝ → ℝ,
      IsImplicitIntegralBVPSolution (3 / 2) 1 0 1 id exampleLam exampleDelta exampleTau
        exampleRhs y ∧
        ∀ z : ℝ → ℝ,
          IsImplicitIntegralBVPSolution (3 / 2) 1 0 1 id exampleLam exampleDelta exampleTau
            exampleRhs z → EqOn z y (Icc 0 1) :=
  example_general_existsUnique_integralBVP (isPsiScaleOn_id zero_lt_one) (by norm_num)
    (by norm_num) zero_le_one le_rfl
    ((by norm_num : (0 : ℝ) < 2 / 5).trans two_fifths_lt_exampleCaputo_nonlocalLambda)
    exampleCaputo_contractionSigma_lt_one

/-- **Unconditional classical existence and uniqueness** for the particular Caputo nonlocal
implicit BVP `\eqref{eq111}`–`\eqref{eq113}` (`main.tex:915–927`). -/
theorem exampleCaputo_existsUnique_classicalBVP :
    ∃ y : ℝ → ℝ,
      IsImplicitNonlocalBVPSolution (3 / 2) 1 0 1 id exampleLam exampleDelta exampleTau
        exampleRhs y ∧
        ∀ z : ℝ → ℝ,
          IsImplicitNonlocalBVPSolution (3 / 2) 1 0 1 id exampleLam exampleDelta exampleTau
            exampleRhs z → EqOn z y (Icc 0 1) := by
  have hΛ : nonlocalLambda (3 / 2) 1 0 1 id exampleLam exampleDelta exampleTau ≠ 0 :=
    ((by norm_num : (0 : ℝ) < 2 / 5).trans two_fifths_lt_exampleCaputo_nonlocalLambda).ne'
  have hsc := isPsiScaleOn_id zero_lt_one
  obtain ⟨y, hy_int, hy_uniq⟩ := exampleCaputo_existsUnique_integralBVP
  refine ⟨y, classical_uplift_exampleCaputo Real.contDiff_sin hy_int, fun z hz ↦ ?_⟩
  exact hy_uniq z (isImplicitIntegralBVPSolution_of_isImplicitNonlocalBVPSolution zero_lt_one hsc
    (by norm_num) (by norm_num) zero_le_one le_rfl exampleDelta_pos exampleTau_mem hΛ
    (mapsWeightedSpace_exampleRhs hsc (by norm_num) le_rfl) exampleLipConst_pos.le
    exampleLipConst_lt_one isImplicitLipschitzOn_exampleRhs hz)

/-- Unconditional classical and integral Ulam–Hyers, generalized Ulam–Hyers, and matched-boundary
BVP Ulam–Hyers stability for the particular Caputo problem (`\eqref{eq111}`–`\eqref{eq113}`). -/
theorem exampleCaputo_ulamHyers_and_bvp :
    IsUlamHyersStableClassical (3 / 2) 1 0 1 id exampleRhs ∧
      IsGeneralizedUlamHyersStableClassical (3 / 2) 1 0 1 id exampleRhs ∧
      IsBVPUlamHyersStableClassical (3 / 2) 1 0 1 id exampleLam exampleDelta exampleTau
        exampleRhs ∧
      IsUlamHyersStable (3 / 2) 1 0 1 id exampleRhs ∧
      IsGeneralizedUlamHyersStable (3 / 2) 1 0 1 id exampleRhs ∧
      IsBVPUlamHyersStable (3 / 2) 1 0 1 id exampleLam exampleDelta exampleTau exampleRhs := by
  have hsc := isPsiScaleOn_id zero_lt_one
  have hΛ : 0 < nonlocalLambda (3 / 2) 1 0 1 id exampleLam exampleDelta exampleTau :=
    (by norm_num : (0 : ℝ) < 2 / 5).trans two_fifths_lt_exampleCaputo_nonlocalLambda
  have hMap := mapsWeightedSpace_exampleRhs (μ := 3 / 2) (ν := 1) hsc (by norm_num) le_rfl
  have huh_cl := isUlamHyersStableClassical_caputo_of_contDiffOn zero_lt_one hsc (by norm_num)
    (by norm_num) exampleLipConst_pos.le exampleLipConst_pos.le exampleLipConst_lt_one hMap
    isImplicitLipschitzOn_exampleRhs contDiffOn_exampleRhs
  have hint := example_general_ulamHyers (μ := 3 / 2) hsc (by norm_num) (by norm_num)
    zero_le_one le_rfl
  exact ⟨huh_cl, huh_cl.isGeneralizedUlamHyersStableClassical,
    isBVPUlamHyersStableClassical_caputo_of_contDiffOn_of_pos zero_lt_one hsc (by norm_num)
      (by norm_num) exampleDelta_pos exampleTau_mem hΛ exampleLam_nonneg exampleLipConst_pos.le
      exampleLipConst_pos.le exampleLipConst_lt_one hMap isImplicitLipschitzOn_exampleRhs
      contDiffOn_exampleRhs exampleCaputo_contractionSigma_lt_one,
    hint.1, hint.2, example_general_bvpUlamHyers hsc (by norm_num) (by norm_num) zero_le_one
      le_rfl hΛ exampleCaputo_contractionSigma_lt_one⟩

/-- Unconditional classical and integral Ulam–Hyers–Rassias, generalized Ulam–Hyers–Rassias, and
matched-boundary BVP Ulam–Hyers–Rassias stability for `\eqref{eq111}`–`\eqref{eq113}` with respect
to $\chi(t) = E_{3/2}(\frac{1}{9} t^{3/2})$ (using repaired $K^* = 9$). -/
theorem exampleCaputo_ulamHyersRassias_and_bvp :
    IsUlamHyersRassiasStableClassical (3 / 2) 1 0 1 id exampleRhs (exampleChi (3 / 2) id) ∧
      IsGeneralizedUlamHyersRassiasStableClassical (3 / 2) 1 0 1 id exampleRhs
        (exampleChi (3 / 2) id) ∧
      IsBVPUlamHyersRassiasStableClassical (3 / 2) 1 0 1 id exampleLam exampleDelta exampleTau
        exampleRhs (exampleChi (3 / 2) id) ∧
      IsUlamHyersRassiasStable (3 / 2) 1 0 1 id exampleRhs (exampleChi (3 / 2) id) ∧
      IsGeneralizedUlamHyersRassiasStable (3 / 2) 1 0 1 id exampleRhs (exampleChi (3 / 2) id) ∧
      IsBVPUlamHyersRassiasStable (3 / 2) 1 0 1 id exampleLam exampleDelta exampleTau exampleRhs
        (exampleChi (3 / 2) id) := by
  have hsc := isPsiScaleOn_id zero_lt_one
  have hΛ : 0 < nonlocalLambda (3 / 2) 1 0 1 id exampleLam exampleDelta exampleTau :=
    (by norm_num : (0 : ℝ) < 2 / 5).trans two_fifths_lt_exampleCaputo_nonlocalLambda
  have hMap := mapsWeightedSpace_exampleRhs (μ := 3 / 2) (ν := 1) hsc (by norm_num) le_rfl
  have hμ : (0 : ℝ) < 3 / 2 := by norm_num
  have huhr_cl := isUlamHyersRassiasStableClassical_caputo_of_contDiffOn (K_star := 9) zero_lt_one
    hsc (by norm_num) (by norm_num) exampleLipConst_pos.le exampleLipConst_pos.le
    exampleLipConst_lt_one hMap isImplicitLipschitzOn_exampleRhs contDiffOn_exampleRhs
    (continuousOn_exampleChi hμ hsc) (fun _ ht ↦ exampleChi_nonneg hμ hsc ht)
    (exampleChi_mono hμ hsc) (by norm_num) (fun _ ht ↦ (exampleChi_integral_eq hμ hsc ht).2)
  have hint := example_general_ulamHyersRassias (μ := 3 / 2) hsc (by norm_num) (by norm_num)
    zero_le_one le_rfl
  exact ⟨huhr_cl, huhr_cl.isGeneralizedUlamHyersRassiasStableClassical,
    isBVPUlamHyersRassiasStableClassical_caputo_of_contDiffOn_of_pos zero_lt_one hsc (by norm_num)
      (by norm_num) exampleDelta_pos exampleTau_mem hΛ exampleLam_nonneg exampleLipConst_pos.le
      exampleLipConst_pos.le exampleLipConst_lt_one hMap isImplicitLipschitzOn_exampleRhs
      contDiffOn_exampleRhs exampleCaputo_contractionSigma_lt_one (exampleChi_mono hμ hsc)
      (by rw [exampleChi_at_zero hμ]; exact zero_lt_one),
    hint.1, hint.2, example_general_bvpUlamHyersRassias hsc (by norm_num) (by norm_num) zero_le_one
      le_rfl hΛ exampleCaputo_contractionSigma_lt_one⟩

/-! ### 5. Erratum 4 Counterexamples and Non-Vacuity Witness -/

/-- **Erratum 4, Part (a) (`main.tex:896–914, 936–951`)**: disproof of the paper's inequality
`\eqref{5.11}` at $K^* = 1/9$ for $\chi(t) = E_{3/2}(\frac{1}{9} t^{3/2})$ at $t = 1$. Since
$\Gamma(5/2) = \frac{3}{4}\sqrt{\pi} < \frac{3}{2}$, $E_{3/2}(1/9) > 29/27 > 81/80$, whereas
$\mathcal{I}_{0+}^{3/2}\chi(1) = 9(E_{3/2}(1/9) - 1)$. -/
theorem exampleChi_counterexample_one_ninth :
    ¬ (psiRiemannLiouvilleIntegral (3 / 2) 0 id (exampleChi (3 / 2) id) 1 ≤
      (1 / 9 : ℝ) * exampleChi (3 / 2) id 1) := by
  have heq := (exampleChi_integral_eq (by norm_num : (0 : ℝ) < 3 / 2) (isPsiScaleOn_id zero_lt_one)
    ⟨zero_le_one, le_rfl⟩).1
  have hsum := Real.hasSum_mittagLeffler (by norm_num : (0 : ℝ) < 3 / 2) 1 (1 / 9)
  have hpart := sum_le_hasSum (Finset.range 2) (fun n _ ↦ div_nonneg (pow_nonneg (by norm_num) n)
    (Real.Gamma_pos_of_pos (by positivity)).le) hsum
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero,
    mul_zero, pow_zero, Real.Gamma_one, div_one, Nat.cast_one, mul_one, pow_one,
    ← Real.mittagLefflerOne_def] at hpart
  have hG52 : Real.Gamma (3 / 2 + 1) < 3 / 2 := by
    rw [Real.Gamma_add_one (by norm_num), show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    have hsqrt : √Real.pi < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_four])
    linarith
  have hG52_pos : 0 < Real.Gamma (3 / 2 + 1) := Real.Gamma_pos_of_pos (by norm_num)
  have hterm1 : (2 / 27 : ℝ) < (1 / 9 : ℝ) / Real.Gamma (3 / 2 + 1) := by
    rw [show (2 / 27 : ℝ) = (1 / 9 : ℝ) / (3 / 2) by norm_num]
    exact div_lt_div_of_pos_left (by norm_num) hG52_pos hG52
  have hchi_eq : exampleChi (3 / 2) id 1 = Real.mittagLefflerOne (3 / 2) (1 / 9) := by
    simp [exampleChi_apply]
  intro hle
  rw [heq, hchi_eq] at hle
  linarith

/-- **Erratum 4, Part (b) (`main.tex:884–894, 927–936`)**: unconstrained approximate solutions
$z \in C([0, 1]; \mathbb{R})$ of the implicit FDE inequality (without boundary conditions $z(0) = 0$
and $z(1) = \text{nonlocal}(z)$) need not stay within $C \cdot \varepsilon$ of the unique BVP
solution $y$, for **any** constant $C \in \mathbb{R}$. -/
theorem exampleCaputo_unconstrained_bvp_ulam_counterexample (C : ℝ) {y : ℝ → ℝ}
    (hy : IsImplicitNonlocalBVPSolution (3 / 2) 1 0 1 id exampleLam exampleDelta exampleTau
      exampleRhs y) :
    ∃ z : ℝ → ℝ, ContDiff ℝ 2 z ∧ MemHilferDomain (3 / 2) 1 0 1 id z ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, |psiHilferDerivOrder 2 (3 / 2) 1 0 id z t -
        exampleRhs t (z t) (psiHilferDerivOrder 2 (3 / 2) 1 0 id z t)| ≤ 1) ∧
      ¬ psiWeightedContinuousNorm (2 - hilferXi (3 / 2) 1) 0 1 id (z - y) ≤ C * 1 := by
  have hsc := isPsiScaleOn_id zero_lt_one
  have h2ξ : 2 - hilferXi (3 / 2) 1 = 0 := by rw [hilferXi_one_right, sub_self]
  have hy_mem : MemPsiWeightedContinuousOn (2 - hilferXi (3 / 2) 1) 0 1 id y :=
    ((memHilferDomain_def _ _ _ _ _ y).mp
      ((isImplicitFDESolution_def _ _ _ _ _ _ y).mp
        ((isImplicitNonlocalBVPSolution_def _ _ _ _ _ _ _ _ _ y).mp hy).1).1).1
  have hy1_le : |y 1| ≤ psiWeightedContinuousNorm 0 0 1 id y := by
    have h := norm_rpow_smul_le_psiWeightedContinuousNorm hsc (h2ξ ▸ hy_mem) ⟨zero_lt_one, le_rfl⟩
    simpa [Real.rpow_zero, one_smul, Real.norm_eq_abs] using h
  let c : ℝ := max 0 (psiWeightedContinuousNorm 0 0 1 id y) + |C| + 1
  let z : ℝ → ℝ := fun _ ↦ c
  have hz_cd : ContDiff ℝ 2 z := contDiff_const
  have hz_mem : MemPsiWeightedContinuousOn (2 - hilferXi (3 / 2) 1) 0 1 id z :=
    MemPsiWeightedContinuousOn.of_continuousOn (by rw [h2ξ]) hsc continuousOn_const
  have hz_dom : MemHilferDomain (3 / 2) 1 0 1 id z := by
    have hz_u : unitalPsiRiemannLiouvilleIntegral (2 - hilferXi (3 / 2) 1) 0 id z = z := by
      ext t; rw [h2ξ, unitalPsiRiemannLiouvilleIntegral_zero_order]
    refine (memHilferDomain_def _ _ _ _ _ _).mpr ⟨hz_mem,
      fun _ _ ↦ by rw [hz_u]; exact differentiableAt_const c,
      fun _ _ ↦ by rw [hz_u, psiDeriv_id, deriv_const']; exact differentiableAt_const 0,
      ⟨c, by rw [hz_u]; exact tendsto_const_nhds⟩,
      ⟨0, by rw [hz_u, psiDeriv_id, deriv_const']; exact tendsto_const_nhds⟩,
      0, zero_lt_one, 0, MemPsiWeightedContinuousOn.zero_fun 0 0 1 id,
      fun _ _ ↦ by rw [hz_u, iteratedPsiDeriv_two, psiDeriv_id, psiDeriv_id, deriv_const',
        deriv_const']; rfl⟩
  have hz_deriv : ∀ t : ℝ, psiHilferDerivOrder 2 (3 / 2) 1 0 id z t = 0 := fun t ↦ by
    have h0 : unitalPsiRiemannLiouvilleIntegral ((1 - 1) * (((2 : ℕ) : ℝ) - 3 / 2)) 0 id z = z := by
      ext s; rw [sub_self, zero_mul, unitalPsiRiemannLiouvilleIntegral_zero_order]
    rw [psiHilferDerivOrder_def, h0, iteratedPsiDeriv_id,
      show iteratedDeriv 2 z = (0 : ℝ → ℝ) from funext fun _ ↦ by simp [z, iteratedDeriv_const],
      show 1 * (((2 : ℕ) : ℝ) - 3 / 2) = 1 / 2 by norm_num,
      unitalPsiRiemannLiouvilleIntegral_of_pos (by norm_num),
      psiRiemannLiouvilleIntegral_zero]
  have hz_res : ∀ t ∈ Ioo (0 : ℝ) 1, |psiHilferDerivOrder 2 (3 / 2) 1 0 id z t -
      exampleRhs t (z t) (psiHilferDerivOrder 2 (3 / 2) 1 0 id z t)| ≤ 1 := fun t ht ↦ by
    rw [hz_deriv t, exampleRhs_apply, add_zero, zero_sub, abs_neg, abs_mul, abs_div,
      abs_of_pos (by positivity : 0 < 10 * Real.exp (t + 1))]
    have hc_bd : |Real.cos t| / (10 * Real.exp (t + 1)) ≤ exampleLipConst := by
      rw [exampleLipConst_def, ← one_div]
      refine div_le_div₀ zero_le_one (Real.abs_cos_le_one t) (by positivity) ?_
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht.1])) (by norm_num)
    exact (mul_le_mul hc_bd (Real.abs_sin_le_one c) (abs_nonneg _) exampleLipConst_pos.le).trans
      (by linarith [exampleLipConst_lt_one])
  refine ⟨z, hz_cd, hz_dom, hz_res, fun hnorm ↦ ?_⟩
  rw [h2ξ] at hnorm
  have h1 := norm_rpow_smul_le_psiWeightedContinuousNorm hsc ((h2ξ ▸ hz_mem).sub (h2ξ ▸ hy_mem))
    ⟨zero_lt_one, le_rfl⟩
  rw [Real.rpow_zero, one_smul, Real.norm_eq_abs] at h1
  change |z 1 - y 1| ≤ psiWeightedContinuousNorm 0 0 1 id (z - y) at h1
  have htri := abs_sub_le (z 1) (y 1) 0
  simp only [sub_zero] at htri
  have hz1_nn : 0 ≤ z 1 := by dsimp only [z, c]; positivity
  rw [abs_of_nonneg hz1_nn] at htri
  have hCc := le_abs_self C
  have hmax := le_max_right (0 : ℝ) (psiWeightedContinuousNorm 0 0 1 id y)
  dsimp only [z, c] at htri
  linarith

/-- Nonzero-forcing variant $f_{\mathrm{nz}}(t, u, v) = \frac{\cos t}{10 e^{t+1}}(\sin u + v + 1)$
satisfying the exact same $(H1)$ bounds and contraction constants on $[0, 1]$, ensuring the unique
Caputo nonlocal BVP solution is non-trivial ($y \not\equiv 0$). -/
noncomputable def exampleRhsNonzero (t u v : ℝ) : ℝ :=
  (Real.cos t / (10 * Real.exp (t + 1))) * (Real.sin u + v + 1)

@[simp] theorem exampleRhsNonzero_apply (t u v : ℝ) :
    exampleRhsNonzero t u v =
      (Real.cos t / (10 * Real.exp (t + 1))) * (Real.sin u + v + 1) := by rfl

theorem mapsWeightedSpace_exampleRhsNonzero {μ ν : ℝ} {φ : ℝ → ℝ} (hφ : IsPsiScaleOn 0 1 φ)
    (hμ_hi : μ ≤ 2) (hν₁ : ν ≤ 1) :
    MapsWeightedSpace (2 - hilferXi μ ν) 0 1 φ exampleRhsNonzero := by
  have heq : exampleRhsNonzero = fun t u v ↦
      (Real.cos t / (10 * Real.exp (t + 1))) * ((Real.sin u + 1) + v) := by
    ext t u v; rw [exampleRhsNonzero_apply]; ring
  rw [heq]
  exact mapsWeightedSpace_sin_add_forcing (two_sub_hilferXi_nonneg hμ_hi hν₁) hφ
    continuous_cos_div_exp (Real.continuous_sin.add continuous_const)
    ⟨2, fun u ↦ (abs_add_le _ _).trans (by linarith [Real.abs_sin_le_one u, abs_one (α := ℝ)])⟩

theorem isImplicitLipschitzOn_exampleRhsNonzero :
    IsImplicitLipschitzOn 0 1 exampleLipConst exampleLipConst exampleRhsNonzero := by
  have heq : exampleRhsNonzero = fun t u v ↦
      (Real.cos t / (10 * Real.exp (t + 1))) * ((Real.sin u + 1) + v) := by
    ext t u v; rw [exampleRhsNonzero_apply]; ring
  rw [heq]
  exact isImplicitLipschitzOn_cos_exp_forcing fun u₁ u₂ ↦ by
    simpa [add_sub_add_right_eq_sub] using Real.abs_sin_sub_sin_le u₁ u₂

/-- Continuous differentiability of `exampleRhsNonzero` on $[0, 1] \times \mathbb{R}^2$. -/
theorem contDiffOn_exampleRhsNonzero :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ exampleRhsNonzero p.1 p.2.1 p.2.2) (Icc 0 1 ×ˢ univ) :=
  ((Real.contDiff_cos.comp contDiff_fst).div
    (contDiff_const.mul (contDiff_fst.add contDiff_const).exp)
    (fun p ↦ (by positivity : 0 < 10 * Real.exp (p.1 + 1)).ne')).mul
    (((Real.contDiff_sin.comp (contDiff_fst.comp contDiff_snd)).add
      (contDiff_snd.comp contDiff_snd)).add contDiff_const) |>.contDiffOn

/-- **Joint non-vacuity witness**: for `exampleRhsNonzero` in the Caputo specialization
($\mu = 3/2, \nu = 1, \varphi = \mathrm{id}$), all standing BVP, $(H1)$, $\Lambda > 0$, and
$\sigma < 1$ hypotheses hold jointly, yielding a unique classical solution $y$ that is strictly
nonzero on $[0, 1]$, together with classical matched-boundary BVP Ulam–Hyers stability. -/
theorem exampleCaputo_nonzero_forcing_nontrivial :
    ∃ y : ℝ → ℝ,
      IsImplicitNonlocalBVPSolution (3 / 2) 1 0 1 id exampleLam exampleDelta exampleTau
        exampleRhsNonzero y ∧
        ¬ EqOn y 0 (Icc 0 1) ∧
        (∀ z : ℝ → ℝ,
          IsImplicitNonlocalBVPSolution (3 / 2) 1 0 1 id exampleLam exampleDelta exampleTau
            exampleRhsNonzero z → EqOn z y (Icc 0 1)) ∧
        IsBVPUlamHyersStableClassical (3 / 2) 1 0 1 id exampleLam exampleDelta exampleTau
          exampleRhsNonzero := by
  have hsc := isPsiScaleOn_id zero_lt_one
  have hΛ : 0 < nonlocalLambda (3 / 2) 1 0 1 id exampleLam exampleDelta exampleTau :=
    (by norm_num : (0 : ℝ) < 2 / 5).trans two_fifths_lt_exampleCaputo_nonlocalLambda
  have hσ := exampleCaputo_contractionSigma_lt_one
  rw [← contractionSigmaAbs_eq_contractionSigma_of_pos (3 / 2) 1 0 1 _ _ id hΛ
    exampleLam_nonneg] at hσ
  have hMap := mapsWeightedSpace_exampleRhsNonzero (μ := 3 / 2) (ν := 1) hsc (by norm_num) le_rfl
  have hLip := isImplicitLipschitzOn_exampleRhsNonzero
  obtain ⟨y, hy_int, hy_uniq⟩ := existsUnique_isImplicitIntegralBVPSolution_on_Icc zero_lt_one hsc
    (by norm_num) (by norm_num) zero_le_one exampleDelta_pos exampleTau_mem hΛ.ne'
    exampleLipConst_pos.le exampleLipConst_pos.le exampleLipConst_lt_one hMap hLip hσ
  have hf_eq : exampleRhsNonzero = fun t u v ↦
      (Real.cos t / (10 * Real.exp (t + 1))) * ((Real.sin u + 1) + v) := by
    funext t u v; rw [exampleRhsNonzero_apply]; ring
  rw [hf_eq] at hy_int
  have hy_cl : IsImplicitNonlocalBVPSolution (3 / 2) 1 0 1 id exampleLam exampleDelta exampleTau
      exampleRhsNonzero y := by
    rw [hf_eq]
    exact classical_uplift_exampleCaputo (Real.contDiff_sin.add contDiff_const) hy_int
  have hy_nz : ¬ EqOn y 0 (Icc 0 1) := by
    intro h0
    have hode := ((isImplicitFDESolution_def _ _ _ _ _ _ y).mp
      ((isImplicitNonlocalBVPSolution_def _ _ _ _ _ _ _ _ _ y).mp hy_cl).1).2
      (1 / 2) ⟨by norm_num, by norm_num⟩
    have hD0 : psiHilferDerivOrder 2 (3 / 2) 1 0 id y (1 / 2) = 0 := by
      rw [psiHilferDerivOrder_congr_on_Ioo (g := (0 : ℝ → ℝ)) ⟨by norm_num, by norm_num⟩
        fun t ht ↦ h0 (Ioo_subset_Icc_self ht), psiHilferDerivOrder_zero]
    have hy_half : y (1 / 2) = 0 := h0 ⟨by norm_num, by norm_num⟩
    rw [hD0, hy_half, exampleRhsNonzero_apply, Real.sin_zero, zero_add, zero_add, mul_one] at hode
    have hcos_pos : 0 < Real.cos (1 / 2) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
    have hrhs_pos : 0 < Real.cos (1 / 2) / (10 * Real.exp (1 / 2 + 1)) := by positivity
    linarith
  refine ⟨y, hy_cl, hy_nz, fun z hz ↦ hy_uniq z
    (isImplicitIntegralBVPSolution_of_isImplicitNonlocalBVPSolution zero_lt_one hsc
      (by norm_num) (by norm_num) zero_le_one le_rfl exampleDelta_pos exampleTau_mem hΛ.ne'
      hMap exampleLipConst_pos.le exampleLipConst_lt_one hLip hz),
    isBVPUlamHyersStableClassical_caputo_of_contDiffOn zero_lt_one hsc (by norm_num) (by norm_num)
      exampleDelta_pos exampleTau_mem hΛ.ne' exampleLipConst_pos.le exampleLipConst_pos.le
      exampleLipConst_lt_one hMap hLip contDiffOn_exampleRhsNonzero hσ⟩

end Papers.arxiv_2001_08479
