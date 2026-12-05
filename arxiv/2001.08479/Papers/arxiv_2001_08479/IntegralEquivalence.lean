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
public import PaperLib.Analysis.FixedPoint.KrasnoselskiiSum
public import PaperLib.Analysis.IntegralEquation.Volterra.PsiFractionalGronwall

import PaperLib.Analysis.SpecialFunctions.HilferFractional.PsiHilferComposition
import PaperLib.Analysis.SpecialFunctions.HilferFractional.PsiHilferInversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Fractional Calculus Preliminaries and Integral Equivalence for Nonlocal Hilfer BVPs

Formalizes Sections 2 and 3 of `arXiv:2001.08479v1` (Ashwini D. Mali and Kishor D. Kucche,
*Nonlocal Boundary Value Problem for Generalized Hilfer Implicit Fractional Differential
Equations*, Mathematical Methods in the Applied Sciences, 2020) on canonical `PaperLib`
fractional calculus carriers under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2001_08479.psiRiemannLiouvilleIntegral_semigroup`,
  `Papers.arxiv_2001_08479.psiRiemannLiouvilleIntegral_rpow`,
  `Papers.arxiv_2001_08479.psiRiemannLiouvilleIntegral_rpow_Icc`,
  `Papers.arxiv_2001_08479.psiHilferDerivOrder_two_kernel_eq_zero`,
  `Papers.arxiv_2001_08479.psiRiemannLiouvilleIntegral_bounded_weighted`,
  `Papers.arxiv_2001_08479.psiRiemannLiouvilleIntegral_bounded_zero_weight`,
  `Papers.arxiv_2001_08479.continuousOn_Icc_psiRiemannLiouvilleIntegral_of_mem_hilferWeight`.
- `Papers.arxiv_2001_08479.psiRiemannLiouvilleIntegral_psiHilferDerivOrder_of_memHilferDomain`,
  `Papers.arxiv_2001_08479.psiRiemannLiouvilleIntegral_psiHilferDerivOrder_preimage`,
  `Papers.arxiv_2001_08479.psiRiemannLiouvilleIntegral_psiHilfer_caputo_of_contDiffOn`,
  `Papers.arxiv_2001_08479.psiHilferDerivOrder_psiRiemannLiouvilleIntegral_contDiffOn`,
  `Papers.arxiv_2001_08479.memHilferDomain_psiHilferDerivOrder_psiRiemannLiouvilleIntegral`,
  `Papers.arxiv_2001_08479.isHilferRhsRegular_of_contDiffOn_one`,
  `Papers.arxiv_2001_08479.lemma2_3_part1_counterexample_contDiffOn`.
- `Papers.arxiv_2001_08479.psi_fractional_gronwall_series_bound`,
  `Papers.arxiv_2001_08479.psi_fractional_gronwall_mittagLeffler_bound`,
  `Papers.arxiv_2001_08479.krasnoselskii_fixedPoint_psiWeighted`.
- `Papers.arxiv_2001_08479.MemHilferDomain.congr_Ioc`,
  `Papers.arxiv_2001_08479.MemHilferDomain.add_and_psiHilferDerivOrder_eq`,
  `Papers.arxiv_2001_08479.IsLinearNonlocalBVPSolution.congr_Icc`,
  `Papers.arxiv_2001_08479.continuousOn_linearIntegralSolution`,
  `Papers.arxiv_2001_08479.eqOn_linearIntegralSolution_of_isLinearNonlocalBVPSolution`,
  `Papers.arxiv_2001_08479.isLinearNonlocalBVPSolution_linearIntegralSolution`,
  `Papers.arxiv_2001_08479.isLinearNonlocalBVPSolution_iff`,
  `Papers.arxiv_2001_08479.isLinearNonlocalBVPSolution_zero_type_iff`,
  `Papers.arxiv_2001_08479.isLinearNonlocalBVPSolution_of_contDiffOn_iff`,
  `Papers.arxiv_2001_08479.thm3_1_counterexample_continuousOn_Ioc`,
  `Papers.arxiv_2001_08479.thm3_1_counterexample_regularity`.
- `Papers.arxiv_2001_08479.isImplicitIntegralBVPSolution_of_isImplicitNonlocalBVPSolution`,
  `Papers.arxiv_2001_08479.isImplicitIntegralBVPSolution_of_continuousOn`,
  `Papers.arxiv_2001_08479.isImplicitNonlocalBVPSolution_of_integral_witness`,
  `Papers.arxiv_2001_08479.isImplicitNonlocalBVPSolution_of_isImplicitIntegralBVPSolution`,
  `Papers.arxiv_2001_08479.isImplicitNonlocalBVPSolution_iff_of_implicitSlope_regular`,
  `Papers.arxiv_2001_08479.isImplicitNonlocalBVPSolution_zero_type_iff`,
  `Papers.arxiv_2001_08479.sqrtShiftRhs`,
  `Papers.arxiv_2001_08479.not_exists_isImplicitFDESolution_sqrtShiftRhs`,
  `Papers.arxiv_2001_08479.thm3_2_counterexample_classical`.

## Source correspondence

- `main.tex` (`arXiv:2001.08479v1`):
  `\label{lema2}` (`135–149`), `\label{lema1}` (`151–153`), `\label{teo1}` (`156–167`),
  `\label{lema4}` (`170–196`), `\label{Krasnoselskii}` (`198–208`), `\label{thm3.1}` (`215–360`),
  `\label{thm3.2}` (`362–387`).

## Formalization Notes

- `\label{teo1}`(1) (`main.tex:157–161`): $h \in C^n([a, b])$ alone does not make
  $\delta_\varphi^j \mathcal{I}_{a^+}^{(1-\nu)(n-\mu);\varphi} h$ converge at $a^+$ for
  $\nu < 1$ (`lemma2_3_part1_counterexample_contDiffOn`).
- `\label{thm3.1}` (`main.tex:216`): unweighted continuity $h \in C((a, b]; \mathbb{R})$ does not
  guarantee fractional integrability (`thm3_1_counterexample_continuousOn_Ioc`), and for
  $\nu > 0$ even $h \in C([a, b]; \mathbb{R})$ need not satisfy `IsHilferRhsRegular`
  (`thm3_1_counterexample_regularity`).
- `\label{thm3.2}` (`main.tex:363`): even continuous $(H1)$-Lipschitz right-hand sides on
  $[a, b] \times \mathbb{R}^2$ can fail to admit any classical solution for $\nu = 1$
  (`thm3_2_counterexample_classical`).
-/

public section

namespace Papers.arxiv_2001_08479

open Filter Function MeasureTheory PsiHilfer Set
open scoped Topology Interval

private lemma tendsto_nhdsGT_of_continuousOn_Icc {a b : ℝ} {F : ℝ → ℝ}
    (hab : a < b) (hF : ContinuousOn F (Icc a b)) : Tendsto F (𝓝[>] a) (𝓝 (F a)) :=
  (hF.continuousWithinAt (left_mem_Icc.mpr hab.le)).mono_left
    (nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hab) Ioc_subset_Icc_self))

private lemma mem_Ioo_psi {a b t : ℝ} {φ : ℝ → ℝ}
    (hφ : IsPsiScaleOn a b φ) (ht : t ∈ Ioo a b) : φ t ∈ Ioo (φ a) (φ b) :=
  have hab := (ht.1.trans ht.2).le
  ⟨hφ.strictMonoOn hab (left_mem_Icc.mpr hab) (Ioo_subset_Icc_self ht) ht.1,
    hφ.strictMonoOn hab (Ioo_subset_Icc_self ht) (right_mem_Icc.mpr hab) ht.2⟩

/-! ### 1. Fractional Calculus Preliminaries (Section 2) -/

/-- Semigroup composition law $\mathcal{I}_{a^+}^{\mu;\varphi}(\mathcal{I}_{a^+}^{\chi;\varphi} h)
= \mathcal{I}_{a^+}^{\mu + \chi;\varphi} h$ on $[a, b]$ for $h \in C_{\gamma;\varphi}([a, b];
\mathbb{R})$ ($\gamma < 1$). -/
theorem psiRiemannLiouvilleIntegral_semigroup {μ χ γ a b t : ℝ} {φ h : ℝ → ℝ}
    (hμ : 0 < μ) (hχ : 0 < χ) (hγ : γ < 1) (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hh : MemPsiWeightedContinuousOn γ a b φ h) (ht : t ∈ Icc a b) :
    psiRiemannLiouvilleIntegral μ a φ (psiRiemannLiouvilleIntegral χ a φ h) t =
      psiRiemannLiouvilleIntegral (μ + χ) a φ h t :=
  psiRiemannLiouvilleIntegral_comp_of_memPsiWeightedContinuousOn hμ hχ hγ hab hφ hh ht

/-- Euler Beta power rule
$\mathcal{I}_{a^+}^{\mu;\varphi}((\varphi(\cdot) - \varphi(a))^{\delta-1})(t) =
\frac{\Gamma(\delta)}{\Gamma(\mu + \delta)} (\varphi(t) - \varphi(a))^{\mu + \delta - 1}$
on $(a, b]$. -/
theorem psiRiemannLiouvilleIntegral_rpow {μ δ a b t : ℝ} {φ : ℝ → ℝ}
    (hμ : 0 < μ) (hδ : 0 < δ) (hab : a < b) (hφ : IsPsiScaleOn a b φ) (ht : t ∈ Ioc a b) :
    psiRiemannLiouvilleIntegral μ a φ (fun s ↦ (φ s - φ a) ^ (δ - 1)) t =
      Real.Gamma δ / Real.Gamma (μ + δ) * (φ t - φ a) ^ (μ + δ - 1) :=
  psiRiemannLiouvilleIntegral_sub_rpow hμ hδ hab hφ ht

/-- Closed-interval Euler Beta power rule on $[a, b]$ when $\mu + \delta - 1 > 0$. -/
theorem psiRiemannLiouvilleIntegral_rpow_Icc {μ δ a b t : ℝ} {φ : ℝ → ℝ}
    (hμ : 0 < μ) (hδ : 0 < δ) (hsum : 0 < μ + δ - 1) (hab : a < b)
    (hφ : IsPsiScaleOn a b φ) (ht : t ∈ Icc a b) :
    psiRiemannLiouvilleIntegral μ a φ (fun s ↦ (φ s - φ a) ^ (δ - 1)) t =
      Real.Gamma δ / Real.Gamma (μ + δ) * (φ t - φ a) ^ (μ + δ - 1) := by
  rcases ht.1.eq_or_lt with rfl | hta
  · rw [psiRiemannLiouvilleIntegral_same, sub_self, Real.zero_rpow hsum.ne', mul_zero]
  · exact psiRiemannLiouvilleIntegral_sub_rpow hμ hδ hab hφ ⟨hta, ht.2⟩

/-- Annihilation of the leading singular kernel $s \mapsto (\varphi(s) - \varphi(a))^{\xi - 1}$ on
$(a, b)$ under `psiHilferDerivOrder 2 μ ν a φ` for $1 < \mu < 2$ and $0 \le \nu \le 1$. -/
theorem psiHilferDerivOrder_two_kernel_eq_zero {μ ν a b t : ℝ} {φ : ℝ → ℝ}
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hab : a < b) (hφ : IsPsiScaleOn a b φ) (ht : t ∈ Ioo a b) :
    psiHilferDerivOrder 2 μ ν a φ (fun s ↦ (φ s - φ a) ^ (hilferXi μ ν - 1)) t = 0 := by
  rw [hilferXi_eq_hilferParamOrder]
  simpa using psiHilferDerivOrder_sub_rpow_eq_zero (n := 2) (by omega)
    (by norm_num; exact hμ_lo) (by norm_num; exact hμ_hi) hν₀ hν₁ hab hφ (1 : ℝ) ht

/-- Boundedness of $\mathcal{I}_{a^+}^{\mu;\varphi}$ on $C_{\alpha;\varphi}([a, b]; \mathbb{R})$
for $\mu > 0$ and $\alpha < 1$, with explicit Euler Beta norm bound. -/
theorem psiRiemannLiouvilleIntegral_bounded_weighted {μ α a b : ℝ} {φ h : ℝ → ℝ}
    (hμ : 0 < μ) (hα : α < 1) (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hh : MemPsiWeightedContinuousOn α a b φ h) :
    MemPsiWeightedContinuousOn α a b φ (psiRiemannLiouvilleIntegral μ a φ h) ∧
      psiWeightedContinuousNorm α a b φ (psiRiemannLiouvilleIntegral μ a φ h) ≤
        Real.Gamma (1 - α) / Real.Gamma (1 - α + μ) * (φ b - φ a) ^ μ *
          psiWeightedContinuousNorm α a b φ h :=
  ⟨memPsiWeightedContinuousOn_psiRiemannLiouvilleIntegral hμ hα hab hφ hh,
    psiWeightedContinuousNorm_psiRiemannLiouvilleIntegral_le hμ hα hab hφ hh⟩

/-- Boundedness of $\mathcal{I}_{a^+}^{\mu;\varphi}$ from $C_{\alpha;\varphi}([a, b]; \mathbb{R})$
into $C_{0;\varphi}([a, b]; \mathbb{R})$ when $0 < \mu$, $\alpha < 1$, and $\alpha \le \mu$. -/
theorem psiRiemannLiouvilleIntegral_bounded_zero_weight {μ α a b : ℝ} {φ h : ℝ → ℝ}
    (hμ : 0 < μ) (hα : α < 1) (hαμ : α ≤ μ) (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hh : MemPsiWeightedContinuousOn α a b φ h) :
    MemPsiWeightedContinuousOn 0 a b φ (psiRiemannLiouvilleIntegral μ a φ h) ∧
      psiWeightedContinuousNorm 0 a b φ (psiRiemannLiouvilleIntegral μ a φ h) ≤
        Real.Gamma (1 - α) / Real.Gamma (1 - α + μ) * (φ b - φ a) ^ (μ - α) *
          psiWeightedContinuousNorm α a b φ h :=
  ⟨memPsiWeightedContinuousOn_zero_psiRiemannLiouvilleIntegral hμ hα hαμ hab hφ hh,
    psiWeightedContinuousNorm_zero_psiRiemannLiouvilleIntegral_le hμ hα hαμ hab hφ hh⟩

/-- Continuity on $[a, b]$ and uniform norm bound of $\mathcal{I}_{a^+}^{\mu;\varphi} h$ for
$h \in C_{2 - \xi;\varphi}([a, b]; \mathbb{R})$ when $1 < \mu \le 2$ and $0 \le \nu$. -/
theorem continuousOn_Icc_psiRiemannLiouvilleIntegral_of_mem_hilferWeight {μ ν a b : ℝ}
    {φ h : ℝ → ℝ} (hμ_lo : 1 < μ) (hμ_hi : μ ≤ 2) (hν₀ : 0 ≤ ν)
    (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hh : MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ h) :
    ContinuousOn (psiRiemannLiouvilleIntegral μ a φ h) (Icc a b) ∧
      psiWeightedContinuousNorm 0 a b φ (psiRiemannLiouvilleIntegral μ a φ h) ≤
        Real.Gamma (hilferXi μ ν - 1) / Real.Gamma (hilferXi μ ν - 1 + μ) *
          (φ b - φ a) ^ (μ - (2 - hilferXi μ ν)) *
          psiWeightedContinuousNorm (2 - hilferXi μ ν) a b φ h := by
  have hμ_pos := zero_lt_one.trans hμ_lo
  have h2ξ_lt1 := two_sub_hilferXi_lt_one hμ_lo hμ_hi hν₀
  have h2ξ_ltμ := two_sub_hilferXi_lt_mu hμ_lo hμ_hi hν₀
  refine ⟨continuousOn_Icc_psiRiemannLiouvilleIntegral_of_lt hμ_pos h2ξ_lt1 h2ξ_ltμ hab hφ hh, ?_⟩
  have hn := psiWeightedContinuousNorm_zero_psiRiemannLiouvilleIntegral_le
    hμ_pos h2ξ_lt1 h2ξ_ltμ.le hab hφ hh
  rwa [show 1 - (2 - hilferXi μ ν) = hilferXi μ ν - 1 by ring] at hn

/-- Second-order $\varphi$-Hilfer Fractional Fundamental Theorem of Calculus on `MemHilferDomain`
for $t \in (a, b]$. -/
theorem psiRiemannLiouvilleIntegral_psiHilferDerivOrder_of_memHilferDomain
    {μ ν a b t c₀ c₁ : ℝ} {φ h : ℝ → ℝ}
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hh : MemHilferDomain μ ν a b φ h)
    (hc₀ : Tendsto (unitalPsiRiemannLiouvilleIntegral (2 - hilferXi μ ν) a φ h) (𝓝[>] a) (𝓝 c₀))
    (hc₁ : Tendsto (psiDeriv φ (unitalPsiRiemannLiouvilleIntegral (2 - hilferXi μ ν) a φ h))
      (𝓝[>] a) (𝓝 c₁))
    (ht : t ∈ Ioc a b) :
    psiRiemannLiouvilleIntegral μ a φ (psiHilferDerivOrder 2 μ ν a φ h) t =
      h t - c₁ * ((φ t - φ a) ^ (hilferXi μ ν - 1) / Real.Gamma (hilferXi μ ν)) -
        c₀ * ((φ t - φ a) ^ (hilferXi μ ν - 2) / Real.Gamma (hilferXi μ ν - 1)) := by
  obtain ⟨hh_mem, hdiff₀, hdiff₁, -, -, γ, hγ, d, hd_mem, hd_eq⟩ :=
    (memHilferDomain_def μ ν a b φ h).mp hh
  have hη := two_sub_hilferXi_lt_one hμ_lo hμ_hi.le hν₀
  rw [hilferXi_eq_hilferParamOrder] at hh_mem hdiff₀ hdiff₁ hc₀ hc₁ hd_eq hη ⊢
  rw [psiRiemannLiouvilleIntegral_psiHilferDerivOrder_two
    hμ_lo hμ_hi hν₀ hν₁ hab hφ hγ hη hh_mem hdiff₀ hdiff₁ hc₀ hc₁ hd_mem hd_eq ht,
    smul_eq_mul, smul_eq_mul]
  ring

/-- General-$n$ smooth-preimage $\varphi$-Hilfer Fractional Fundamental Theorem of Calculus on
$(a, b]$ when $\widetilde{\mathcal{I}}_{a^+}^{n - \xi_n;\varphi} h \circ \varphi_{[a,b]}^{-1} \in
C^n([\varphi(a), \varphi(b)]; \mathbb{R})$. -/
theorem psiRiemannLiouvilleIntegral_psiHilferDerivOrder_preimage
    {n : ℕ} {μ ν η a b t : ℝ} {φ h : ℝ → ℝ}
    (hn : 1 ≤ n) (hμ_lo : (n : ℝ) - 1 < μ) (hμ_hi : μ < (n : ℝ))
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hη : η < 1) (hh : MemPsiWeightedContinuousOn η a b φ h)
    (hu_cd : ContDiffOn ℝ n
      (unitalPsiRiemannLiouvilleIntegral ((n : ℝ) - hilferParamOrder n μ ν) a φ h ∘
        psiInvOn a b φ) (Icc (φ a) (φ b)))
    (ht : t ∈ Ioc a b) :
    psiRiemannLiouvilleIntegral μ a φ (psiHilferDerivOrder n μ ν a φ h) t =
      h t - ∑ k ∈ Finset.Icc 1 n,
        (φ t - φ a) ^ (hilferParamOrder n μ ν - (k : ℝ)) /
          Real.Gamma (hilferParamOrder n μ ν - (k : ℝ) + 1) *
        iteratedDerivWithin (n - k)
          (unitalPsiRiemannLiouvilleIntegral ((n : ℝ) - hilferParamOrder n μ ν) a φ h ∘
            psiInvOn a b φ) (Icc (φ a) (φ b)) (φ a) := by
  simpa only [smul_eq_mul] using psiRiemannLiouvilleIntegral_psiHilferDerivOrder_of_contDiffOn
    hn hμ_lo hμ_hi hν₀ hν₁ hab hφ hη hh hu_cd ht

/-- $\varphi$-Caputo ($\nu = 1$) Fractional Taylor expansion on $(a, b]$ when
$h \circ \varphi_{[a,b]}^{-1} \in C^n([\varphi(a), \varphi(b)]; \mathbb{R})$. -/
theorem psiRiemannLiouvilleIntegral_psiHilfer_caputo_of_contDiffOn
    {n : ℕ} {μ a b t : ℝ} {φ h : ℝ → ℝ}
    (hn : 1 ≤ n) (hμ_lo : (n : ℝ) - 1 < μ) (hμ_hi : μ < (n : ℝ))
    (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hh_cd : ContDiffOn ℝ n (h ∘ psiInvOn a b φ) (Icc (φ a) (φ b))) (ht : t ∈ Ioc a b) :
    psiRiemannLiouvilleIntegral μ a φ (psiHilferDerivOrder n μ 1 a φ h) t =
      h t - ∑ j ∈ Finset.range n,
        (φ t - φ a) ^ j / (j.factorial : ℝ) *
          iteratedDerivWithin j (h ∘ psiInvOn a b φ) (Icc (φ a) (φ b)) (φ a) := by
  simpa only [smul_eq_mul] using
    psiRiemannLiouvilleIntegral_psiHilferDerivOrder_one_right_of_contDiffOn
      hn hμ_lo hμ_hi hab hφ hh_cd ht

/-- Pointwise right-inverse identity
${}^H\mathcal{D}_{a^+}^{\mu,\nu;\varphi,n}(\mathcal{I}_{a^+}^{\mu;\varphi} h)(t) = h(t)$ on
$(a, b)$ for $h \in C^m([a, b]; \mathbb{R})$ ($m, n \ge 1$). -/
theorem psiHilferDerivOrder_psiRiemannLiouvilleIntegral_contDiffOn
    {n m : ℕ} {μ ν a b t : ℝ} {φ h : ℝ → ℝ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hμ_lo : (n : ℝ) - 1 < μ) (hμ_hi : μ < (n : ℝ))
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hh : ContDiffOn ℝ m h (Icc a b)) (ht : t ∈ Ioo a b) :
    psiHilferDerivOrder n μ ν a φ (psiRiemannLiouvilleIntegral μ a φ h) t = h t :=
  psiHilferDerivOrder_psiRiemannLiouvilleIntegral_of_contDiffOn_one
    hn hμ_lo hμ_hi hν₀ hν₁ hab hφ (hh.of_le (Nat.one_le_cast.mpr hm)) ht

/-- Second-order right-inverse and `MemHilferDomain` membership for
$\mathcal{I}_{a^+}^{\mu;\varphi} h$ when $h \in C_{2-\xi;\varphi}([a, b]; \mathbb{R})$ satisfies
`IsHilferRhsRegular μ ν a b φ h`. -/
theorem memHilferDomain_psiHilferDerivOrder_psiRiemannLiouvilleIntegral {μ ν a b : ℝ}
    {φ h : ℝ → ℝ} (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hh : MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ h)
    (hreg : IsHilferRhsRegular μ ν a b φ h) :
    MemHilferDomain μ ν a b φ (psiRiemannLiouvilleIntegral μ a φ h) ∧
      ∀ t ∈ Ioo a b,
        psiHilferDerivOrder 2 μ ν a φ (psiRiemannLiouvilleIntegral μ a φ h) t = h t := by
  have hγ := two_sub_hilferXi_lt_one hμ_lo hμ_hi.le hν₀
  obtain ⟨hinv, hlim₀, hlim₁, hdiff, ζ, hζ, d₂, hd₂_mem, hd₂_eq⟩ :=
    psiHilferDerivOrder_two_psiRiemannLiouvilleIntegral hμ_lo hμ_hi hν₀ hν₁ hγ hab hφ hh
      ((isHilferRhsRegular_def μ ν a b φ h).mp hreg)
  rw [← hilferXi_eq_hilferParamOrder] at hlim₀ hlim₁ hdiff hd₂_eq
  exact ⟨(memHilferDomain_def μ ν a b φ _).mpr
    ⟨memPsiWeightedContinuousOn_psiRiemannLiouvilleIntegral (zero_lt_one.trans hμ_lo) hγ hab hφ hh,
      fun t ht ↦ by simpa [iteratedPsiDeriv_zero] using hdiff 0 (by omega) t ht,
      fun t ht ↦ by simpa [iteratedPsiDeriv_one] using hdiff 1 (by omega) t ht,
      ⟨0, hlim₀⟩, ⟨0, hlim₁⟩, ζ, hζ, d₂, hd₂_mem, hd₂_eq⟩, hinv⟩

/-- Every $h \in C^1([a, b]; \mathbb{R})$ satisfies `IsHilferRhsRegular μ ν a b φ h` across all
$1 < \mu < 2$ and $0 \le \nu \le 1$. -/
theorem isHilferRhsRegular_of_contDiffOn_one {μ ν a b : ℝ} {φ h : ℝ → ℝ}
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hh : ContDiffOn ℝ 1 h (Icc a b)) :
    IsHilferRhsRegular μ ν a b φ h := by
  rw [isHilferRhsRegular_def]
  rcases hν₀.eq_or_lt with rfl | hν_pos
  · exact Or.inl rfl
  · right
    set α := 1 - ν * (2 - μ)
    have hα_pos : 0 < α := by dsimp only [α]; nlinarith
    have hα_lt : α < 1 := by dsimp only [α]; nlinarith [mul_pos hν_pos (sub_pos.mpr hμ_hi)]
    set A := φ a; set B := φ b; set ψ_inv := psiInvOn a b φ
    have hAB := hφ.strictMonoOn hab.le (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
    have hh_mem0 := MemPsiWeightedContinuousOn.of_continuousOn le_rfl hφ hh.continuousOn
    have hg_lim : Tendsto (psiRiemannLiouvilleIntegral α a φ h) (𝓝[>] a) (𝓝 0) := by
      simpa [psiRiemannLiouvilleIntegral_same] using tendsto_nhdsGT_of_continuousOn_Icc hab
        (continuousOn_Icc_psiRiemannLiouvilleIntegral_of_lt hα_pos zero_lt_one hα_pos hab hφ
          hh_mem0)
    let dh : ℝ → ℝ := fun t ↦ (derivWithin φ (Icc a b) t)⁻¹ * derivWithin h (Icc a b) t
    have hdh_cont : ContinuousOn dh (Icc a b) :=
      ((hφ.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).inv₀
        fun _ ht ↦ (hφ.derivWithin_pos ht).ne').mul
        (hh.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl)
    set F := h ∘ ψ_inv; set DF := dh ∘ ψ_inv
    have hF_cont : ContinuousOn F (Icc A B) := hh.continuousOn.comp
      (continuousOn_psiInvOn hab.le hφ) fun _ hw ↦ psiInvOn_mem_Icc hab.le hφ hw
    have hdh_mem := MemPsiWeightedContinuousOn.of_continuousOn le_rfl hφ hdh_cont
    have hDF_mem : MemWeightedContinuousOn 0 A B DF :=
      (memPsiWeightedContinuousOn_iff_comp_psiInvOn hab hφ).mp hdh_mem
    have hh_diff : ∀ t ∈ Ioo a b, DifferentiableAt ℝ h t := fun t ht ↦
      (hh.contDiffAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt one_ne_zero
    have hF_ftc : ∀ w ∈ Ioo A B, F w = h a + riemannLiouvilleIntegral 1 A DF w := fun w hw ↦ by
      have hFA : F A = h a := by
        dsimp only [F, Function.comp_apply, ψ_inv, A]
        rw [psiInvOn_apply_self hab.le hφ (left_mem_Icc.mpr hab.le)]
      have h1 := riemannLiouvilleIntegral_one_eq_sub_of_hasDeriv_on_Ioo_of_tendsto zero_lt_one
        (fun z hz ↦ (hh_diff (ψ_inv z) (psiInvOn_mem_Ioo hab hφ hz)).comp z
          (hasDerivAt_psiInvOn_on_Ioo hab hφ hz).differentiableAt)
        (hFA ▸ tendsto_nhdsGT_of_continuousOn_Icc hAB hF_cont) hDF_mem
        (fun z hz ↦ by
          have htz := psiInvOn_mem_Ioo hab hφ hz
          rw [deriv_comp_psiInvOn_eq_on_Ioo hab hφ hz (hh_diff _ htz), psiDeriv_def, smul_eq_mul,
            ← hφ.derivWithin_eq_deriv htz, ← derivWithin_of_mem_nhds (Icc_mem_nhds htz.1 htz.2)]
          rfl) hw
      linarith
    set H := riemannLiouvilleIntegral α A DF; set G := riemannLiouvilleIntegral α A F
    have hH_cont := continuousOn_Icc_riemannLiouvilleIntegral_of_lt hα_pos zero_lt_one hα_pos
      hDF_mem
    have hG_hasDeriv : ∀ w ∈ Ioo A B,
        HasDerivAt G (h a * ((w - A) ^ (α - 1) / Real.Gamma α) + H w) w := fun w hw ↦ by
      have hG_split : ∀ z ∈ Ioo A B,
          G z = h a * ((z - A) ^ α / Real.Gamma (α + 1)) + riemannLiouvilleIntegral 1 A H z :=
        fun z hz ↦ by
          have hz_cc := Ioo_subset_Icc_self hz
          rw [show G z = riemannLiouvilleIntegral α A F z from rfl,
            riemannLiouvilleIntegral_congr (g := (fun _ ↦ h a) + riemannLiouvilleIntegral 1 A DF)
              (fun s hs ↦ hF_ftc s ⟨hs.1, hs.2.trans hz.2⟩),
            riemannLiouvilleIntegral_add
              (riemannLiouvilleIntegrable_of_memWeightedContinuousOn hα_pos zero_lt_one
                (MemWeightedContinuousOn.const le_rfl (h a)) hz_cc)
              (riemannLiouvilleIntegrable_of_memWeightedContinuousOn hα_pos zero_lt_one
                (memWeightedContinuousOn_riemannLiouvilleIntegral one_pos zero_lt_one hDF_mem)
                hz_cc),
            riemannLiouvilleIntegral_const hα_pos hz.1.le (h a), smul_eq_mul, mul_comm,
            riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn hα_pos one_pos zero_lt_one
              hDF_mem hz_cc,
            riemannLiouvilleIntegral_comp_of_memWeightedContinuousOn one_pos hα_pos zero_lt_one
              hDF_mem hz_cc, add_comm α 1]
      have hd1 : HasDerivAt (fun z ↦ h a * ((z - A) ^ α / Real.Gamma (α + 1)))
          (h a * ((w - A) ^ (α - 1) / Real.Gamma α)) w := by
        refine (((((hasDerivAt_id w).sub_const A).rpow_const (p := α)
          (Or.inl (sub_pos.mpr hw.1).ne')).div_const _).const_mul (h a)).congr_deriv ?_
        have hGne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα_pos).ne'
        simp only [id_eq, Real.Gamma_add_one hα_pos.ne']; field_simp [hα_pos.ne', hGne]
      have hd2 : HasDerivAt (riemannLiouvilleIntegral 1 A H) (H w) w := by
        have hm : StronglyMeasurableAtFilter H (𝓝 w) volume :=
          _root_.AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
            (hH_cont.intervalIntegrable_of_Icc hAB.le).1.aestronglyMeasurable
            (Ioc_mem_nhds hw.1 hw.2)
        refine (intervalIntegral.integral_hasDerivAt_right
          ((hH_cont.mono (Icc_subset_Icc_right hw.2.le)).intervalIntegrable_of_Icc hw.1.le)
          hm (hH_cont.continuousAt (Icc_mem_nhds hw.1 hw.2))).congr_of_eventuallyEq
          (eventuallyEq_of_mem (Ioo_mem_nhds hw.1 hw.2) fun z hz ↦ by
            rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
              ← intervalIntegral.integral_of_le hz.1.le])
      exact (hd1.add hd2).congr_of_eventuallyEq (eventuallyEq_of_mem (Ioo_mem_nhds hw.1 hw.2)
        hG_split)
    let d : ℝ → ℝ := fun t ↦ (φ t - φ a) ^ (α - 1) * (h a / Real.Gamma α) +
      psiRiemannLiouvilleIntegral α a φ dh t
    have hd_mem : MemPsiWeightedContinuousOn (1 - α) a b φ d :=
      ((memPsiWeightedContinuousOn_sub_rpow_smul (γ := 1 - α) (δ := α) hφ (by linarith)
          (h a / Real.Gamma α)).congr fun _ _ ↦ by simp [smul_eq_mul]).add
        (MemPsiWeightedContinuousOn.of_continuousOn (sub_nonneg.mpr hα_lt.le) hφ
          (continuousOn_Icc_psiRiemannLiouvilleIntegral_of_lt hα_pos zero_lt_one hα_pos
            hab hφ hdh_mem))
    have hg_eq : ∀ s ∈ Icc a b, psiRiemannLiouvilleIntegral α a φ h s = (G ∘ φ) s :=
      fun _ hs ↦ psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral hab hφ hs
    refine ⟨1 - α, sub_lt_self 1 hα_pos, d, hd_mem, hg_lim, fun t ht ↦
      (((hG_hasDeriv (φ t) (mem_Ioo_psi hφ ht)).differentiableAt).comp t
        (hφ.hasDerivAt_on_Ioo ht).differentiableAt).congr_of_eventuallyEq
        (eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ hg_eq s (Ioo_subset_Icc_self hs)),
      fun t ht ↦ ?_⟩
    rw [psiDeriv_congr_on_Ioo ht (fun s hs ↦ hg_eq s (Ioo_subset_Icc_self hs)),
      psiDeriv_comp_eq_on_Ioo hφ ht (hG_hasDeriv (φ t) (mem_Ioo_psi hφ ht)).differentiableAt,
      (hG_hasDeriv (φ t) (mem_Ioo_psi hφ ht)).deriv]
    dsimp only [d, H]
    rw [psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral hab hφ (Ioo_subset_Icc_self ht)]
    ring

/-- Smooth counterexample on $[0, 1]$ showing that $h \in C^2([0, 1]; \mathbb{R})$ alone does not
make $\delta_\varphi \widetilde{\mathcal{I}}_{a^+}^{2-\xi;\varphi} h$ converge at $a^+$ when
$\nu < 1$: for $\mu = 3/2$, $\nu = 0$, $\varphi = \mathrm{id}$, and $h \equiv 1$, the derivative
equals $(2 \Gamma(3/2))^{-1} t^{-1/2}$ on $(0, 1)$ and diverges as $t \to 0^+$. -/
theorem lemma2_3_part1_counterexample_contDiffOn :
    let h : ℝ → ℝ := fun _ ↦ 1
    IsPsiScaleOn 0 1 id ∧ ContDiffOn ℝ 2 h (Icc 0 1) ∧
      (¬ ∃ L : ℝ, Tendsto
        (psiDeriv id (unitalPsiRiemannLiouvilleIntegral (2 - hilferXi (3 / 2) 0) 0 id h))
        (𝓝[>] 0) (𝓝 L)) ∧
      ¬ MemHilferDomain (3 / 2) 0 0 1 id h := by
  intro h
  have hφ := isPsiScaleOn_id zero_lt_one
  have hnot_lim : ¬ ∃ L : ℝ, Tendsto
      (psiDeriv id (unitalPsiRiemannLiouvilleIntegral (2 - hilferXi (3 / 2) 0) 0 id h))
      (𝓝[>] 0) (𝓝 L) := by
    rintro ⟨L, hL⟩
    set u := unitalPsiRiemannLiouvilleIntegral (2 - hilferXi (3 / 2) 0) 0 id h
    have hu_eq : ∀ s ∈ Ioo (0 : ℝ) 1, u s = (Real.Gamma (3 / 2))⁻¹ * s ^ (1 / 2 : ℝ) :=
      fun s hs ↦ by
        dsimp only [u]
        rw [hilferXi_zero_right, show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num,
          show h = fun z : ℝ ↦ (id z - id 0) ^ ((1 : ℝ) - 1) by ext z; simp [h],
          unitalPsiRiemannLiouvilleIntegral_sub_rpow (by norm_num) zero_lt_one zero_lt_one hφ
            ⟨hs.1, hs.2.le⟩]
        simp only [Real.Gamma_one, id_eq, sub_zero]; norm_num [div_eq_mul_inv]
    let c : ℝ := (2 * Real.Gamma (3 / 2))⁻¹
    have hc_pos : 0 < c := by
      dsimp only [c]; positivity [Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    have hdu_eq : ∀ t ∈ Ioo (0 : ℝ) 1, psiDeriv id u t = c * t ^ (-(1 / 2 : ℝ)) := fun t ht ↦ by
      rw [psiDeriv_id]
      have hd : HasDerivAt (fun s : ℝ ↦ (Real.Gamma (3 / 2))⁻¹ * s ^ (1 / 2 : ℝ))
          (c * t ^ (-(1 / 2 : ℝ))) t := by
        refine (((hasDerivAt_id t).rpow_const (p := (1 / 2 : ℝ))
          (Or.inl ht.1.ne')).const_mul (Real.Gamma (3 / 2))⁻¹).congr_deriv ?_
        dsimp only [c]; simp only [id_eq]; norm_num; ring
      exact (Filter.EventuallyEq.deriv_eq
        (eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) hu_eq)).trans hd.deriv
    have hrt_lim : Tendsto (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have ht0 : Tendsto (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (1 / 2 : ℝ))) :=
        (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num : (0 : ℝ) ≤ 1 / 2)).tendsto 0
      rw [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] at ht0
      exact ht0.mono_left nhdsWithin_le_nhds
    have hprod : Tendsto (fun t : ℝ ↦ psiDeriv id u t * t ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hL.mul hrt_lim
    have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have h0 : c = 0 := tendsto_nhds_unique tendsto_const_nhds (hprod.congr'
      (eventuallyEq_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ by
        rw [hdu_eq t ht, mul_assoc, ← Real.rpow_add ht.1, neg_add_cancel, Real.rpow_zero,
          mul_one]))
    linarith
  exact ⟨hφ, contDiffOn_const, hnot_lim,
    fun hm ↦ hnot_lim ((memHilferDomain_def (3 / 2) 0 0 1 id h).mp hm).2.2.2.2.1⟩

/-- Pointwise $\varphi$-fractional Gronwall series inequality on $[a, b]$. -/
theorem psi_fractional_gronwall_series_bound {μ a b : ℝ} {φ u v g : ℝ → ℝ}
    (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hμ : 0 < μ)
    (hv_nn : ∀ s ∈ Ioc a b, 0 ≤ v s) (hu_nn : ∀ s ∈ Ioc a b, 0 ≤ u s)
    (hv_int : IntervalIntegrable v volume a b) (hu_int : IntervalIntegrable u volume a b)
    (hg_nn : ∀ s ∈ Icc a b, 0 ≤ g s) (hg_mono : MonotoneOn g (Icc a b)) (ha : u a ≤ v a)
    (hstep : ∀ r ∈ Ioc a b,
      u r ≤ v r + g r * ∫ s in a..r, deriv φ s * (φ r - φ s) ^ (μ - 1) * u s)
    {t : ℝ} (ht : t ∈ Icc a b)
    (hv_sing : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * μ < 1 → IntervalIntegrable
      (fun s ↦ deriv φ s * (φ t - φ s) ^ (((k + 1 : ℕ) : ℝ) * μ - 1) * v s) volume a t) :
    u t ≤ v t + ∫ s in a..t,
      ∑' k : ℕ, ((g t * Real.Gamma μ) ^ (k + 1) / Real.Gamma (((k + 1 : ℕ) : ℝ) * μ)) *
        deriv φ s * (φ t - φ s) ^ (((k + 1 : ℕ) : ℝ) * μ - 1) * v s := by
  refine (psi_fractional_gronwall_Icc hab hφ hμ hv_nn hu_nn hv_int hu_int hg_nn hg_mono
    ha hstep ht hv_sing).trans_eq ?_
  congr 1
  rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [fractionalGronwallSeries_def, ← tsum_mul_left, ← tsum_mul_right]
  exact tsum_congr fun k ↦ by rw [fractionalGronwallTerm_def]; ring

/-- Nondecreasing-forcing $\varphi$-fractional Gronwall Mittag-Leffler inequality on $[a, b]$. -/
theorem psi_fractional_gronwall_mittagLeffler_bound {μ a b : ℝ} {φ u v g : ℝ → ℝ}
    (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hμ : 0 < μ)
    (hv_nn : ∀ s ∈ Icc a b, 0 ≤ v s) (hv_mono : MonotoneOn v (Icc a b))
    (hu_nn : ∀ s ∈ Ioc a b, 0 ≤ u s) (hu_int : IntervalIntegrable u volume a b)
    (hg_nn : ∀ s ∈ Icc a b, 0 ≤ g s) (hg_mono : MonotoneOn g (Icc a b)) (ha : u a ≤ v a)
    (hstep : ∀ r ∈ Ioc a b,
      u r ≤ v r + g r * ∫ s in a..r, deriv φ s * (φ r - φ s) ^ (μ - 1) * u s)
    {t : ℝ} (ht : t ∈ Icc a b) :
    u t ≤ v t * Real.mittagLefflerOne μ (g t * Real.Gamma μ * (φ t - φ a) ^ μ) :=
  psi_fractional_gronwall_mittagLeffler hab hφ hμ hv_nn hv_mono hu_nn hu_int hg_nn hg_mono
    ha hstep ht

/-- Krasnosel'skii's sum fixed-point theorem specialized to a nonempty closed convex subset $M$ of
$C_{2 - \xi;\varphi}([a, b]; \mathbb{R})$ (`PsiWeightedContinuousMap`). -/
theorem krasnoselskii_fixedPoint_psiWeighted {μ ν a b : ℝ} {φ : ℝ → ℝ}
    {M : Set (PsiWeightedContinuousMap (2 - hilferXi μ ν) a b φ ℝ)}
    (hM_closed : IsClosed M) (hM_conv : Convex ℝ M) (hM_ne : M.Nonempty)
    {P Q : PsiWeightedContinuousMap (2 - hilferXi μ ν) a b φ ℝ →
      PsiWeightedContinuousMap (2 - hilferXi μ ν) a b φ ℝ}
    {k : ℝ} (hk : k < 1) (hP : ∀ x ∈ M, ∀ y ∈ M, ‖P x - P y‖ ≤ k * ‖x - y‖)
    (hQ_cont : ContinuousOn Q M) (hQ_comp : IsCompact (closure (Q '' M)))
    (hPQ : ∀ x ∈ M, ∀ y ∈ M, P x + Q y ∈ M) :
    ∃ y_star ∈ M, P y_star + Q y_star = y_star :=
  FixedPoint.krasnoselskiiFixedPoint_of_norm_sub_le hM_closed hM_conv hM_ne hk hP hQ_cont
    hQ_comp hPQ

/-! ### 2. Equivalent Integral Equation for the Linear Nonlocal Hilfer BVP (Section 3) -/

private lemma unitalPsiRiemannLiouvilleIntegral_congr_Ioc {α a b : ℝ} {φ y₁ y₂ : ℝ → ℝ}
    (hy : EqOn y₁ y₂ (Ioc a b)) :
    EqOn (unitalPsiRiemannLiouvilleIntegral α a φ y₁)
      (unitalPsiRiemannLiouvilleIntegral α a φ y₂) (Ioc a b) := fun t ht ↦ by
  rw [unitalPsiRiemannLiouvilleIntegral_def, unitalPsiRiemannLiouvilleIntegral_def]
  split_ifs
  · exact hy ht
  · exact psiRiemannLiouvilleIntegral_congr fun _ hs ↦ hy ⟨hs.1, hs.2.le.trans ht.2⟩

/-- Invariance of `MemHilferDomain` under pointwise equality on $(a, b]$. -/
theorem MemHilferDomain.congr_Ioc {μ ν a b : ℝ} {φ y₁ y₂ : ℝ → ℝ}
    (hab : a < b) (h₁ : MemHilferDomain μ ν a b φ y₁) (hy : EqOn y₁ y₂ (Ioc a b)) :
    MemHilferDomain μ ν a b φ y₂ := by
  obtain ⟨hmem, hdiff₀, hdiff₁, ⟨c₀, hc₀⟩, ⟨c₁, hc₁⟩, γ, hγ, d, hd_mem, hd_eq⟩ :=
    (memHilferDomain_def μ ν a b φ y₁).mp h₁
  have hu := unitalPsiRiemannLiouvilleIntegral_congr_Ioc (α := 2 - hilferXi μ ν) (φ := φ) hy
  have hu_oo := hu.mono Ioo_subset_Ioc_self
  have hdu_oo : EqOn (psiDeriv φ (unitalPsiRiemannLiouvilleIntegral (2 - hilferXi μ ν) a φ y₁))
      (psiDeriv φ (unitalPsiRiemannLiouvilleIntegral (2 - hilferXi μ ν) a φ y₂)) (Ioo a b) :=
    fun _ hs ↦ psiDeriv_congr_on_Ioo hs hu_oo
  refine (memHilferDomain_def μ ν a b φ y₂).mpr ⟨hmem.congr hy,
    fun t ht ↦ (hdiff₀ t ht).congr_of_eventuallyEq
      (eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) hu_oo.symm),
    fun t ht ↦ (hdiff₁ t ht).congr_of_eventuallyEq
      (eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) hdu_oo.symm),
    ⟨c₀, hc₀.congr' (eventuallyEq_of_mem (Ioc_mem_nhdsGT hab) fun _ hs ↦ hu hs)⟩,
    ⟨c₁, hc₁.congr' (eventuallyEq_of_mem (Ioo_mem_nhdsGT hab) fun _ hs ↦ hdu_oo hs)⟩,
    γ, hγ, d, hd_mem, fun _ ht ↦ (iteratedPsiDeriv_congr_on_Ioo ht hu_oo.symm).trans (hd_eq ht)⟩

/-- Invariance of `IsLinearNonlocalBVPSolution` under pointwise equality on $[a, b]$. -/
theorem IsLinearNonlocalBVPSolution.congr_Icc {m : ℕ} {μ ν a b : ℝ} {φ : ℝ → ℝ}
    {lam δ τ : Fin m → ℝ} {h y₁ y₂ : ℝ → ℝ} (hab : a < b) (hτ : ∀ i : Fin m, τ i ∈ Icc a b)
    (h₁ : IsLinearNonlocalBVPSolution μ ν a b φ lam δ τ h y₁) (hy : EqOn y₁ y₂ (Icc a b)) :
    IsLinearNonlocalBVPSolution μ ν a b φ lam δ τ h y₂ := by
  obtain ⟨hdom, hode, hlim, ha, hb⟩ :=
    (isLinearNonlocalBVPSolution_def μ ν a b φ lam δ τ h y₁).mp h₁
  refine (isLinearNonlocalBVPSolution_def μ ν a b φ lam δ τ h y₂).mpr
    ⟨hdom.congr_Ioc hab (hy.mono Ioc_subset_Icc_self),
      fun t ht ↦ (psiHilferDerivOrder_congr_on_Ioo ht (hy.mono Ioo_subset_Icc_self).symm).trans
        (hode t ht),
      hlim.congr' (eventuallyEq_of_mem (Ioc_mem_nhdsGT hab) fun _ hs ↦
        hy (Ioc_subset_Icc_self hs)),
      (hy ⟨le_rfl, hab.le⟩).symm.trans ha, ?_⟩
  rw [← hy ⟨hab.le, le_rfl⟩, hb, nonlocalBoundaryFunctional_def, nonlocalBoundaryFunctional_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [psiRiemannLiouvilleIntegral_congr fun _ hs ↦ hy ⟨hs.1.le, hs.2.le.trans (hτ i).2⟩]

private lemma memHilferDomain_kernel_mul {μ ν a b : ℝ} {φ : ℝ → ℝ}
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hab : a < b) (hφ : IsPsiScaleOn a b φ) (K : ℝ) :
    MemHilferDomain μ ν a b φ (fun t ↦ (φ t - φ a) ^ (hilferXi μ ν - 1) * K) ∧
      ∀ t ∈ Ioo a b,
        psiHilferDerivOrder 2 μ ν a φ (fun s ↦ (φ s - φ a) ^ (hilferXi μ ν - 1) * K) t = 0 := by
  set ξ := hilferXi μ ν
  let y₁ : ℝ → ℝ := fun t ↦ (φ t - φ a) ^ (ξ - 1) * K
  have hy₁_smul : y₁ = fun t ↦ (φ t - φ a) ^ (ξ - 1) • K := by ext t; simp [y₁, smul_eq_mul]
  let M : ℝ := Real.Gamma ξ * K
  set u₁ := unitalPsiRiemannLiouvilleIntegral (2 - ξ) a φ y₁
  have hu₁_eq : ∀ s ∈ Ioc a b, u₁ s = M * (φ s - φ a) := fun s hs ↦ by
    dsimp only [u₁]
    rw [hy₁_smul, unitalPsiRiemannLiouvilleIntegral_sub_rpow_smul
        (two_sub_hilferXi_nonneg hμ_hi.le hν₁) (hilferXi_pos hμ_lo hμ_hi.le hν₀) hab hφ hs K,
      show 2 - ξ + ξ = (1 : ℝ) + 1 by ring, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
      mul_one, div_one, add_sub_cancel_right, Real.rpow_one, smul_eq_mul]
    dsimp only [M]; ring
  have hdu₁_eq : ∀ s ∈ Ioo a b, psiDeriv φ u₁ s = M := fun s hs ↦ by
    rw [psiDeriv_congr_on_Ioo hs (g := fun z ↦ M * (φ z - φ a))
        (fun z hz ↦ hu₁_eq z (Ioo_subset_Ioc_self hz)),
      psiDeriv_def, (((hφ.hasDerivAt_on_Ioo hs).sub_const (φ a)).const_mul M).deriv, smul_eq_mul]
    field_simp [(hφ.deriv_pos_on_Ioo hs).ne']
  have hu₁_lim : Tendsto u₁ (𝓝[>] a) (𝓝 0) := by
    have h0 : Tendsto (fun s : ℝ ↦ M * (φ s - φ a)) (𝓝[>] a) (𝓝 (M * (φ a - φ a))) :=
      tendsto_nhdsGT_of_continuousOn_Icc (F := fun s : ℝ ↦ M * (φ s - φ a)) hab
        (continuousOn_const.mul (hφ.continuousOn.sub continuousOn_const))
    rw [sub_self, mul_zero] at h0
    exact h0.congr'
      (eventuallyEq_of_mem (Ioc_mem_nhdsGT hab) fun s hs ↦ (hu₁_eq s hs).symm)
  refine ⟨(memHilferDomain_def μ ν a b φ y₁).mpr
    ⟨hy₁_smul ▸ memPsiWeightedContinuousOn_sub_rpow_smul hφ (by linarith) K,
      fun t ht ↦ (((hφ.hasDerivAt_on_Ioo ht).sub_const (φ a)).const_mul
          M).differentiableAt.congr_of_eventuallyEq
        (eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦ hu₁_eq s (Ioo_subset_Ioc_self hs)),
      fun t ht ↦ (differentiableAt_const M).congr_of_eventuallyEq
        (eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) hdu₁_eq),
      ⟨0, hu₁_lim⟩,
      ⟨M, tendsto_const_nhds.congr' (eventuallyEq_of_mem (Ioo_mem_nhdsGT hab)
        fun s hs ↦ (hdu₁_eq s hs).symm)⟩,
      0, zero_lt_one, 0, MemPsiWeightedContinuousOn.zero_fun 0 a b φ, fun t ht ↦ by
        rw [iteratedPsiDeriv_two, psiDeriv_congr_on_Ioo ht hdu₁_eq, psiDeriv_const, Pi.zero_apply]⟩,
    fun t ht ↦ ?_⟩
  change psiHilferDerivOrder 2 μ ν a φ y₁ t = 0
  rw [hy₁_smul]; dsimp only [ξ]; rw [hilferXi_eq_hilferParamOrder]
  exact psiHilferDerivOrder_sub_rpow_eq_zero (n := 2) (by omega)
    (by norm_num; exact hμ_lo) (by norm_num; exact hμ_hi) hν₀ hν₁ hab hφ K ht

/-- Closure of `MemHilferDomain` and additivity of `psiHilferDerivOrder 2 μ ν a φ` on $(a, b)$. -/
theorem MemHilferDomain.add_and_psiHilferDerivOrder_eq {μ ν a b : ℝ} {φ f g : ℝ → ℝ}
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hf : MemHilferDomain μ ν a b φ f) (hg : MemHilferDomain μ ν a b φ g) :
    MemHilferDomain μ ν a b φ (f + g) ∧
      ∀ t ∈ Ioo a b, psiHilferDerivOrder 2 μ ν a φ (f + g) t =
        psiHilferDerivOrder 2 μ ν a φ f t + psiHilferDerivOrder 2 μ ν a φ g t := by
  obtain ⟨hf_mem, hf_d0, hf_d1, ⟨c₀f, hf_l0⟩, ⟨c₁f, hf_l1⟩, γ₁, hγ₁, d₁, hd₁_mem, hd₁_eq⟩ :=
    (memHilferDomain_def μ ν a b φ f).mp hf
  obtain ⟨hg_mem, hg_d0, hg_d1, ⟨c₀g, hg_l0⟩, ⟨c₁g, hg_l1⟩, γ₂, hγ₂, d₂, hd₂_mem, hd₂_eq⟩ :=
    (memHilferDomain_def μ ν a b φ g).mp hg
  set α := 2 - hilferXi μ ν
  have hα_nn := two_sub_hilferXi_nonneg hμ_hi.le hν₁
  have hα_lt := two_sub_hilferXi_lt_one hμ_lo hμ_hi.le hν₀
  set uf := unitalPsiRiemannLiouvilleIntegral α a φ f
  set ug := unitalPsiRiemannLiouvilleIntegral α a φ g
  set ufg := unitalPsiRiemannLiouvilleIntegral α a φ (f + g)
  have hufg_eq : EqOn ufg (uf + ug) (Ioc a b) := fun s hs ↦ by
    dsimp only [ufg, uf, ug, Pi.add_apply]
    rcases hα_nn.eq_or_lt with h0 | hpos
    · have hα0 : α = 0 := h0.symm
      rw [hα0, unitalPsiRiemannLiouvilleIntegral_zero_order,
        unitalPsiRiemannLiouvilleIntegral_zero_order,
        unitalPsiRiemannLiouvilleIntegral_zero_order, Pi.add_apply]
    · rw [unitalPsiRiemannLiouvilleIntegral_of_pos hpos,
        unitalPsiRiemannLiouvilleIntegral_of_pos hpos,
        unitalPsiRiemannLiouvilleIntegral_of_pos hpos]
      exact psiRiemannLiouvilleIntegral_add
        (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hpos hα_lt hab hφ hf_mem
          (Ioc_subset_Icc_self hs))
        (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hpos hα_lt hab hφ hg_mem
          (Ioc_subset_Icc_self hs))
  have hufg_oo := hufg_eq.mono Ioo_subset_Ioc_self
  have hdufg_oo : EqOn (psiDeriv φ ufg) (psiDeriv φ uf + psiDeriv φ ug) (Ioo a b) := fun s hs ↦
    (psiDeriv_congr_on_Ioo hs hufg_oo).trans (psiDeriv_add (hf_d0 s hs) (hg_d0 s hs))
  have hd2_oo : EqOn (iteratedPsiDeriv 2 φ ufg) (d₁ + d₂) (Ioo a b) := fun s hs ↦ by
    rw [iteratedPsiDeriv_two, psiDeriv_congr_on_Ioo hs hdufg_oo,
      psiDeriv_add (hf_d1 s hs) (hg_d1 s hs), ← iteratedPsiDeriv_two, ← iteratedPsiDeriv_two,
      hd₁_eq hs, hd₂_eq hs, Pi.add_apply]
  refine ⟨(memHilferDomain_def μ ν a b φ (f + g)).mpr ⟨hf_mem.add hg_mem,
    fun t ht ↦ ((hf_d0 t ht).add (hg_d0 t ht)).congr_of_eventuallyEq
      (eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) hufg_oo),
    fun t ht ↦ ((hf_d1 t ht).add (hg_d1 t ht)).congr_of_eventuallyEq
      (eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) hdufg_oo),
    ⟨c₀f + c₀g, (hf_l0.add hg_l0).congr'
      (eventuallyEq_of_mem (Ioc_mem_nhdsGT hab) fun _ hs ↦ (hufg_eq hs).symm)⟩,
    ⟨c₁f + c₁g, (hf_l1.add hg_l1).congr'
      (eventuallyEq_of_mem (Ioo_mem_nhdsGT hab) fun _ hs ↦ (hdufg_oo hs).symm)⟩,
    max γ₁ γ₂, max_lt hγ₁ hγ₂, d₁ + d₂,
    (hd₁_mem.mono_weight hφ (le_max_left _ _)).add (hd₂_mem.mono_weight hφ (le_max_right _ _)),
    hd2_oo⟩, fun t ht ↦ ?_⟩
  have hsub : (1 - ν) * ((2 : ℕ) - μ) = α := by push_cast; exact (two_sub_hilferXi_eq μ ν).symm
  rw [psiHilferDerivOrder_def, psiHilferDerivOrder_def, psiHilferDerivOrder_def, hsub]
  rcases hν₀.eq_or_lt with rfl | hν_pos
  · simp only [zero_mul, unitalPsiRiemannLiouvilleIntegral_zero_order]
    change iteratedPsiDeriv 2 φ ufg t = iteratedPsiDeriv 2 φ uf t + iteratedPsiDeriv 2 φ ug t
    rw [hd2_oo ht, hd₁_eq ht, hd₂_eq ht, Pi.add_apply]
  · have hout : 0 < ν * ((2 : ℕ) - μ) := by push_cast; exact mul_pos hν_pos (sub_pos.mpr hμ_hi)
    rw [unitalPsiRiemannLiouvilleIntegral_of_pos hout,
      unitalPsiRiemannLiouvilleIntegral_of_pos hout,
      unitalPsiRiemannLiouvilleIntegral_of_pos hout]
    change psiRiemannLiouvilleIntegral _ a φ (iteratedPsiDeriv 2 φ ufg) t =
      psiRiemannLiouvilleIntegral _ a φ (iteratedPsiDeriv 2 φ uf) t +
        psiRiemannLiouvilleIntegral _ a φ (iteratedPsiDeriv 2 φ ug) t
    have ht_cc := Ioo_subset_Icc_self ht
    rw [psiRiemannLiouvilleIntegral_congr (fun _ hs ↦ hd2_oo ⟨hs.1, hs.2.trans ht.2⟩),
      psiRiemannLiouvilleIntegral_congr (g := d₁)
        (fun _ hs ↦ hd₁_eq ⟨hs.1, hs.2.trans ht.2⟩),
      psiRiemannLiouvilleIntegral_congr (g := d₂)
        (fun _ hs ↦ hd₂_eq ⟨hs.1, hs.2.trans ht.2⟩),
      psiRiemannLiouvilleIntegral_add
        (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn
          hout hγ₁ hab hφ hd₁_mem ht_cc)
        (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn
          hout hγ₂ hab hφ hd₂_mem ht_cc)]

/-- Continuity on $[a, b]$ of `linearIntegralSolution μ ν a b φ lam δ τ h` for
$h \in C_{2-\xi;\varphi}([a, b]; \mathbb{R})$. -/
theorem continuousOn_linearIntegralSolution {m : ℕ} {μ ν a b : ℝ} {φ : ℝ → ℝ}
    (lam δ τ : Fin m → ℝ) {h : ℝ → ℝ} (hμ_lo : 1 < μ) (hμ_hi : μ ≤ 2) (hν₀ : 0 ≤ ν)
    (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hh : MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ h) :
    ContinuousOn (linearIntegralSolution μ ν a b φ lam δ τ h) (Icc a b) :=
  ((((hφ.continuousOn.sub continuousOn_const).rpow_const fun _ _ ↦
      Or.inr (sub_nonneg.mpr (one_lt_hilferXi hμ_lo hμ_hi hν₀).le)).mul continuousOn_const).add
    (continuousOn_Icc_psiRiemannLiouvilleIntegral_of_mem_hilferWeight
      hμ_lo hμ_hi hν₀ hab hφ hh).1).congr
    fun t _ ↦ linearIntegralSolution_apply μ ν a b φ lam δ τ h t

private lemma boundary_residual_of_kernel_add_integral {m : ℕ} {μ ν a b K : ℝ} {φ : ℝ → ℝ}
    {lam δ τ : Fin m → ℝ} {h w : ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ ≤ 2) (hν₀ : 0 ≤ ν)
    (hδ : ∀ i : Fin m, 0 < δ i) (hτ : ∀ i : Fin m, τ i ∈ Icc a b)
    (hh : MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ h)
    (hw_oo : ∀ s ∈ Ioo a b,
      w s = (φ s - φ a) ^ (hilferXi μ ν - 1) * K + psiRiemannLiouvilleIntegral μ a φ h s)
    (hw_b : w b = (φ b - φ a) ^ (hilferXi μ ν - 1) * K + psiRiemannLiouvilleIntegral μ a φ h b) :
    w b - nonlocalBoundaryFunctional a φ lam δ τ w =
      K * (nonlocalLambda μ ν a b φ lam δ τ * Real.Gamma (hilferXi μ ν)) -
        ((∑ i : Fin m, lam i * psiRiemannLiouvilleIntegral (μ + δ i) a φ h (τ i)) -
          psiRiemannLiouvilleIntegral μ a φ h b) := by
  set ξ := hilferXi μ ν
  have hμ_pos := zero_lt_one.trans hμ_lo
  have hξ_pos := hilferXi_pos hμ_lo hμ_hi hν₀
  have h2ξ_lt1 := two_sub_hilferXi_lt_one hμ_lo hμ_hi hν₀
  have hGξ_ne : Real.Gamma ξ ≠ 0 := (Real.Gamma_pos_of_pos hξ_pos).ne'
  let w₁ : ℝ → ℝ := K • fun s ↦ (φ s - φ a) ^ (ξ - 1)
  have hw₁_mem : MemPsiWeightedContinuousOn (2 - ξ) a b φ w₁ :=
    (memPsiWeightedContinuousOn_sub_rpow_smul (γ := 2 - ξ) (δ := ξ) hφ
      (by linarith) K).congr
      fun _ _ ↦ by simp [w₁, smul_eq_mul, mul_comm]
  have hw₂_mem := memPsiWeightedContinuousOn_psiRiemannLiouvilleIntegral hμ_pos h2ξ_lt1 hab hφ hh
  have hterm : ∀ i : Fin m, psiRiemannLiouvilleIntegral (δ i) a φ w (τ i) =
      K * Real.Gamma ξ / Real.Gamma (ξ + δ i) * (φ (τ i) - φ a) ^ (ξ + δ i - 1) +
        psiRiemannLiouvilleIntegral (μ + δ i) a φ h (τ i) := fun i ↦ by
    have hδi := hδ i; have hτi := hτ i
    rw [psiRiemannLiouvilleIntegral_congr (g := w₁ + psiRiemannLiouvilleIntegral μ a φ h)
        (fun s hs ↦ by
          simpa [w₁, smul_eq_mul, mul_comm] using hw_oo s ⟨hs.1, hs.2.trans_le hτi.2⟩),
      psiRiemannLiouvilleIntegral_add
        (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hδi h2ξ_lt1 hab hφ
          hw₁_mem hτi)
        (psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hδi h2ξ_lt1 hab hφ
          hw₂_mem hτi),
      psiRiemannLiouvilleIntegral_const_smul, smul_eq_mul,
      psiRiemannLiouvilleIntegral_rpow_Icc hδi hξ_pos
        (by linarith [one_lt_hilferXi hμ_lo hμ_hi hν₀]) hab hφ hτi, add_comm (δ i) ξ,
      psiRiemannLiouvilleIntegral_comp_of_memPsiWeightedContinuousOn hδi hμ_pos h2ξ_lt1 hab hφ
        hh hτi, add_comm (δ i) μ]
    ring
  have hbf : nonlocalBoundaryFunctional a φ lam δ τ w =
      (K * Real.Gamma ξ) *
        (∑ i : Fin m, lam i / Real.Gamma (ξ + δ i) * (φ (τ i) - φ a) ^ (ξ + δ i - 1)) +
        ∑ i : Fin m, lam i * psiRiemannLiouvilleIntegral (μ + δ i) a φ h (τ i) := by
    rw [nonlocalBoundaryFunctional_def]; simp_rw [hterm, mul_add]
    rw [Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hwb' : w b = (K * Real.Gamma ξ) * ((φ b - φ a) ^ (ξ - 1) / Real.Gamma ξ) +
      psiRiemannLiouvilleIntegral μ a φ h b := by rw [hw_b]; field_simp [hGξ_ne]
  rw [hwb', hbf, nonlocalLambda_def]
  change _ = K * (((φ b - φ a) ^ (ξ - 1) / Real.Gamma ξ - _) * Real.Gamma ξ) - _
  field_simp [hGξ_ne]; ring

/-- Forward direction of the linear nonlocal integral equivalence: every classical solution $y$ of
the linear nonlocal $\varphi$-Hilfer BVP agrees on $[a, b]$ with
`linearIntegralSolution μ ν a b φ lam δ τ h`. -/
theorem eqOn_linearIntegralSolution_of_isLinearNonlocalBVPSolution {m : ℕ} {μ ν a b : ℝ}
    {φ : ℝ → ℝ} {lam δ τ : Fin m → ℝ} {h y : ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hδ : ∀ i : Fin m, 0 < δ i) (hτ : ∀ i : Fin m, τ i ∈ Icc a b)
    (hΛ : nonlocalLambda μ ν a b φ lam δ τ ≠ 0)
    (hh : MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ h)
    (hy : IsLinearNonlocalBVPSolution μ ν a b φ lam δ τ h y) :
    EqOn y (linearIntegralSolution μ ν a b φ lam δ τ h) (Icc a b) := by
  obtain ⟨hy_dom, hy_ode, hy_lim, hy_a, hy_b⟩ :=
    (isLinearNonlocalBVPSolution_def μ ν a b φ lam δ τ h y).mp hy
  obtain ⟨-, -, -, ⟨c₀, hc₀⟩, ⟨c₁, hc₁⟩, -⟩ := (memHilferDomain_def μ ν a b φ y).mp hy_dom
  set ξ := hilferXi μ ν
  have heq35 : ∀ t ∈ Ioc a b, y t = c₁ * ((φ t - φ a) ^ (ξ - 1) / Real.Gamma ξ) +
      c₀ * ((φ t - φ a) ^ (ξ - 2) / Real.Gamma (ξ - 1)) +
      psiRiemannLiouvilleIntegral μ a φ h t := fun t ht ↦ by
    have hftc := psiRiemannLiouvilleIntegral_psiHilferDerivOrder_of_memHilferDomain
      hμ_lo hμ_hi hν₀ hν₁ hab hφ hy_dom hc₀ hc₁ ht
    have hcongr := psiRiemannLiouvilleIntegral_congr (μ := μ) (a := a) (ψ := φ) (x := t)
      fun s hs ↦ hy_ode s ⟨hs.1, hs.2.trans_le ht.2⟩
    linarith [hftc, hcongr]
  have hc₀_zero : c₀ = 0 := by
    have hφ_lim : Tendsto (fun s ↦ φ s - φ a) (𝓝[>] a) (𝓝 0) := by
      have h0 : Tendsto (fun s ↦ φ s - φ a) (𝓝[>] a) (𝓝 (φ a - φ a)) :=
        tendsto_nhdsGT_of_continuousOn_Icc hab (hφ.continuousOn.sub continuousOn_const)
      simpa using h0
    have hr_lim : Tendsto (fun s ↦ (φ s - φ a) ^ (2 - ξ)) (𝓝[>] a)
        (𝓝 ((φ a - φ a) ^ (2 - ξ))) :=
      tendsto_nhdsGT_of_continuousOn_Icc hab
        ((hφ.continuousOn.sub continuousOn_const).rpow_const fun _ _ ↦
          Or.inr (two_sub_hilferXi_nonneg hμ_hi.le hν₁))
    have hIh_lim : Tendsto (psiRiemannLiouvilleIntegral μ a φ h) (𝓝[>] a) (𝓝 0) := by
      simpa [psiRiemannLiouvilleIntegral_same] using tendsto_nhdsGT_of_continuousOn_Icc hab
        (continuousOn_Icc_psiRiemannLiouvilleIntegral_of_mem_hilferWeight
          hμ_lo hμ_hi.le hν₀ hab hφ hh).1
    let Q : ℝ → ℝ := fun s ↦ (φ s - φ a) ^ (2 - ξ) * y s - (c₁ / Real.Gamma ξ) * (φ s - φ a) -
      (φ s - φ a) ^ (2 - ξ) * psiRiemannLiouvilleIntegral μ a φ h s
    have hQ_lim : Tendsto Q (𝓝[>] a) (𝓝 0) := by
      simpa [Q] using ((hr_lim.mul hy_lim).sub (hφ_lim.const_mul (c₁ / Real.Gamma ξ))).sub
        (hr_lim.mul hIh_lim)
    have hQ_const : ∀ s ∈ Ioc a b, Q s = c₀ / Real.Gamma (ξ - 1) := fun s hs ↦ by
      have hpos := hφ.sub_pos hs
      have hr1 : (φ s - φ a) ^ (2 - ξ) * (φ s - φ a) ^ (ξ - 1) = φ s - φ a := by
        rw [← Real.rpow_add hpos, show 2 - ξ + (ξ - 1) = (1 : ℝ) by ring, Real.rpow_one]
      have hr2 : (φ s - φ a) ^ (2 - ξ) * (φ s - φ a) ^ (ξ - 2) = 1 := by
        rw [← Real.rpow_add hpos, show 2 - ξ + (ξ - 2) = (0 : ℝ) by ring, Real.rpow_zero]
      dsimp only [Q]; rw [heq35 s hs]
      calc _ = (c₁ / Real.Gamma ξ) * ((φ s - φ a) ^ (2 - ξ) * (φ s - φ a) ^ (ξ - 1)) +
            (c₀ / Real.Gamma (ξ - 1)) * ((φ s - φ a) ^ (2 - ξ) * (φ s - φ a) ^ (ξ - 2)) -
            c₁ / Real.Gamma ξ * (φ s - φ a) := by ring
        _ = c₀ / Real.Gamma (ξ - 1) := by rw [hr1, hr2]; ring
    have : (𝓝[>] a).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hdiv0 := tendsto_nhds_unique (tendsto_const_nhds.congr'
      (eventuallyEq_of_mem (Ioc_mem_nhdsGT hab) fun s hs ↦ (hQ_const s hs).symm)) hQ_lim
    exact (div_eq_zero_iff.mp hdiv0).resolve_right
      (Real.Gamma_pos_of_pos (sub_pos.mpr (one_lt_hilferXi hμ_lo hμ_hi.le hν₀))).ne'
  let K : ℝ := c₁ / Real.Gamma ξ
  have heq34 : ∀ t ∈ Ioc a b,
      y t = (φ t - φ a) ^ (ξ - 1) * K + psiRiemannLiouvilleIntegral μ a φ h t := fun t ht ↦ by
    rw [heq35 t ht, hc₀_zero, zero_mul, add_zero]; dsimp only [K]; ring
  have hres := boundary_residual_of_kernel_add_integral (lam := lam) hab hφ hμ_lo hμ_hi.le hν₀
    hδ hτ hh (fun s hs ↦ heq34 s (Ioo_subset_Ioc_self hs)) (heq34 b ⟨hab, le_rfl⟩)
  rw [hy_b, sub_self] at hres
  have hK_eq : K = boundaryCoeff μ ν a b φ lam δ τ h := by
    have hmul : K * (nonlocalLambda μ ν a b φ lam δ τ * Real.Gamma ξ) =
        (∑ i : Fin m, lam i * psiRiemannLiouvilleIntegral (μ + δ i) a φ h (τ i)) -
          psiRiemannLiouvilleIntegral μ a φ h b := by linarith [hres]
    rw [boundaryCoeff_def]
    dsimp only [ξ] at hmul
    exact (eq_inv_mul_iff_mul_eq₀ (mul_ne_zero hΛ (Real.Gamma_pos_of_pos
      (hilferXi_pos hμ_lo hμ_hi.le hν₀)).ne')).mpr (by rw [mul_comm, hmul])
  intro t ht
  rcases ht.1.eq_or_lt with rfl | hta
  · rw [hy_a, linearIntegralSolution_at_left a b φ lam δ τ h hμ_lo hμ_hi.le hν₀]
  · rw [heq34 t ⟨hta, ht.2⟩, hK_eq, linearIntegralSolution_apply]

/-- Converse direction of the linear nonlocal integral equivalence: under
$h \in C_{2-\xi;\varphi}([a, b]; \mathbb{R})$, `IsHilferRhsRegular μ ν a b φ h`, and
$\Lambda \ne 0$, `linearIntegralSolution μ ν a b φ lam δ τ h` solves
`IsLinearNonlocalBVPSolution`. -/
theorem isLinearNonlocalBVPSolution_linearIntegralSolution {m : ℕ} {μ ν a b : ℝ} {φ : ℝ → ℝ}
    {lam δ τ : Fin m → ℝ} {h : ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hδ : ∀ i : Fin m, 0 < δ i) (hτ : ∀ i : Fin m, τ i ∈ Icc a b)
    (hΛ : nonlocalLambda μ ν a b φ lam δ τ ≠ 0)
    (hh : MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ h)
    (hreg : IsHilferRhsRegular μ ν a b φ h) :
    IsLinearNonlocalBVPSolution μ ν a b φ lam δ τ h
      (linearIntegralSolution μ ν a b φ lam δ τ h) := by
  let K := boundaryCoeff μ ν a b φ lam δ τ h
  let y₁ : ℝ → ℝ := fun t ↦ (φ t - φ a) ^ (hilferXi μ ν - 1) * K
  have hy_sum : linearIntegralSolution μ ν a b φ lam δ τ h =
      y₁ + psiRiemannLiouvilleIntegral μ a φ h := by
    ext t; exact linearIntegralSolution_apply μ ν a b φ lam δ τ h t
  obtain ⟨hy₁_dom, hy₁_ker⟩ := memHilferDomain_kernel_mul hμ_lo hμ_hi hν₀ hν₁ hab hφ K
  obtain ⟨hy₂_dom, hy₂_inv⟩ := memHilferDomain_psiHilferDerivOrder_psiRiemannLiouvilleIntegral
    hμ_lo hμ_hi hν₀ hν₁ hab hφ hh hreg
  obtain ⟨hsum_dom, hsum_deriv⟩ := MemHilferDomain.add_and_psiHilferDerivOrder_eq
    hμ_lo hμ_hi hν₀ hν₁ hab hφ hy₁_dom hy₂_dom
  have hy_a := linearIntegralSolution_at_left a b φ lam δ τ h hμ_lo hμ_hi.le hν₀
  have hres := boundary_residual_of_kernel_add_integral (lam := lam) hab hφ hμ_lo hμ_hi.le hν₀
    hδ hτ hh (w := linearIntegralSolution μ ν a b φ lam δ τ h) (K := K)
    (fun s _ ↦ linearIntegralSolution_apply μ ν a b φ lam δ τ h s)
    (linearIntegralSolution_apply μ ν a b φ lam δ τ h b)
  have hdenom_ne : nonlocalLambda μ ν a b φ lam δ τ * Real.Gamma (hilferXi μ ν) ≠ 0 :=
    mul_ne_zero hΛ (Real.Gamma_pos_of_pos (hilferXi_pos hμ_lo hμ_hi.le hν₀)).ne'
  have hy_b : linearIntegralSolution μ ν a b φ lam δ τ h b =
      nonlocalBoundaryFunctional a φ lam δ τ (linearIntegralSolution μ ν a b φ lam δ τ h) := by
    have hK_mul : K * (nonlocalLambda μ ν a b φ lam δ τ * Real.Gamma (hilferXi μ ν)) =
        (∑ i : Fin m, lam i * psiRiemannLiouvilleIntegral (μ + δ i) a φ h (τ i)) -
          psiRiemannLiouvilleIntegral μ a φ h b := by
      dsimp only [K]; rw [boundaryCoeff_def, inv_mul_eq_div, div_mul_cancel₀ _ hdenom_ne]
    linarith [hres, hK_mul]
  refine (isLinearNonlocalBVPSolution_def μ ν a b φ lam δ τ h _).mpr ⟨hy_sum ▸ hsum_dom,
    fun t ht ↦ by rw [hy_sum, hsum_deriv t ht, hy₁_ker t ht, hy₂_inv t ht, zero_add],
    hy_a ▸ tendsto_nhdsGT_of_continuousOn_Icc hab
      (continuousOn_linearIntegralSolution lam δ τ hμ_lo hμ_hi.le hν₀ hab hφ hh),
    hy_a, hy_b⟩

/-- Equivalence between classical solutions of the linear nonlocal $\varphi$-Hilfer BVP and
`linearIntegralSolution μ ν a b φ lam δ τ h` on $[a, b]$. -/
theorem isLinearNonlocalBVPSolution_iff {m : ℕ} {μ ν a b : ℝ} {φ : ℝ → ℝ}
    {lam δ τ : Fin m → ℝ} {h y : ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hδ : ∀ i : Fin m, 0 < δ i) (hτ : ∀ i : Fin m, τ i ∈ Icc a b)
    (hΛ : nonlocalLambda μ ν a b φ lam δ τ ≠ 0)
    (hh : MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ h)
    (hreg : IsHilferRhsRegular μ ν a b φ h) :
    IsLinearNonlocalBVPSolution μ ν a b φ lam δ τ h y ↔
      EqOn y (linearIntegralSolution μ ν a b φ lam δ τ h) (Icc a b) :=
  ⟨eqOn_linearIntegralSolution_of_isLinearNonlocalBVPSolution
      hab hφ hμ_lo hμ_hi hν₀ hν₁ hδ hτ hΛ hh,
    fun hEq ↦ (isLinearNonlocalBVPSolution_linearIntegralSolution
      hab hφ hμ_lo hμ_hi hν₀ hν₁ hδ hτ hΛ hh hreg).congr_Icc hab hτ hEq.symm⟩

/-- Unconditional Riemann–Liouville ($\nu = 0$) linear nonlocal BVP equivalence for every
$h \in C_{2 - \mu;\varphi}([a, b]; \mathbb{R})$. -/
theorem isLinearNonlocalBVPSolution_zero_type_iff {m : ℕ} {μ a b : ℝ} {φ : ℝ → ℝ}
    {lam δ τ : Fin m → ℝ} {h y : ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2)
    (hδ : ∀ i : Fin m, 0 < δ i) (hτ : ∀ i : Fin m, τ i ∈ Icc a b)
    (hΛ : nonlocalLambda μ 0 a b φ lam δ τ ≠ 0)
    (hh : MemPsiWeightedContinuousOn (2 - hilferXi μ 0) a b φ h) :
    IsLinearNonlocalBVPSolution μ 0 a b φ lam δ τ h y ↔
      EqOn y (linearIntegralSolution μ 0 a b φ lam δ τ h) (Icc a b) :=
  isLinearNonlocalBVPSolution_iff hab hφ hμ_lo hμ_hi le_rfl zero_le_one hδ hτ hΛ hh
    (isHilferRhsRegular_zero_type μ a b φ h)

/-- Smooth right-hand-side linear nonlocal BVP equivalence across all $0 \le \nu \le 1$ when
$h \in C^1([a, b]; \mathbb{R})$. -/
theorem isLinearNonlocalBVPSolution_of_contDiffOn_iff {m : ℕ} {μ ν a b : ℝ} {φ : ℝ → ℝ}
    {lam δ τ : Fin m → ℝ} {h y : ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hδ : ∀ i : Fin m, 0 < δ i) (hτ : ∀ i : Fin m, τ i ∈ Icc a b)
    (hΛ : nonlocalLambda μ ν a b φ lam δ τ ≠ 0) (hh : ContDiffOn ℝ 1 h (Icc a b)) :
    IsLinearNonlocalBVPSolution μ ν a b φ lam δ τ h y ↔
      EqOn y (linearIntegralSolution μ ν a b φ lam δ τ h) (Icc a b) :=
  isLinearNonlocalBVPSolution_iff hab hφ hμ_lo hμ_hi hν₀ hν₁ hδ hτ hΛ
    (MemPsiWeightedContinuousOn.of_continuousOn (two_sub_hilferXi_nonneg hμ_hi.le hν₁) hφ
      hh.continuousOn)
    (isHilferRhsRegular_of_contDiffOn_one hμ_lo hμ_hi hν₀ hν₁ hab hφ hh)

/-- Counterexample showing that unweighted continuity $h \in C((0, 1]; \mathbb{R})$ does not
guarantee fractional integrability: $h(s) = s^{-1}$ fails `PsiRiemannLiouvilleIntegrable (3/2) 0
id` at every $t \in (0, 1]$. -/
theorem thm3_1_counterexample_continuousOn_Ioc :
    let h : ℝ → ℝ := fun s ↦ s⁻¹
    IsPsiScaleOn 0 1 id ∧ ContinuousOn h (Ioc 0 1) ∧
      ∀ t ∈ Ioc (0 : ℝ) 1, ¬ PsiRiemannLiouvilleIntegrable (3 / 2) 0 id h t := by
  intro h
  refine ⟨isPsiScaleOn_id zero_lt_one, continuousOn_inv₀.mono fun _ hs ↦ hs.1.ne', fun t ht hint ↦
    ?_⟩
  have ht2 := half_pos ht.1
  have hint_half : IntegrableOn
      (fun s ↦ (deriv id s * ((id t - id s) ^ ((3 / 2 : ℝ) - 1) / Real.Gamma (3 / 2))) • h s)
      (Ioo 0 (t / 2)) volume :=
    (psiRiemannLiouvilleIntegrable_iff.mp hint).mono_set
      (Ioo_subset_Ioo_right (half_lt_self ht.1).le)
  let c : ℝ := (t / 2) ^ (1 / 2 : ℝ) / Real.Gamma (3 / 2)
  have hc_pos : 0 < c :=
    div_pos (Real.rpow_pos_of_pos ht2 (1 / 2 : ℝ))
      (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2))
  have hinv_int : IntegrableOn (fun s : ℝ ↦ s⁻¹) (Ioo 0 (t / 2)) volume := by
    refine (hint_half.const_mul c⁻¹).mono' measurable_inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hkern_ge : c ≤ (t - s) ^ ((3 / 2 : ℝ) - 1) / Real.Gamma (3 / 2) := by
      dsimp only [c]; rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
      exact div_le_div_of_nonneg_right
        (Real.rpow_le_rpow ht2.le (by linarith [hs.2]) (by norm_num))
        (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2)).le
    have hinv_pos := inv_pos.mpr hs.1
    dsimp only [h, id_eq]; rw [deriv_id, one_mul, smul_eq_mul, Real.norm_of_nonneg hinv_pos.le]
    calc s⁻¹ = c⁻¹ * (c * s⁻¹) := by rw [inv_mul_cancel_left₀ hc_pos.ne']
      _ ≤ c⁻¹ * (((t - s) ^ ((3 / 2 : ℝ) - 1) / Real.Gamma (3 / 2)) * s⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkern_ge hinv_pos.le)
            (inv_nonneg.mpr hc_pos.le)
  have hnot_int : ¬ IntervalIntegrable (fun s : ℝ ↦ s⁻¹) volume 0 (t / 2) := by
    rw [intervalIntegrable_inv_iff]; push Not; exact ⟨ht2.ne, left_mem_uIcc⟩
  exact hnot_int ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht2.le).mpr hinv_int)

/-! ### 3. Equivalent Integral Equation for the Implicit Nonlocal Hilfer BVP (Section 3) -/

private lemma isHilferRhsRegular_congr_Ioc {μ ν a b : ℝ} {φ g₁ g₂ : ℝ → ℝ}
    (hab : a < b) (h₁ : IsHilferRhsRegular μ ν a b φ g₁) (hg : EqOn g₁ g₂ (Ioc a b)) :
    IsHilferRhsRegular μ ν a b φ g₂ := by
  rw [isHilferRhsRegular_def] at h₁ ⊢
  rcases h₁ with rfl | ⟨η, hη, d, hd_mem, hlim, hdiff, hd_eq⟩
  · exact Or.inl rfl
  · right
    have hI_eq : EqOn (psiRiemannLiouvilleIntegral (1 - ν * (2 - μ)) a φ g₁)
        (psiRiemannLiouvilleIntegral (1 - ν * (2 - μ)) a φ g₂) (Ioc a b) := fun _ hs ↦
      psiRiemannLiouvilleIntegral_congr fun _ hz ↦ hg ⟨hz.1, hz.2.le.trans hs.2⟩
    have hI_oo := hI_eq.mono Ioo_subset_Ioc_self
    exact ⟨η, hη, d, hd_mem,
      hlim.congr' (eventuallyEq_of_mem (Ioc_mem_nhdsGT hab) fun _ hs ↦ hI_eq hs),
      fun t ht ↦ (hdiff t ht).congr_of_eventuallyEq
        (eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) hI_oo.symm),
      fun _ ht ↦ (psiDeriv_congr_on_Ioo ht hI_oo.symm).trans (hd_eq ht)⟩

/-- Forward direction of the implicit nonlocal integral equivalence under `MapsWeightedSpace` and
`IsImplicitLipschitzOn` ($0 \le L < 1$). -/
theorem isImplicitIntegralBVPSolution_of_isImplicitNonlocalBVPSolution {m : ℕ}
    {μ ν a b K L : ℝ} {φ : ℝ → ℝ} {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hδ : ∀ i : Fin m, 0 < δ i) (hτ : ∀ i : Fin m, τ i ∈ Icc a b)
    (hΛ : nonlocalLambda μ ν a b φ lam δ τ ≠ 0)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f)
    (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hLip : IsImplicitLipschitzOn a b K L f)
    (hy : IsImplicitNonlocalBVPSolution μ ν a b φ lam δ τ f y) :
    IsImplicitIntegralBVPSolution μ ν a b φ lam δ τ f y := by
  obtain ⟨hy_fde, hy_lim, hy_a, hy_b⟩ :=
    (isImplicitNonlocalBVPSolution_def μ ν a b φ lam δ τ f y).mp hy
  obtain ⟨hy_dom, hy_ode⟩ := (isImplicitFDESolution_def μ ν a b φ f y).mp hy_fde
  let g : ℝ → ℝ := fun t ↦ implicitSlope f t (y t)
  have hg_mem := memPsiWeightedContinuousOn_implicitSlope hab hφ hL₀ hL₁ hMap hLip
    ((memHilferDomain_def μ ν a b φ y).mp hy_dom).1
  have hy_eq := eqOn_linearIntegralSolution_of_isLinearNonlocalBVPSolution hab hφ hμ_lo hμ_hi
    hν₀ hν₁ hδ hτ hΛ hg_mem ((isLinearNonlocalBVPSolution_def μ ν a b φ lam δ τ g y).mpr
      ⟨hy_dom, fun t ht ↦ (eq_implicitSlope_iff hL₀ hL₁ hLip (Ioo_subset_Ioc_self ht)).mpr
        (hy_ode t ht), hy_lim, hy_a, hy_b⟩)
  refine (isImplicitIntegralBVPSolution_def μ ν a b φ lam δ τ f y).mpr ⟨g, hg_mem, ?_, hy_eq⟩
  intro t ht; dsimp only [g]; rw [← hy_eq (Ioc_subset_Icc_self ht)]
  exact implicitSlope_fixed hL₀ hL₁ hLip ht (y t)

/-- Lipschitz-free forward direction of the implicit nonlocal integral equivalence when $f$ is
jointly continuous on $(a, b] \times \mathbb{R}^2$ and
${}^H\mathcal{D}_{a^+}^{\mu,\nu;\varphi,2} y$ extends from $(a, b)$ to
$g \in C_{2-\xi;\varphi}([a, b]; \mathbb{R})$. -/
theorem isImplicitIntegralBVPSolution_of_continuousOn {m : ℕ}
    {μ ν a b : ℝ} {φ : ℝ → ℝ} {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {y g : ℝ → ℝ}
    (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hδ : ∀ i : Fin m, 0 < δ i) (hτ : ∀ i : Fin m, τ i ∈ Icc a b)
    (hΛ : nonlocalLambda μ ν a b φ lam δ τ ≠ 0)
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (Ioc a b ×ˢ univ))
    (hg_mem : MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ g)
    (hg_eq : EqOn (psiHilferDerivOrder 2 μ ν a φ y) g (Ioo a b))
    (hy : IsImplicitNonlocalBVPSolution μ ν a b φ lam δ τ f y) :
    IsImplicitIntegralBVPSolution μ ν a b φ lam δ τ f y := by
  obtain ⟨hy_fde, hy_lim, hy_a, hy_b⟩ :=
    (isImplicitNonlocalBVPSolution_def μ ν a b φ lam δ τ f y).mp hy
  obtain ⟨hy_dom, hy_ode⟩ := (isImplicitFDESolution_def μ ν a b φ f y).mp hy_fde
  have hy_eq := eqOn_linearIntegralSolution_of_isLinearNonlocalBVPSolution
    hab hφ hμ_lo hμ_hi hν₀ hν₁ hδ hτ hΛ hg_mem
    ((isLinearNonlocalBVPSolution_def μ ν a b φ lam δ τ g y).mpr
      ⟨hy_dom, fun _ ht ↦ hg_eq ht, hy_lim, hy_a, hy_b⟩)
  set L_g := linearIntegralSolution μ ν a b φ lam δ τ g
  have hfp_oo : ∀ t ∈ Ioo a b, g t = f t (L_g t) (g t) := fun t ht ↦ by
    rw [← hg_eq ht, ← hy_eq (Ioo_subset_Icc_self ht)]; exact hy_ode t ht
  refine (isImplicitIntegralBVPSolution_def μ ν a b φ lam δ τ f y).mpr ⟨g, hg_mem, ?_, hy_eq⟩
  intro t ht
  rcases ht.2.eq_or_lt with htb_eq | htb
  · subst htb_eq
    have hL_c := (continuousOn_linearIntegralSolution lam δ τ hμ_lo hμ_hi.le hν₀ hab hφ
      hg_mem).mono Ioc_subset_Icc_self
    have hR_c : ContinuousOn (fun s ↦ f s (L_g s) (g s)) (Ioc a t) := hf_cont.comp
      (continuousOn_id.prodMk (hL_c.prodMk (hg_mem.continuousOn_Ioc hφ))) fun _ hs ↦ ⟨hs, trivial⟩
    have hsub : nhdsWithin t (Iio t) ≤ nhdsWithin t (Ioc a t) :=
      nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsLT hab) Ioo_subset_Ioc_self)
    have : (𝓝[<] t).NeBot := nhdsWithin_Iio_neBot le_rfl
    exact tendsto_nhds_unique
      (((hg_mem.continuousOn_Ioc hφ).continuousWithinAt ⟨hab, le_rfl⟩).mono_left hsub)
      (((hR_c.continuousWithinAt ⟨hab, le_rfl⟩).mono_left hsub).congr'
        (eventuallyEq_of_mem (Ioo_mem_nhdsLT hab) fun s hs ↦ (hfp_oo s hs).symm))
  · exact hfp_oo t ⟨ht.1, htb⟩

/-- Converse direction of the implicit nonlocal integral equivalence for a slope profile
$g \in C_{2-\xi;\varphi}([a, b]; \mathbb{R})$ satisfying `IsHilferRhsRegular`. -/
theorem isImplicitNonlocalBVPSolution_of_integral_witness {m : ℕ} {μ ν a b : ℝ} {φ : ℝ → ℝ}
    {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {y g : ℝ → ℝ}
    (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hδ : ∀ i : Fin m, 0 < δ i) (hτ : ∀ i : Fin m, τ i ∈ Icc a b)
    (hΛ : nonlocalLambda μ ν a b φ lam δ τ ≠ 0)
    (hg_mem : MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ g)
    (hg_reg : IsHilferRhsRegular μ ν a b φ g)
    (hg_fp : ∀ t ∈ Ioc a b, g t = f t (linearIntegralSolution μ ν a b φ lam δ τ g t) (g t))
    (hy_eq : EqOn y (linearIntegralSolution μ ν a b φ lam δ τ g) (Icc a b)) :
    IsImplicitNonlocalBVPSolution μ ν a b φ lam δ τ f y := by
  obtain ⟨hy_dom, hy_ode, hy_lim, hy_a, hy_b⟩ :=
    (isLinearNonlocalBVPSolution_def μ ν a b φ lam δ τ g y).mp
      ((isLinearNonlocalBVPSolution_linearIntegralSolution
        hab hφ hμ_lo hμ_hi hν₀ hν₁ hδ hτ hΛ hg_mem hg_reg).congr_Icc hab hτ hy_eq.symm)
  refine (isImplicitNonlocalBVPSolution_def μ ν a b φ lam δ τ f y).mpr
    ⟨(isImplicitFDESolution_def μ ν a b φ f y).mpr ⟨hy_dom, fun t ht ↦ ?_⟩, hy_lim, hy_a, hy_b⟩
  rw [hy_ode t ht, hy_eq (Ioo_subset_Icc_self ht)]
  exact hg_fp t (Ioo_subset_Ioc_self ht)

/-- Converse direction of the implicit nonlocal integral equivalence from
`IsImplicitIntegralBVPSolution` when its slope witness satisfies `IsHilferRhsRegular`. -/
theorem isImplicitNonlocalBVPSolution_of_isImplicitIntegralBVPSolution {m : ℕ} {μ ν a b : ℝ}
    {φ : ℝ → ℝ} {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hδ : ∀ i : Fin m, 0 < δ i) (hτ : ∀ i : Fin m, τ i ∈ Icc a b)
    (hΛ : nonlocalLambda μ ν a b φ lam δ τ ≠ 0)
    (hint : IsImplicitIntegralBVPSolution μ ν a b φ lam δ τ f y)
    (hreg : ∀ g : ℝ → ℝ, MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ g →
      (∀ t ∈ Ioc a b, g t = f t (linearIntegralSolution μ ν a b φ lam δ τ g t) (g t)) →
      EqOn y (linearIntegralSolution μ ν a b φ lam δ τ g) (Icc a b) →
      IsHilferRhsRegular μ ν a b φ g) :
    IsImplicitNonlocalBVPSolution μ ν a b φ lam δ τ f y := by
  obtain ⟨g, hg_mem, hg_fp, hy_eq⟩ :=
    (isImplicitIntegralBVPSolution_def μ ν a b φ lam δ τ f y).mp hint
  exact isImplicitNonlocalBVPSolution_of_integral_witness hab hφ hμ_lo hμ_hi hν₀ hν₁ hδ hτ hΛ
    hg_mem (hreg g hg_mem hg_fp hy_eq) hg_fp hy_eq

/-- Equivalence between `IsImplicitNonlocalBVPSolution` and `IsImplicitIntegralBVPSolution`
under `MapsWeightedSpace` and `IsImplicitLipschitzOn` ($0 \le L < 1$) whenever
`fun t ↦ implicitSlope f t (y t)` satisfies `IsHilferRhsRegular`. -/
theorem isImplicitNonlocalBVPSolution_iff_of_implicitSlope_regular {m : ℕ} {μ ν a b K L : ℝ}
    {φ : ℝ → ℝ} {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hδ : ∀ i : Fin m, 0 < δ i) (hτ : ∀ i : Fin m, τ i ∈ Icc a b)
    (hΛ : nonlocalLambda μ ν a b φ lam δ τ ≠ 0)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f)
    (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hLip : IsImplicitLipschitzOn a b K L f)
    (hreg : IsHilferRhsRegular μ ν a b φ (fun t ↦ implicitSlope f t (y t))) :
    IsImplicitNonlocalBVPSolution μ ν a b φ lam δ τ f y ↔
      IsImplicitIntegralBVPSolution μ ν a b φ lam δ τ f y := by
  refine ⟨isImplicitIntegralBVPSolution_of_isImplicitNonlocalBVPSolution
    hab hφ hμ_lo hμ_hi hν₀ hν₁ hδ hτ hΛ hMap hL₀ hL₁ hLip, fun hint ↦ ?_⟩
  refine isImplicitNonlocalBVPSolution_of_isImplicitIntegralBVPSolution hab hφ hμ_lo hμ_hi hν₀ hν₁
    hδ hτ hΛ hint fun g _ hg_fp hy_eq ↦ isHilferRhsRegular_congr_Ioc hab hreg fun t ht ↦ ?_
  symm; rw [eq_implicitSlope_iff hL₀ hL₁ hLip ht, hy_eq (Ioc_subset_Icc_self ht)]
  exact hg_fp t ht

/-- Unconditional Riemann–Liouville ($\nu = 0$) equivalence between classical solutions of the
implicit nonlocal $\varphi$-Hilfer BVP and solutions of the coupled fractional integral
equation. -/
theorem isImplicitNonlocalBVPSolution_zero_type_iff {m : ℕ} {μ a b K L : ℝ} {φ : ℝ → ℝ}
    {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2)
    (hδ : ∀ i : Fin m, 0 < δ i) (hτ : ∀ i : Fin m, τ i ∈ Icc a b)
    (hΛ : nonlocalLambda μ 0 a b φ lam δ τ ≠ 0)
    (hMap : MapsWeightedSpace (2 - hilferXi μ 0) a b φ f)
    (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hLip : IsImplicitLipschitzOn a b K L f) :
    IsImplicitNonlocalBVPSolution μ 0 a b φ lam δ τ f y ↔
      IsImplicitIntegralBVPSolution μ 0 a b φ lam δ τ f y :=
  isImplicitNonlocalBVPSolution_iff_of_implicitSlope_regular hab hφ hμ_lo hμ_hi le_rfl
    zero_le_one hδ hτ hΛ hMap hL₀ hL₁ hLip (isHilferRhsRegular_zero_type μ a b φ _)

/-! ### 4. Necessity of `IsHilferRhsRegular` when $\nu > 0$ (Theorems 3.1 and 3.2) -/

private noncomputable def sqrtHalf (t : ℝ) : ℝ := Real.sqrt (max (t - 1 / 2) 0)

private lemma continuous_sqrtHalf : Continuous sqrtHalf :=
  Real.continuous_sqrt.comp ((continuous_id.sub continuous_const).max continuous_const)

private lemma caputo_half_nonlocalLambda :
    nonlocalLambda (3 / 2) 1 0 1 id (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ 1) (fun _ ↦ 1 / 2) =
      7 / 8 := by
  have hG2 : Real.Gamma 2 = 1 := by simp
  have hG3 : Real.Gamma 3 = 2 := by simp [Nat.factorial]
  rw [nonlocalLambda_def, hilferXi_one_right, Fin.sum_univ_one]
  simp only [id_eq, sub_zero, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, hG2,
    show (2 : ℝ) + 1 = 3 by norm_num, hG3, show (3 : ℝ) - 1 = (2 : ℕ) by norm_num,
    Real.rpow_natCast]
  norm_num

private lemma psiRL_half_sqrtHalf {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    psiRiemannLiouvilleIntegral (1 / 2) 0 id sqrtHalf t =
      (√Real.pi / 2) * max (t - 1 / 2) 0 := by
  rcases le_or_gt t (1 / 2) with hle | hgt
  · rw [max_eq_right (sub_nonpos.mpr hle), mul_zero]
    rcases ht.1.eq_or_lt with rfl | _
    · exact psiRiemannLiouvilleIntegral_same _ _ _ _
    · rw [psiRiemannLiouvilleIntegral_congr (g := 0) fun s hs ↦ by
        simp [sqrtHalf]; linarith [hs.2, hle], psiRiemannLiouvilleIntegral_zero]
  · have hpos : (0 : ℝ) < t := by linarith
    let F : ℝ → ℝ := fun s ↦ (t - s) ^ ((1 / 2 : ℝ) - 1) * sqrtHalf s
    let p : ℝ → ℝ := fun s ↦ (s - 1 / 2) ^ ((3 / 2 : ℝ) - 1)
    have hF0 : ∀ s ∈ Icc (0 : ℝ) (1 / 2), F s = 0 := fun s hs ↦ by
      dsimp only [F, sqrtHalf]; rw [max_eq_right (by linarith [hs.2]), Real.sqrt_zero, mul_zero]
    have hi1 : IntervalIntegrable F volume 0 (1 / 2) :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr fun s hs ↦ by
        rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs; exact (hF0 s ⟨hs.1.le, hs.2⟩).symm
    have hp_mem : MemPsiWeightedContinuousOn 0 (1 / 2) t id p :=
      MemPsiWeightedContinuousOn.of_continuousOn le_rfl (isPsiScaleOn_id hgt)
        ((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr (by norm_num))
    have hp_int := psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn (μ := 1 / 2)
      (by norm_num) zero_lt_one hgt (isPsiScaleOn_id hgt) hp_mem ⟨hgt.le, le_rfl⟩
    have hG12 := Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    have hi2_p : IntervalIntegrable (fun s ↦ (t - s) ^ ((1 / 2 : ℝ) - 1) * p s) volume (1 / 2) t :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hgt.le).mpr <|
        ((psiRiemannLiouvilleIntegrable_iff.mp hp_int).const_mul (Real.Gamma (1 / 2))).congr
          (ae_of_all _ fun s ↦ by
            simp only [id_eq, deriv_id, one_mul, smul_eq_mul]; field_simp [hG12.ne'])
    have hFp : ∀ s ∈ Icc (1 / 2 : ℝ) t, F s = (t - s) ^ ((1 / 2 : ℝ) - 1) * p s := fun s hs ↦ by
      dsimp only [F, p, sqrtHalf]
      rw [max_eq_left (by linarith [hs.1]), Real.sqrt_eq_rpow]; norm_num
    have hi2 : IntervalIntegrable F volume (1 / 2) t := hi2_p.congr fun s hs ↦ by
      rw [uIoc_of_le hgt.le] at hs; exact (hFp s ⟨hs.1.le, hs.2⟩).symm
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    have hi1_0 : ∫ s in (0 : ℝ)..(1 / 2), F s = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs; exact hF0 s hs]; simp
    have hi2_eq : ∫ s in (1 / 2 : ℝ)..t, F s =
        ∫ s in (1 / 2 : ℝ)..t, (t - s) ^ ((1 / 2 : ℝ) - 1) * p s :=
      intervalIntegral.integral_congr fun s hs ↦ by rw [uIcc_of_le hgt.le] at hs; exact hFp s hs
    have hsub := psiRiemannLiouvilleIntegral_sub_rpow (μ := 1 / 2) (δ := 3 / 2) (a := 1 / 2)
      (b := t) (ψ := id) (by norm_num) (by norm_num) hgt (isPsiScaleOn_id hgt) ⟨hgt, le_rfl⟩
    have hRL0 : psiRiemannLiouvilleIntegral (1 / 2) 0 id sqrtHalf t =
        (Real.Gamma (1 / 2))⁻¹ * ∫ s in (0 : ℝ)..t, F s :=
      (psiRiemannLiouvilleIntegral_eq_inv_gamma_smul_intervalIntegral id sqrtHalf hpos.le).trans
        (by rw [smul_eq_mul]; congr; ext; simp [F])
    have hRL12 : psiRiemannLiouvilleIntegral (1 / 2) (1 / 2) id p t =
        (Real.Gamma (1 / 2))⁻¹ * ∫ s in (1 / 2 : ℝ)..t, (t - s) ^ ((1 / 2 : ℝ) - 1) * p s :=
      (psiRiemannLiouvilleIntegral_eq_inv_gamma_smul_intervalIntegral id p hgt.le).trans
        (by rw [smul_eq_mul]; congr; ext; simp)
    have hG2 : Real.Gamma 2 = 1 := by simp
    have hG32 : Real.Gamma (3 / 2) = √Real.pi / 2 := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]; ring
    rw [show (fun x ↦ (id x - id (1 / 2)) ^ ((3 / 2 : ℝ) - 1)) = p from rfl] at hsub
    rw [hRL0, ← hsplit, hi1_0, zero_add, hi2_eq, ← hRL12, hsub,
      show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num, hG2, hG32,
      div_one, Real.rpow_one, max_eq_left (sub_pos.mpr hgt).le]
    simp only [id_eq]

private lemma memHilferDomain_caputo_deriv_eq {y : ℝ → ℝ}
    (hy_dom : MemHilferDomain (3 / 2) 1 0 1 id y)
    {D : ℝ → ℝ} (hD_eq : EqOn (psiHilferDerivOrder 2 (3 / 2) 1 0 id y) D (Ioo 0 1)) :
    ∃ (c₁ : ℝ) (y_ext : ℝ → ℝ), ContDiff ℝ 1 y_ext ∧ EqOn y y_ext (Ioo 0 1) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, deriv y t = c₁ + psiRiemannLiouvilleIntegral (1 / 2) 0 id D t := by
  have hsc := isPsiScaleOn_id zero_lt_one
  have h2ξ : 2 - hilferXi (3 / 2) 1 = 0 := by rw [hilferXi_one_right, sub_self]
  obtain ⟨-, hdiff₀, hdiff₁, ⟨c₀, hc₀⟩, ⟨c₁, hc₁⟩, γ, hγ, d, hd_mem, hd_eq⟩ :=
    (memHilferDomain_def (3 / 2) 1 0 1 id y).mp hy_dom
  have hu_eq : unitalPsiRiemannLiouvilleIntegral (2 - hilferXi (3 / 2) 1) 0 id y = y := by
    ext t; rw [h2ξ, unitalPsiRiemannLiouvilleIntegral_zero_order]
  rw [hu_eq] at hdiff₀ hc₀; rw [hu_eq, psiDeriv_id] at hdiff₁ hc₁
  rw [hu_eq, iteratedPsiDeriv_two, psiDeriv_id, psiDeriv_id] at hd_eq
  have hd_w : MemWeightedContinuousOn γ 0 1 d :=
    ((memPsiWeightedContinuousOn_iff_comp_psiInvOn zero_lt_one hsc).mp hd_mem).congr fun s hs ↦ by
      simp [psiInvOn_id (Ioc_subset_Icc_self (by simpa using hs))]
  have hd_int : IntervalIntegrable d volume 0 1 :=
    hd_mem.intervalIntegrable hsc hγ ⟨zero_le_one, le_rfl⟩
  let H : ℝ → ℝ := fun t ↦ c₁ + ∫ s in (0 : ℝ)..t, d s
  have hH_int : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, d s) [[(0 : ℝ), 1]] :=
    intervalIntegral.continuousOn_primitive_interval' hd_int left_mem_uIcc
  rw [uIcc_of_le zero_le_one] at hH_int
  let H_ext : ℝ → ℝ := fun t ↦ H (Set.projIcc 0 1 zero_le_one t)
  have hH_ext_cont : Continuous H_ext := (continuousOn_const.add hH_int).comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun t ↦ Subtype.coe_prop _
  let y_ext : ℝ → ℝ := fun t ↦ c₀ + ∫ s in (0 : ℝ)..t, H_ext s
  have hy_ext_deriv : ∀ t : ℝ, HasDerivAt y_ext (H_ext t) t := fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hH_ext_cont.intervalIntegrable 0 t)
      hH_ext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hH_ext_cont.continuousAt).const_add c₀
  have hy_ext_cd : ContDiff ℝ 1 y_ext := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hy_ext_deriv t).differentiableAt, by
      rw [show deriv y_ext = H_ext from funext fun t ↦ (hy_ext_deriv t).deriv]; exact hH_ext_cont⟩
  have hdy_eq_H : ∀ t ∈ Ioo (0 : ℝ) 1, deriv y t = H t := fun t ht ↦ by
    have hftc := riemannLiouvilleIntegral_one_eq_sub_of_hasDeriv_on_Ioo_of_tendsto hγ
      hdiff₁ hc₁ hd_w (fun s hs ↦ hd_eq hs) ht
    rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht.1.le] at hftc
    dsimp only [H]; linarith
  have hy_eq_ext : EqOn y y_ext (Ioo 0 1) := fun t ht ↦ by
    have hlim : Tendsto (fun z ↦ y z - y_ext z) (𝓝[>] 0) (𝓝 0) := by
      simpa [y_ext] using hc₀.sub ((hy_ext_cd.continuous.tendsto 0).mono_left nhdsWithin_le_nhds)
    have hftc := riemannLiouvilleIntegral_one_eq_sub_of_hasDeriv_on_Ioo_of_tendsto hγ
      (V := fun z ↦ y z - y_ext z)
      (fun s hs ↦ (hdiff₀ s hs).sub (hy_ext_deriv s).differentiableAt) hlim
      (MemWeightedContinuousOn.zero_fun γ 0 1) (fun s hs ↦ by
        rw [show deriv (fun z ↦ y z - y_ext z) s = deriv y s - deriv y_ext s from
            deriv_sub (hdiff₀ s hs) (hy_ext_deriv s).differentiableAt,
          (hy_ext_deriv s).deriv, hdy_eq_H s hs]
        simp [H_ext, Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs)]) ht
    rw [show (fun _ : ℝ ↦ (0 : ℝ)) = (0 : ℝ → ℝ) from rfl, riemannLiouvilleIntegral_zero] at hftc
    linarith
  refine ⟨c₁, y_ext, hy_ext_cd, hy_eq_ext, fun t ht ↦ ?_⟩
  have h0 : unitalPsiRiemannLiouvilleIntegral ((1 - (1 : ℝ)) * (((2 : ℕ) : ℝ) - 3 / 2)) 0 id y =
      y := by
    ext s; rw [show (1 - (1 : ℝ)) * (((2 : ℕ) : ℝ) - 3 / 2) = 0 by norm_num,
      unitalPsiRiemannLiouvilleIntegral_zero_order]
  have hD_rl : EqOn (psiRiemannLiouvilleIntegral (1 / 2) 0 id d) D (Ioo 0 1) := fun s hs ↦ by
    rw [← hD_eq hs, psiHilferDerivOrder_def, h0, show (1 : ℝ) * (((2 : ℕ) : ℝ) - 3 / 2) = 1 / 2 by
        norm_num, unitalPsiRiemannLiouvilleIntegral_of_pos (by norm_num),
      iteratedPsiDeriv_two, psiDeriv_id, psiDeriv_id]
    exact psiRiemannLiouvilleIntegral_congr fun z hz ↦ (hd_eq ⟨hz.1, hz.2.trans hs.2⟩).symm
  have hsemi := psiRiemannLiouvilleIntegral_comp_of_memPsiWeightedContinuousOn (μ := 1 / 2)
    (χ := 1 / 2) (γ := γ) (a := 0) (b := 1) (x := t) (ψ := id) (by norm_num) (by norm_num) hγ
    zero_lt_one hsc hd_mem (Ioo_subset_Icc_self ht)
  rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num] at hsemi
  simp_rw [psiRiemannLiouvilleIntegral_id] at hsemi
  rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht.1.le] at hsemi
  rw [hdy_eq_H t ht]; dsimp only [H]; rw [← hsemi, ← psiRiemannLiouvilleIntegral_id]
  exact congrArg (c₁ + ·)
    (psiRiemannLiouvilleIntegral_congr fun s hs ↦ hD_rl ⟨hs.1, hs.2.trans ht.2⟩)

private lemma not_differentiableAt_max_sub_half :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ max (t - 1 / 2) 0) (1 / 2) := by
  intro hdiff
  have h0 : HasDerivWithinAt (fun t : ℝ ↦ max (t - 1 / 2) 0) 0 (Iio (1 / 2)) (1 / 2) :=
    (hasDerivWithinAt_const (1 / 2) (Iio (1 / 2)) (0 : ℝ)).congr
      (fun t ht ↦ max_eq_right (by linarith [mem_Iio.mp ht])) (by norm_num)
  have h1r : HasDerivWithinAt (fun t : ℝ ↦ max (t - 1 / 2) 0) 1 (Ioi (1 / 2)) (1 / 2) :=
    ((hasDerivWithinAt_id (1 / 2) (Ioi (1 / 2))).sub_const (1 / 2)).congr
      (fun t ht ↦ max_eq_left (by linarith [mem_Ioi.mp ht])) (by norm_num)
  have hd0 := (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffWithinAt_Iio (1 / 2))).symm.trans (h0.derivWithin (uniqueDiffWithinAt_Iio (1 / 2)))
  have hd1 := (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffWithinAt_Ioi (1 / 2))).symm.trans (h1r.derivWithin (uniqueDiffWithinAt_Ioi (1 / 2)))
  linarith

private lemma memHilferDomain_caputo_sqrtHalf_contra {y : ℝ → ℝ}
    (hy_dom : MemHilferDomain (3 / 2) 1 0 1 id y) {c₁ c : ℝ} (hc : c ≠ 0) {r : ℝ → ℝ}
    (hr_diff : DifferentiableAt ℝ r (1 / 2))
    (heq : ∀ t ∈ Ioo (0 : ℝ) 1, deriv y t = c₁ + c * max (t - 1 / 2) 0 + r t) : False := by
  have h2ξ : 2 - hilferXi (3 / 2) 1 = 0 := by rw [hilferXi_one_right, sub_self]
  have hdiff₁ := ((memHilferDomain_def (3 / 2) 1 0 1 id y).mp hy_dom).2.2.1 (1 / 2)
    ⟨by norm_num, by norm_num⟩
  have hu_eq : unitalPsiRiemannLiouvilleIntegral (2 - hilferXi (3 / 2) 1) 0 id y = y := by
    ext t; rw [h2ξ, unitalPsiRiemannLiouvilleIntegral_zero_order]
  rw [hu_eq, psiDeriv_id] at hdiff₁
  refine not_differentiableAt_max_sub_half
    ((((hdiff₁.sub_const c₁).sub hr_diff).const_mul c⁻¹).congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
    with t ht
  rw [Pi.sub_apply, heq t ht]; field_simp [hc]; ring

/-- **Erratum 1 counterexample (`main.tex:216`)**: for $\mu = 3/2, \nu = 1, \varphi = \mathrm{id}$,
$h(t) = \sqrt{\max(t - 1/2, 0)} \in C([0, 1]; \mathbb{R}) \subseteq C_{0;\mathrm{id}}([0, 1])$
has $\Lambda = 7/8 > 0$ and continuous integral solution `linearIntegralSolution`, yet fails
`IsHilferRhsRegular` and fails `MemHilferDomain` (differentiability of `deriv y` fails at $1/2$),
so no classical solution of the linear nonlocal BVP exists. -/
theorem thm3_1_counterexample_regularity :
    let h : ℝ → ℝ := fun t ↦ Real.sqrt (max (t - 1 / 2) 0)
    let lam : Fin 1 → ℝ := fun _ ↦ 1; let δ : Fin 1 → ℝ := fun _ ↦ 1
    let τ : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let y₀ := linearIntegralSolution (3 / 2) 1 0 1 id lam δ τ h
    IsPsiScaleOn 0 1 id ∧ Continuous h ∧
      MemPsiWeightedContinuousOn (2 - hilferXi (3 / 2) 1) 0 1 id h ∧
      0 < nonlocalLambda (3 / 2) 1 0 1 id lam δ τ ∧
      ¬ IsHilferRhsRegular (3 / 2) 1 0 1 id h ∧ ¬ MemHilferDomain (3 / 2) 1 0 1 id y₀ ∧
      ¬ IsLinearNonlocalBVPSolution (3 / 2) 1 0 1 id lam δ τ h y₀ ∧
      ¬ ∃ y : ℝ → ℝ, IsLinearNonlocalBVPSolution (3 / 2) 1 0 1 id lam δ τ h y := by
  intro h lam δ τ y₀; have hsc := isPsiScaleOn_id zero_lt_one; have hΛ := caputo_half_nonlocalLambda
  have hh_mem : MemPsiWeightedContinuousOn (2 - hilferXi (3 / 2) 1) 0 1 id h :=
    MemPsiWeightedContinuousOn.of_continuousOn (by rw [hilferXi_one_right, sub_self]) hsc
      continuous_sqrtHalf.continuousOn
  have hno_sol : ¬ ∃ y : ℝ → ℝ, IsLinearNonlocalBVPSolution (3 / 2) 1 0 1 id lam δ τ h y := by
    rintro ⟨y, hy⟩
    obtain ⟨hy_dom, hy_ode, -⟩ := (isLinearNonlocalBVPSolution_def _ _ _ _ _ _ _ _ h y).mp hy
    obtain ⟨c₁, _, _, _, hdy⟩ := memHilferDomain_caputo_deriv_eq hy_dom hy_ode
    exact memHilferDomain_caputo_sqrtHalf_contra hy_dom (c₁ := c₁)
      (by positivity : √Real.pi / 2 ≠ 0) (differentiableAt_const (0 : ℝ)) fun t ht ↦ by
        rw [hdy t ht, show h = sqrtHalf from rfl, psiRL_half_sqrtHalf (Ioo_subset_Icc_self ht),
          add_zero]
  have hno_reg : ¬ IsHilferRhsRegular (3 / 2) 1 0 1 id h := fun hreg ↦
    hno_sol ⟨y₀, isLinearNonlocalBVPSolution_linearIntegralSolution zero_lt_one hsc
      (by norm_num) (by norm_num) zero_le_one le_rfl (fun _ ↦ zero_lt_one)
      (fun _ ↦ ⟨by norm_num, by norm_num⟩) (by rw [hΛ]; norm_num) hh_mem hreg⟩
  have hno_dom : ¬ MemHilferDomain (3 / 2) 1 0 1 id y₀ := by
    intro hy₀_dom; let A := boundaryCoeff (3 / 2) 1 0 1 id lam δ τ h
    have heq_y₀ : ∀ t ∈ Icc (0 : ℝ) 1, y₀ t =
        A * t + ∫ s in (0 : ℝ)..t, psiRiemannLiouvilleIntegral (1 / 2) 0 id h s := fun t ht ↦ by
      dsimp only [y₀, A]; simp only [linearIntegralSolution_apply, hilferXi_one_right, id_eq,
        sub_zero, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm t]
      rcases ht.1.eq_or_lt with rfl | _
      · simp [psiRiemannLiouvilleIntegral_same]
      · rw [show h = sqrtHalf from rfl, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
          ← psiRiemannLiouvilleIntegral_comp_of_continuousOn (μ := 1) (χ := 1 / 2) one_pos
            (by norm_num) zero_lt_one hsc continuous_sqrtHalf.continuousOn ht,
          psiRiemannLiouvilleIntegral_id, riemannLiouvilleIntegral_one,
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1]
    have hI_cont : Continuous (fun s ↦ (√Real.pi / 2) * max (s - 1 / 2) 0) :=
      continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const)
    let F_y₀ : ℝ → ℝ := fun t ↦ A * t + ∫ s in (0 : ℝ)..t, (√Real.pi / 2) * max (s - 1 / 2) 0
    have hy₀_eq_F : EqOn y₀ F_y₀ (Ioo 0 1) := fun t ht ↦ by
      rw [heq_y₀ t (Ioo_subset_Icc_self ht)]
      exact congrArg _ (intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht.1.le] at hs
        rw [show h = sqrtHalf from rfl, psiRL_half_sqrtHalf ⟨hs.1, hs.2.trans ht.2.le⟩])
    exact memHilferDomain_caputo_sqrtHalf_contra hy₀_dom (c₁ := A)
      (by positivity : √Real.pi / 2 ≠ 0) (differentiableAt_const (0 : ℝ)) fun t ht ↦ by
        have hd : HasDerivAt F_y₀ (A + (√Real.pi / 2) * max (t - 1 / 2) 0) t :=
          (((hasDerivAt_id t).const_mul A).congr_deriv (mul_one _)).add
            (intervalIntegral.integral_hasDerivAt_right (hI_cont.intervalIntegrable 0 t)
              hI_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hI_cont.continuousAt)
        rw [Filter.EventuallyEq.deriv_eq (eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) hy₀_eq_F),
          hd.deriv, add_zero]
  exact ⟨hsc, continuous_sqrtHalf, hh_mem, by rw [hΛ]; norm_num, hno_reg, hno_dom,
    fun hy₀ ↦ hno_sol ⟨y₀, hy₀⟩, hno_sol⟩

/-- Explicit continuous $(H1)$-Lipschitz right-hand side
$f(t, u, v) = \sqrt{\max(t - 1/2, 0)} + \frac{1}{100}(\sin u + v)$ exhibiting failure of
classical Caputo solutions without `IsHilferRhsRegular` when $\nu > 0$. -/
noncomputable def sqrtShiftRhs (t u v : ℝ) : ℝ :=
  Real.sqrt (max (t - 1 / 2) 0) + (1 / 100 : ℝ) * (Real.sin u + v)

@[simp] theorem sqrtShiftRhs_apply (t u v : ℝ) :
    sqrtShiftRhs t u v = Real.sqrt (max (t - 1 / 2) 0) + (1 / 100 : ℝ) * (Real.sin u + v) := by
  rfl

/-- For `sqrtShiftRhs` at $\mu = 3/2, \nu = 1, \varphi = \mathrm{id}$, no classical solution
`IsImplicitFDESolution` exists on $(0, 1)$, because any solution satisfies
${}^C\mathcal{D}_{0^+}^{3/2} y = \frac{100}{99}\sqrt{\max(t-1/2,0)} + \frac{1}{99}\sin(y(t))$
whose $(1/2)$-integral fails differentiability at $1/2$. -/
theorem not_exists_isImplicitFDESolution_sqrtShiftRhs :
    ¬ ∃ y : ℝ → ℝ, IsImplicitFDESolution (3 / 2) 1 0 1 id sqrtShiftRhs y := by
  rintro ⟨y, hy_fde⟩
  obtain ⟨hy_dom, hy_ode⟩ := (isImplicitFDESolution_def (3 / 2) 1 0 1 id sqrtShiftRhs y).mp hy_fde
  obtain ⟨c₁, y_ext, hy_ext_cd, hy_eq_ext, hdy⟩ :=
    memHilferDomain_caputo_deriv_eq hy_dom (fun _ _ ↦ rfl)
  let hsin : ℝ → ℝ := fun t ↦ Real.sin (y_ext t); have hsc := isPsiScaleOn_id zero_lt_one
  have hsin_cd : ContDiffOn ℝ 1 hsin (Icc 0 1) := (Real.contDiff_sin.comp hy_ext_cd).contDiffOn
  rcases (isHilferRhsRegular_def (3 / 2) 1 0 1 id hsin).mp (isHilferRhsRegular_of_contDiffOn_one
      (μ := 3 / 2) (ν := 1) (by norm_num) (by norm_num) zero_le_one le_rfl zero_lt_one hsc
      hsin_cd) with h0 | ⟨_, _, _, _, _, hsin_diff, -⟩
  · norm_num at h0
  · rw [show (1 - 1 * (2 - 3 / 2) : ℝ) = 1 / 2 by norm_num] at hsin_diff
    have hD_eq : ∀ s ∈ Ioo (0 : ℝ) 1, psiHilferDerivOrder 2 (3 / 2) 1 0 id y s =
        (100 / 99 : ℝ) * sqrtHalf s + (1 / 99 : ℝ) * hsin s := fun s hs ↦ by
      have hode := hy_ode s hs; rw [sqrtShiftRhs_apply] at hode
      dsimp only [sqrtHalf, hsin]; rw [← hy_eq_ext hs]; linarith
    have hint_sqrt := MemPsiWeightedContinuousOn.of_continuousOn (γ := 0) le_rfl hsc
      continuous_sqrtHalf.continuousOn
    have hint_sin := MemPsiWeightedContinuousOn.of_continuousOn (γ := 0) le_rfl hsc
      hsin_cd.continuousOn
    refine memHilferDomain_caputo_sqrtHalf_contra hy_dom (c₁ := c₁)
      (by positivity : (100 / 99 : ℝ) * (√Real.pi / 2) ≠ 0)
      ((hsin_diff (1 / 2) ⟨by norm_num, by norm_num⟩).const_mul (1 / 99 : ℝ)) fun t ht ↦ ?_
    have ht_cc := Ioo_subset_Icc_self ht
    have hadd := psiRiemannLiouvilleIntegral_add
      ((psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn (μ := 1 / 2) (by norm_num)
        zero_lt_one zero_lt_one hsc hint_sqrt ht_cc).smul (100 / 99 : ℝ))
      ((psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn (μ := 1 / 2) (by norm_num)
        zero_lt_one zero_lt_one hsc hint_sin ht_cc).smul (1 / 99 : ℝ))
    rw [psiRiemannLiouvilleIntegral_const_smul, psiRiemannLiouvilleIntegral_const_smul,
      psiRL_half_sqrtHalf ht_cc, smul_eq_mul, smul_eq_mul] at hadd
    rw [hdy t ht, psiRiemannLiouvilleIntegral_congr fun s hs ↦ hD_eq s ⟨hs.1, hs.2.trans ht.2⟩,
      show (fun s ↦ 100 / 99 * sqrtHalf s + 1 / 99 * hsin s) =
        (100 / 99 : ℝ) • sqrtHalf + (1 / 99 : ℝ) • hsin from rfl, hadd]; ring

/-- **Erratum 1 counterexample (`main.tex:363`)**: `sqrtShiftRhs` is globally continuous on
$\mathbb{R}^3$, maps $C_{0;\mathrm{id}}([0, 1])$ to itself, satisfies `IsImplicitLipschitzOn`
with $K = L = 1/100$, and satisfies $0 < \Lambda$ and $\sigma < 1$, yet admits no classical FDE
solution or classical nonlocal BVP solution for $\mu = 3/2, \nu = 1$. -/
theorem thm3_2_counterexample_classical :
    let lam : Fin 1 → ℝ := fun _ ↦ 1; let δ : Fin 1 → ℝ := fun _ ↦ 1
    let τ : Fin 1 → ℝ := fun _ ↦ 1 / 2
    Continuous (fun p : ℝ × ℝ × ℝ ↦ sqrtShiftRhs p.1 p.2.1 p.2.2) ∧
      MapsWeightedSpace (2 - hilferXi (3 / 2) 1) 0 1 id sqrtShiftRhs ∧
      IsImplicitLipschitzOn 0 1 (1 / 100) (1 / 100) sqrtShiftRhs ∧
      0 < nonlocalLambda (3 / 2) 1 0 1 id lam δ τ ∧
      contractionSigma (3 / 2) 1 0 1 (1 / 100) (1 / 100) id lam δ τ < 1 ∧
      (¬ ∃ y : ℝ → ℝ, IsImplicitFDESolution (3 / 2) 1 0 1 id sqrtShiftRhs y) ∧
      ¬ ∃ y : ℝ → ℝ, IsImplicitNonlocalBVPSolution (3 / 2) 1 0 1 id lam δ τ sqrtShiftRhs y := by
  intro lam δ τ; have hΛ := caputo_half_nonlocalLambda
  have h2ξ : 2 - hilferXi (3 / 2) 1 = 0 := by rw [hilferXi_one_right, sub_self]
  have hcont : Continuous (fun p : ℝ × ℝ × ℝ ↦ sqrtShiftRhs p.1 p.2.1 p.2.2) :=
    (continuous_sqrtHalf.comp continuous_fst).add (continuous_const.mul
      ((Real.continuous_sin.comp (continuous_fst.comp continuous_snd)).add
        (continuous_snd.comp continuous_snd)))
  have hmap : MapsWeightedSpace (2 - hilferXi (3 / 2) 1) 0 1 id sqrtShiftRhs := by
    rw [h2ξ, mapsWeightedSpace_def]; rintro y g hy hg
    obtain ⟨gy, hgyc, hgy⟩ := (memPsiWeightedContinuousOn_iff).mp hy
    obtain ⟨gg, hggc, hgg⟩ := (memPsiWeightedContinuousOn_iff).mp hg
    refine (memPsiWeightedContinuousOn_iff).mpr
      ⟨fun t ↦ sqrtHalf t + (1 / 100 : ℝ) * (Real.sin (gy t) + gg t),
      continuous_sqrtHalf.continuousOn.add
        (continuousOn_const.mul ((Real.continuous_sin.comp_continuousOn hgyc).add hggc)),
      fun t ht ↦ ?_⟩
    dsimp only; rw [Real.rpow_zero, one_smul, sqrtShiftRhs_apply,
      show gy t = y t by simpa using hgy t ht, show gg t = g t by simpa using hgg t ht]; rfl
  have hlip : IsImplicitLipschitzOn 0 1 (1 / 100) (1 / 100) sqrtShiftRhs := by
    rw [isImplicitLipschitzOn_def]; intro t _ x₁ x₂ y₁ y₂
    rw [sqrtShiftRhs_apply, sqrtShiftRhs_apply]
    calc |sqrtHalf t + (1 / 100 : ℝ) * (Real.sin x₁ + y₁) -
            (sqrtHalf t + (1 / 100 : ℝ) * (Real.sin x₂ + y₂))|
        = (1 / 100 : ℝ) * |(Real.sin x₁ - Real.sin x₂) + (y₁ - y₂)| := by
          rw [← abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100), ← abs_mul]; congr 1; ring
      _ ≤ (1 / 100 : ℝ) * (|x₁ - x₂| + |y₁ - y₂|) := mul_le_mul_of_nonneg_left
          ((abs_add_le _ _).trans (add_le_add (Real.abs_sin_sub_sin_le x₁ x₂) le_rfl)) (by norm_num)
      _ = (1 / 100 : ℝ) * |x₁ - x₂| + (1 / 100 : ℝ) * |y₁ - y₂| := by ring
  have hσ : contractionSigma (3 / 2) 1 0 1 (1 / 100) (1 / 100) id lam δ τ < 1 := by
    have h1 : (1 : ℝ) < √Real.pi := Real.lt_sqrt_of_sq_lt (by linarith [Real.two_le_pi])
    have h32 : (1 / 2 : ℝ) < Real.Gamma (3 / 2) := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]; linarith
    have h52 : (3 / 4 : ℝ) < Real.Gamma (5 / 2) := by
      rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]; linarith
    have h72 : (15 / 8 : ℝ) < Real.Gamma (7 / 2) := by
      rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]; linarith
    have hG2 : Real.Gamma 2 = 1 := by simp
    rw [contractionSigma_def, boundaryOmega_def, hilferXi_one_right, hΛ, Fin.sum_univ_one]
    simp only [lam, δ, id_eq, sub_zero, Real.one_rpow, show (2 : ℝ) - 1 = 1 by norm_num,
      Real.Gamma_one, hG2, mul_one, show (2 : ℝ) + 3 / 2 + 1 - 1 = 7 / 2 by norm_num,
      show (2 : ℝ) + 3 / 2 - 1 = 5 / 2 by norm_num, one_div]
    have ha : (Real.Gamma (7 / 2))⁻¹ < 8 / 15 := by
      rw [← one_div, div_lt_iff₀ (by linarith)]; linarith
    have hb : (Real.Gamma (5 / 2))⁻¹ < 4 / 3 := by
      rw [← one_div, div_lt_iff₀ (by linarith)]; linarith
    nlinarith
  exact ⟨hcont, hmap, hlip, by rw [hΛ]; norm_num, hσ,
    not_exists_isImplicitFDESolution_sqrtShiftRhs,
    fun ⟨y, hy⟩ ↦ not_exists_isImplicitFDESolution_sqrtShiftRhs
      ⟨y, ((isImplicitNonlocalBVPSolution_def _ _ _ _ _ _ _ _ _ y).mp hy).1⟩⟩

end Papers.arxiv_2001_08479
