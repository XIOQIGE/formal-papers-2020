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
public import Papers.arxiv_2001_08479.IntegralEquivalence

import PaperLib.Analysis.SpecialFunctions.HilferFractional.PsiHilferComposition
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Papers.arxiv_2001_08479.BVPUlamStability
import Papers.arxiv_2001_08479.Existence
import Papers.arxiv_2001_08479.ImplicitRegularity
import Papers.arxiv_2001_08479.UlamStability

/-!
# Classical Differential Ulam Stability and $\nu > 0$ Regularity Counterexamples

Formalizes the classical-solution Ulam stability theorems corresponding to Section 5
(`Definitions 5.1–5.4`, `Remark 5.1`, `Theorem 5.2`, `Remark 5.3`,
`Theorem 5.4`, and `Remark 5.5` in `main.tex:620–835`):

- Classical generalized Ulam–Hyers and Ulam–Hyers–Rassias implications (`_classical`).
- Unconditional classical FDE and matched-boundary BVP stability at $\nu = 0$.
- General $0 \le \nu \le 1$ classical FDE and BVP stability under `IsHilferRhsRegular` slopes.
- Unconditional Caputo ($\nu = 1$) classical FDE and BVP stability for arbitrary $C^1$ scales
  $\varphi$ and $f \in C^1([a, b] \times \mathbb{R}^2; \mathbb{R})$.
- Explicit counterexamples (`sec5_classical_ulam_counterexample_of_pos_nu`,
  `sec5_bvp_classical_ulam_counterexample_of_pos_nu`) showing that without additional regularity,
  classical Ulam stability fails for $\nu = 1$ even when $f$ satisfies $(H1)$, joint continuity,
  $0 < \Lambda$, $\lambda_i \ge 0$, $\sigma < 1$, and integral Ulam stability.
-/

public section

namespace Papers.arxiv_2001_08479

open Filter Function MeasureTheory PsiHilfer Set
open scoped Topology

/-! ### 1. Generic Classical Uplift and Generalized-Stability Combinators -/

/-- Classical **Remark 5.3 (`main.tex:789–794`)**: classical Ulam–Hyers stability implies
classical generalized Ulam–Hyers stability via $\phi_f(\varepsilon) = C_f \varepsilon$. -/
theorem IsUlamHyersStableClassical.isGeneralizedUlamHyersStableClassical {μ ν a b : ℝ}
    {φ : ℝ → ℝ} {f : ℝ → ℝ → ℝ → ℝ} (h : IsUlamHyersStableClassical μ ν a b φ f) :
    IsGeneralizedUlamHyersStableClassical μ ν a b φ f := by
  obtain ⟨C_f, hC_pos, hstab⟩ := (isUlamHyersStableClassical_def μ ν a b φ f).mp h
  exact (isGeneralizedUlamHyersStableClassical_def μ ν a b φ f).mpr ⟨fun r ↦ C_f * r,
    (continuous_const.mul continuous_id).continuousOn, fun r hr ↦ mul_nonneg hC_pos.le hr,
    mul_zero C_f, hstab⟩

/-- Classical **Remark 5.5 (`main.tex:833–835`)**: classical Ulam–Hyers–Rassias stability implies
classical generalized Ulam–Hyers–Rassias stability by specializing $\varepsilon = 1$. -/
theorem IsUlamHyersRassiasStableClassical.isGeneralizedUlamHyersRassiasStableClassical
    {μ ν a b : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {χ : ℝ → ℝ}
    (h : IsUlamHyersRassiasStableClassical μ ν a b φ f χ) :
    IsGeneralizedUlamHyersRassiasStableClassical μ ν a b φ f χ := by
  obtain ⟨C_fχ, hC_pos, hstab⟩ := (isUlamHyersRassiasStableClassical_def μ ν a b φ f χ).mp h
  refine (isGeneralizedUlamHyersRassiasStableClassical_def μ ν a b φ f χ).mpr
    ⟨C_fχ, hC_pos, fun z hz hres ↦ ?_⟩
  obtain ⟨y, hy, hb⟩ := hstab 1 zero_lt_one z hz (by simpa only [one_mul] using hres)
  exact ⟨y, hy, fun t ht ↦ by simpa only [one_mul] using hb t ht⟩

private lemma isUlamHyersStableClassical_of_integral_uplift {μ ν a b : ℝ} {φ : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} (hstab : IsUlamHyersStable μ ν a b φ f)
    (huplift : ∀ y : ℝ → ℝ,
      IsImplicitIntegralFDESolution μ ν a b φ f y → IsImplicitFDESolution μ ν a b φ f y) :
    IsUlamHyersStableClassical μ ν a b φ f := by
  obtain ⟨C_f, hC_pos, h⟩ := (isUlamHyersStable_def μ ν a b φ f).mp hstab
  refine (isUlamHyersStableClassical_def μ ν a b φ f).mpr
    ⟨C_f, hC_pos, fun ε hε z hz hres ↦ ?_⟩
  obtain ⟨y, hy, hbd⟩ := h ε hε z hz hres
  exact ⟨y, huplift y hy, hbd⟩

private lemma isUlamHyersRassiasStableClassical_of_integral_uplift {μ ν a b : ℝ} {φ : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {χ : ℝ → ℝ} (hstab : IsUlamHyersRassiasStable μ ν a b φ f χ)
    (huplift : ∀ y : ℝ → ℝ,
      IsImplicitIntegralFDESolution μ ν a b φ f y → IsImplicitFDESolution μ ν a b φ f y) :
    IsUlamHyersRassiasStableClassical μ ν a b φ f χ := by
  obtain ⟨C_fχ, hC_pos, h⟩ := (isUlamHyersRassiasStable_def μ ν a b φ f χ).mp hstab
  refine (isUlamHyersRassiasStableClassical_def μ ν a b φ f χ).mpr
    ⟨C_fχ, hC_pos, fun ε hε z hz hres ↦ ?_⟩
  obtain ⟨y, hy, hbd⟩ := h ε hε z hz hres
  exact ⟨y, huplift y hy, hbd⟩

private lemma isBVPUlamHyersStableClassical_of_integral_uplift {m : ℕ} {μ ν a b : ℝ} {φ : ℝ → ℝ}
    {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hstab : IsBVPUlamHyersStable μ ν a b φ lam δ τ f)
    (huplift : ∀ y : ℝ → ℝ,
      IsImplicitIntegralBVPSolution μ ν a b φ lam δ τ f y →
        IsImplicitNonlocalBVPSolution μ ν a b φ lam δ τ f y) :
    IsBVPUlamHyersStableClassical μ ν a b φ lam δ τ f := by
  obtain ⟨C_f, hC_pos, h⟩ := (isBVPUlamHyersStable_def μ ν a b φ lam δ τ f).mp hstab
  refine (isBVPUlamHyersStableClassical_def μ ν a b φ lam δ τ f).mpr
    ⟨C_f, hC_pos, fun ε hε z hz_dom hz_lim hz_a hz_b hres ↦ ?_⟩
  obtain ⟨y, hy, hbd⟩ := h ε hε z hz_dom hz_lim hz_a hz_b hres
  exact ⟨y, huplift y hy, hbd⟩

private lemma isBVPUlamHyersRassiasStableClassical_of_integral_uplift {m : ℕ} {μ ν a b : ℝ}
    {φ : ℝ → ℝ} {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {χ : ℝ → ℝ}
    (hstab : IsBVPUlamHyersRassiasStable μ ν a b φ lam δ τ f χ)
    (huplift : ∀ y : ℝ → ℝ,
      IsImplicitIntegralBVPSolution μ ν a b φ lam δ τ f y →
        IsImplicitNonlocalBVPSolution μ ν a b φ lam δ τ f y) :
    IsBVPUlamHyersRassiasStableClassical μ ν a b φ lam δ τ f χ := by
  obtain ⟨C_fχ, hC_pos, h⟩ := (isBVPUlamHyersRassiasStable_def μ ν a b φ lam δ τ f χ).mp hstab
  refine (isBVPUlamHyersRassiasStableClassical_def μ ν a b φ lam δ τ f χ).mpr
    ⟨C_fχ, hC_pos, fun ε hε z hz_dom hz_lim hz_a hz_b hres ↦ ?_⟩
  obtain ⟨y, hy, hbd⟩ := h ε hε z hz_dom hz_lim hz_a hz_b hres
  exact ⟨y, huplift y hy, hbd⟩

/-! ### 2. Unconditional Zero-Type ($\nu = 0$) Classical FDE and BVP Stability -/

/-- Classical generalized Ulam–Hyers stability (**Remark 5.3**) at $\nu = 0$. -/
theorem isGeneralizedUlamHyersStableClassical_zero_type_of_lipschitz {μ a b K L : ℝ} {φ : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2)
    (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hMap : MapsWeightedSpace (2 - hilferXi μ 0) a b φ f)
    (hLip : IsImplicitLipschitzOn a b K L f) :
    IsGeneralizedUlamHyersStableClassical μ 0 a b φ f :=
  (isUlamHyersStableClassical_zero_type_of_lipschitz hab hφ hμ_lo hμ_hi hK hL₀ hL₁ hMap
    hLip).isGeneralizedUlamHyersStableClassical

/-- Classical generalized Ulam–Hyers–Rassias stability (**Remark 5.5**) at $\nu = 0$. -/
theorem isGeneralizedUlamHyersRassiasStableClassical_zero_type_of_lipschitz {μ a b K L K_star : ℝ}
    {φ : ℝ → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {χ : ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ 0) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (hχ_cont : ContinuousOn χ (Icc a b)) (hχ_nn : ∀ t ∈ Icc a b, 0 ≤ χ t)
    (hχ_mono : MonotoneOn χ (Icc a b)) (hK_star : 0 < K_star)
    (hχ_int : ∀ t ∈ Icc a b, psiRiemannLiouvilleIntegral μ a φ χ t ≤ K_star * χ t) :
    IsGeneralizedUlamHyersRassiasStableClassical μ 0 a b φ f χ :=
  (isUlamHyersRassiasStableClassical_zero_type_of_lipschitz hab hφ hμ_lo hμ_hi hK hL₀ hL₁ hMap
    hLip hχ_cont hχ_nn hχ_mono hK_star hχ_int).isGeneralizedUlamHyersRassiasStableClassical

/-- Classical matched-boundary nonlocal BVP Ulam–Hyers stability at $\nu = 0$ under $(H1)$,
$\Lambda \ne 0$, and $\sigma_{\mathrm{abs}} < 1$. -/
theorem isBVPUlamHyersStableClassical_zero_type_of_contractionSigmaAbs {m : ℕ} {μ a b K L : ℝ}
    {φ : ℝ → ℝ} {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hδ : ∀ i : Fin m, 0 < δ i)
    (hτ : ∀ i : Fin m, τ i ∈ Icc a b) (hΛ : nonlocalLambda μ 0 a b φ lam δ τ ≠ 0) (hK : 0 ≤ K)
    (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hMap : MapsWeightedSpace (2 - hilferXi μ 0) a b φ f)
    (hLip : IsImplicitLipschitzOn a b K L f)
    (hσ : contractionSigmaAbs μ 0 a b K L φ lam δ τ < 1) :
    IsBVPUlamHyersStableClassical μ 0 a b φ lam δ τ f :=
  isBVPUlamHyersStableClassical_of_integral_uplift
    (isBVPUlamHyersStable_of_contractionSigmaAbs hab hφ hμ_lo hμ_hi le_rfl zero_le_one hδ hτ hΛ hK
      hL₀ hL₁ hMap hLip hσ)
    fun _ hy ↦ (isImplicitNonlocalBVPSolution_zero_type_iff hab hφ hμ_lo hμ_hi hδ hτ hΛ hMap hL₀
      hL₁ hLip).mpr hy

/-- Classical matched-boundary nonlocal BVP Ulam–Hyers stability at $\nu = 0$ under $\Lambda > 0$,
$\lambda_i \ge 0$, and $\sigma < 1$. -/
theorem isBVPUlamHyersStableClassical_zero_type_of_contractionSigma_pos {m : ℕ} {μ a b K L : ℝ}
    {φ : ℝ → ℝ} {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hδ : ∀ i : Fin m, 0 < δ i)
    (hτ : ∀ i : Fin m, τ i ∈ Icc a b) (hΛ : 0 < nonlocalLambda μ 0 a b φ lam δ τ)
    (hlam : ∀ i, 0 ≤ lam i) (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ 0) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (hσ : contractionSigma μ 0 a b K L φ lam δ τ < 1) :
    IsBVPUlamHyersStableClassical μ 0 a b φ lam δ τ f := by
  rw [← contractionSigmaAbs_eq_contractionSigma_of_pos μ 0 a b K L φ hΛ hlam] at hσ
  exact isBVPUlamHyersStableClassical_zero_type_of_contractionSigmaAbs hab hφ hμ_lo hμ_hi hδ hτ
    hΛ.ne' hK hL₀ hL₁ hMap hLip hσ

/-- Classical matched-boundary nonlocal BVP Ulam–Hyers–Rassias stability at $\nu = 0$ under
$(H1)$, $\Lambda \ne 0$, $\sigma_{\mathrm{abs}} < 1$, and $\chi(a) > 0$. -/
theorem isBVPUlamHyersRassiasStableClassical_zero_type_of_contractionSigmaAbs {m : ℕ}
    {μ a b K L : ℝ} {φ : ℝ → ℝ} {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {χ : ℝ → ℝ}
    (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2)
    (hδ : ∀ i : Fin m, 0 < δ i) (hτ : ∀ i : Fin m, τ i ∈ Icc a b)
    (hΛ : nonlocalLambda μ 0 a b φ lam δ τ ≠ 0) (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ 0) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (hσ : contractionSigmaAbs μ 0 a b K L φ lam δ τ < 1)
    (hχ_mono : MonotoneOn χ (Icc a b)) (hχa : 0 < χ a) :
    IsBVPUlamHyersRassiasStableClassical μ 0 a b φ lam δ τ f χ :=
  isBVPUlamHyersRassiasStableClassical_of_integral_uplift
    (isBVPUlamHyersRassiasStable_of_contractionSigmaAbs hab hφ hμ_lo hμ_hi le_rfl zero_le_one hδ hτ
      hΛ hK hL₀ hL₁ hMap hLip hσ hχ_mono hχa)
    fun _ hy ↦ (isImplicitNonlocalBVPSolution_zero_type_iff hab hφ hμ_lo hμ_hi hδ hτ hΛ hMap hL₀
      hL₁ hLip).mpr hy

/-- Classical matched-boundary nonlocal BVP Ulam–Hyers–Rassias stability at $\nu = 0$ under
$\Lambda > 0$, $\lambda_i \ge 0$, $\sigma < 1$, and $\chi(a) > 0$. -/
theorem isBVPUlamHyersRassiasStableClassical_zero_type_of_contractionSigma_pos {m : ℕ}
    {μ a b K L : ℝ} {φ : ℝ → ℝ} {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {χ : ℝ → ℝ}
    (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2)
    (hδ : ∀ i : Fin m, 0 < δ i) (hτ : ∀ i : Fin m, τ i ∈ Icc a b)
    (hΛ : 0 < nonlocalLambda μ 0 a b φ lam δ τ) (hlam : ∀ i, 0 ≤ lam i) (hK : 0 ≤ K)
    (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hMap : MapsWeightedSpace (2 - hilferXi μ 0) a b φ f)
    (hLip : IsImplicitLipschitzOn a b K L f) (hσ : contractionSigma μ 0 a b K L φ lam δ τ < 1)
    (hχ_mono : MonotoneOn χ (Icc a b)) (hχa : 0 < χ a) :
    IsBVPUlamHyersRassiasStableClassical μ 0 a b φ lam δ τ f χ := by
  rw [← contractionSigmaAbs_eq_contractionSigma_of_pos μ 0 a b K L φ hΛ hlam] at hσ
  exact isBVPUlamHyersRassiasStableClassical_zero_type_of_contractionSigmaAbs hab hφ hμ_lo hμ_hi
    hδ hτ hΛ.ne' hK hL₀ hL₁ hMap hLip hσ hχ_mono hχa

/-! ### 3. General $0 \le \nu \le 1$ Classical Stability under Regular Implicit Slopes -/

private lemma bvp_regular_uplift {m : ℕ} {μ ν a b K L : ℝ} {φ : ℝ → ℝ} {lam δ τ : Fin m → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2)
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hδ : ∀ i : Fin m, 0 < δ i) (hτ : ∀ i : Fin m, τ i ∈ Icc a b)
    (hΛ : nonlocalLambda μ ν a b φ lam δ τ ≠ 0) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (hreg : ∀ u : ℝ → ℝ, MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ u →
      IsHilferRhsRegular μ ν a b φ (fun t ↦ implicitSlope f t (u t)))
    {y : ℝ → ℝ} (hy_int : IsImplicitIntegralBVPSolution μ ν a b φ lam δ τ f y) :
    IsImplicitNonlocalBVPSolution μ ν a b φ lam δ τ f y := by
  obtain ⟨g, hg_mem, _, hy_eq⟩ := (isImplicitIntegralBVPSolution_def μ ν a b φ lam δ τ f y).mp
    hy_int
  let L_g := linearIntegralSolution μ ν a b φ lam δ τ g
  have hL_mem : MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ L_g :=
    MemPsiWeightedContinuousOn.of_continuousOn (two_sub_hilferXi_nonneg hμ_hi.le hν₁) hφ
      (continuousOn_linearIntegralSolution lam δ τ hμ_lo hμ_hi.le hν₀ hab hφ hg_mem)
  have hreg_y : IsHilferRhsRegular μ ν a b φ (fun t ↦ implicitSlope f t (y t)) :=
    isHilferRhsRegular_congr_Ioc hab (hreg L_g hL_mem) fun t ht ↦ by
      rw [hy_eq (Ioc_subset_Icc_self ht)]
  exact (isImplicitNonlocalBVPSolution_iff_of_implicitSlope_regular hab hφ hμ_lo hμ_hi hν₀ hν₁ hδ
    hτ hΛ hMap hL₀ hL₁ hLip hreg_y).mpr hy_int

/-- Classical Ulam–Hyers stability for general $0 \le \nu \le 1$ under `IsHilferRhsRegular`
implicit slopes. -/
theorem isUlamHyersStableClassical_of_regular {μ ν a b K L : ℝ} {φ : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2)
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (hreg : ∀ u : ℝ → ℝ, MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ u →
      IsHilferRhsRegular μ ν a b φ (fun t ↦ implicitSlope f t (u t))) :
    IsUlamHyersStableClassical μ ν a b φ f :=
  isUlamHyersStableClassical_of_integral_uplift
    (isUlamHyersStable_of_lipschitz hab hφ hμ_lo hμ_hi hν₀ hν₁ hK hL₀ hL₁ hMap hLip)
    fun _ hy ↦ isImplicitFDESolution_of_isImplicitIntegralFDESolution_of_regular hab hφ hμ_lo hμ_hi
      hν₀ hν₁ hL₀ hL₁ hLip hreg hy

/-- Classical generalized Ulam–Hyers stability for general $0 \le \nu \le 1$ under
`IsHilferRhsRegular` implicit slopes. -/
theorem isGeneralizedUlamHyersStableClassical_of_regular {μ ν a b K L : ℝ} {φ : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2)
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (hreg : ∀ u : ℝ → ℝ, MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ u →
      IsHilferRhsRegular μ ν a b φ (fun t ↦ implicitSlope f t (u t))) :
    IsGeneralizedUlamHyersStableClassical μ ν a b φ f :=
  (isUlamHyersStableClassical_of_regular hab hφ hμ_lo hμ_hi hν₀ hν₁ hK hL₀ hL₁ hMap hLip
    hreg).isGeneralizedUlamHyersStableClassical

/-- Classical Ulam–Hyers–Rassias stability for general $0 \le \nu \le 1$ under `IsHilferRhsRegular`
implicit slopes. -/
theorem isUlamHyersRassiasStableClassical_of_regular {μ ν a b K L K_star : ℝ} {φ : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {χ : ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ)
    (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (hχ_cont : ContinuousOn χ (Icc a b)) (hχ_nn : ∀ t ∈ Icc a b, 0 ≤ χ t)
    (hχ_mono : MonotoneOn χ (Icc a b)) (hK_star : 0 < K_star)
    (hχ_int : ∀ t ∈ Icc a b, psiRiemannLiouvilleIntegral μ a φ χ t ≤ K_star * χ t)
    (hreg : ∀ u : ℝ → ℝ, MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ u →
      IsHilferRhsRegular μ ν a b φ (fun t ↦ implicitSlope f t (u t))) :
    IsUlamHyersRassiasStableClassical μ ν a b φ f χ :=
  isUlamHyersRassiasStableClassical_of_integral_uplift
    (isUlamHyersRassiasStable_of_lipschitz hab hφ hμ_lo hμ_hi hν₀ hν₁ hK hL₀ hL₁ hMap hLip
      hχ_cont hχ_nn hχ_mono hK_star hχ_int)
    fun _ hy ↦ isImplicitFDESolution_of_isImplicitIntegralFDESolution_of_regular hab hφ hμ_lo hμ_hi
      hν₀ hν₁ hL₀ hL₁ hLip hreg hy

/-- Classical generalized Ulam–Hyers–Rassias stability for general $0 \le \nu \le 1$ under
`IsHilferRhsRegular` implicit slopes. -/
theorem isGeneralizedUlamHyersRassiasStableClassical_of_regular {μ ν a b K L K_star : ℝ}
    {φ : ℝ → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {χ : ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hK : 0 ≤ K) (hL₀ : 0 ≤ L)
    (hL₁ : L < 1) (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f)
    (hLip : IsImplicitLipschitzOn a b K L f) (hχ_cont : ContinuousOn χ (Icc a b))
    (hχ_nn : ∀ t ∈ Icc a b, 0 ≤ χ t) (hχ_mono : MonotoneOn χ (Icc a b)) (hK_star : 0 < K_star)
    (hχ_int : ∀ t ∈ Icc a b, psiRiemannLiouvilleIntegral μ a φ χ t ≤ K_star * χ t)
    (hreg : ∀ u : ℝ → ℝ, MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ u →
      IsHilferRhsRegular μ ν a b φ (fun t ↦ implicitSlope f t (u t))) :
    IsGeneralizedUlamHyersRassiasStableClassical μ ν a b φ f χ :=
  (isUlamHyersRassiasStableClassical_of_regular hab hφ hμ_lo hμ_hi hν₀ hν₁ hK hL₀ hL₁ hMap hLip
    hχ_cont hχ_nn hχ_mono hK_star hχ_int hreg).isGeneralizedUlamHyersRassiasStableClassical

/-- Classical matched-boundary nonlocal BVP Ulam–Hyers stability for general $0 \le \nu \le 1$
under `IsHilferRhsRegular` implicit slopes and $\sigma_{\mathrm{abs}} < 1$. -/
theorem isBVPUlamHyersStableClassical_of_regular {m : ℕ} {μ ν a b K L : ℝ} {φ : ℝ → ℝ}
    {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hδ : ∀ i : Fin m, 0 < δ i)
    (hτ : ∀ i : Fin m, τ i ∈ Icc a b) (hΛ : nonlocalLambda μ ν a b φ lam δ τ ≠ 0) (hK : 0 ≤ K)
    (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f)
    (hLip : IsImplicitLipschitzOn a b K L f) (hσ : contractionSigmaAbs μ ν a b K L φ lam δ τ < 1)
    (hreg : ∀ u : ℝ → ℝ, MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ u →
      IsHilferRhsRegular μ ν a b φ (fun t ↦ implicitSlope f t (u t))) :
    IsBVPUlamHyersStableClassical μ ν a b φ lam δ τ f :=
  isBVPUlamHyersStableClassical_of_integral_uplift
    (isBVPUlamHyersStable_of_contractionSigmaAbs hab hφ hμ_lo hμ_hi hν₀ hν₁ hδ hτ hΛ hK hL₀ hL₁
      hMap hLip hσ)
    fun _ hy ↦ bvp_regular_uplift hab hφ hμ_lo hμ_hi hν₀ hν₁ hδ hτ hΛ hL₀ hL₁ hMap hLip hreg hy

/-- Classical matched-boundary nonlocal BVP Ulam–Hyers–Rassias stability for general
$0 \le \nu \le 1$ under `IsHilferRhsRegular` implicit slopes and $\sigma_{\mathrm{abs}} < 1$. -/
theorem isBVPUlamHyersRassiasStableClassical_of_regular {m : ℕ} {μ ν a b K L : ℝ} {φ : ℝ → ℝ}
    {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {χ : ℝ → ℝ} (hab : a < b)
    (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hδ : ∀ i : Fin m, 0 < δ i) (hτ : ∀ i : Fin m, τ i ∈ Icc a b)
    (hΛ : nonlocalLambda μ ν a b φ lam δ τ ≠ 0) (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (hσ : contractionSigmaAbs μ ν a b K L φ lam δ τ < 1)
    (hχ_mono : MonotoneOn χ (Icc a b)) (hχa : 0 < χ a)
    (hreg : ∀ u : ℝ → ℝ, MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ u →
      IsHilferRhsRegular μ ν a b φ (fun t ↦ implicitSlope f t (u t))) :
    IsBVPUlamHyersRassiasStableClassical μ ν a b φ lam δ τ f χ :=
  isBVPUlamHyersRassiasStableClassical_of_integral_uplift
    (isBVPUlamHyersRassiasStable_of_contractionSigmaAbs hab hφ hμ_lo hμ_hi hν₀ hν₁ hδ hτ hΛ hK hL₀
      hL₁ hMap hLip hσ hχ_mono hχa)
    fun _ hy ↦ bvp_regular_uplift hab hφ hμ_lo hμ_hi hν₀ hν₁ hδ hτ hΛ hL₀ hL₁ hMap hLip hreg hy

/-! ### 4. Unconditional Caputo ($\nu = 1$) Classical Stability for $C^1$ Right-Hand Sides -/

/-- Unconditional Caputo ($\nu = 1$) classical Ulam–Hyers stability for any $C^1$ scale
$\varphi$ and $f \in C^1([a, b] \times \mathbb{R}^2; \mathbb{R})$ satisfying $(H1)$. -/
theorem isUlamHyersStableClassical_caputo_of_contDiffOn {μ a b K L : ℝ} {φ : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2)
    (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hMap : MapsWeightedSpace (2 - hilferXi μ 1) a b φ f)
    (hLip : IsImplicitLipschitzOn a b K L f)
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (Icc a b ×ˢ univ)) :
    IsUlamHyersStableClassical μ 1 a b φ f :=
  isUlamHyersStableClassical_of_integral_uplift
    (isUlamHyersStable_of_lipschitz hab hφ hμ_lo hμ_hi zero_le_one le_rfl hK hL₀ hL₁ hMap hLip)
    fun _ hy ↦ classical_uplift_caputo_fde_of_contDiffOn hab hφ hμ_lo hμ_hi hL₀ hL₁ hLip hf hy

/-- Unconditional Caputo ($\nu = 1$) classical generalized Ulam–Hyers stability for any $C^1$
scale $\varphi$ and $f \in C^1([a, b] \times \mathbb{R}^2; \mathbb{R})$. -/
theorem isGeneralizedUlamHyersStableClassical_caputo_of_contDiffOn {μ a b K L : ℝ} {φ : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2)
    (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hMap : MapsWeightedSpace (2 - hilferXi μ 1) a b φ f)
    (hLip : IsImplicitLipschitzOn a b K L f)
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (Icc a b ×ˢ univ)) :
    IsGeneralizedUlamHyersStableClassical μ 1 a b φ f :=
  (isUlamHyersStableClassical_caputo_of_contDiffOn hab hφ hμ_lo hμ_hi hK hL₀ hL₁ hMap hLip
    hf).isGeneralizedUlamHyersStableClassical

/-- Unconditional Caputo ($\nu = 1$) classical Ulam–Hyers–Rassias stability for any $C^1$ scale
$\varphi$ and $f \in C^1([a, b] \times \mathbb{R}^2; \mathbb{R})$. -/
theorem isUlamHyersRassiasStableClassical_caputo_of_contDiffOn {μ a b K L K_star : ℝ} {φ : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {χ : ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ)
    (hμ_hi : μ < 2) (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ 1) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (Icc a b ×ˢ univ))
    (hχ_cont : ContinuousOn χ (Icc a b)) (hχ_nn : ∀ t ∈ Icc a b, 0 ≤ χ t)
    (hχ_mono : MonotoneOn χ (Icc a b)) (hK_star : 0 < K_star)
    (hχ_int : ∀ t ∈ Icc a b, psiRiemannLiouvilleIntegral μ a φ χ t ≤ K_star * χ t) :
    IsUlamHyersRassiasStableClassical μ 1 a b φ f χ :=
  isUlamHyersRassiasStableClassical_of_integral_uplift
    (isUlamHyersRassiasStable_of_lipschitz hab hφ hμ_lo hμ_hi zero_le_one le_rfl hK hL₀ hL₁ hMap
      hLip hχ_cont hχ_nn hχ_mono hK_star hχ_int)
    fun _ hy ↦ classical_uplift_caputo_fde_of_contDiffOn hab hφ hμ_lo hμ_hi hL₀ hL₁ hLip hf hy

/-- Unconditional Caputo ($\nu = 1$) classical generalized Ulam–Hyers–Rassias stability for any
$C^1$ scale $\varphi$ and $f \in C^1([a, b] \times \mathbb{R}^2; \mathbb{R})$. -/
theorem isGeneralizedUlamHyersRassiasStableClassical_caputo_of_contDiffOn {μ a b K L K_star : ℝ}
    {φ : ℝ → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {χ : ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ 1) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (Icc a b ×ˢ univ))
    (hχ_cont : ContinuousOn χ (Icc a b)) (hχ_nn : ∀ t ∈ Icc a b, 0 ≤ χ t)
    (hχ_mono : MonotoneOn χ (Icc a b)) (hK_star : 0 < K_star)
    (hχ_int : ∀ t ∈ Icc a b, psiRiemannLiouvilleIntegral μ a φ χ t ≤ K_star * χ t) :
    IsGeneralizedUlamHyersRassiasStableClassical μ 1 a b φ f χ :=
  (isUlamHyersRassiasStableClassical_caputo_of_contDiffOn hab hφ hμ_lo hμ_hi hK hL₀ hL₁ hMap hLip
    hf hχ_cont hχ_nn hχ_mono hK_star hχ_int).isGeneralizedUlamHyersRassiasStableClassical

/-- Unconditional Caputo ($\nu = 1$) classical matched-boundary nonlocal BVP Ulam–Hyers stability
for any $C^1$ scale $\varphi$ and $f \in C^1([a, b] \times \mathbb{R}^2; \mathbb{R})$. -/
theorem isBVPUlamHyersStableClassical_caputo_of_contDiffOn {m : ℕ} {μ a b K L : ℝ} {φ : ℝ → ℝ}
    {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hδ : ∀ i : Fin m, 0 < δ i)
    (hτ : ∀ i : Fin m, τ i ∈ Icc a b) (hΛ : nonlocalLambda μ 1 a b φ lam δ τ ≠ 0) (hK : 0 ≤ K)
    (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hMap : MapsWeightedSpace (2 - hilferXi μ 1) a b φ f)
    (hLip : IsImplicitLipschitzOn a b K L f)
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (Icc a b ×ˢ univ))
    (hσ : contractionSigmaAbs μ 1 a b K L φ lam δ τ < 1) :
    IsBVPUlamHyersStableClassical μ 1 a b φ lam δ τ f :=
  isBVPUlamHyersStableClassical_of_integral_uplift
    (isBVPUlamHyersStable_of_contractionSigmaAbs hab hφ hμ_lo hμ_hi zero_le_one le_rfl hδ hτ hΛ hK
      hL₀ hL₁ hMap hLip hσ)
    fun _ hy ↦ classical_uplift_caputo_bvp_of_contDiffOn hab hφ hμ_lo hμ_hi hδ hτ hΛ hL₀ hL₁ hLip hf
      hy

/-- Signed Caputo ($\nu = 1$) classical matched-boundary BVP Ulam–Hyers stability under
$\Lambda > 0$, $\lambda_i \ge 0$, and $\sigma < 1$. -/
theorem isBVPUlamHyersStableClassical_caputo_of_contDiffOn_of_pos {m : ℕ} {μ a b K L : ℝ}
    {φ : ℝ → ℝ} {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hδ : ∀ i : Fin m, 0 < δ i)
    (hτ : ∀ i : Fin m, τ i ∈ Icc a b) (hΛ : 0 < nonlocalLambda μ 1 a b φ lam δ τ)
    (hlam : ∀ i, 0 ≤ lam i) (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ 1) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (Icc a b ×ˢ univ))
    (hσ : contractionSigma μ 1 a b K L φ lam δ τ < 1) :
    IsBVPUlamHyersStableClassical μ 1 a b φ lam δ τ f := by
  rw [← contractionSigmaAbs_eq_contractionSigma_of_pos μ 1 a b K L φ hΛ hlam] at hσ
  exact isBVPUlamHyersStableClassical_caputo_of_contDiffOn hab hφ hμ_lo hμ_hi hδ hτ hΛ.ne' hK hL₀
    hL₁ hMap hLip hf hσ

/-- Unconditional Caputo ($\nu = 1$) classical matched-boundary nonlocal BVP Ulam–Hyers–Rassias
stability for any $C^1$ scale $\varphi$ and $f \in C^1([a, b] \times \mathbb{R}^2; \mathbb{R})$. -/
theorem isBVPUlamHyersRassiasStableClassical_caputo_of_contDiffOn {m : ℕ} {μ a b K L : ℝ}
    {φ : ℝ → ℝ} {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {χ : ℝ → ℝ} (hab : a < b)
    (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hδ : ∀ i : Fin m, 0 < δ i)
    (hτ : ∀ i : Fin m, τ i ∈ Icc a b) (hΛ : nonlocalLambda μ 1 a b φ lam δ τ ≠ 0) (hK : 0 ≤ K)
    (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hMap : MapsWeightedSpace (2 - hilferXi μ 1) a b φ f)
    (hLip : IsImplicitLipschitzOn a b K L f)
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (Icc a b ×ˢ univ))
    (hσ : contractionSigmaAbs μ 1 a b K L φ lam δ τ < 1)
    (hχ_mono : MonotoneOn χ (Icc a b)) (hχa : 0 < χ a) :
    IsBVPUlamHyersRassiasStableClassical μ 1 a b φ lam δ τ f χ :=
  isBVPUlamHyersRassiasStableClassical_of_integral_uplift
    (isBVPUlamHyersRassiasStable_of_contractionSigmaAbs hab hφ hμ_lo hμ_hi zero_le_one le_rfl hδ hτ
      hΛ hK hL₀ hL₁ hMap hLip hσ hχ_mono hχa)
    fun _ hy ↦ classical_uplift_caputo_bvp_of_contDiffOn hab hφ hμ_lo hμ_hi hδ hτ hΛ hL₀ hL₁ hLip hf
      hy

/-- Signed Caputo ($\nu = 1$) classical matched-boundary BVP Ulam–Hyers–Rassias stability under
$\Lambda > 0$, $\lambda_i \ge 0$, $\sigma < 1$, and $\chi(a) > 0$. -/
theorem isBVPUlamHyersRassiasStableClassical_caputo_of_contDiffOn_of_pos {m : ℕ} {μ a b K L : ℝ}
    {φ : ℝ → ℝ} {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {χ : ℝ → ℝ} (hab : a < b)
    (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hδ : ∀ i : Fin m, 0 < δ i)
    (hτ : ∀ i : Fin m, τ i ∈ Icc a b) (hΛ : 0 < nonlocalLambda μ 1 a b φ lam δ τ)
    (hlam : ∀ i, 0 ≤ lam i) (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ 1) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (Icc a b ×ˢ univ))
    (hσ : contractionSigma μ 1 a b K L φ lam δ τ < 1)
    (hχ_mono : MonotoneOn χ (Icc a b)) (hχa : 0 < χ a) :
    IsBVPUlamHyersRassiasStableClassical μ 1 a b φ lam δ τ f χ := by
  rw [← contractionSigmaAbs_eq_contractionSigma_of_pos μ 1 a b K L φ hΛ hlam] at hσ
  exact isBVPUlamHyersRassiasStableClassical_caputo_of_contDiffOn hab hφ hμ_lo hμ_hi hδ hτ hΛ.ne'
    hK hL₀ hL₁ hMap hLip hf hσ hχ_mono hχa

/-! ### 5. Counterexamples to Classical Ulam Stability when $\nu > 0$ without Regularity -/

private lemma zero_memHilferDomain_caputo : MemHilferDomain (3 / 2) 1 0 1 id 0 :=
  ((memHilferDomain_initialModeProfile (μ := 3 / 2) (ν := 1) zero_lt_one
    (isPsiScaleOn_id zero_lt_one) (by norm_num) (by norm_num) zero_le_one le_rfl 0 0).1).congr_Ioc
    zero_lt_one fun _ _ ↦ by simp [initialModeProfile_apply]

private lemma zero_sqrtShiftRhs_residual (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    |psiHilferDerivOrder 2 (3 / 2) 1 0 id 0 t -
      sqrtShiftRhs t ((0 : ℝ → ℝ) t) (psiHilferDerivOrder 2 (3 / 2) 1 0 id 0 t)| ≤ 1 := by
  rw [psiHilferDerivOrder_zero, Pi.zero_apply, sqrtShiftRhs_apply, Real.sin_zero, zero_add,
    mul_zero, add_zero, zero_sub, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
  exact max_le (by linarith [ht.2]) zero_le_one

/-- **Section 5 counterexample for $\nu > 0$ (`Theorems 5.2, 5.4`, `Remarks 5.3, 5.5`)**: for
`sqrtShiftRhs` at $\mu = 3/2, \nu = 1, \varphi = \mathrm{id}$, all standing hypotheses, joint
continuity, $(H1)$, $0 < \Lambda$, $\sigma < 1$, and integral Ulam–Hyers / Ulam–Hyers–Rassias
stabilities hold, yet all four classical stability predicates (`IsUlamHyersStableClassical`,
`IsGeneralizedUlamHyersStableClassical`, `IsUlamHyersRassiasStableClassical`, and
`IsGeneralizedUlamHyersRassiasStableClassical`) fail because $z \equiv 0$ is a unit-residual
approximate solution while no classical solution `IsImplicitFDESolution` exists. -/
theorem sec5_classical_ulam_counterexample_of_pos_nu :
    let lam : Fin 1 → ℝ := fun _ ↦ 1; let δ : Fin 1 → ℝ := fun _ ↦ 1
    let τ : Fin 1 → ℝ := fun _ ↦ 1 / 2
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ sqrtShiftRhs p.1 p.2.1 p.2.2) (Ioc 0 1 ×ˢ univ) ∧
      MapsWeightedSpace (2 - hilferXi (3 / 2) 1) 0 1 id sqrtShiftRhs ∧
      IsImplicitLipschitzOn 0 1 (1 / 100) (1 / 100) sqrtShiftRhs ∧
      0 < nonlocalLambda (3 / 2) 1 0 1 id lam δ τ ∧
      contractionSigma (3 / 2) 1 0 1 (1 / 100) (1 / 100) id lam δ τ < 1 ∧
      IsUlamHyersStable (3 / 2) 1 0 1 id sqrtShiftRhs ∧
      IsUlamHyersRassiasStable (3 / 2) 1 0 1 id sqrtShiftRhs (fun _ ↦ 1) ∧
      ¬ IsUlamHyersStableClassical (3 / 2) 1 0 1 id sqrtShiftRhs ∧
      ¬ IsGeneralizedUlamHyersStableClassical (3 / 2) 1 0 1 id sqrtShiftRhs ∧
      ¬ IsUlamHyersRassiasStableClassical (3 / 2) 1 0 1 id sqrtShiftRhs (fun _ ↦ 1) ∧
      ¬ IsGeneralizedUlamHyersRassiasStableClassical (3 / 2) 1 0 1 id sqrtShiftRhs (fun _ ↦ 1) := by
  intro lam δ τ
  obtain ⟨hcont, hmap, hlip, hΛ, hσ, hno, _⟩ := thm3_2_counterexample_classical
  have hsc := isPsiScaleOn_id zero_lt_one
  have huh : IsUlamHyersStable (3 / 2) 1 0 1 id sqrtShiftRhs :=
    isUlamHyersStable_of_lipschitz zero_lt_one hsc (by norm_num) (by norm_num) zero_le_one le_rfl
      (by norm_num) (by norm_num) (by norm_num) hmap hlip
  have huhr : IsUlamHyersRassiasStable (3 / 2) 1 0 1 id sqrtShiftRhs (fun _ ↦ 1) :=
    isUlamHyersRassiasStable_of_lipschitz (K_star := 2) zero_lt_one hsc (by norm_num) (by norm_num)
      zero_le_one le_rfl (by norm_num) (by norm_num) (by norm_num) hmap hlip continuousOn_const
      (fun _ _ ↦ zero_le_one) monotoneOn_const (by norm_num) fun t ht ↦ by
        rw [show (fun _ : ℝ ↦ (1 : ℝ)) = fun s ↦ (id s - id 0) ^ ((1 : ℝ) - 1) by ext; simp,
          psiRiemannLiouvilleIntegral_rpow_Icc (by norm_num) zero_lt_one (by norm_num) zero_lt_one
            hsc ht]
        have hG52 : (3 / 4 : ℝ) < Real.Gamma (5 / 2) := by
          have h1 : (1 : ℝ) < √Real.pi := Real.lt_sqrt_of_sq_lt (by linarith [Real.two_le_pi])
          rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
            show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
            Real.Gamma_one_half_eq]
          linarith
        have hG52p : 0 < Real.Gamma (5 / 2) := by linarith
        have hr1 : t ^ ((5 / 2 : ℝ) - 1) ≤ 1 :=
          Real.rpow_le_one ht.1 ht.2 (by norm_num)
        simp only [id_eq, sub_zero, Real.Gamma_one, mul_one]
        rw [show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num]
        calc 1 / Real.Gamma (5 / 2) * t ^ ((5 / 2 : ℝ) - 1)
            ≤ 1 / Real.Gamma (5 / 2) * 1 :=
              mul_le_mul_of_nonneg_left hr1 (div_nonneg zero_le_one hG52p.le)
          _ ≤ 2 := by rw [mul_one, one_div_le hG52p zero_lt_two]; linarith
  refine ⟨hcont.continuousOn, hmap, hlip, hΛ, hσ, huh, huhr, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [isUlamHyersStableClassical_def] at h
    obtain ⟨_, _, hstab⟩ := h
    obtain ⟨y, hy, _⟩ :=
      hstab 1 zero_lt_one 0 zero_memHilferDomain_caputo zero_sqrtShiftRhs_residual
    exact hno ⟨y, hy⟩
  · intro h
    rw [isGeneralizedUlamHyersStableClassical_def] at h
    obtain ⟨_, _, _, _, hstab⟩ := h
    obtain ⟨y, hy, _⟩ :=
      hstab 1 zero_lt_one 0 zero_memHilferDomain_caputo zero_sqrtShiftRhs_residual
    exact hno ⟨y, hy⟩
  · intro h
    rw [isUlamHyersRassiasStableClassical_def] at h
    obtain ⟨_, _, hstab⟩ := h
    obtain ⟨y, hy, _⟩ := hstab 1 zero_lt_one 0 zero_memHilferDomain_caputo
      fun t ht ↦ by simpa only [mul_one] using zero_sqrtShiftRhs_residual t ht
    exact hno ⟨y, hy⟩
  · intro h
    rw [isGeneralizedUlamHyersRassiasStableClassical_def] at h
    obtain ⟨_, _, hstab⟩ := h
    obtain ⟨y, hy, _⟩ := hstab 0 zero_memHilferDomain_caputo zero_sqrtShiftRhs_residual
    exact hno ⟨y, hy⟩

/-- **Section 5 matched-boundary BVP counterexample for $\nu > 0$**: for `sqrtShiftRhs` with
$\mu = 3/2, \nu = 1, \varphi = \mathrm{id}, \lambda_1 = \delta_1 = 1, \tau_1 = 1/2$, matched
integral BVP stability (`IsBVPUlamHyersStable`, `IsBVPUlamHyersRassiasStable`) holds, yet
classical matched-boundary BVP stability (`IsBVPUlamHyersStableClassical`,
`IsBVPUlamHyersRassiasStableClassical`) fails because $z \equiv 0$ satisfies all boundary and
residual hypotheses while no classical BVP solution exists. -/
theorem sec5_bvp_classical_ulam_counterexample_of_pos_nu :
    let lam : Fin 1 → ℝ := fun _ ↦ 1; let δ : Fin 1 → ℝ := fun _ ↦ 1
    let τ : Fin 1 → ℝ := fun _ ↦ 1 / 2
    IsBVPUlamHyersStable (3 / 2) 1 0 1 id lam δ τ sqrtShiftRhs ∧
      IsBVPUlamHyersRassiasStable (3 / 2) 1 0 1 id lam δ τ sqrtShiftRhs (fun _ ↦ 1) ∧
      ¬ IsBVPUlamHyersStableClassical (3 / 2) 1 0 1 id lam δ τ sqrtShiftRhs ∧
      ¬ IsBVPUlamHyersRassiasStableClassical (3 / 2) 1 0 1 id lam δ τ sqrtShiftRhs (fun _ ↦ 1) :=
  by
    intro lam δ τ
    obtain ⟨_, hmap, hlip, hΛ, hσ, _, hno⟩ := thm3_2_counterexample_classical
    have hsc := isPsiScaleOn_id zero_lt_one
    have hbf0 : (0 : ℝ → ℝ) 1 = nonlocalBoundaryFunctional 0 id lam δ τ 0 := by
      simp [nonlocalBoundaryFunctional_def, psiRiemannLiouvilleIntegral_zero]
    refine ⟨isBVPUlamHyersStable_of_contractionSigma_pos zero_lt_one hsc (by norm_num) (by norm_num)
        zero_le_one le_rfl (fun _ ↦ zero_lt_one) (fun _ ↦ ⟨by norm_num, by norm_num⟩) hΛ
        (fun _ ↦ zero_le_one) (by norm_num) (by norm_num) (by norm_num) hmap hlip hσ,
      isBVPUlamHyersRassiasStable_of_contractionSigma_pos zero_lt_one hsc (by norm_num)
        (by norm_num) zero_le_one le_rfl (fun _ ↦ zero_lt_one) (fun _ ↦ ⟨by norm_num, by norm_num⟩)
        hΛ (fun _ ↦ zero_le_one) (by norm_num) (by norm_num) (by norm_num) hmap hlip hσ
        monotoneOn_const zero_lt_one, ?_, ?_⟩
    · intro h
      rw [isBVPUlamHyersStableClassical_def] at h
      obtain ⟨_, _, hstab⟩ := h
      obtain ⟨y, hy, _⟩ := hstab 1 zero_lt_one 0 zero_memHilferDomain_caputo tendsto_const_nhds rfl
        hbf0 zero_sqrtShiftRhs_residual
      exact hno ⟨y, hy⟩
    · intro h
      rw [isBVPUlamHyersRassiasStableClassical_def] at h
      obtain ⟨_, _, hstab⟩ := h
      obtain ⟨y, hy, _⟩ := hstab 1 zero_lt_one 0 zero_memHilferDomain_caputo tendsto_const_nhds rfl
        hbf0 fun t ht ↦ by simpa only [mul_one] using zero_sqrtShiftRhs_residual t ht
      exact hno ⟨y, hy⟩

end Papers.arxiv_2001_08479
