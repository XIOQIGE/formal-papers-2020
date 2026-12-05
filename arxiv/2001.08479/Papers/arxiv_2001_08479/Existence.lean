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
public import Mathlib.Topology.MetricSpace.Contracting

import PaperLib.Analysis.FixedPoint.KrasnoselskiiSum
import PaperLib.Analysis.IntegralEquation.Volterra.PsiFractionalGronwall
import Papers.arxiv_2001_08479.ImplicitRegularity

/-!
# Existence Theory for Nonlocal Generalized Hilfer Implicit FDEs

Formalizes Section 4 (`main.tex:389–615`, `arXiv:2001.08479v1`) under standard Lean axioms:
`operatorP` / `operatorQ`, Step 1–3 estimates (`\eqref{4.1}`–`\eqref{4.8}`), Krasnosel'skii
existence, global Banach uniqueness, signed specialization, classical nonlocal
BVP existence and uniqueness (unconditionally at $\nu = 0$, under `IsHilferRhsRegular` for general
$0 \le \nu \le 1$, and unconditionally at $\nu = 1$ for $C^1$ right-hand sides), and Section 4
counterexamples `thm4_1_counterexample_signed_sigma` and
`thm4_1_counterexample_classical_of_pos_nu` (noting that `\eqref{41}`–`\eqref{42}` require
$|\Lambda|, |\lambda_i|$ unless $\Lambda > 0, \lambda_i \ge 0$, and `main.tex:429` prints
$\varphi(t)$ for $\varphi(b)$ and omits $|\Lambda|^{-1}$ in $\zeta$).
-/

public section

namespace Papers.arxiv_2001_08479

open Filter Function MeasureTheory PsiHilfer Set
open scoped Topology

/-! ### 1. Decomposition Operators `operatorP` and `operatorQ` -/

private lemma mem_implicitSlope {μ ν a b K L : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b)
    (hφ : IsPsiScaleOn a b φ) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (y : PsiWeightedContinuousMap (2 - hilferXi μ ν) a b φ ℝ) :
    MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ (fun s ↦ implicitSlope f s (y s)) :=
  memPsiWeightedContinuousOn_implicitSlope hab hφ hL₀ hL₁ hMap hLip
    (y.memPsiWeightedContinuousOn hφ)

/-- Boundary operator $P(y)(t) = (\varphi(t) - \varphi(a))^{\xi - 1} \tilde{A}(g_y)$. -/
noncomputable def operatorP {m : ℕ} (μ ν : ℝ) {a b : ℝ} {φ : ℝ → ℝ} (hab : a < b)
    (hφ : IsPsiScaleOn a b φ) (lam δ τ : Fin m → ℝ) (f : ℝ → ℝ → ℝ → ℝ)
    (y : PsiWeightedContinuousMap (2 - hilferXi μ ν) a b φ ℝ) :
    PsiWeightedContinuousMap (2 - hilferXi μ ν) a b φ ℝ :=
  PsiWeightedContinuousMap.ofMem hab hφ (memPsiWeightedContinuousOn_sub_rpow_smul
    (γ := 2 - hilferXi μ ν) (δ := hilferXi μ ν) hφ (by linarith)
    (boundaryCoeff μ ν a b φ lam δ τ (fun s ↦ implicitSlope f s (y s))))

theorem operatorP_def {m : ℕ} (μ ν : ℝ) {a b : ℝ} {φ : ℝ → ℝ} (hab : a < b)
    (hφ : IsPsiScaleOn a b φ) (lam δ τ : Fin m → ℝ) (f : ℝ → ℝ → ℝ → ℝ)
    (y : PsiWeightedContinuousMap (2 - hilferXi μ ν) a b φ ℝ) : operatorP μ ν hab hφ lam δ τ f y =
    PsiWeightedContinuousMap.ofMem hab hφ (memPsiWeightedContinuousOn_sub_rpow_smul
      (γ := 2 - hilferXi μ ν) (δ := hilferXi μ ν) hφ (by linarith)
      (boundaryCoeff μ ν a b φ lam δ τ (fun s ↦ implicitSlope f s (y s)))) := by rfl

@[simp] theorem operatorP_apply_of_mem_Ioc {m : ℕ} (μ ν : ℝ) {a b : ℝ} {φ : ℝ → ℝ} (hab : a < b)
    (hφ : IsPsiScaleOn a b φ) (lam δ τ : Fin m → ℝ) (f : ℝ → ℝ → ℝ → ℝ)
    (y : PsiWeightedContinuousMap (2 - hilferXi μ ν) a b φ ℝ) {t : ℝ} (ht : t ∈ Ioc a b) :
    operatorP μ ν hab hφ lam δ τ f y t = (φ t - φ a) ^ (hilferXi μ ν - 1) *
      boundaryCoeff μ ν a b φ lam δ τ (fun s ↦ implicitSlope f s (y s)) := by
  rw [operatorP_def, PsiWeightedContinuousMap.ofMem_apply_of_mem_Ioc hab hφ _ ht, smul_eq_mul]

/-- Volterra integral operator $Q(y) = \mathcal{I}_{a^+}^{\mu; \varphi} g_y$. -/
noncomputable def operatorQ {μ ν a b K L : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b)
    (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hL₀ : 0 ≤ L)
    (hL₁ : L < 1) (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f)
    (hLip : IsImplicitLipschitzOn a b K L f)
    (y : PsiWeightedContinuousMap (2 - hilferXi μ ν) a b φ ℝ) :
    PsiWeightedContinuousMap (2 - hilferXi μ ν) a b φ ℝ :=
  PsiWeightedContinuousMap.ofMem hab hφ (memPsiWeightedContinuousOn_psiRiemannLiouvilleIntegral
    (zero_lt_one.trans hμ_lo) (two_sub_hilferXi_lt_one hμ_lo hμ_hi.le hν₀) hab hφ
    (mem_implicitSlope hab hφ hL₀ hL₁ hMap hLip y))

theorem operatorQ_def {μ ν a b K L : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b)
    (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hL₀ : 0 ≤ L)
    (hL₁ : L < 1) (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f)
    (hLip : IsImplicitLipschitzOn a b K L f)
    (y : PsiWeightedContinuousMap (2 - hilferXi μ ν) a b φ ℝ) :
    operatorQ hab hφ hμ_lo hμ_hi hν₀ hL₀ hL₁ hMap hLip y = PsiWeightedContinuousMap.ofMem hab hφ
      (memPsiWeightedContinuousOn_psiRiemannLiouvilleIntegral (zero_lt_one.trans hμ_lo)
        (two_sub_hilferXi_lt_one hμ_lo hμ_hi.le hν₀) hab hφ
        (memPsiWeightedContinuousOn_implicitSlope hab hφ hL₀ hL₁ hMap hLip
          (y.memPsiWeightedContinuousOn hφ))) := by rfl

@[simp] theorem operatorQ_apply_of_mem_Ioc {μ ν a b K L : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν)
    (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f)
    (hLip : IsImplicitLipschitzOn a b K L f)
    (y : PsiWeightedContinuousMap (2 - hilferXi μ ν) a b φ ℝ) {t : ℝ} (ht : t ∈ Ioc a b) :
    operatorQ hab hφ hμ_lo hμ_hi hν₀ hL₀ hL₁ hMap hLip y t =
      psiRiemannLiouvilleIntegral μ a φ (fun s ↦ implicitSlope f s (y s)) t := by
  rw [operatorQ_def, PsiWeightedContinuousMap.ofMem_apply_of_mem_Ioc hab hφ _ ht]

/-- On $(a, b]$, $(Py + Qy)(t)$ equals `linearIntegralSolution` at $g_y$. -/
theorem operatorP_add_operatorQ_apply_of_mem_Ioc {m : ℕ} {μ ν a b K L : ℝ} {φ : ℝ → ℝ}
    {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (y : PsiWeightedContinuousMap (2 - hilferXi μ ν) a b φ ℝ) {t : ℝ} (ht : t ∈ Ioc a b) :
    (operatorP μ ν hab hφ lam δ τ f y + operatorQ hab hφ hμ_lo hμ_hi hν₀ hL₀ hL₁ hMap hLip y) t =
      linearIntegralSolution μ ν a b φ lam δ τ (fun s ↦ implicitSlope f s (y s)) t := by
  simp [PsiWeightedContinuousMap.add_apply, ht]

/-- Every fixed point $Py + Qy = y$ solves the nonlocal implicit integral BVP on $[a, b]$. -/
theorem isImplicitIntegralBVPSolution_of_fixedPoint {m : ℕ} {μ ν a b K L : ℝ} {φ : ℝ → ℝ}
    {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    {y : PsiWeightedContinuousMap (2 - hilferXi μ ν) a b φ ℝ}
    (hfp : operatorP μ ν hab hφ lam δ τ f y +
      operatorQ hab hφ hμ_lo hμ_hi hν₀ hL₀ hL₁ hMap hLip y = y) :
    IsImplicitIntegralBVPSolution μ ν a b φ lam δ τ f y ∧ IsImplicitIntegralBVPSolution μ ν a b φ
      lam δ τ f (linearIntegralSolution μ ν a b φ lam δ τ (fun s ↦ implicitSlope f s (y s))) := by
  let g := fun s ↦ implicitSlope f s (y s); have hg := mem_implicitSlope hab hφ hL₀ hL₁ hMap hLip y
  have hy_Ioc : ∀ t ∈ Ioc a b, y t = linearIntegralSolution μ ν a b φ lam δ τ g t := fun t ht ↦
    hfp ▸ operatorP_add_operatorQ_apply_of_mem_Ioc hab hφ hμ_lo hμ_hi hν₀ hL₀ hL₁ hMap hLip y ht
  have hfg : ∀ t ∈ Ioc a b, g t = f t (linearIntegralSolution μ ν a b φ lam δ τ g t) (g t) :=
    fun t ht ↦ hy_Ioc t ht ▸ implicitSlope_fixed hL₀ hL₁ hLip ht (y t)
  rw [isImplicitIntegralBVPSolution_def, isImplicitIntegralBVPSolution_def]
  exact ⟨⟨g, hg, hfg, fun t ht ↦ ht.1.eq_or_lt.elim (fun h ↦ by rw [← h, y.apply_of_notMem_Ioc
    (fun h0 ↦ lt_irrefl a h0.1), linearIntegralSolution_at_left a b φ lam δ τ g hμ_lo hμ_hi.le
    hν₀]) fun hta ↦ hy_Ioc t ⟨hta, ht.2⟩⟩, ⟨g, hg, hfg, eqOn_refl _ _⟩⟩

private lemma exists_fixedPoint_of_isImplicitIntegralBVPSolution {m : ℕ} {μ ν a b K L : ℝ}
    {φ : ℝ → ℝ} {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ} (hab : a < b)
    (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν)
    (hτ : ∀ i : Fin m, τ i ∈ Icc a b) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (hu : IsImplicitIntegralBVPSolution μ ν a b φ lam δ τ f u) :
    ∃ U : PsiWeightedContinuousMap (2 - hilferXi μ ν) a b φ ℝ, operatorP μ ν hab hφ lam δ τ f U +
      operatorQ hab hφ hμ_lo hμ_hi hν₀ hL₀ hL₁ hMap hLip U = U ∧ EqOn u U (Icc a b) := by
  obtain ⟨g, hg, hfg, hu_eq⟩ := (isImplicitIntegralBVPSolution_def μ ν a b φ lam δ τ f u).mp hu
  let U := PsiWeightedContinuousMap.ofMem hab hφ ((memPsiWeightedContinuousOn_sub_rpow_smul
    (γ := 2 - hilferXi μ ν) (δ := hilferXi μ ν) hφ (by linarith) (boundaryCoeff μ ν a b φ lam δ
    τ g)).add (memPsiWeightedContinuousOn_psiRiemannLiouvilleIntegral (zero_lt_one.trans hμ_lo)
    (two_sub_hilferXi_lt_one hμ_lo hμ_hi.le hν₀) hab hφ hg))
  have hU : ∀ t ∈ Ioc a b, U t = linearIntegralSolution μ ν a b φ lam δ τ g t := fun _ ht ↦ by
    simp [U, PsiWeightedContinuousMap.ofMem_apply_of_mem_Ioc hab hφ _ ht, smul_eq_mul]
  have hg_eq : EqOn (fun s ↦ implicitSlope f s (U s)) g (Ioc a b) := fun t ht ↦
    ((eq_implicitSlope_iff hL₀ hL₁ hLip ht).mpr (hU t ht ▸ hfg t ht)).symm
  refine ⟨U, PsiWeightedContinuousMap.ext_Ioc hab hφ fun t ht ↦ ?_, fun t ht ↦ ht.1.eq_or_lt.elim
    (fun h ↦ by rw [hu_eq ht, ← h, linearIntegralSolution_at_left a b φ lam δ τ g hμ_lo hμ_hi.le
      hν₀, U.apply_of_notMem_Ioc (fun h0 ↦ lt_irrefl a h0.1)])
    fun hta ↦ (hu_eq ht).trans (hU t ⟨hta, ht.2⟩).symm⟩
  rw [operatorP_add_operatorQ_apply_of_mem_Ioc hab hφ hμ_lo hμ_hi hν₀ hL₀ hL₁ hMap hLip U ht,
    linearIntegralSolution_apply, hU t ht, linearIntegralSolution_apply, boundaryCoeff_def,
    boundaryCoeff_def]
  congr 1
  · congr 2; congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ congrArg (lam i * ·)
        (psiRiemannLiouvilleIntegral_congr fun s hs ↦ hg_eq ⟨hs.1, hs.2.le.trans (hτ i).2⟩)
    · exact psiRiemannLiouvilleIntegral_congr fun s hs ↦ hg_eq ⟨hs.1, hs.2.le⟩
  · exact psiRiemannLiouvilleIntegral_congr fun s hs ↦ hg_eq ⟨hs.1, hs.2.le.trans ht.2⟩

/-! ### 2. Step 1: Weighted Beta Integral Estimates and Closed-Ball Invariance -/

/-- Weighted supremum norm $M = \|f(\cdot, 0, 0)\|_{C_{2 - \xi; \varphi}}$ on $(a, b]$. -/
noncomputable def zeroForcingNorm (μ ν a b : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  psiWeightedContinuousNorm (2 - hilferXi μ ν) a b φ (fun t ↦ f t 0 0)

theorem zeroForcingNorm_def (μ ν a b : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    zeroForcingNorm μ ν a b φ f =
      psiWeightedContinuousNorm (2 - hilferXi μ ν) a b φ (fun t ↦ f t 0 0) := by rfl

theorem zeroForcingNorm_nonneg (μ ν a b : ℝ) (φ : ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ) :
    0 ≤ zeroForcingNorm μ ν a b φ f := psiWeightedContinuousNorm_nonneg _ _ _ _ _

/-- Invariant-ball constant $\zeta_{\mathrm{abs}}$ with $|\Lambda|$, $\Omega_{\mathrm{abs}}$. -/
noncomputable def ballGrowthZetaAbs {m : ℕ} (μ ν a b L : ℝ) (φ : ℝ → ℝ) (lam δ τ : Fin m → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  zeroForcingNorm μ ν a b φ f * Real.Gamma (hilferXi μ ν - 1) * (φ b - φ a) ^ μ / (1 - L) *
    ((φ b - φ a) ^ (hilferXi μ ν - 1) / (Real.Gamma (hilferXi μ ν) *
        |nonlocalLambda μ ν a b φ lam δ τ|) * boundaryOmegaAbs μ ν a b φ lam δ +
      (Real.Gamma (hilferXi μ ν + μ - 1))⁻¹)

theorem ballGrowthZetaAbs_def {m : ℕ} (μ ν a b L : ℝ) (φ : ℝ → ℝ) (lam δ τ : Fin m → ℝ)
    (f : ℝ → ℝ → ℝ → ℝ) : ballGrowthZetaAbs μ ν a b L φ lam δ τ f =
    zeroForcingNorm μ ν a b φ f * Real.Gamma (hilferXi μ ν - 1) * (φ b - φ a) ^ μ / (1 - L) *
      ((φ b - φ a) ^ (hilferXi μ ν - 1) / (Real.Gamma (hilferXi μ ν) *
          |nonlocalLambda μ ν a b φ lam δ τ|) * boundaryOmegaAbs μ ν a b φ lam δ +
        (Real.Gamma (hilferXi μ ν + μ - 1))⁻¹) := by rfl

private lemma hilfer_params_pos {μ ν a b : ℝ} {φ : ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) : 1 < hilferXi μ ν ∧ 0 < φ b - φ a ∧
    0 < Real.Gamma (hilferXi μ ν - 1) ∧ 0 < Real.Gamma (hilferXi μ ν) ∧
    0 < Real.Gamma (hilferXi μ ν + μ - 1) :=
  have hξ := one_lt_hilferXi hμ_lo hμ_hi.le hν₀
  ⟨hξ, hφ.sub_pos ⟨hab, le_rfl⟩, Real.Gamma_pos_of_pos (by linarith),
    Real.Gamma_pos_of_pos (by linarith), Real.Gamma_pos_of_pos (by linarith)⟩

private lemma boundaryOmegaAbs_nonneg {m : ℕ} {μ ν a b : ℝ} {φ : ℝ → ℝ} {lam δ : Fin m → ℝ}
    (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν)
    (hδ : ∀ i : Fin m, 0 < δ i) : 0 ≤ boundaryOmegaAbs μ ν a b φ lam δ := by
  obtain ⟨_, _, _, _, _⟩ := hilfer_params_pos hab hφ hμ_lo hμ_hi hν₀; rw [boundaryOmegaAbs_def]
  exact add_nonneg (Finset.sum_nonneg fun i _ ↦ by
    have := Real.Gamma_pos_of_pos (by linarith [hδ i] : 0 < hilferXi μ ν + μ + δ i - 1)
    positivity) (by positivity)

theorem ballGrowthZetaAbs_nonneg {m : ℕ} {μ ν a b L : ℝ} {φ : ℝ → ℝ} {lam δ τ : Fin m → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2)
    (hν₀ : 0 ≤ ν) (hδ : ∀ i : Fin m, 0 < δ i) (hL₁ : L < 1) :
    0 ≤ ballGrowthZetaAbs μ ν a b L φ lam δ τ f := by
  obtain ⟨_, _, _, _, _⟩ := hilfer_params_pos hab hφ hμ_lo hμ_hi hν₀; have := sub_pos.mpr hL₁
  have := zeroForcingNorm_nonneg μ ν a b φ f
  have := boundaryOmegaAbs_nonneg hab hφ hμ_lo hμ_hi hν₀ (lam := lam) hδ
  rw [ballGrowthZetaAbs_def]; positivity

/-- Pointwise Euler Beta estimate on $[a, b]$ for $\mathcal{I}_{a^+}^{p; \varphi} w$. -/
theorem abs_psiRiemannLiouvilleIntegral_le_of_mem {μ ν p a b t : ℝ} {φ w : ℝ → ℝ} (hab : a < b)
    (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hp : 0 < p)
    (hw : MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ w) (ht : t ∈ Icc a b) :
    |psiRiemannLiouvilleIntegral p a φ w t| ≤ psiWeightedContinuousNorm (2 - hilferXi μ ν) a b φ w
      * (Real.Gamma (hilferXi μ ν - 1) / Real.Gamma (p + hilferXi μ ν - 1)) *
      (φ t - φ a) ^ (p + hilferXi μ ν - 2) := by
  have hξ := one_lt_hilferXi hμ_lo hμ_hi.le hν₀; rcases ht.1.eq_or_lt with rfl | hta
  · have := psiWeightedContinuousNorm_nonneg (2 - hilferXi μ ν) a b φ w
    have := Real.Gamma_pos_of_pos (by linarith : 0 < p + hilferXi μ ν - 1)
    have := Real.rpow_nonneg le_rfl (p + hilferXi μ ν - 2)
    rw [psiRiemannLiouvilleIntegral_same, abs_zero, sub_self]; positivity
  · have hφt : φ t ∈ Ioc (φ a) (φ b) := ⟨hφ.strictMonoOn hab.le ⟨le_rfl, hab.le⟩ ht hta,
      (hφ.strictMonoOn hab.le).monotoneOn ht ⟨hab.le, le_rfl⟩ ht.2⟩
    have hφs := _root_.sub_pos.mpr hφt.1; set Δ := φ t - φ a
    rw [psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral hab hφ ht,
      psiWeightedContinuousNorm_eq_comp_psiInvOn hab hφ]
    have hb := norm_rpow_smul_riemannLiouvilleIntegral_le hp
      (two_sub_hilferXi_lt_one hμ_lo hμ_hi.le hν₀)
      ((memPsiWeightedContinuousOn_iff_comp_psiInvOn hab hφ).mp hw) hφt
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hφs _)] at hb
    calc |riemannLiouvilleIntegral p (φ a) (w ∘ psiInvOn a b φ) (φ t)|
        = Δ ^ (hilferXi μ ν - 2) * (Δ ^ (2 - hilferXi μ ν) *
            |riemannLiouvilleIntegral p (φ a) (w ∘ psiInvOn a b φ) (φ t)|) := by
          rw [← mul_assoc, ← Real.rpow_add hφs,
            show hilferXi μ ν - 2 + (2 - hilferXi μ ν) = 0 by ring, Real.rpow_zero, one_mul]
      _ ≤ Δ ^ (hilferXi μ ν - 2) * (Real.Gamma (1 - (2 - hilferXi μ ν)) /
            Real.Gamma (1 - (2 - hilferXi μ ν) + p) * Δ ^ p *
            weightedContinuousNorm (2 - hilferXi μ ν) (φ a) (φ b) (w ∘ psiInvOn a b φ)) :=
          mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hφs.le _)
      _ = _ := by rw [show 1 - (2 - hilferXi μ ν) = hilferXi μ ν - 1 by ring,
          show hilferXi μ ν - 1 + p = p + hilferXi μ ν - 1 by ring,
          show p + hilferXi μ ν - 2 = (hilferXi μ ν - 2) + p by ring, Real.rpow_add hφs]; ring

private lemma psiWeightedContinuousNorm_implicitSlope_le_ball {μ ν a b K L r : ℝ} {φ : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {y : PsiWeightedContinuousMap (2 - hilferXi μ ν) a b φ ℝ} (hab : a < b)
    (hφ : IsPsiScaleOn a b φ) (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (hy : y ∈ Metric.closedBall 0 r) :
    psiWeightedContinuousNorm (2 - hilferXi μ ν) a b φ (fun s ↦ implicitSlope f s (y s)) ≤
      (K * r + zeroForcingNorm μ ν a b φ f) / (1 - L) := by
  have h1L := sub_pos.mpr hL₁; have hy_n : ‖y‖ ≤ r := by simpa [dist_zero_right] using hy
  have := (norm_nonneg y).trans hy_n; have := zeroForcingNorm_nonneg μ ν a b φ f
  rw [psiWeightedContinuousNorm_le_iff hφ (mem_implicitSlope hab hφ hL₀ hL₁ hMap hLip y)
    (by positivity)]
  intro t ht; have hrp := Real.rpow_pos_of_pos (hφ.sub_pos ht) (2 - hilferXi μ ν)
  have hy_le : (φ t - φ a) ^ (2 - hilferXi μ ν) * |y t| ≤ r := (by
    simpa [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hrp] using
      (y.norm_le_iff hab hφ (norm_nonneg y)).mp le_rfl t ht : _ ≤ ‖y‖).trans hy_n
  have hf0 : (φ t - φ a) ^ (2 - hilferXi μ ν) * |f t 0 0| ≤ zeroForcingNorm μ ν a b φ f := by
    rw [zeroForcingNorm_def]; simpa [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hrp] using
      norm_rpow_smul_le_psiWeightedContinuousNorm hφ hMap.zero_args ht
  rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hrp]
  exact ((mul_le_mul_of_nonneg_left (abs_implicitSlope_le hL₀ hL₁ hLip ht (y t)) hrp.le).trans_eq
    (by ring)).trans ((by gcongr : K / (1 - L) * ((φ t - φ a) ^ (2 - hilferXi μ ν) * |y t|) +
    (1 - L)⁻¹ * ((φ t - φ a) ^ (2 - hilferXi μ ν) * |f t 0 0|) ≤ K / (1 - L) * r + (1 - L)⁻¹ *
    zeroForcingNorm μ ν a b φ f).trans_eq (by rw [inv_eq_one_div]; ring))

private lemma norm_sub_rpow_boundaryCoeff_le {m : ℕ} {μ ν a b : ℝ} {φ : ℝ → ℝ}
    {lam δ τ : Fin m → ℝ} {w : ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ)
    (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hδ : ∀ i : Fin m, 0 < δ i) (hτ : ∀ i : Fin m, τ i ∈ Icc a b)
    (hw : MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ w) :
    psiWeightedContinuousNorm (2 - hilferXi μ ν) a b φ
        (fun t ↦ (φ t - φ a) ^ (hilferXi μ ν - 1) • boundaryCoeff μ ν a b φ lam δ τ w) ≤
      psiWeightedContinuousNorm (2 - hilferXi μ ν) a b φ w * Real.Gamma (hilferXi μ ν - 1) *
        (φ b - φ a) ^ (μ + hilferXi μ ν - 1) / (Real.Gamma (hilferXi μ ν) *
        |nonlocalLambda μ ν a b φ lam δ τ|) * boundaryOmegaAbs μ ν a b φ lam δ := by
  obtain ⟨_, hφba, hGξ1, hGξ, _⟩ := hilfer_params_pos hab hφ hμ_lo hμ_hi hν₀
  set N := psiWeightedContinuousNorm (2 - hilferXi μ ν) a b φ w
  have hN := psiWeightedContinuousNorm_nonneg (2 - hilferXi μ ν) a b φ w
  have := boundaryOmegaAbs_nonneg hab hφ hμ_lo hμ_hi hν₀ (lam := lam) hδ
  have hmono := (hφ.strictMonoOn hab.le).monotoneOn
  have hbc : |boundaryCoeff μ ν a b φ lam δ τ w| ≤ N * Real.Gamma (hilferXi μ ν - 1) *
      (φ b - φ a) ^ (μ + hilferXi μ ν - 2) / (Real.Gamma (hilferXi μ ν) *
      |nonlocalLambda μ ν a b φ lam δ τ|) * boundaryOmegaAbs μ ν a b φ lam δ := by
    have hsum : |∑ i : Fin m, lam i * psiRiemannLiouvilleIntegral (μ + δ i) a φ w (τ i)| ≤
        N * Real.Gamma (hilferXi μ ν - 1) * (φ b - φ a) ^ (μ + hilferXi μ ν - 2) *
          ∑ i : Fin m, |lam i| * (φ b - φ a) ^ δ i / Real.Gamma (hilferXi μ ν + μ + δ i - 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hrpow : (φ (τ i) - φ a) ^ (μ + δ i + hilferXi μ ν - 2) ≤
          (φ b - φ a) ^ (μ + hilferXi μ ν - 2) * (φ b - φ a) ^ δ i :=
        (Real.rpow_le_rpow (sub_nonneg.mpr (hmono ⟨le_rfl, hab.le⟩ (hτ i) (hτ i).1))
          (sub_le_sub_right (hmono (hτ i) ⟨hab.le, le_rfl⟩ (hτ i).2) _)
          (by linarith [hδ i])).trans_eq (by rw [← Real.rpow_add hφba]; congr 1; ring)
      have hi := abs_psiRiemannLiouvilleIntegral_le_of_mem hab hφ hμ_lo hμ_hi hν₀
        (by linarith [hδ i] : 0 < μ + δ i) hw (hτ i)
      rw [show μ + δ i + hilferXi μ ν - 1 = hilferXi μ ν + μ + δ i - 1 by ring] at hi
      have hGi := Real.Gamma_pos_of_pos (by linarith [hδ i] : 0 < hilferXi μ ν + μ + δ i - 1)
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_left hrpow
        (mul_nonneg hN (div_nonneg hGξ1.le hGi.le)))) (abs_nonneg _)).trans_eq (by ring)
    have hb : |psiRiemannLiouvilleIntegral μ a φ w b| ≤ N * Real.Gamma (hilferXi μ ν - 1) *
        (φ b - φ a) ^ (μ + hilferXi μ ν - 2) * (Real.Gamma (hilferXi μ ν + μ - 1))⁻¹ :=
      (abs_psiRiemannLiouvilleIntegral_le_of_mem hab hφ hμ_lo hμ_hi hν₀ (zero_lt_one.trans hμ_lo)
        hw ⟨hab.le, le_rfl⟩).trans_eq (by
          rw [show μ + hilferXi μ ν - 1 = hilferXi μ ν + μ - 1 by ring, div_eq_mul_inv]; ring)
    have h1 := (abs_sub _ _).trans (add_le_add hsum hb)
    rw [← mul_add, ← boundaryOmegaAbs_def] at h1
    rw [boundaryCoeff_def, abs_mul, abs_inv, abs_mul, abs_of_pos hGξ]
    exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
      (by rw [div_eq_mul_inv, mul_comm (Real.Gamma (hilferXi μ ν)) _]; ring)
  rw [psiWeightedContinuousNorm_le_iff hφ (memPsiWeightedContinuousOn_sub_rpow_smul
    (γ := 2 - hilferXi μ ν) (δ := hilferXi μ ν) hφ (by linarith) _) (by positivity)]
  intro t ht; have hφt := hφ.sub_pos ht
  rw [smul_eq_mul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos hφt _), abs_of_pos (Real.rpow_pos_of_pos hφt _), ← mul_assoc,
    ← Real.rpow_add hφt, show 2 - hilferXi μ ν + (hilferXi μ ν - 1) = 1 by ring, Real.rpow_one]
  exact (mul_le_mul (sub_le_sub_right (hmono (Ioc_subset_Icc_self ht) ⟨hab.le, le_rfl⟩ ht.2) _)
    hbc (abs_nonneg _) hφba.le).trans_eq (by
      rw [show μ + hilferXi μ ν - 1 = (μ + hilferXi μ ν - 2) + 1 by ring, Real.rpow_add hφba,
        Real.rpow_one]; ring)

/-- Weighted norm bound on $Px$ for $x \in \overline{B}_r(0)$ (`\eqref{4.5}`). -/
theorem norm_operatorP_le {m : ℕ} {μ ν a b K L r : ℝ} {φ : ℝ → ℝ} {lam δ τ : Fin m → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} {x : PsiWeightedContinuousMap (2 - hilferXi μ ν) a b φ ℝ} (hab : a < b)
    (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν)
    (hδ : ∀ i : Fin m, 0 < δ i) (hτ : ∀ i : Fin m, τ i ∈ Icc a b)
    (hΛ : nonlocalLambda μ ν a b φ lam δ τ ≠ 0) (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (hx : x ∈ Metric.closedBall 0 r) :
    ‖operatorP μ ν hab hφ lam δ τ f x‖ ≤ (φ b - φ a) ^ (μ + hilferXi μ ν - 1) *
      Real.Gamma (hilferXi μ ν - 1) / (|nonlocalLambda μ ν a b φ lam δ τ| *
      Real.Gamma (hilferXi μ ν)) * ((K * r + zeroForcingNorm μ ν a b φ f) / (1 - L)) *
      boundaryOmegaAbs μ ν a b φ lam δ := by
  obtain ⟨_, _, _, hGξ, _⟩ := hilfer_params_pos hab hφ hμ_lo hμ_hi hν₀
  have h1L := sub_pos.mpr hL₁; have hΛp := abs_pos.mpr hΛ
  have := boundaryOmegaAbs_nonneg hab hφ hμ_lo hμ_hi hν₀ (lam := lam) hδ
  have hb := psiWeightedContinuousNorm_implicitSlope_le_ball hab hφ hK hL₀ hL₁ hMap hLip hx
  rw [operatorP_def, PsiWeightedContinuousMap.norm_ofMem]
  refine (norm_sub_rpow_boundaryCoeff_le hab hφ hμ_lo hμ_hi hν₀ hδ hτ
    (mem_implicitSlope hab hφ hL₀ hL₁ hMap hLip x)).trans ?_
  calc _ ≤ (K * r + zeroForcingNorm μ ν a b φ f) / (1 - L) * Real.Gamma (hilferXi μ ν - 1) *
        (φ b - φ a) ^ (μ + hilferXi μ ν - 1) /
        (Real.Gamma (hilferXi μ ν) * |nonlocalLambda μ ν a b φ lam δ τ|) *
        boundaryOmegaAbs μ ν a b φ lam δ := by gcongr
    _ = _ := by field_simp [h1L.ne', hGξ.ne', hΛp.ne']

/-- Weighted norm bound on $Qy$ for $y \in \overline{B}_r(0)$ (`\eqref{4.6}`). -/
theorem norm_operatorQ_le {μ ν a b K L r : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    {y : PsiWeightedContinuousMap (2 - hilferXi μ ν) a b φ ℝ} (hab : a < b)
    (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hK : 0 ≤ K)
    (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f)
    (hLip : IsImplicitLipschitzOn a b K L f) (hy : y ∈ Metric.closedBall 0 r) :
    ‖operatorQ hab hφ hμ_lo hμ_hi hν₀ hL₀ hL₁ hMap hLip y‖ ≤ (φ b - φ a) ^ μ *
      Real.Gamma (hilferXi μ ν - 1) / ((1 - L) * Real.Gamma (hilferXi μ ν + μ - 1)) *
      (K * r + zeroForcingNorm μ ν a b φ f) := by
  obtain ⟨_, _, _, _, hGμ⟩ := hilfer_params_pos hab hφ hμ_lo hμ_hi hν₀
  have h1L := sub_pos.mpr hL₁; rw [operatorQ_def, PsiWeightedContinuousMap.norm_ofMem]
  refine (psiWeightedContinuousNorm_psiRiemannLiouvilleIntegral_le (zero_lt_one.trans hμ_lo)
    (two_sub_hilferXi_lt_one hμ_lo hμ_hi.le hν₀) hab hφ
    (mem_implicitSlope hab hφ hL₀ hL₁ hMap hLip y)).trans ?_
  rw [show 1 - (2 - hilferXi μ ν) = hilferXi μ ν - 1 by ring,
    show hilferXi μ ν - 1 + μ = hilferXi μ ν + μ - 1 by ring]
  exact (mul_le_mul_of_nonneg_left (psiWeightedContinuousNorm_implicitSlope_le_ball hab hφ hK hL₀
    hL₁ hMap hLip hy) (by positivity)).trans_eq (by field_simp [h1L.ne', hGμ.ne'])

/-- Norm-sum invariance $\|Px\| + \|Qy\| \le r$ when $\sigma_{\mathrm{abs}} < 1$ and
$r \ge \zeta_{\mathrm{abs}} / (1 - \sigma_{\mathrm{abs}})$. -/
theorem norm_operatorP_add_norm_operatorQ_le {m : ℕ} {μ ν a b K L r : ℝ} {φ : ℝ → ℝ}
    {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    {x y : PsiWeightedContinuousMap (2 - hilferXi μ ν) a b φ ℝ} (hab : a < b)
    (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν)
    (hδ : ∀ i : Fin m, 0 < δ i) (hτ : ∀ i : Fin m, τ i ∈ Icc a b)
    (hΛ : nonlocalLambda μ ν a b φ lam δ τ ≠ 0) (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (hσ : contractionSigmaAbs μ ν a b K L φ lam δ τ < 1)
    (hr : ballGrowthZetaAbs μ ν a b L φ lam δ τ f /
      (1 - contractionSigmaAbs μ ν a b K L φ lam δ τ) ≤ r)
    (hx : x ∈ Metric.closedBall 0 r) (hy : y ∈ Metric.closedBall 0 r) :
    ‖operatorP μ ν hab hφ lam δ τ f x‖ +
      ‖operatorQ hab hφ hμ_lo hμ_hi hν₀ hL₀ hL₁ hMap hLip y‖ ≤ r := by
  obtain ⟨_, hφba, _, hGξ, hGμ⟩ := hilfer_params_pos hab hφ hμ_lo hμ_hi hν₀
  have h1L := sub_pos.mpr hL₁; have hΛp := abs_pos.mpr hΛ
  have hcomb : ‖operatorP μ ν hab hφ lam δ τ f x‖ +
      ‖operatorQ hab hφ hμ_lo hμ_hi hν₀ hL₀ hL₁ hMap hLip y‖ ≤ r * contractionSigmaAbs μ ν a b K L
      φ lam δ τ + ballGrowthZetaAbs μ ν a b L φ lam δ τ f := by
    refine (add_le_add (norm_operatorP_le hab hφ hμ_lo hμ_hi hν₀ hδ hτ hΛ hK hL₀ hL₁ hMap hLip hx)
      (norm_operatorQ_le hab hφ hμ_lo hμ_hi hν₀ hK hL₀ hL₁ hMap hLip hy)).trans_eq ?_
    rw [show μ + hilferXi μ ν - 1 = μ + (hilferXi μ ν - 1) by ring, Real.rpow_add hφba,
      contractionSigmaAbs_def, ballGrowthZetaAbs_def]
    field_simp [h1L.ne', hGξ.ne', hGμ.ne', hΛp.ne']
  linarith [(div_le_iff₀ (sub_pos.mpr hσ)).mp hr]

/-- Closed-ball invariance $Px + Qy \in \overline{B}_r(0)$ for $x, y \in \overline{B}_r(0)$. -/
theorem operatorP_add_operatorQ_mem_closedBall {m : ℕ} {μ ν a b K L r : ℝ} {φ : ℝ → ℝ}
    {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    {x y : PsiWeightedContinuousMap (2 - hilferXi μ ν) a b φ ℝ} (hab : a < b)
    (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν)
    (hδ : ∀ i : Fin m, 0 < δ i) (hτ : ∀ i : Fin m, τ i ∈ Icc a b)
    (hΛ : nonlocalLambda μ ν a b φ lam δ τ ≠ 0) (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (hσ : contractionSigmaAbs μ ν a b K L φ lam δ τ < 1)
    (hr : ballGrowthZetaAbs μ ν a b L φ lam δ τ f /
      (1 - contractionSigmaAbs μ ν a b K L φ lam δ τ) ≤ r)
    (hx : x ∈ Metric.closedBall 0 r) (hy : y ∈ Metric.closedBall 0 r) :
    operatorP μ ν hab hφ lam δ τ f x +
      operatorQ hab hφ hμ_lo hμ_hi hν₀ hL₀ hL₁ hMap hLip y ∈ Metric.closedBall 0 r :=
  Metric.mem_closedBall.mpr ((dist_zero_right _).trans_le ((norm_add_le _ _).trans
    (norm_operatorP_add_norm_operatorQ_le hab hφ hμ_lo hμ_hi hν₀ hδ hτ hΛ hK hL₀ hL₁ hMap hLip hσ
      hr hx hy)))

/-! ### 3. Step 2: Contraction of `operatorP` and `operatorP + operatorQ` -/

private lemma psiWeightedContinuousNorm_implicitSlope_sub_le {μ ν a b K L : ℝ} {φ : ℝ → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hK : 0 ≤ K) (hL₀ : 0 ≤ L)
    (hL₁ : L < 1) (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f)
    (hLip : IsImplicitLipschitzOn a b K L f)
    (y₁ y₂ : PsiWeightedContinuousMap (2 - hilferXi μ ν) a b φ ℝ) :
    psiWeightedContinuousNorm (2 - hilferXi μ ν) a b φ
        (fun s ↦ implicitSlope f s (y₁ s) - implicitSlope f s (y₂ s)) ≤ K / (1 - L) * ‖y₁ - y₂‖
    := by
  have h1L := sub_pos.mpr hL₁
  rw [psiWeightedContinuousNorm_le_iff hφ ((mem_implicitSlope hab hφ hL₀ hL₁ hMap hLip y₁).sub
    (mem_implicitSlope hab hφ hL₀ hL₁ hMap hLip y₂)) (by positivity)]
  intro t ht; have hrp := Real.rpow_pos_of_pos (hφ.sub_pos ht) (2 - hilferXi μ ν)
  have hy_sub : (φ t - φ a) ^ (2 - hilferXi μ ν) * |y₁ t - y₂ t| ≤ ‖y₁ - y₂‖ := by
    simpa [PsiWeightedContinuousMap.sub_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_pos hrp] using ((y₁ - y₂).norm_le_iff hab hφ (norm_nonneg _)).mp le_rfl t ht
  rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hrp]
  exact ((mul_le_mul_of_nonneg_left (abs_implicitSlope_sub_le hL₀ hL₁ hLip ht (y₁ t) (y₂ t))
    hrp.le).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hy_sub (div_nonneg hK h1L.le))

private lemma boundaryCoeff_sub_eq {m : ℕ} {μ ν a b : ℝ} {φ : ℝ → ℝ} {lam δ τ : Fin m → ℝ}
    {w₁ w₂ : ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2)
    (hν₀ : 0 ≤ ν) (hδ : ∀ i : Fin m, 0 < δ i) (hτ : ∀ i : Fin m, τ i ∈ Icc a b)
    (hw₁ : MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ w₁)
    (hw₂ : MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ w₂) :
    boundaryCoeff μ ν a b φ lam δ τ w₁ - boundaryCoeff μ ν a b φ lam δ τ w₂ =
      boundaryCoeff μ ν a b φ lam δ τ (fun s ↦ w₁ s - w₂ s) := by
  have hint := fun {p : ℝ} (hp : 0 < p) {t : ℝ} (ht : t ∈ Icc a b) {w : ℝ → ℝ}
    (hw : MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ w) ↦
    psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn hp
      (two_sub_hilferXi_lt_one hμ_lo hμ_hi.le hν₀) hab hφ hw ht
  rw [boundaryCoeff_def, boundaryCoeff_def, boundaryCoeff_def, ← mul_sub]; congr 1
  rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ ↦ by
      rw [← mul_sub, ← psiRiemannLiouvilleIntegral_sub (hint (by linarith [hδ i]) (hτ i) hw₁)
        (hint (by linarith [hδ i]) (hτ i) hw₂)],
    ← psiRiemannLiouvilleIntegral_sub (hint (zero_lt_one.trans hμ_lo) ⟨hab.le, le_rfl⟩ hw₁)
      (hint (zero_lt_one.trans hμ_lo) ⟨hab.le, le_rfl⟩ hw₂)]; rfl

/-- Global Lipschitz bound on $P$ with explicit boundary constant $\sigma_P$. -/
theorem norm_operatorP_sub_le_explicit {m : ℕ} {μ ν a b K L : ℝ} {φ : ℝ → ℝ}
    {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hδ : ∀ i : Fin m, 0 < δ i)
    (hτ : ∀ i : Fin m, τ i ∈ Icc a b) (hΛ : nonlocalLambda μ ν a b φ lam δ τ ≠ 0)
    (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (y₁ y₂ : PsiWeightedContinuousMap (2 - hilferXi μ ν) a b φ ℝ) :
    ‖operatorP μ ν hab hφ lam δ τ f y₁ - operatorP μ ν hab hφ lam δ τ f y₂‖ ≤
      K * Real.Gamma (hilferXi μ ν - 1) * (φ b - φ a) ^ μ / (1 - L) *
        ((φ b - φ a) ^ (hilferXi μ ν - 1) / (Real.Gamma (hilferXi μ ν) *
          |nonlocalLambda μ ν a b φ lam δ τ|) * boundaryOmegaAbs μ ν a b φ lam δ) *
        ‖y₁ - y₂‖ := by
  obtain ⟨_, hφba, _, hGξ, _⟩ := hilfer_params_pos hab hφ hμ_lo hμ_hi hν₀
  have h1L := sub_pos.mpr hL₁; have hΛp := abs_pos.mpr hΛ
  have := boundaryOmegaAbs_nonneg hab hφ hμ_lo hμ_hi hν₀ (lam := lam) hδ
  have hg₁ := mem_implicitSlope hab hφ hL₀ hL₁ hMap hLip y₁
  have hg₂ := mem_implicitSlope hab hφ hL₀ hL₁ hMap hLip y₂
  let P := operatorP μ ν hab hφ lam δ τ f
  rw [(P y₁ - P y₂).norm_eq_psiWeightedContinuousNorm hab hφ, psiWeightedContinuousNorm_congr
    fun t ht ↦ by rw [PsiWeightedContinuousMap.sub_apply, operatorP_apply_of_mem_Ioc _ _ _ _ _ _ _
      _ _ ht, operatorP_apply_of_mem_Ioc _ _ _ _ _ _ _ _ _ ht, ← mul_sub,
      boundaryCoeff_sub_eq hab hφ hμ_lo hμ_hi hν₀ hδ hτ hg₁ hg₂]]
  have hb := psiWeightedContinuousNorm_implicitSlope_sub_le hab hφ hK hL₀ hL₁ hMap hLip y₁ y₂
  refine (norm_sub_rpow_boundaryCoeff_le hab hφ hμ_lo hμ_hi hν₀ hδ hτ (hg₁.sub hg₂)).trans ?_
  calc _ ≤ (K / (1 - L) * ‖y₁ - y₂‖) * Real.Gamma (hilferXi μ ν - 1) *
        (φ b - φ a) ^ (μ + hilferXi μ ν - 1) /
        (Real.Gamma (hilferXi μ ν) * |nonlocalLambda μ ν a b φ lam δ τ|) *
        boundaryOmegaAbs μ ν a b φ lam δ := by gcongr
    _ = _ := by
      rw [show μ + hilferXi μ ν - 1 = μ + (hilferXi μ ν - 1) by ring, Real.rpow_add hφba]
      field_simp [h1L.ne', hGξ.ne', hΛp.ne']

/-- Global Lipschitz bound on $Q$ with explicit Volterra constant $\sigma_Q$. -/
theorem norm_operatorQ_sub_le {μ ν a b K L : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν)
    (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f)
    (hLip : IsImplicitLipschitzOn a b K L f)
    (y₁ y₂ : PsiWeightedContinuousMap (2 - hilferXi μ ν) a b φ ℝ) :
    ‖operatorQ hab hφ hμ_lo hμ_hi hν₀ hL₀ hL₁ hMap hLip y₁ -
        operatorQ hab hφ hμ_lo hμ_hi hν₀ hL₀ hL₁ hMap hLip y₂‖ ≤
      K * Real.Gamma (hilferXi μ ν - 1) * (φ b - φ a) ^ μ /
        ((1 - L) * Real.Gamma (hilferXi μ ν + μ - 1)) * ‖y₁ - y₂‖ := by
  obtain ⟨_, _, _, _, hGμ⟩ := hilfer_params_pos hab hφ hμ_lo hμ_hi hν₀
  have h1L := sub_pos.mpr hL₁; have hγ := two_sub_hilferXi_lt_one hμ_lo hμ_hi.le hν₀
  have hg₁ := mem_implicitSlope hab hφ hL₀ hL₁ hMap hLip y₁
  have hg₂ := mem_implicitSlope hab hφ hL₀ hL₁ hMap hLip y₂
  let Q := operatorQ hab hφ hμ_lo hμ_hi hν₀ hL₀ hL₁ hMap hLip
  rw [(Q y₁ - Q y₂).norm_eq_psiWeightedContinuousNorm hab hφ, psiWeightedContinuousNorm_congr
    fun t ht ↦ by
      have hi : ∀ {w : ℝ → ℝ}, MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ w →
          PsiRiemannLiouvilleIntegrable μ a φ w t := fun hw ↦
        psiRiemannLiouvilleIntegrable_of_memPsiWeightedContinuousOn (zero_lt_one.trans hμ_lo) hγ
          hab hφ hw (Ioc_subset_Icc_self ht)
      rw [PsiWeightedContinuousMap.sub_apply, operatorQ_apply_of_mem_Ioc _ _ _ _ _ _ _ _ _ _ ht,
        operatorQ_apply_of_mem_Ioc _ _ _ _ _ _ _ _ _ _ ht,
        ← psiRiemannLiouvilleIntegral_sub (hi hg₁) (hi hg₂)]]
  refine (psiWeightedContinuousNorm_psiRiemannLiouvilleIntegral_le (zero_lt_one.trans hμ_lo) hγ
    hab hφ (hg₁.sub hg₂)).trans ?_
  rw [show 1 - (2 - hilferXi μ ν) = hilferXi μ ν - 1 by ring,
    show hilferXi μ ν - 1 + μ = hilferXi μ ν + μ - 1 by ring]
  exact (mul_le_mul_of_nonneg_left (psiWeightedContinuousNorm_implicitSlope_sub_le hab hφ hK hL₀
    hL₁ hMap hLip y₁ y₂) (by positivity)).trans_eq (by field_simp [h1L.ne', hGμ.ne'])

/-- Global Lipschitz bound $\|Py_1 - Py_2\| \le \sigma_{\mathrm{abs}} \|y_1 - y_2\|$. -/
theorem norm_operatorP_sub_le {m : ℕ} {μ ν a b K L : ℝ} {φ : ℝ → ℝ} {lam δ τ : Fin m → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2)
    (hν₀ : 0 ≤ ν) (hδ : ∀ i : Fin m, 0 < δ i) (hτ : ∀ i : Fin m, τ i ∈ Icc a b)
    (hΛ : nonlocalLambda μ ν a b φ lam δ τ ≠ 0) (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (y₁ y₂ : PsiWeightedContinuousMap (2 - hilferXi μ ν) a b φ ℝ) :
    ‖operatorP μ ν hab hφ lam δ τ f y₁ - operatorP μ ν hab hφ lam δ τ f y₂‖ ≤
      contractionSigmaAbs μ ν a b K L φ lam δ τ * ‖y₁ - y₂‖ := by
  obtain ⟨_, _, _, _, _⟩ := hilfer_params_pos hab hφ hμ_lo hμ_hi hν₀; have := sub_pos.mpr hL₁
  have : 0 ≤ K * Real.Gamma (hilferXi μ ν - 1) * (φ b - φ a) ^ μ / (1 - L) *
      (Real.Gamma (hilferXi μ ν + μ - 1))⁻¹ * ‖y₁ - y₂‖ := by positivity
  refine (norm_operatorP_sub_le_explicit hab hφ hμ_lo hμ_hi hν₀ hδ hτ hΛ hK hL₀ hL₁ hMap hLip
    y₁ y₂).trans ?_; rw [contractionSigmaAbs_def]; linarith

/-- Global Lipschitz bound $\|(Py_1 + Qy_1) - (Py_2 + Qy_2)\| \le \sigma_{\mathrm{abs}} \|y_1 -
y_2\|$. -/
theorem norm_operatorSum_sub_le {m : ℕ} {μ ν a b K L : ℝ} {φ : ℝ → ℝ} {lam δ τ : Fin m → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2)
    (hν₀ : 0 ≤ ν) (hδ : ∀ i : Fin m, 0 < δ i) (hτ : ∀ i : Fin m, τ i ∈ Icc a b)
    (hΛ : nonlocalLambda μ ν a b φ lam δ τ ≠ 0) (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (y₁ y₂ : PsiWeightedContinuousMap (2 - hilferXi μ ν) a b φ ℝ) :
    ‖(operatorP μ ν hab hφ lam δ τ f y₁ +
          operatorQ hab hφ hμ_lo hμ_hi hν₀ hL₀ hL₁ hMap hLip y₁) -
        (operatorP μ ν hab hφ lam δ τ f y₂ +
          operatorQ hab hφ hμ_lo hμ_hi hν₀ hL₀ hL₁ hMap hLip y₂)‖ ≤
      contractionSigmaAbs μ ν a b K L φ lam δ τ * ‖y₁ - y₂‖ := by
  obtain ⟨_, _, _, _, hGμ⟩ := hilfer_params_pos hab hφ hμ_lo hμ_hi hν₀
  have h1L := sub_pos.mpr hL₁; rw [add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add
    (norm_operatorP_sub_le_explicit hab hφ hμ_lo hμ_hi hν₀ hδ hτ hΛ hK hL₀ hL₁ hMap hLip y₁ y₂)
    (norm_operatorQ_sub_le hab hφ hμ_lo hμ_hi hν₀ hK hL₀ hL₁ hMap hLip y₁ y₂)).trans_eq ?_)
  rw [contractionSigmaAbs_def]; field_simp [h1L.ne', hGμ.ne']

/-- When $\sigma_{\mathrm{abs}} < 1$, $y \mapsto Py + Qy$ is a global Banach contraction with
factor $\sigma_{\mathrm{abs}}$. -/
theorem contractingWith_operatorSum {m : ℕ} {μ ν a b K L : ℝ} {φ : ℝ → ℝ} {lam δ τ : Fin m → ℝ}
    {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2)
    (hν₀ : 0 ≤ ν) (hδ : ∀ i : Fin m, 0 < δ i) (hτ : ∀ i : Fin m, τ i ∈ Icc a b)
    (hΛ : nonlocalLambda μ ν a b φ lam δ τ ≠ 0) (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (hσ : contractionSigmaAbs μ ν a b K L φ lam δ τ < 1) :
    ContractingWith (Real.toNNReal (contractionSigmaAbs μ ν a b K L φ lam δ τ))
      (fun y ↦ operatorP μ ν hab hφ lam δ τ f y +
        operatorQ hab hφ hμ_lo hμ_hi hν₀ hL₀ hL₁ hMap hLip y) := by
  obtain ⟨_, _, _, _, _⟩ := hilfer_params_pos hab hφ hμ_lo hμ_hi hν₀
  have := sub_pos.mpr hL₁; have := boundaryOmegaAbs_nonneg hab hφ hμ_lo hμ_hi hν₀ (lam := lam) hδ
  have hσ_nn : 0 ≤ contractionSigmaAbs μ ν a b K L φ lam δ τ := by
    rw [contractionSigmaAbs_def]; positivity
  refine ⟨by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hσ_nn, NNReal.coe_one]; exact hσ,
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  rw [Real.coe_toNNReal _ hσ_nn, dist_eq_norm, dist_eq_norm]
  exact norm_operatorSum_sub_le hab hφ hμ_lo hμ_hi hν₀ hδ hτ hΛ hK hL₀ hL₁ hMap hLip y₁ y₂

/-! ### 4. Step 3: Continuity, Modulus Estimate, and Relative Compactness of `operatorQ` -/

/-- Global continuity of $Q$ on $C_{2 - \xi; \varphi}([a, b]; \mathbb{R})$. -/
theorem continuous_operatorQ {μ ν a b K L : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b)
    (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hK : 0 ≤ K)
    (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f)
    (hLip : IsImplicitLipschitzOn a b K L f) :
    Continuous (operatorQ hab hφ hμ_lo hμ_hi hν₀ hL₀ hL₁ hMap hLip) := by
  obtain ⟨_, _, _, _, _⟩ := hilfer_params_pos hab hφ hμ_lo hμ_hi hν₀; have := sub_pos.mpr hL₁
  set c := K * Real.Gamma (hilferXi μ ν - 1) * (φ b - φ a) ^ μ /
    ((1 - L) * Real.Gamma (hilferXi μ ν + μ - 1))
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal c) fun y₁ y₂ ↦ ?_).continuous
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
  exact norm_operatorQ_sub_le hab hφ hμ_lo hμ_hi hν₀ hK hL₀ hL₁ hMap hLip y₁ y₂

private lemma abs_riemannLiouvilleIntegral_sub_le_ordered {μ γ A B M_w u₁ u₂ : ℝ} {W : ℝ → ℝ}
    (hμ : 1 < μ) (hγ : γ < 1) (hW : MemWeightedContinuousOn γ A B W)
    (hM : weightedContinuousNorm γ A B W ≤ M_w) (hu₂ : u₂ ∈ Icc A B) (hu₁ : u₁ ∈ Icc A B)
    (hu₂₁ : u₂ ≤ u₁) :
    |riemannLiouvilleIntegral μ A W u₁ - riemannLiouvilleIntegral μ A W u₂| ≤ M_w *
      (Real.Gamma (1 - γ) / Real.Gamma (μ + 1 - γ)) * ((u₁ - A) ^ (μ - γ) - (u₂ - A) ^ (μ - γ))
    := by
  have hμp := zero_lt_one.trans hμ; have hGμ := Real.Gamma_pos_of_pos hμp
  have hG1 := Real.Gamma_pos_of_pos (by linarith : 0 < 1 - γ)
  have hG2 := Real.Gamma_pos_of_pos (by linarith : 0 < μ + 1 - γ)
  let RL : (ℝ → ℝ) → ℝ → ℝ := riemannLiouvilleIntegral μ A
  rcases hu₂.1.eq_or_lt with rfl | hAu₂
  · rw [riemannLiouvilleIntegral_same, sub_zero, sub_self, Real.zero_rpow (by linarith), sub_zero]
    rcases hu₁.1.eq_or_lt with rfl | hAu₁
    · simp [riemannLiouvilleIntegral_same, Real.zero_rpow (by linarith : μ - γ ≠ 0)]
    · have hu₁A := sub_pos.mpr hAu₁
      have hb := norm_rpow_smul_riemannLiouvilleIntegral_le hμp hγ hW ⟨hAu₁, hu₁.2⟩
      rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu₁A γ)] at hb
      have hm := mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hu₁A.le (-γ))
      rw [← mul_assoc, ← Real.rpow_add hu₁A, neg_add_cancel, Real.rpow_zero, one_mul,
        show 1 - γ + μ = μ + 1 - γ by ring] at hm
      exact hm.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM (by positivity))
        (Real.rpow_nonneg hu₁A.le _)).trans_eq'
        (by rw [show μ - γ = -γ + μ by ring, Real.rpow_add hu₁A]; ring))
  · rcases hu₂₁.eq_or_lt with rfl | hlt
    · simp
    · let K₁ : ℝ → ℝ := fun s ↦ (u₁ - s) ^ (μ - 1); let K₂ : ℝ → ℝ := fun s ↦ (u₂ - s) ^ (μ - 1)
      let g₀ : ℝ → ℝ := fun s ↦ (s - A) ^ (-γ)
      have hintW : ∀ u ∈ Icc A B, IntervalIntegrable (fun s ↦ (u - s) ^ (μ - 1) * W s) volume A u
        := fun u hu ↦ by simpa [smul_eq_mul] using
          intervalIntegrable_rpow_smul_of_memWeightedContinuousOn hμp hγ hW hu
      have hintg : ∀ u ∈ Icc A B, IntervalIntegrable (fun s ↦ (u - s) ^ (μ - 1) * g₀ s)
          volume A u := fun u hu ↦ by
        simpa [g₀, mul_comm, show 1 - γ - 1 = -γ by ring] using
          intervalIntegrable_sub_rpow_mul_sub_rpow (sub_pos.mpr hγ) hμp hu.1
      have hRL : ∀ x (_ : A ≤ x) (f : ℝ → ℝ),
          RL f x = (Real.Gamma μ)⁻¹ * ∫ s in A..x, (x - s) ^ (μ - 1) * f s := fun x hx f ↦ by
        simp [RL, riemannLiouvilleIntegral_eq_inv_gamma_smul_intervalIntegral f hx]
      have hWs : ∀ s ∈ Ioc A B, |W s| ≤ M_w * g₀ s := fun s hs ↦ by
        have hsa := sub_pos.mpr hs.1
        have hb := (norm_rpow_smul_le_weightedContinuousNorm hW hs).trans hM
        rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hsa γ)] at hb
        exact ((mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hsa.le (-γ))).trans_eq' (by
          rw [← mul_assoc, ← Real.rpow_add hsa, neg_add_cancel, Real.rpow_zero,
            one_mul])).trans_eq (by dsimp only [g₀]; ring)
      have hI1 : uIcc A u₂ ⊆ uIcc A u₁ := by
        rw [uIcc_of_le hu₂.1, uIcc_of_le hu₁.1]; exact Icc_subset_Icc_right hu₂₁
      have hI2 : uIcc u₂ u₁ ⊆ uIcc A u₁ := by
        rw [uIcc_of_le hu₂₁, uIcc_of_le hu₁.1]; exact Icc_subset_Icc_left hu₂.1
      have hbA2 : ‖∫ s in A..u₂, (K₁ s - K₂ s) * W s‖ ≤
          ∫ s in A..u₂, M_w * ((K₁ s - K₂ s) * g₀ s) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hAu₂.le
          (Filter.Eventually.of_forall fun s hs ↦ ?_) ((((hintg u₁ hu₁).mono_set hI1).sub
          (hintg u₂ hu₂)).congr (fun _ _ ↦ by dsimp only [K₁, K₂]; ring) |>.const_mul M_w)
        have hKs : 0 ≤ K₁ s - K₂ s := sub_nonneg.mpr (Real.rpow_le_rpow (sub_nonneg.mpr hs.2)
          (sub_le_sub_right hu₂₁ s) (by linarith))
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hKs]
        exact (mul_le_mul_of_nonneg_left (hWs s ⟨hs.1, hs.2.trans hu₂.2⟩) hKs).trans_eq (by ring)
      have hb21 : ‖∫ s in u₂..u₁, K₁ s * W s‖ ≤ ∫ s in u₂..u₁, M_w * (K₁ s * g₀ s) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hu₂₁ (Filter.Eventually.of_forall
          fun s hs ↦ ?_) (((hintg u₁ hu₁).mono_set hI2).const_mul M_w)
        have hK₁ := Real.rpow_nonneg (sub_nonneg.mpr hs.2) (μ - 1)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK₁]
        exact (mul_le_mul_of_nonneg_left (hWs s ⟨hAu₂.trans hs.1, hs.2.trans hu₁.2⟩)
          hK₁).trans_eq (by ring)
      have hg₀ : ∀ x (_ : A < x), (Real.Gamma μ)⁻¹ * (∫ s in A..x, (x - s) ^ (μ - 1) * g₀ s) =
          Real.Gamma (1 - γ) / Real.Gamma (μ + 1 - γ) * (x - A) ^ (μ - γ) := fun x hx ↦ by
        rw [← hRL x hx.le g₀]; dsimp only [RL]
        rw [riemannLiouvilleIntegral_sub_rpow hμp (by linarith) hx, show -γ + 1 = 1 - γ by ring,
          show μ + (-γ) + 1 = μ + 1 - γ by ring, show μ + (-γ) = μ - γ by ring]
      rw [show riemannLiouvilleIntegral μ A W u₁ = RL W u₁ from rfl,
        show riemannLiouvilleIntegral μ A W u₂ = RL W u₂ from rfl, hRL u₁ hu₁.1 W, hRL u₂ hu₂.1 W,
        ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hGμ), ← Real.norm_eq_abs,
        ← intervalIntegral.integral_add_adjacent_intervals ((hintW u₁ hu₁).mono_set hI1)
          ((hintW u₁ hu₁).mono_set hI2),
        show (∫ s in A..u₂, K₁ s * W s) + (∫ s in u₂..u₁, K₁ s * W s) - ∫ s in A..u₂, K₂ s * W s
          = (∫ s in A..u₂, (K₁ s - K₂ s) * W s) + ∫ s in u₂..u₁, K₁ s * W s by
            rw [(intervalIntegral.integral_congr fun _ _ ↦ sub_mul _ _ _).trans
              (intervalIntegral.integral_sub ((hintW u₁ hu₁).mono_set hI1) (hintW u₂ hu₂))]; ring]
      calc (Real.Gamma μ)⁻¹ * ‖(∫ s in A..u₂, (K₁ s - K₂ s) * W s) + ∫ s in u₂..u₁, K₁ s * W s‖
          ≤ (Real.Gamma μ)⁻¹ * ((∫ s in A..u₂, M_w * ((K₁ s - K₂ s) * g₀ s)) +
              ∫ s in u₂..u₁, M_w * (K₁ s * g₀ s)) :=
            mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hbA2 hb21))
              (inv_nonneg.mpr hGμ.le)
        _ = M_w * ((Real.Gamma μ)⁻¹ * (∫ s in A..u₁, K₁ s * g₀ s) -
              (Real.Gamma μ)⁻¹ * (∫ s in A..u₂, K₂ s * g₀ s)) := by
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
              ← intervalIntegral.integral_add_adjacent_intervals ((hintg u₁ hu₁).mono_set hI1)
              ((hintg u₁ hu₁).mono_set hI2), (intervalIntegral.integral_congr fun _ _ ↦
                sub_mul _ _ _).trans (intervalIntegral.integral_sub ((hintg u₁ hu₁).mono_set hI1)
                (hintg u₂ hu₂))]; ring
        _ = _ := by dsimp only [K₁, K₂]; rw [hg₀ u₁ (hAu₂.trans hlt), hg₀ u₂ hAu₂]; ring

/-- Uniform fractional modulus of continuity for $\mathcal{I}_{a^+}^{\mu; \varphi} w$
on $[a, b]$. -/
theorem abs_psiRiemannLiouvilleIntegral_sub_le {μ ν a b t₁ t₂ : ℝ} {φ w : ℝ → ℝ} (hab : a < b)
    (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν)
    (hw : MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ w)
    (ht₁ : t₁ ∈ Icc a b) (ht₂ : t₂ ∈ Icc a b) :
    |psiRiemannLiouvilleIntegral μ a φ w t₁ - psiRiemannLiouvilleIntegral μ a φ w t₂| ≤
      psiWeightedContinuousNorm (2 - hilferXi μ ν) a b φ w *
        (Real.Gamma (hilferXi μ ν - 1) / Real.Gamma (μ + hilferXi μ ν - 1)) *
        |(φ t₁ - φ a) ^ (μ + hilferXi μ ν - 2) - (φ t₂ - φ a) ^ (μ + hilferXi μ ν - 2)| := by
  have hξ := one_lt_hilferXi hμ_lo hμ_hi.le hν₀; have hmono := (hφ.strictMonoOn hab.le).monotoneOn
  have hWN : weightedContinuousNorm (2 - hilferXi μ ν) (φ a) (φ b) (w ∘ psiInvOn a b φ) ≤
      psiWeightedContinuousNorm (2 - hilferXi μ ν) a b φ w := by
    rw [psiWeightedContinuousNorm_eq_comp_psiInvOn hab hφ]
  have hmem : ∀ {p}, p ∈ Icc a b → φ p ∈ Icc (φ a) (φ b) := fun hp ↦
    ⟨hmono ⟨le_rfl, hab.le⟩ hp hp.1, hmono hp ⟨hab.le, le_rfl⟩ hp.2⟩
  rw [psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral hab hφ ht₁,
    psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral hab hφ ht₂]
  have hord : ∀ {p₁ p₂}, p₁ ∈ Icc a b → p₂ ∈ Icc a b → p₂ ≤ p₁ →
      |riemannLiouvilleIntegral μ (φ a) (w ∘ psiInvOn a b φ) (φ p₁) -
          riemannLiouvilleIntegral μ (φ a) (w ∘ psiInvOn a b φ) (φ p₂)| ≤
        psiWeightedContinuousNorm (2 - hilferXi μ ν) a b φ w *
          (Real.Gamma (hilferXi μ ν - 1) / Real.Gamma (μ + hilferXi μ ν - 1)) *
          |(φ p₁ - φ a) ^ (μ + hilferXi μ ν - 2) - (φ p₂ - φ a) ^ (μ + hilferXi μ ν - 2)| := by
    intro p₁ p₂ hp₁ hp₂ hle; have hφle := hmono hp₂ hp₁ hle
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow (sub_nonneg.mpr (hmem hp₂).1)
      (sub_le_sub_right hφle _) (by linarith)))]
    exact (abs_riemannLiouvilleIntegral_sub_le_ordered hμ_lo
      (two_sub_hilferXi_lt_one hμ_lo hμ_hi.le hν₀)
      ((memPsiWeightedContinuousOn_iff_comp_psiInvOn hab hφ).mp hw) hWN (hmem hp₂) (hmem hp₁)
      hφle).trans_eq (by rw [show 1 - (2 - hilferXi μ ν) = hilferXi μ ν - 1 by ring,
        show μ + 1 - (2 - hilferXi μ ν) = μ + hilferXi μ ν - 1 by ring,
        show μ - (2 - hilferXi μ ν) = μ + hilferXi μ ν - 2 by ring])
  rcases le_total t₂ t₁ with hle | hle
  · exact hord ht₁ ht₂ hle
  · rw [abs_sub_comm, abs_sub_comm ((φ t₁ - φ a) ^ _) _]; exact hord ht₂ ht₁ hle

private lemma operatorQ_weightedProfile_apply {μ ν a b K L : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν)
    (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f)
    (hLip : IsImplicitLipschitzOn a b K L f)
    (y : PsiWeightedContinuousMap (2 - hilferXi μ ν) a b φ ℝ) (x : Icc a b) :
    (operatorQ hab hφ hμ_lo hμ_hi hν₀ hL₀ hL₁ hMap hLip y).weightedProfile x =
      (φ x.1 - φ a) ^ (2 - hilferXi μ ν) *
        psiRiemannLiouvilleIntegral μ a φ (fun s ↦ implicitSlope f s (y s)) x.1 := by
  let Qy := operatorQ hab hφ hμ_lo hμ_hi hν₀ hL₀ hL₁ hMap hLip y
  rcases x.2.1.eq_or_lt with hxa | hxa
  · rw [show x = ⟨a, le_rfl, hab.le⟩ from Subtype.ext hxa.symm, psiRiemannLiouvilleIntegral_same,
      mul_zero]
    have hμp := zero_lt_one.trans hμ_lo
    have hφ_lim : Tendsto (fun t ↦ φ t - φ a) (𝓝[>] a) (𝓝 0) := by
      simpa [sub_self] using ((hφ.continuousOn a ⟨le_rfl, hab.le⟩).mono_left (nhdsWithin_le_iff.mpr
        (mem_of_superset (Ioc_mem_nhdsGT hab) Ioc_subset_Icc_self))).sub
        (tendsto_const_nhds (x := φ a))
    have hlim₁ : Tendsto (fun t ↦ Qy.weightedProfile (Set.projIcc a b hab.le t)) (𝓝[>] a)
        (𝓝 (Qy.weightedProfile ⟨a, le_rfl, hab.le⟩)) :=
      (Set.projIcc_of_mem hab.le ⟨le_rfl, hab.le⟩ : Set.projIcc a b hab.le a = _) ▸
        (Qy.weightedProfile.continuous.comp continuous_projIcc).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds
    refine tendsto_nhds_unique hlim₁
      (squeeze_zero_norm' (eventually_of_mem (Ioc_mem_nhdsGT hab) fun t ht ↦ ?_)
        (by simpa [Real.zero_rpow hμp.ne', mul_zero] using (hφ_lim.rpow_const (Or.inr
          hμp.le)).const_mul (psiWeightedContinuousNorm (2 - hilferXi μ ν) a b φ
          (fun s ↦ implicitSlope f s (y s)) *
          (Real.Gamma (hilferXi μ ν - 1) / Real.Gamma (μ + hilferXi μ ν - 1)))))
    have hφt := hφ.sub_pos ht
    rw [Set.projIcc_of_mem hab.le (Ioc_subset_Icc_self ht), ← Qy.rpow_smul_apply hφ ht,
      smul_eq_mul, operatorQ_apply_of_mem_Ioc hab hφ hμ_lo hμ_hi hν₀ hL₀ hL₁ hMap hLip y ht,
      Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hφt _)]
    exact (mul_le_mul_of_nonneg_left (abs_psiRiemannLiouvilleIntegral_le_of_mem hab hφ hμ_lo hμ_hi
      hν₀ hμp (mem_implicitSlope hab hφ hL₀ hL₁ hMap hLip y) (Ioc_subset_Icc_self ht))
      (Real.rpow_nonneg hφt.le _)).trans_eq (by rw [mul_left_comm, ← Real.rpow_add hφt,
        show 2 - hilferXi μ ν + (μ + hilferXi μ ν - 2) = μ by ring])
  · have ht : x.1 ∈ Ioc a b := ⟨hxa, x.2.2⟩
    rw [show x = ⟨x.1, Ioc_subset_Icc_self ht⟩ from Subtype.ext rfl, ← Qy.rpow_smul_apply hφ ht,
      smul_eq_mul, operatorQ_apply_of_mem_Ioc hab hφ hμ_lo hμ_hi hν₀ hL₀ hL₁ hMap hLip y ht]

/-- Arzelà–Ascoli relative compactness of $Q(\overline{B}_r(0))$. -/
theorem isCompact_closure_image_operatorQ {μ ν a b K L : ℝ} {φ : ℝ → ℝ} {f : ℝ → ℝ → ℝ → ℝ}
    (hab : a < b) (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν)
    (hν₁ : ν ≤ 1) (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (r : ℝ) :
    IsCompact (closure (operatorQ hab hφ hμ_lo hμ_hi hν₀ hL₀ hL₁ hMap hLip ''
      Metric.closedBall 0 r)) := by
  rcases lt_or_ge r 0 with hr_neg | hr
  · simp [Metric.closedBall_eq_empty.mpr hr_neg]
  · obtain ⟨_, hφba, _, _, hG2⟩ := hilfer_params_pos hab hφ hμ_lo hμ_hi hν₀
    have hG2' : 0 < Real.Gamma (μ + hilferXi μ ν - 1) := by rwa [add_comm μ (hilferXi μ ν)]
    have h2ξ_nn := two_sub_hilferXi_nonneg hμ_hi.le hν₁
    have hexp_nn : 0 ≤ μ + hilferXi μ ν - 2 := by linarith
    have h1L : 0 < 1 - L := sub_pos.mpr hL₁
    refine PsiWeightedContinuousMap.isCompact_closure_of_bounded_of_equicontinuous
      ((Metric.isBounded_iff_subset_closedBall (c := 0)).mpr ⟨_, by
        rintro _ ⟨y, hy, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right]
        exact norm_operatorQ_le hab hφ hμ_lo hμ_hi hν₀ hK hL₀ hL₁ hMap hLip hy⟩) fun x₀ ↦ ?_
    let K_r := (K * r + zeroForcingNorm μ ν a b φ f) / (1 - L)
    let C₀ := K_r * (Real.Gamma (hilferXi μ ν - 1) / Real.Gamma (μ + hilferXi μ ν - 1))
    let B_r := C₀ * (φ b - φ a) ^ (μ + hilferXi μ ν - 2)
    let C₂ := (φ b - φ a) ^ (2 - hilferXi μ ν) * C₀
    have := zeroForcingNorm_nonneg μ ν a b φ f; have : 0 ≤ K_r := by positivity
    let α₁ : Icc a b → ℝ := fun x ↦ (φ x.1 - φ a) ^ (2 - hilferXi μ ν)
    let α₂ : Icc a b → ℝ := fun x ↦ (φ x.1 - φ a) ^ (μ + hilferXi μ ν - 2)
    have hφ_c : Continuous (fun x : Icc a b ↦ φ x.1 - φ a) :=
      (continuousOn_iff_continuous_domRestrict.mp hφ.continuousOn).sub continuous_const
    let maj : Icc a b → ℝ := fun x ↦ B_r * |α₁ x - α₁ x₀| + C₂ * |α₂ x - α₂ x₀|
    have hmaj_c : Continuous maj :=
      (((hφ_c.rpow_const fun _ ↦ Or.inr h2ξ_nn).sub continuous_const).abs.const_mul B_r).add
        (((hφ_c.rpow_const fun _ ↦ Or.inr hexp_nn).sub continuous_const).abs.const_mul C₂)
    rw [Metric.equicontinuousAt_iff_right]; intro ε hε
    filter_upwards [hmaj_c.continuousAt.tendsto.eventually
      ((by simp [maj] : maj x₀ = 0) ▸ gt_mem_nhds hε)] with x hx f_S
    obtain ⟨y, hy, hfy⟩ := f_S.2; have hg := mem_implicitSlope hab hφ hL₀ hL₁ hMap hLip y
    have hg_norm := psiWeightedContinuousNorm_implicitSlope_le_ball hab hφ hK hL₀ hL₁ hMap hLip hy
    let I_y := psiRiemannLiouvilleIntegral μ a φ (fun s ↦ implicitSlope f s (y s))
    have hφ_sub : ∀ z : Icc a b, 0 ≤ φ z.1 - φ a ∧ φ z.1 - φ a ≤ φ b - φ a := fun z ↦
      ⟨sub_nonneg.mpr ((hφ.strictMonoOn hab.le).monotoneOn ⟨le_rfl, hab.le⟩ z.2 z.2.1),
        sub_le_sub_right ((hφ.strictMonoOn hab.le).monotoneOn z.2 ⟨hab.le, le_rfl⟩ z.2.2) _⟩
    have hIy_x : |I_y x.1| ≤ B_r :=
      (abs_psiRiemannLiouvilleIntegral_le_of_mem hab hφ hμ_lo hμ_hi hν₀ (zero_lt_one.trans hμ_lo)
        hg x.2).trans (mul_le_mul (mul_le_mul_of_nonneg_right hg_norm (by positivity))
          (Real.rpow_le_rpow (hφ_sub x).1 (hφ_sub x).2 hexp_nn) (Real.rpow_nonneg (hφ_sub x).1 _)
          (by positivity))
    have hα₁_le : |α₁ x₀| ≤ (φ b - φ a) ^ (2 - hilferXi μ ν) :=
      (abs_of_nonneg (Real.rpow_nonneg (hφ_sub x₀).1 _)).symm ▸
        Real.rpow_le_rpow (hφ_sub x₀).1 (hφ_sub x₀).2 h2ξ_nn
    change dist (f_S.1.weightedProfile x₀) (f_S.1.weightedProfile x) < ε
    rw [dist_comm, ← hfy, Real.dist_eq,
      operatorQ_weightedProfile_apply hab hφ hμ_lo hμ_hi hν₀ hL₀ hL₁ hMap hLip y x,
      operatorQ_weightedProfile_apply hab hφ hμ_lo hμ_hi hν₀ hL₀ hL₁ hMap hLip y x₀]
    refine (le_of_eq (congrArg abs (by ring : α₁ x * I_y x.1 - α₁ x₀ * I_y x₀.1 =
      (α₁ x - α₁ x₀) * I_y x.1 + α₁ x₀ * (I_y x.1 - I_y x₀.1)))).trans_lt
      (((abs_add_le _ _).trans ?_).trans_lt hx)
    rw [abs_mul, abs_mul]
    have hdiff : |I_y x.1 - I_y x₀.1| ≤ C₀ * |α₂ x - α₂ x₀| :=
      (abs_psiRiemannLiouvilleIntegral_sub_le hab hφ hμ_lo hμ_hi hν₀ hg x.2 x₀.2).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg_norm (by positivity))
          (abs_nonneg _))
    exact add_le_add (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hIy_x (abs_nonneg _))
      ((mul_le_mul hα₁_le hdiff (abs_nonneg _) (by positivity)).trans_eq
        (by dsimp only [C₂, C₀]; ring))

/-! ### 5. Existence, Signed Specialization, and Uniqueness Theorems -/

/-- **Existence via Krasnosel'skii's fixed-point theorem**: under $(H1)$,
$\Lambda \ne 0$, and $\sigma_{\mathrm{abs}} < 1$, the nonlocal implicit integral BVP has a
solution in $C_{2 - \xi; \varphi}([a, b]; \mathbb{R})$. -/
theorem exists_isImplicitIntegralBVPSolution {m : ℕ} {μ ν a b K L : ℝ} {φ : ℝ → ℝ}
    {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hδ : ∀ i : Fin m, 0 < δ i) (hτ : ∀ i : Fin m, τ i ∈ Icc a b)
    (hΛ : nonlocalLambda μ ν a b φ lam δ τ ≠ 0) (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (hσ : contractionSigmaAbs μ ν a b K L φ lam δ τ < 1) :
    ∃ y : ℝ → ℝ, IsImplicitIntegralBVPSolution μ ν a b φ lam δ τ f y := by
  let r := ballGrowthZetaAbs μ ν a b L φ lam δ τ f /
    (1 - contractionSigmaAbs μ ν a b K L φ lam δ τ)
  obtain ⟨y, _, hfp⟩ := FixedPoint.krasnoselskiiFixedPoint_closedBall_zero_of_bounds
    (div_nonneg (ballGrowthZetaAbs_nonneg (lam := lam) (τ := τ) (f := f) hab hφ hμ_lo hμ_hi hν₀
      hδ hL₁) (sub_pos.mpr hσ).le) hσ
    (fun x _ z _ ↦ norm_operatorP_sub_le hab hφ hμ_lo hμ_hi hν₀ hδ hτ hΛ hK hL₀ hL₁ hMap hLip x z)
    (continuous_operatorQ hab hφ hμ_lo hμ_hi hν₀ hK hL₀ hL₁ hMap hLip).continuousOn
    (isCompact_closure_image_operatorQ hab hφ hμ_lo hμ_hi hν₀ hν₁ hK hL₀ hL₁ hMap hLip r)
    (fun x hx z hz ↦ norm_operatorP_add_norm_operatorQ_le hab hφ hμ_lo hμ_hi hν₀ hδ hτ hΛ hK hL₀
      hL₁ hMap hLip hσ le_rfl hx hz)
  exact ⟨y, (isImplicitIntegralBVPSolution_of_fixedPoint hab hφ hμ_lo hμ_hi hν₀ hL₀ hL₁ hMap hLip
    hfp).1⟩

/-- **Signed specialization when $\Lambda > 0$ and $\lambda_i \ge 0$**: $\sigma_{\mathrm{abs}} =
\sigma$, so $\sigma < 1$ yields existence of an integral BVP solution. -/
theorem exists_isImplicitIntegralBVPSolution_of_pos {m : ℕ} {μ ν a b K L : ℝ} {φ : ℝ → ℝ}
    {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hδ : ∀ i : Fin m, 0 < δ i) (hτ : ∀ i : Fin m, τ i ∈ Icc a b)
    (hΛ : 0 < nonlocalLambda μ ν a b φ lam δ τ) (hlam : ∀ i : Fin m, 0 ≤ lam i)
    (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (hσ : contractionSigma μ ν a b K L φ lam δ τ < 1) :
    ∃ y : ℝ → ℝ, IsImplicitIntegralBVPSolution μ ν a b φ lam δ τ f y := by
  rw [← contractionSigmaAbs_eq_contractionSigma_of_pos μ ν a b K L φ hΛ hlam] at hσ
  exact exists_isImplicitIntegralBVPSolution hab hφ hμ_lo hμ_hi hν₀ hν₁ hδ hτ hΛ.ne' hK hL₀ hL₁
    hMap hLip hσ

/-- **Global Banach existence and uniqueness on $[a, b]$**: when $\sigma_{\mathrm{abs}} < 1$, the
integral BVP admits a solution unique up to agreement on $[a, b]$. -/
theorem existsUnique_isImplicitIntegralBVPSolution_on_Icc {m : ℕ} {μ ν a b K L : ℝ} {φ : ℝ → ℝ}
    {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hδ : ∀ i : Fin m, 0 < δ i)
    (hτ : ∀ i : Fin m, τ i ∈ Icc a b) (hΛ : nonlocalLambda μ ν a b φ lam δ τ ≠ 0) (hK : 0 ≤ K)
    (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f)
    (hLip : IsImplicitLipschitzOn a b K L f)
    (hσ : contractionSigmaAbs μ ν a b K L φ lam δ τ < 1) :
    ∃ y : ℝ → ℝ, IsImplicitIntegralBVPSolution μ ν a b φ lam δ τ f y ∧
      ∀ z : ℝ → ℝ, IsImplicitIntegralBVPSolution μ ν a b φ lam δ τ f z → EqOn z y (Icc a b) := by
  have hc := contractingWith_operatorSum hab hφ hμ_lo hμ_hi hν₀ hδ hτ hΛ hK hL₀ hL₁ hMap hLip hσ
  refine ⟨hc.fixedPoint _, (isImplicitIntegralBVPSolution_of_fixedPoint hab hφ hμ_lo hμ_hi hν₀ hL₀
    hL₁ hMap hLip hc.fixedPoint_isFixedPt).1, fun z hz ↦ ?_⟩
  obtain ⟨Z, hZ_fp, hzZ⟩ := exists_fixedPoint_of_isImplicitIntegralBVPSolution hab hφ hμ_lo hμ_hi
    hν₀ hτ hL₀ hL₁ hMap hLip hz
  exact hc.fixedPoint_unique hZ_fp ▸ hzZ

/-- **Classical nonlocal BVP existence at $\nu = 0$**: under $(H1)$, $\Lambda \ne 0$, and
$\sigma_{\mathrm{abs}} < 1$, the Riemann–Liouville ($\nu = 0$) nonlocal BVP `\eqref{eq1}`–
`\eqref{eq3}` admits a classical solution `IsImplicitNonlocalBVPSolution`. -/
theorem exists_isImplicitNonlocalBVPSolution_zero_type {m : ℕ} {μ a b K L : ℝ} {φ : ℝ → ℝ}
    {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hδ : ∀ i : Fin m, 0 < δ i)
    (hτ : ∀ i : Fin m, τ i ∈ Icc a b) (hΛ : nonlocalLambda μ 0 a b φ lam δ τ ≠ 0) (hK : 0 ≤ K)
    (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hMap : MapsWeightedSpace (2 - hilferXi μ 0) a b φ f)
    (hLip : IsImplicitLipschitzOn a b K L f)
    (hσ : contractionSigmaAbs μ 0 a b K L φ lam δ τ < 1) :
    ∃ y : ℝ → ℝ, IsImplicitNonlocalBVPSolution μ 0 a b φ lam δ τ f y := by
  obtain ⟨y, hy⟩ := exists_isImplicitIntegralBVPSolution hab hφ hμ_lo hμ_hi le_rfl zero_le_one
    hδ hτ hΛ hK hL₀ hL₁ hMap hLip hσ
  exact ⟨y, (isImplicitNonlocalBVPSolution_zero_type_iff hab hφ hμ_lo hμ_hi hδ hτ hΛ hMap hL₀
    hL₁ hLip).mpr hy⟩

/-- **Signed classical nonlocal BVP existence at $\nu = 0$** when $\Lambda > 0$, $\lambda_i \ge 0$,
and $\sigma < 1$. -/
theorem exists_isImplicitNonlocalBVPSolution_zero_type_of_pos {m : ℕ} {μ a b K L : ℝ} {φ : ℝ → ℝ}
    {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hδ : ∀ i : Fin m, 0 < δ i)
    (hτ : ∀ i : Fin m, τ i ∈ Icc a b) (hΛ : 0 < nonlocalLambda μ 0 a b φ lam δ τ)
    (hlam : ∀ i : Fin m, 0 ≤ lam i) (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ 0) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (hσ : contractionSigma μ 0 a b K L φ lam δ τ < 1) :
    ∃ y : ℝ → ℝ, IsImplicitNonlocalBVPSolution μ 0 a b φ lam δ τ f y := by
  rw [← contractionSigmaAbs_eq_contractionSigma_of_pos μ 0 a b K L φ hΛ hlam] at hσ
  exact exists_isImplicitNonlocalBVPSolution_zero_type hab hφ hμ_lo hμ_hi hδ hτ hΛ.ne' hK hL₀ hL₁
    hMap hLip hσ

/-- **Global classical existence and uniqueness on $[a, b]$ at $\nu = 0$** when
$\sigma_{\mathrm{abs}} < 1$. -/
theorem existsUnique_isImplicitNonlocalBVPSolution_zero_type_on_Icc {m : ℕ} {μ a b K L : ℝ}
    {φ : ℝ → ℝ} {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hδ : ∀ i : Fin m, 0 < δ i)
    (hτ : ∀ i : Fin m, τ i ∈ Icc a b) (hΛ : nonlocalLambda μ 0 a b φ lam δ τ ≠ 0) (hK : 0 ≤ K)
    (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hMap : MapsWeightedSpace (2 - hilferXi μ 0) a b φ f)
    (hLip : IsImplicitLipschitzOn a b K L f)
    (hσ : contractionSigmaAbs μ 0 a b K L φ lam δ τ < 1) :
    ∃ y : ℝ → ℝ, IsImplicitNonlocalBVPSolution μ 0 a b φ lam δ τ f y ∧
      ∀ z : ℝ → ℝ, IsImplicitNonlocalBVPSolution μ 0 a b φ lam δ τ f z → EqOn z y (Icc a b) := by
  obtain ⟨y, hy_int, hy_uniq⟩ := existsUnique_isImplicitIntegralBVPSolution_on_Icc hab hφ hμ_lo
    hμ_hi le_rfl hδ hτ hΛ hK hL₀ hL₁ hMap hLip hσ
  have heq := fun z ↦ isImplicitNonlocalBVPSolution_zero_type_iff hab hφ hμ_lo hμ_hi hδ hτ hΛ hMap
    hL₀ hL₁ hLip (y := z)
  exact ⟨y, (heq y).mpr hy_int, fun z hz ↦ hy_uniq z ((heq z).mp hz)⟩

/-- **Regular classical nonlocal BVP existence** for general $0 \le \nu \le 1$ when the implicit
slope map produces `IsHilferRhsRegular` forcing profiles on $C_{2-\xi;\varphi}([a, b]; \mathbb{R})$.
-/
theorem exists_isImplicitNonlocalBVPSolution_of_regular {m : ℕ} {μ ν a b K L : ℝ} {φ : ℝ → ℝ}
    {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hδ : ∀ i : Fin m, 0 < δ i) (hτ : ∀ i : Fin m, τ i ∈ Icc a b)
    (hΛ : nonlocalLambda μ ν a b φ lam δ τ ≠ 0) (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (hσ : contractionSigmaAbs μ ν a b K L φ lam δ τ < 1)
    (hreg : ∀ u : ℝ → ℝ, MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ u →
      IsHilferRhsRegular μ ν a b φ (fun t ↦ implicitSlope f t (u t))) :
    ∃ y : ℝ → ℝ, IsImplicitNonlocalBVPSolution μ ν a b φ lam δ τ f y := by
  obtain ⟨y, hy_int⟩ := exists_isImplicitIntegralBVPSolution hab hφ hμ_lo hμ_hi hν₀ hν₁ hδ hτ hΛ
    hK hL₀ hL₁ hMap hLip hσ
  obtain ⟨g, hg_mem, _, hy_eq⟩ := (isImplicitIntegralBVPSolution_def μ ν a b φ lam δ τ f y).mp
    hy_int
  let L_g := linearIntegralSolution μ ν a b φ lam δ τ g
  have hL_mem : MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ L_g :=
    MemPsiWeightedContinuousOn.of_continuousOn (two_sub_hilferXi_nonneg hμ_hi.le hν₁) hφ
      (continuousOn_linearIntegralSolution lam δ τ hμ_lo hμ_hi.le hν₀ hab hφ hg_mem)
  have hreg_y : IsHilferRhsRegular μ ν a b φ (fun t ↦ implicitSlope f t (y t)) :=
    isHilferRhsRegular_congr_Ioc hab (hreg L_g hL_mem) fun t ht ↦ by
      rw [hy_eq (Ioc_subset_Icc_self ht)]
  exact ⟨y, (isImplicitNonlocalBVPSolution_iff_of_implicitSlope_regular hab hφ hμ_lo hμ_hi hν₀ hν₁
    hδ hτ hΛ hMap hL₀ hL₁ hLip hreg_y).mpr hy_int⟩

/-- **Regular global classical existence and uniqueness on $[a, b]$** for general $0 \le \nu \le 1$.
-/
theorem existsUnique_isImplicitNonlocalBVPSolution_of_regular {m : ℕ} {μ ν a b K L : ℝ}
    {φ : ℝ → ℝ} {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b)
    (hφ : IsPsiScaleOn a b φ) (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hδ : ∀ i : Fin m, 0 < δ i) (hτ : ∀ i : Fin m, τ i ∈ Icc a b)
    (hΛ : nonlocalLambda μ ν a b φ lam δ τ ≠ 0) (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ ν) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (hσ : contractionSigmaAbs μ ν a b K L φ lam δ τ < 1)
    (hreg : ∀ u : ℝ → ℝ, MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ u →
      IsHilferRhsRegular μ ν a b φ (fun t ↦ implicitSlope f t (u t))) :
    ∃ y : ℝ → ℝ, IsImplicitNonlocalBVPSolution μ ν a b φ lam δ τ f y ∧
      ∀ z : ℝ → ℝ, IsImplicitNonlocalBVPSolution μ ν a b φ lam δ τ f z → EqOn z y (Icc a b) := by
  obtain ⟨y, hy_int, hy_uniq⟩ := existsUnique_isImplicitIntegralBVPSolution_on_Icc hab hφ hμ_lo
    hμ_hi hν₀ hδ hτ hΛ hK hL₀ hL₁ hMap hLip hσ
  obtain ⟨g, hg_mem, _, hy_eq⟩ := (isImplicitIntegralBVPSolution_def μ ν a b φ lam δ τ f y).mp
    hy_int
  let L_g := linearIntegralSolution μ ν a b φ lam δ τ g
  have hL_mem : MemPsiWeightedContinuousOn (2 - hilferXi μ ν) a b φ L_g :=
    MemPsiWeightedContinuousOn.of_continuousOn (two_sub_hilferXi_nonneg hμ_hi.le hν₁) hφ
      (continuousOn_linearIntegralSolution lam δ τ hμ_lo hμ_hi.le hν₀ hab hφ hg_mem)
  have hreg_y : IsHilferRhsRegular μ ν a b φ (fun t ↦ implicitSlope f t (y t)) :=
    isHilferRhsRegular_congr_Ioc hab (hreg L_g hL_mem) fun t ht ↦ by
      rw [hy_eq (Ioc_subset_Icc_self ht)]
  refine ⟨y, (isImplicitNonlocalBVPSolution_iff_of_implicitSlope_regular hab hφ hμ_lo hμ_hi hν₀
    hν₁ hδ hτ hΛ hMap hL₀ hL₁ hLip hreg_y).mpr hy_int, fun z hz ↦ ?_⟩
  exact hy_uniq z (isImplicitIntegralBVPSolution_of_isImplicitNonlocalBVPSolution hab hφ hμ_lo hμ_hi
    hν₀ hν₁ hδ hτ hΛ hMap hL₀ hL₁ hLip hz)

/-- **Unconditional Caputo ($\nu = 1$) classical nonlocal BVP existence** for arbitrary $C^1$
scale $\varphi$ and $f \in C^1([a, b] \times \mathbb{R}^2; \mathbb{R})$ under
$\sigma_{\mathrm{abs}} < 1$. -/
theorem exists_isImplicitNonlocalBVPSolution_caputo_of_contDiffOn {m : ℕ} {μ a b K L : ℝ}
    {φ : ℝ → ℝ} {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hδ : ∀ i : Fin m, 0 < δ i)
    (hτ : ∀ i : Fin m, τ i ∈ Icc a b) (hΛ : nonlocalLambda μ 1 a b φ lam δ τ ≠ 0) (hK : 0 ≤ K)
    (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hMap : MapsWeightedSpace (2 - hilferXi μ 1) a b φ f)
    (hLip : IsImplicitLipschitzOn a b K L f)
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (Icc a b ×ˢ univ))
    (hσ : contractionSigmaAbs μ 1 a b K L φ lam δ τ < 1) :
    ∃ y : ℝ → ℝ, IsImplicitNonlocalBVPSolution μ 1 a b φ lam δ τ f y := by
  obtain ⟨y, hy⟩ := exists_isImplicitIntegralBVPSolution hab hφ hμ_lo hμ_hi zero_le_one le_rfl
    hδ hτ hΛ hK hL₀ hL₁ hMap hLip hσ
  exact ⟨y, classical_uplift_caputo_bvp_of_contDiffOn hab hφ hμ_lo hμ_hi hδ hτ hΛ hL₀ hL₁ hLip hf
    hy⟩

/-- **Signed Caputo ($\nu = 1$) classical nonlocal BVP existence** under $\Lambda > 0$,
$\lambda_i \ge 0$, and $\sigma < 1$ for $f \in C^1([a, b] \times \mathbb{R}^2; \mathbb{R})$. -/
theorem exists_isImplicitNonlocalBVPSolution_caputo_of_contDiffOn_of_pos {m : ℕ} {μ a b K L : ℝ}
    {φ : ℝ → ℝ} {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hδ : ∀ i : Fin m, 0 < δ i)
    (hτ : ∀ i : Fin m, τ i ∈ Icc a b) (hΛ : 0 < nonlocalLambda μ 1 a b φ lam δ τ)
    (hlam : ∀ i : Fin m, 0 ≤ lam i) (hK : 0 ≤ K) (hL₀ : 0 ≤ L) (hL₁ : L < 1)
    (hMap : MapsWeightedSpace (2 - hilferXi μ 1) a b φ f) (hLip : IsImplicitLipschitzOn a b K L f)
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (Icc a b ×ˢ univ))
    (hσ : contractionSigma μ 1 a b K L φ lam δ τ < 1) :
    ∃ y : ℝ → ℝ, IsImplicitNonlocalBVPSolution μ 1 a b φ lam δ τ f y := by
  rw [← contractionSigmaAbs_eq_contractionSigma_of_pos μ 1 a b K L φ hΛ hlam] at hσ
  exact exists_isImplicitNonlocalBVPSolution_caputo_of_contDiffOn hab hφ hμ_lo hμ_hi hδ hτ hΛ.ne'
    hK hL₀ hL₁ hMap hLip hf hσ

/-- **Unconditional Caputo ($\nu = 1$) classical existence and uniqueness on $[a, b]$** for any
$C^1$ scale $\varphi$ and $f \in C^1([a, b] \times \mathbb{R}^2; \mathbb{R})$. -/
theorem existsUnique_isImplicitNonlocalBVPSolution_caputo_of_contDiffOn {m : ℕ} {μ a b K L : ℝ}
    {φ : ℝ → ℝ} {lam δ τ : Fin m → ℝ} {f : ℝ → ℝ → ℝ → ℝ} (hab : a < b) (hφ : IsPsiScaleOn a b φ)
    (hμ_lo : 1 < μ) (hμ_hi : μ < 2) (hδ : ∀ i : Fin m, 0 < δ i)
    (hτ : ∀ i : Fin m, τ i ∈ Icc a b) (hΛ : nonlocalLambda μ 1 a b φ lam δ τ ≠ 0) (hK : 0 ≤ K)
    (hL₀ : 0 ≤ L) (hL₁ : L < 1) (hMap : MapsWeightedSpace (2 - hilferXi μ 1) a b φ f)
    (hLip : IsImplicitLipschitzOn a b K L f)
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (Icc a b ×ˢ univ))
    (hσ : contractionSigmaAbs μ 1 a b K L φ lam δ τ < 1) :
    ∃ y : ℝ → ℝ, IsImplicitNonlocalBVPSolution μ 1 a b φ lam δ τ f y ∧
      ∀ z : ℝ → ℝ, IsImplicitNonlocalBVPSolution μ 1 a b φ lam δ τ f z → EqOn z y (Icc a b) := by
  obtain ⟨y, hy_int, hy_uniq⟩ := existsUnique_isImplicitIntegralBVPSolution_on_Icc hab hφ hμ_lo
    hμ_hi zero_le_one hδ hτ hΛ hK hL₀ hL₁ hMap hLip hσ
  refine ⟨y, classical_uplift_caputo_bvp_of_contDiffOn hab hφ hμ_lo hμ_hi hδ hτ hΛ hL₀ hL₁ hLip hf
    hy_int, fun z hz ↦ hy_uniq z (isImplicitIntegralBVPSolution_of_isImplicitNonlocalBVPSolution
    hab hφ hμ_lo hμ_hi zero_le_one le_rfl hδ hτ hΛ hMap hL₀ hL₁ hLip hz)⟩

/-! ### 6. Resonance Counterexample to the Unguarded Signed Contraction Condition -/

/-- **Erratum 2 counterexample**: for $\mu = 3/2, \nu = 1$ ($\xi = 2$), $\varphi = \mathrm{id}$
on $[0, 1]$, and $16 \int_0^{1/2} y$ ($\Lambda = -1 \ne 0$), there exist $K > 0$, $L = 1/2$, and
$f(t, x, y) = a(t) x + \frac{1}{2} y + h_0(t)$ continuous on $(0, 1] \times \mathbb{R}^2$
satisfying $(H1)$ and signed $\sigma < 0 < 1$ with no integral or classical BVP solution. -/
theorem thm4_1_counterexample_signed_sigma :
    let lam : Fin 1 → ℝ := fun _ ↦ 16; let δ : Fin 1 → ℝ := fun _ ↦ 1
    let τ : Fin 1 → ℝ := fun _ ↦ 1 / 2
    ∃ (K : ℝ) (f : ℝ → ℝ → ℝ → ℝ),
      0 < K ∧ ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (Ioc 0 1 ×ˢ univ) ∧
      MapsWeightedSpace (2 - hilferXi (3 / 2) 1) 0 1 id f ∧
      IsImplicitLipschitzOn 0 1 K (1 / 2) f ∧ nonlocalLambda (3 / 2) 1 0 1 id lam δ τ ≠ 0 ∧
      contractionSigma (3 / 2) 1 0 1 K (1 / 2) id lam δ τ < 1 ∧
      (¬ ∃ y : ℝ → ℝ, IsImplicitIntegralBVPSolution (3 / 2) 1 0 1 id lam δ τ f y) ∧
      (¬ ∃ y : ℝ → ℝ, IsImplicitNonlocalBVPSolution (3 / 2) 1 0 1 id lam δ τ f y) := by
  intro lam δ τ; let RL : (ℝ → ℝ) → ℝ → ℝ := riemannLiouvilleIntegral (3 / 2) 0
  have hξ2 := hilferXi_one_right (3 / 2); have hG2 : Real.Gamma 2 = 1 := by simp
  have h2ξ : 2 - hilferXi (3 / 2) 1 = 0 := by rw [hξ2, sub_self]
  have hΛ : nonlocalLambda (3 / 2) 1 0 1 id lam δ τ = -1 := by
    rw [nonlocalLambda_def, hξ2]; simp [lam, δ, τ]; norm_num
  have hG72 : 0 < Real.Gamma (7 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  let α₀ : ℝ := 1 - 32 / 7 * (1 / 2 : ℝ) ^ (7 / 2 : ℝ)
  have hα₀ : 0 < α₀ := by
    have := (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (by norm_num : (3 : ℝ) ≤ 7 / 2)).trans_eq (by norm_num : (1 / 2 : ℝ) ^ (3 : ℝ) = 1 / 8)
    dsimp only [α₀]; linarith
  let c₁ : ℝ := α₀⁻¹; let d : ℝ := c₁ * Real.Gamma (7 / 2)
  have hd : 0 < d := mul_pos (inv_pos.mpr hα₀) hG72
  let c : ℝ → ℝ := fun s ↦ d / (1 + c₁ * (max 0 s) ^ (3 / 2 : ℝ))
  let φc : ℝ → ℝ := fun t ↦ t + c₁ * (max 0 t) ^ (5 / 2 : ℝ)
  let h₀ : ℝ → ℝ := fun t ↦ max 0 (t - 1 / 2)
  have hh₀ : Continuous h₀ := continuous_const.max (continuous_id.sub continuous_const)
  have hc_c : Continuous c := continuous_const.div (continuous_const.add (continuous_const.mul
    ((continuous_const.max continuous_id).rpow_const fun _ ↦ Or.inr (by norm_num)))) fun s ↦
    (by positivity : 0 < 1 + c₁ * (max 0 s) ^ (3 / 2 : ℝ)).ne'
  have hc0 : ∀ s, 0 ≤ c s := fun s ↦ by dsimp only [c]; positivity
  have hcd : ∀ s, c s ≤ d := fun s ↦ div_le_self hd.le (le_add_of_nonneg_right (by positivity))
  have hφc_c : Continuous φc := continuous_id.add (continuous_const.mul
    ((continuous_const.max continuous_id).rpow_const fun _ ↦ Or.inr (by norm_num)))
  have hφc_eq : ∀ t ∈ Icc (0 : ℝ) 1, φc t = t + RL (fun s ↦ c s * φc s) t := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | ht0
    · simp [φc, RL, riemannLiouvilleIntegral_same]
    · have hcg : RL (fun s ↦ c s * φc s) t = RL (d • fun s ↦ (s - 0) ^ ((2 : ℝ) - 1)) t :=
        riemannLiouvilleIntegral_congr fun s hs ↦ by
          have := hs.1; have hdn := (by positivity : 0 < 1 + c₁ * s ^ (3 / 2 : ℝ)).ne'
          have hsp : s * s ^ (3 / 2 : ℝ) = s ^ (5 / 2 : ℝ) := by
            nth_rw 1 [← Real.rpow_one s]; rw [← Real.rpow_add hs.1]; norm_num
          dsimp only [c, φc, Pi.smul_apply, smul_eq_mul]
          rw [max_eq_right hs.1.le, sub_zero, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
            show s + c₁ * s ^ (5 / 2 : ℝ) = s * (1 + c₁ * s ^ (3 / 2 : ℝ)) by rw [← hsp]; ring]
          field_simp [hdn]
      dsimp only [RL] at hcg ⊢
      rw [hcg, riemannLiouvilleIntegral_const_smul, smul_eq_mul, riemannLiouvilleIntegral_sub_rpow
        (by norm_num) (by norm_num) ht0, sub_zero, show (2 : ℝ) - 1 + 1 = 2 by norm_num, hG2,
        show (3 / 2 : ℝ) + (2 - 1) + 1 = 7 / 2 by norm_num,
        show (3 / 2 : ℝ) + (2 - 1) = 5 / 2 by norm_num]
      dsimp only [φc, d]; rw [max_eq_right ht0.le]; field_simp [hG72.ne']
  have hΔ : φc 1 = 16 * ∫ s in (0 : ℝ)..(1 / 2), φc s := by
    have hp : ∫ s in (0 : ℝ)..(1 / 2), (max 0 s) ^ (5 / 2 : ℝ) = 2 / 7 * (1 / 2 : ℝ) ^ (7 / 2 : ℝ)
      := by rw [intervalIntegral.integral_congr (g := fun s ↦ s ^ (5 / 2 : ℝ)) fun s hs ↦ by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs; rw [max_eq_right hs.1],
        integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num)]; norm_num; ring
    have hi1 : IntervalIntegrable (fun s : ℝ ↦ s) volume 0 (1 / 2) :=
      continuous_id.intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun s : ℝ ↦ c₁ * (max 0 s) ^ (5 / 2 : ℝ)) volume 0 (1 / 2) :=
      (continuous_const.mul ((continuous_const.max continuous_id).rpow_const fun _ ↦ Or.inr
        (by norm_num))).intervalIntegrable _ _
    have hcα := inv_mul_cancel₀ hα₀.ne'
    rw [show φc 1 = 1 + c₁ by dsimp only [φc]; norm_num [Real.one_rpow],
      show ∫ s in (0 : ℝ)..(1 / 2), φc s = 1 / 8 + c₁ * (2 / 7 * (1 / 2 : ℝ) ^ (7 / 2 : ℝ)) by
        rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
          integral_id, hp]; norm_num]
    dsimp only [c₁, α₀] at hcα ⊢; linarith
  let f : ℝ → ℝ → ℝ → ℝ := fun t x y ↦ c t / 2 * x + (1 / 2 : ℝ) * y + h₀ t
  have hmap : MapsWeightedSpace (2 - hilferXi (3 / 2) 1) 0 1 id f := by
    rw [h2ξ, mapsWeightedSpace_def]; rintro y g hy hg
    rw [memPsiWeightedContinuousOn_iff] at hy hg ⊢
    obtain ⟨gy, hgyc, hgy⟩ := hy; obtain ⟨gg, hggc, hgg⟩ := hg
    refine ⟨fun t ↦ c t / 2 * gy t + (1 / 2 : ℝ) * gg t + h₀ t,
      (((hc_c.continuousOn.div_const 2).mul hgyc).add (continuousOn_const.mul hggc)).add
        hh₀.continuousOn, fun t ht ↦ ?_⟩
    dsimp only [f]; rw [Real.rpow_zero, one_smul, show gy t = y t by simpa using hgy t ht,
      show gg t = g t by simpa using hgg t ht]
  have hlip : IsImplicitLipschitzOn 0 1 (d / 2) (1 / 2) f := by
    rw [isImplicitLipschitzOn_def]; intro t _ x₁ x₂ y₁ y₂
    have hct : |c t / 2| ≤ d / 2 := (abs_of_nonneg (div_nonneg (hc0 t) zero_le_two)).symm ▸
      div_le_div_of_nonneg_right (hcd t) zero_le_two
    calc |f t x₁ y₁ - f t x₂ y₂| = |c t / 2 * (x₁ - x₂) + 1 / 2 * (y₁ - y₂)| := by
          dsimp only [f]; ring_nf
      _ ≤ |c t / 2 * (x₁ - x₂)| + |1 / 2 * (y₁ - y₂)| := abs_add_le _ _
      _ ≤ d / 2 * |x₁ - x₂| + 1 / 2 * |y₁ - y₂| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; gcongr
  have hσ : contractionSigma (3 / 2) 1 0 1 (d / 2) (1 / 2) id lam δ τ < 1 := by
    rw [contractionSigma_def, boundaryOmega_def, hξ2, hΛ]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, id_eq, sub_zero,
      Real.one_rpow, show (2 : ℝ) - 1 = 1 by norm_num, Real.Gamma_one, hG2, lam, δ,
      show (2 : ℝ) + 3 / 2 - 1 = 5 / 2 by norm_num,
      show (2 : ℝ) + 3 / 2 + 1 - 1 = 7 / 2 by norm_num]
    have : 0 < d / 2 / (1 - 1 / 2) * (16 / Real.Gamma (7 / 2)) :=
      mul_pos (div_pos (half_pos hd) (by norm_num)) (div_pos (by norm_num) hG72)
    linarith [show d / 2 * 1 * 1 / (1 - 1 / 2) * (1 / (1 * -(1 : ℝ)) * (16 * 1 / Real.Gamma (7 / 2)
      + (Real.Gamma (5 / 2))⁻¹) + (Real.Gamma (5 / 2))⁻¹) =
      -(d / 2 / (1 - 1 / 2) * (16 / Real.Gamma (7 / 2))) by
        rw [show (1 : ℝ) / (1 * -(1 : ℝ)) = -1 by norm_num]; ring]
  have hno : ¬ ∃ y : ℝ → ℝ, IsImplicitIntegralBVPSolution (3 / 2) 1 0 1 id lam δ τ f y := by
    rintro ⟨y, hy_sol⟩
    obtain ⟨g, hg_mem, hg_fp, hy_eq⟩ :=
      (isImplicitIntegralBVPSolution_def (3 / 2) 1 0 1 id lam δ τ f y).mp hy_sol
    let A := boundaryCoeff (3 / 2) 1 0 1 id lam δ τ g
    have hlin : ∀ t ∈ Icc (0 : ℝ) 1, y t = A * t + RL g t := fun t ht ↦ by
      rw [hy_eq ht]; rcases ht.1.eq_or_lt with rfl | ht0
      · rw [linearIntegralSolution_at_left 0 1 id lam δ τ g (μ := 3 / 2) (ν := 1) (by norm_num)
          (by norm_num) zero_le_one, mul_zero, zero_add]; dsimp only [RL]
        rw [riemannLiouvilleIntegral_same]
      · rw [linearIntegralSolution_apply, hξ2]; simp only [id_eq, sub_zero,
          show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, psiRiemannLiouvilleIntegral_id,
          mul_comm t A, A, RL]
    have hg_RL : ContinuousOn (RL g) (Icc 0 1) :=
      (continuousOn_Icc_psiRiemannLiouvilleIntegral_of_lt
        (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 3 / 2)
        zero_lt_one (isPsiScaleOn_id zero_lt_one) (by simpa [h2ξ] using hg_mem)).congr
        fun _ _ ↦ (psiRiemannLiouvilleIntegral_id _ _ _ _).symm
    have hyc : ContinuousOn y (Icc 0 1) := ((continuousOn_const.mul continuousOn_id).add
      hg_RL).congr fun t ht ↦ by simpa [Pi.add_apply, Pi.mul_apply, id_eq] using hlin t ht
    have hy_bnd : y 1 = 16 * ∫ s in (0 : ℝ)..(1 / 2), y s := by
      have hL1 := hlin 1 ⟨zero_le_one, le_rfl⟩
      have hA : A = boundaryCoeff (3 / 2) 1 0 1 id lam δ τ g := rfl
      rw [boundaryCoeff_def, hξ2, hΛ, hG2, mul_one, inv_neg, inv_one,
        psiRiemannLiouvilleIntegral_id,
        show (∑ i : Fin 1, lam i * psiRiemannLiouvilleIntegral ((3 / 2 : ℝ) + δ i) 0 id g (τ i))
          = 16 * riemannLiouvilleIntegral (1 + 3 / 2) 0 g (1 / 2) by
          simp [lam, δ, τ, psiRiemannLiouvilleIntegral_id, add_comm]] at hA
      have hsemi := psiRiemannLiouvilleIntegral_comp_of_memPsiWeightedContinuousOn (μ := 1)
        (χ := 3 / 2) (γ := 0) (a := 0) (b := 1) (x := 1 / 2) (ψ := id) zero_lt_one (by norm_num)
        zero_lt_one zero_lt_one (isPsiScaleOn_id zero_lt_one) (by simpa [h2ξ] using hg_mem)
        (by norm_num)
      rw [psiRiemannLiouvilleIntegral_id, psiRiemannLiouvilleIntegral_id,
        riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by norm_num)] at hsemi
      have hi1 : IntervalIntegrable (fun s : ℝ ↦ A * s) volume 0 (1 / 2) :=
        (continuous_const.mul continuous_id).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (RL g) volume 0 (1 / 2) :=
        (hg_RL.mono (Icc_subset_Icc_right (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
      rw [intervalIntegral.integral_congr (g := fun s ↦ A * s + RL g s) fun s hs ↦ by
          rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
          exact hlin s ⟨hs.1, hs.2.trans (by norm_num)⟩,
        intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul, integral_id,
        (intervalIntegral.integral_congr fun s _ ↦
          (psiRiemannLiouvilleIntegral_id _ _ _ _).symm).trans hsemi]
      dsimp only [RL] at hL1; linarith
    let v : ℝ → ℝ := fun t ↦ y t - A * φc t
    have hc2 : ContinuousOn (fun s ↦ 2 * h₀ s) (Icc 0 1) := continuousOn_const.mul hh₀.continuousOn
    have hvc : ContinuousOn v (Icc 0 1) := hyc.sub (continuousOn_const.mul hφc_c.continuousOn)
    have hRL : ∀ {w : ℝ → ℝ}, ContinuousOn w (Icc 0 1) → ∀ t ∈ Icc (0 : ℝ) 1,
        RiemannLiouvilleIntegrable (3 / 2) 0 w t := fun hw _ ht ↦
      ContinuousOn.riemannLiouvilleIntegrable (by norm_num) (hw.mono (Icc_subset_Icc_right ht.2))
    have hv_eq : ∀ t ∈ Icc (0 : ℝ) 1, v t = RL (fun s ↦ c s * v s + 2 * h₀ s) t := fun t ht ↦ by
      have hy_int : y t = A * t + RL (fun s ↦ c s * y s + 2 * h₀ s) t := by
        rw [hlin t ht]; congr 1; exact riemannLiouvilleIntegral_congr fun s hs ↦ by
          have hfp := hg_fp s ⟨hs.1, hs.2.le.trans ht.2⟩
          rw [← hy_eq (Ioc_subset_Icc_self ⟨hs.1, hs.2.le.trans ht.2⟩)] at hfp
          dsimp only [f] at hfp; linarith
      have hs := riemannLiouvilleIntegral_sub (hRL ((hc_c.continuousOn.mul hyc).add hc2) t ht)
        ((hRL (hc_c.continuousOn.mul hφc_c.continuousOn) t ht).smul A)
      rw [riemannLiouvilleIntegral_const_smul, smul_eq_mul] at hs
      exact (by dsimp only [v, RL]; rw [hy_int, hφc_eq t ht]; ring :
        v t = RL (fun s ↦ c s * y s + 2 * h₀ s) t - A * RL (fun s ↦ c s * φc s) t).trans
        (hs.symm.trans (riemannLiouvilleIntegral_congr fun _ _ ↦ by
          dsimp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, v]
          ring))
    have hgr : ∀ T > 0, ∀ u : ℝ → ℝ, ContinuousOn u (Icc 0 T) → (∀ s ∈ Icc 0 T, 0 ≤ u s) →
        u 0 ≤ 0 → (∀ t ∈ Ioc 0 T, u t ≤ d * RL u t) → ∀ t ∈ Icc 0 T, u t = 0 :=
      fun T hT u huc hun hu0 hule t ht ↦ le_antisymm
        ((psi_fractional_gronwall_Icc_of_psiRiemannLiouvilleIntegral_le (v := fun _ ↦ 0) hT
          (isPsiScaleOn_id hT) (by norm_num : (0 : ℝ) < 3 / 2) hd.le (fun _ _ ↦ le_rfl)
          monotoneOn_const (fun s hs ↦ hun s (Ioc_subset_Icc_self hs))
          (huc.intervalIntegrable_of_Icc hT.le) hu0 (fun s hs ↦ by
            simpa [psiRiemannLiouvilleIntegral_id] using hule s hs) ht).trans_eq (zero_mul _))
        (hun t ht)
    have hmd : ∀ {u w : ℝ → ℝ}, ContinuousOn u (Icc 0 1) → ContinuousOn w (Icc 0 1) →
        ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → (∀ r ∈ Ioo 0 s, w r ≤ d * u r) → RL w s ≤ d * RL u s := by
      intro u w huc hwc s hs hb
      simpa only [show ((fun _ ↦ d) * _) = d • _ from rfl,
        riemannLiouvilleIntegral_const_smul, smul_eq_mul] using riemannLiouvilleIntegral_mono_on
        (by norm_num : (0 : ℝ) < 3 / 2) (hRL hwc s hs)
        (hRL ((continuousOn_const (c := d)).mul huc) s hs) hb
    have hv0 : v 0 = 0 := by
      simpa [RL, riemannLiouvilleIntegral_same] using hv_eq 0 ⟨le_rfl, zero_le_one⟩
    have hv_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ v t := fun t ht ↦ by
      let u : ℝ → ℝ := fun s ↦ max 0 (-v s)
      have huc : ContinuousOn u (Icc 0 1) := (continuousOn_const (c := (0 : ℝ))).sup hvc.neg
      have huz := hgr 1 zero_lt_one u huc (fun _ _ ↦ le_max_left _ _) (by simp [u, hv0])
        fun s hs ↦ by
          have hneg := hmd huc ((hc_c.continuousOn.mul hvc).add hc2).neg (Ioc_subset_Icc_self hs)
            fun r hr ↦ by
              have := le_max_left (0 : ℝ) (r - 1 / 2)
              have := mul_le_mul_of_nonneg_left (le_max_right 0 (-v r)) (hc0 r)
              have := mul_le_mul_of_nonneg_right (hcd r) (le_max_left 0 (-v r))
              dsimp only [Pi.neg_apply, Pi.add_apply, Pi.mul_apply, h₀, u]; linarith
          dsimp only [RL] at hneg ⊢; rw [riemannLiouvilleIntegral_neg] at hneg
          have hvs := hv_eq s (Ioc_subset_Icc_self hs); dsimp only [RL] at hvs
          change -riemannLiouvilleIntegral (3 / 2) 0 (fun s ↦ c s * v s + 2 * h₀ s) s ≤
            d * riemannLiouvilleIntegral (3 / 2) 0 u s at hneg
          exact max_le (mul_nonneg hd.le (riemannLiouvilleIntegral_nonneg (by norm_num)
            fun _ _ ↦ le_max_left _ _)) (by linarith)
      linarith [huz t ht, le_max_right (0 : ℝ) (-v t)]
    have h0h : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc_right (by norm_num)
    have hv_half : ∀ t ∈ Icc (0 : ℝ) (1 / 2), v t = 0 := hgr (1 / 2) (by norm_num) v (hvc.mono h0h)
      (fun s hs ↦ hv_nn s (h0h hs)) hv0.le fun s hs ↦ by
        have hs1 := h0h (Ioc_subset_Icc_self hs); rw [hv_eq s hs1]
        refine hmd hvc ((hc_c.continuousOn.mul hvc).add hc2) hs1 fun r hr ↦ ?_
        have hr1 : r ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le, hr.2.le.trans hs1.2⟩
        dsimp only [Pi.add_apply, Pi.mul_apply]
        rw [show h₀ r = 0 from max_eq_left (by linarith [hr.2, hs.2]), mul_zero, add_zero]
        exact mul_le_mul_of_nonneg_right (hcd r) (hv_nn r hr1)
    have hv1 : 0 < v 1 := by
      have hm := riemannLiouvilleIntegral_mono_on (by norm_num : (0 : ℝ) < 3 / 2)
        (hRL hc2 1 ⟨zero_le_one, le_rfl⟩) (hRL ((hc_c.continuousOn.mul hvc).add hc2) 1
        ⟨zero_le_one, le_rfl⟩) fun s hs ↦ by
          have := mul_nonneg (hc0 s) (hv_nn s (Ioo_subset_Icc_self hs))
          dsimp only [Pi.add_apply, Pi.mul_apply]; linarith
      have hhp : 0 < RL h₀ 1 := by
        dsimp only [RL]
        rw [riemannLiouvilleIntegral_eq_inv_gamma_smul_intervalIntegral h₀ zero_le_one, smul_eq_mul]
        exact mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos (by norm_num)))
          (intervalIntegral.integral_pos zero_lt_one ((((continuousOn_const (c := (1 : ℝ))).sub
            continuousOn_id).rpow_const fun _ _ ↦ Or.inr (by norm_num)).mul hh₀.continuousOn)
            (fun _ hs ↦ mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2) _) (le_max_left _ _))
            ⟨3 / 4, ⟨by norm_num, by norm_num⟩, mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
            (by dsimp only [h₀]; norm_num)⟩)
      rw [show (fun s ↦ 2 * h₀ s) = (2 : ℝ) • h₀ from rfl, riemannLiouvilleIntegral_const_smul,
        smul_eq_mul] at hm
      have hve := hv_eq 1 ⟨zero_le_one, le_rfl⟩; dsimp only [RL] at hm hhp hve
      change 2 * riemannLiouvilleIntegral (3 / 2) 0 h₀ 1 ≤
        riemannLiouvilleIntegral (3 / 2) 0 (fun s ↦ c s * v s + 2 * h₀ s) 1 at hm
      linarith
    have hvi : ∫ s in (0 : ℝ)..(1 / 2), v s = 0 := (intervalIntegral.integral_congr
      (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs; exact hv_half s hs).trans (by simp)
    have hie : (∫ s in (0 : ℝ)..(1 / 2), v s) =
        (∫ s in (0 : ℝ)..(1 / 2), y s) - A * (∫ s in (0 : ℝ)..(1 / 2), φc s) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
        ((hyc.mono h0h).intervalIntegrable_of_Icc (by norm_num))
        (((hφc_c.continuousOn.mono h0h).intervalIntegrable_of_Icc (by norm_num)).const_mul A)]
    have hvb : v 1 = 16 * ∫ s in (0 : ℝ)..(1 / 2), v s := by
      dsimp only [v]; rw [hie, hy_bnd, hΔ]; ring
    rw [hvi, mul_zero] at hvb; linarith
  have hf_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) (Ioc 0 1 ×ˢ univ) :=
    ((((hc_c.comp continuous_fst).div_const 2).mul (continuous_fst.comp continuous_snd)).add
      (continuous_const.mul (continuous_snd.comp continuous_snd))).add
      (hh₀.comp continuous_fst) |>.continuousOn
  exact ⟨d / 2, f, half_pos hd, hf_cont, hmap, hlip, by rw [hΛ]; norm_num, hσ, hno,
    fun ⟨y, hy⟩ ↦ hno ⟨y, isImplicitIntegralBVPSolution_of_isImplicitNonlocalBVPSolution
      zero_lt_one (isPsiScaleOn_id zero_lt_one) (by norm_num) (by norm_num) zero_le_one le_rfl
      (fun _ ↦ zero_lt_one) (fun _ ↦ ⟨by norm_num, by norm_num⟩) (by rw [hΛ]; norm_num) hmap
      (by norm_num) (by norm_num) hlip hy⟩⟩

/-- **Regularity counterexample for Theorem 4.1 when $\nu > 0$**: for $\mu = 3/2$, $\nu = 1$,
$\varphi = \mathrm{id}$, $\lambda_1 = \delta_1 = 1$, $\tau_1 = 1/2$, `sqrtShiftRhs` satisfies
$(H1)$, joint continuity, $0 < \Lambda$, $\lambda_i \ge 0$, and $\sigma < 1$, and admits a unique
`IsImplicitIntegralBVPSolution`, yet admits **no** classical `IsImplicitNonlocalBVPSolution`. -/
theorem thm4_1_counterexample_classical_of_pos_nu :
    let lam : Fin 1 → ℝ := fun _ ↦ 1; let δ : Fin 1 → ℝ := fun _ ↦ 1
    let τ : Fin 1 → ℝ := fun _ ↦ 1 / 2
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ sqrtShiftRhs p.1 p.2.1 p.2.2) (Ioc 0 1 ×ˢ univ) ∧
      MapsWeightedSpace (2 - hilferXi (3 / 2) 1) 0 1 id sqrtShiftRhs ∧
      IsImplicitLipschitzOn 0 1 (1 / 100) (1 / 100) sqrtShiftRhs ∧
      0 < nonlocalLambda (3 / 2) 1 0 1 id lam δ τ ∧
      (∀ i : Fin 1, 0 ≤ lam i) ∧
      contractionSigma (3 / 2) 1 0 1 (1 / 100) (1 / 100) id lam δ τ < 1 ∧
      (∃ y : ℝ → ℝ, IsImplicitIntegralBVPSolution (3 / 2) 1 0 1 id lam δ τ sqrtShiftRhs y ∧
        ∀ z : ℝ → ℝ,
          IsImplicitIntegralBVPSolution (3 / 2) 1 0 1 id lam δ τ sqrtShiftRhs z →
            EqOn z y (Icc 0 1)) ∧
      ¬ ∃ y : ℝ → ℝ, IsImplicitNonlocalBVPSolution (3 / 2) 1 0 1 id lam δ τ sqrtShiftRhs y := by
  intro lam δ τ
  obtain ⟨hcont, hmap, hlip, hΛ, hσ, _, hno⟩ := thm3_2_counterexample_classical
  have hσ_abs : contractionSigmaAbs (3 / 2) 1 0 1 (1 / 100) (1 / 100) id lam δ τ < 1 := by
    rw [contractionSigmaAbs_eq_contractionSigma_of_pos (3 / 2) 1 0 1 _ _ id hΛ
      fun _ ↦ zero_le_one]
    exact hσ
  have hex := existsUnique_isImplicitIntegralBVPSolution_on_Icc zero_lt_one
    (isPsiScaleOn_id zero_lt_one) (by norm_num) (by norm_num) zero_le_one (fun _ ↦ zero_lt_one)
    (fun _ ↦ ⟨by norm_num, by norm_num⟩) hΛ.ne' (by norm_num) (by norm_num) (by norm_num) hmap
    hlip hσ_abs
  exact ⟨hcont.continuousOn, hmap, hlip, hΛ, fun _ ↦ zero_le_one, hσ, hex, hno⟩

end Papers.arxiv_2001_08479
